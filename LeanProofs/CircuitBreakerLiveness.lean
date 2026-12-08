import LeanProofs.CircuitBreaker

/-!
# Circuit Breaker Liveness

Safety says nothing bad happens; liveness says something good
eventually does. This module extends the circuit breaker with:

1. An inductive trace predicate, proved equivalent to the fold-based
   `run`, so properties can be stated either way.
2. A negative result: no number of ordinary `success` events ever
   closes an open breaker. The naive liveness reading "n consecutive
   successes close the breaker" is false in this model — only the
   tick-then-probe protocol recovers.
3. A positive liveness theorem: from any open state, a schedule that
   keeps the breaker undisturbed until a tick past the timeout, then
   probes successfully, reaches the closed state — even with arbitrary
   neutral events interleaved.
4. A well-formedness predicate (monotone timestamps), a decidable
   checker proved equivalent to it, and a proof that recovery
   schedules can always be chosen well-formed.

Classical fairness ("infinitely often", weak/strong fairness) is a
property of infinite executions and is out of reach for a finite-trace
model; the liveness here is stated per finite schedule, with the
schedule's recovery events as an explicit hypothesis.
-/

namespace CircuitBreaker

/-- Timestamps carried by an event; `success` carries none. -/
def Event.time? : Event → Option Nat
  | .success => none
  | .failure t => some t
  | .tick t => some t
  | .probeSuccess t => some t
  | .probeFailure t => some t

/-- `run` distributes over concatenation of schedules. -/
theorem run_append (cfg : Config) (xs ys : List Event) :
    run cfg (xs ++ ys) = ys.foldl (step cfg) (run cfg xs) := by
  rw [run, run, List.foldl_append]

/-- The inductive trace predicate: `Star cfg s es s'` holds when
    feeding `es` to `step` from `s` lands in `s'`. -/
inductive Star (cfg : Config) : State → List Event → State → Prop
  | refl (s : State) : Star cfg s [] s
  | cons {s s' s'' : State} {e : Event} {es : List Event} :
      s' = step cfg s e → Star cfg s' es s'' → Star cfg s (e :: es) s''

theorem star_iff_foldl (cfg : Config) (s s' : State) (es : List Event) :
    Star cfg s es s' ↔ es.foldl (step cfg) s = s' := by
  constructor
  · intro h
    induction h with
    | refl s => rfl
    | cons he _ ih => subst he; simpa [List.foldl_cons] using ih
  · induction es generalizing s with
    | nil => intro h; simp at h; subst h; exact .refl s
    | cons e es ih =>
      intro h
      rw [List.foldl_cons] at h
      exact .cons rfl (ih _ h)

/-- From a state, reachability of a state by some event list. -/
def Reaches (cfg : Config) (s s' : State) : Prop :=
  ∃ es, Star cfg s es s'

/-- Reflexivity and transitivity make `Reaches` a preorder on states. -/
theorem reaches_refl (cfg : Config) (s : State) : Reaches cfg s s :=
  ⟨[], .refl s⟩

theorem reaches_trans (cfg : Config) {s₁ s₂ s₃ : State}
    (h₁ : Reaches cfg s₁ s₂) (h₂ : Reaches cfg s₂ s₃) : Reaches cfg s₁ s₃ := by
  obtain ⟨es₁, h₁⟩ := h₁
  obtain ⟨es₂, h₂⟩ := h₂
  refine ⟨es₁ ++ es₂, ?_⟩
  rw [star_iff_foldl] at *
  rw [List.foldl_append, h₁, h₂]

/-- **Negative liveness result.** Ordinary successes are no-ops while
    the breaker is open: no number of consecutive `success` events
    closes it. Any liveness claim phrased as "successes eventually
    close the breaker" is false in this model; recovery must go
    through the tick-then-probe protocol. -/
theorem successes_never_close (cfg : Config) (es : List Event) (t : Nat)
    (h : run cfg es = .opened t) (n : Nat) :
    run cfg (es ++ List.replicate n .success) = .opened t := by
  have key : ∀ n, (List.replicate n .success).foldl (step cfg) (.opened t)
      = .opened t := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
  rw [run_append, h, key]

/-- Events that leave an open breaker untouched at `opened t`: anything
    except a tick whose timestamp is far enough past `t`. -/
def StaysOpen (cfg : Config) (t : Nat) : Event → Prop
  | .tick T => T - t < cfg.timeout
  | _ => True

theorem step_opened_stays (cfg : Config) (t : Nat) (e : Event)
    (h : StaysOpen cfg t e) : step cfg (.opened t) e = .opened t := by
  cases e with
  | tick T =>
    have hlt : T - t < cfg.timeout := h
    simp only [step]
    split
    · rename_i hge; exact absurd hge (by omega)
    · rfl
  | success | failure _ | probeSuccess _ | probeFailure _ => rfl

theorem foldl_stays_open (cfg : Config) (t : Nat) :
    ∀ (pre : List Event), (∀ e ∈ pre, StaysOpen cfg t e) →
      pre.foldl (step cfg) (.opened t) = .opened t
  | [], _ => rfl
  | e :: pre, h => by
    rw [List.foldl_cons, step_opened_stays cfg t e (h e List.mem_cons_self)]
    exact foldl_stays_open cfg t pre (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- **Safety dual of liveness**: while open, the breaker stays open —
    with the same `openedAt` — until a tick past the timeout arrives.
    Note the transition function never moves `openedAt` while open, so
    the open state's payload is frozen along such stretches. -/
theorem opened_persists (cfg : Config) (es pre : List Event) (t : Nat)
    (h : run cfg es = .opened t)
    (hpre : ∀ e ∈ pre, StaysOpen cfg t e) :
    run cfg (es ++ pre) = .opened t := by
  rw [run_append, h, foldl_stays_open cfg t pre hpre]

/-- Events that are no-ops in the half-open state. -/
def NeutralHalfOpen : Event → Prop
  | .success | .failure _ | .tick _ => True
  | _ => False

theorem step_halfOpen_neutral (cfg : Config) (e : Event)
    (h : NeutralHalfOpen e) : step cfg .halfOpen e = .halfOpen := by
  cases e with
  | success | failure _ | tick _ => rfl
  | probeSuccess _ | probeFailure _ => simp [NeutralHalfOpen] at h

theorem foldl_neutral_halfOpen (cfg : Config) :
    ∀ (mid : List Event), (∀ e ∈ mid, NeutralHalfOpen e) →
      mid.foldl (step cfg) .halfOpen = .halfOpen
  | [], _ => rfl
  | e :: mid, h => by
    rw [List.foldl_cons, step_halfOpen_neutral cfg e (h e List.mem_cons_self)]
    exact foldl_neutral_halfOpen cfg mid (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- **Positive liveness.** From any open state at `opened t`, any
    schedule of the shape

      neutral-while-open events, then a tick at `T ≥ t + timeout`,
      then half-open-neutral events, then a successful probe

    drives the breaker to `closed 0`. The neutral stretches may be
    arbitrarily long and interleaved with real traffic (`failure`
    events included — while open or half-open they are no-ops). -/
theorem liveness (cfg : Config) (es pre mid : List Event) (t T T' : Nat)
    (h : run cfg es = .opened t)
    (hpre : ∀ e ∈ pre, StaysOpen cfg t e)
    (hT : t + cfg.timeout ≤ T)
    (hmid : ∀ e ∈ mid, NeutralHalfOpen e) :
    run cfg (es ++ pre ++ [.tick T] ++ mid ++ [.probeSuccess T']) = .closed 0 := by
  rw [run_append, run_append, run_append, run_append, h]
  rw [foldl_stays_open cfg t pre hpre]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show step cfg (.opened t) (.tick T) = .halfOpen by
    simp only [step]; rw [if_pos (show cfg.timeout ≤ T - t by omega)]]
  rw [foldl_neutral_halfOpen cfg mid hmid]
  rfl

/-- The two-event recovery schedule is a special case. -/
theorem recovery (cfg : Config) (es : List Event) (t T : Nat)
    (h : run cfg es = .opened t) (hT : t + cfg.timeout ≤ T) :
    run cfg (es ++ [.tick T, .probeSuccess T]) = .closed 0 := by
  rw [run_append, h]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show step cfg (.opened t) (.tick T) = .halfOpen by
    simp only [step]; rw [if_pos (show cfg.timeout ≤ T - t by omega)]]
  rfl

/-- Non-decreasing check on a list of timestamps. -/
def isNondecreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a ≤ b) && isNondecreasing (b :: rest)

/-- The boolean check decides exactly `List.Pairwise (· ≤ ·)`. -/
theorem isNondecreasing_iff : ∀ l, isNondecreasing l = true ↔ l.Pairwise (· ≤ ·)
  | [] => by simp [isNondecreasing]
  | [a] => by simp [isNondecreasing]
  | a :: b :: rest => by
    simp only [isNondecreasing, Bool.and_eq_true, decide_eq_true_eq]
    rw [isNondecreasing_iff (b :: rest),
      List.pairwise_cons (R := (· ≤ ·)) (a := a) (l := b :: rest)]
    constructor
    · rintro ⟨hab, hpair⟩
      refine ⟨fun x hx => ?_, hpair⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · have := (List.pairwise_cons.mp hpair).1 x hx'
        omega
    · rintro ⟨hall, hpair⟩
      exact ⟨hall b List.mem_cons_self, hpair⟩

/-- A schedule is well-formed when its timestamps are non-decreasing. -/
def WellFormed (es : List Event) : Prop :=
  (es.filterMap Event.time?).Pairwise (· ≤ ·)

/-- The decidable checker for well-formedness. -/
def wellFormedB (es : List Event) : Bool :=
  isNondecreasing (es.filterMap Event.time?)

theorem wellFormedB_iff (es : List Event) : wellFormedB es = true ↔ WellFormed es :=
  isNondecreasing_iff _

/-- Recovery schedules can always be chosen well-formed: if every
    timestamp in `es` is at most `T` and `T ≤ T'`, appending the
    two-event recovery keeps the schedule well-formed. -/
theorem wellFormed_recovery (es : List Event) (T T' : Nat)
    (hes : WellFormed es)
    (hbound : ∀ t ∈ es.filterMap Event.time?, t ≤ T)
    (hTT' : T ≤ T') :
    WellFormed (es ++ [.tick T, .probeSuccess T']) := by
  have htimes : ([.tick T, .probeSuccess T'] : List Event).filterMap Event.time?
      = [T, T'] := rfl
  rw [WellFormed, List.filterMap_append, htimes, List.pairwise_append]
  refine ⟨hes, by simp [List.pairwise_cons, hTT'], fun a ha b hb => ?_⟩
  have hb' : b = T ∨ b = T' := by simpa using hb
  rcases hb' with rfl | rfl
  · exact hbound a ha
  · exact Nat.le_trans (hbound a ha) hTT'

/-- Example: a full trip-and-recover execution. Three failures trip the
    breaker at t=30; ordinary successes cannot help, but a tick past
    the timeout plus a probe closes it — and the whole schedule is
    well-formed. -/
example :
    run ⟨3, 50⟩ [.failure 10, .failure 20, .failure 30, .success, .success]
      = .opened 30
    ∧ run ⟨3, 50⟩
        ([.failure 10, .failure 20, .failure 30, .success, .success]
          ++ [.tick 100, .probeSuccess 100]) = .closed 0
    ∧ WellFormed
        ([.failure 10, .failure 20, .failure 30, .success, .success]
          ++ [.tick 100, .probeSuccess 100]) :=
  ⟨rfl,
   recovery ⟨3, 50⟩ [.failure 10, .failure 20, .failure 30, .success, .success]
     30 100 rfl (by decide),
   (wellFormedB_iff _).mp rfl⟩

end CircuitBreaker
