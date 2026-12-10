import LeanProofs.CircuitBreaker
import LeanProofs.CircuitBreakerLiveness

/-!
# Trace Temporal Logic

A tiny temporal logic over finite event schedules. States are visited
by folding `step` over an event list; `Always P` holds when `P` is true
at every visited state, `Eventually P` when it is true at some visited
state.

This is a *finite-trace* logic by construction: there is no greatest
fixed point, no "infinitely often". It captures everything the
executable model can express. See `.local/RESEARCH.md` for the
boundary with classical fairness over infinite streams.
-/

namespace CircuitBreaker
namespace Trace

/-- The sequence of states visited starting from `s` under schedule `es`,
    including the initial `s` and the state after every event. Length
    is `es.length + 1`. -/
def states (cfg : Config) (s : State) : List Event → List State
  | [] => [s]
  | e :: es => s :: states cfg (step cfg s e) es

theorem states_length (cfg : Config) (s : State) :
    ∀ es, (states cfg s es).length = es.length + 1
  | [] => rfl
  | e :: es => by
    simp [states, states_length cfg (step cfg s e) es]

/-- `Always P s es` means every state visited while running `es` from `s`
    satisfies `P`. -/
def Always (P : State → Prop) (cfg : Config) (s : State) (es : List Event) : Prop :=
  ∀ t ∈ states cfg s es, P t

/-- `Eventually P s es` means some state visited while running `es` from
    `s` satisfies `P`. -/
def Eventually (P : State → Prop) (cfg : Config) (s : State) (es : List Event) : Prop :=
  ∃ t ∈ states cfg s es, P t

theorem always_nil (P : State → Prop) (cfg : Config) (s : State) :
    Always P cfg s [] ↔ P s := by
  simp [Always, states]

theorem eventually_nil (P : State → Prop) (cfg : Config) (s : State) :
    Eventually P cfg s [] ↔ P s := by
  simp [Eventually, states]

/-- The fundamental duality: `Always P ↔ ¬ Eventually ¬P`. -/
theorem always_not_iff_not_eventually
    (P : State → Prop) (cfg : Config) (s : State) (es : List Event) :
    Always (fun t => ¬ P t) cfg s es ↔ ¬ Eventually P cfg s es := by
  constructor
  · intro h ⟨t, ht, hp⟩
    exact h t ht hp
  · intro h t ht hp
    exact h ⟨t, ht, hp⟩

/-- Dual direction for decidable predicates: `Eventually (¬P) ↔
    ¬ Always P`. Constructive by walking the finite state list. -/
theorem eventually_not_iff_not_always
    (P : State → Prop) [DecidablePred P] (cfg : Config) (s : State)
    (es : List Event) :
    Eventually (fun t => ¬ P t) cfg s es ↔ ¬ Always P cfg s es := by
  constructor
  · rintro ⟨t, ht, hp⟩ h; exact hp (h t ht)
  · intro h
    have : ∀ (l : List State), ¬ (∀ t ∈ l, P t) → ∃ t ∈ l, ¬ P t := by
      intro l
      induction l with
      | nil =>
        intro hn
        exact absurd (fun (t : State) (h : t ∈ ([] : List State)) =>
          (List.not_mem_nil h).elim) hn
      | cons x xs ih =>
        intro hn
        by_cases hx : P x
        · have : ¬ (∀ t ∈ xs, P t) := by
            intro hall; apply hn
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hx
            · exact hall t ht'
          obtain ⟨t, htm, hpt⟩ := ih this
          exact ⟨t, List.mem_cons_of_mem _ htm, hpt⟩
        · exact ⟨x, List.mem_cons_self, hx⟩
    exact this _ h

/-- Monotonicity: strengthening the implication weakens `Eventually`'s
    conclusion. -/
theorem eventually_mono {P Q : State → Prop} (hpq : ∀ t, P t → Q t)
    (cfg : Config) (s : State) (es : List Event) :
    Eventually P cfg s es → Eventually Q cfg s es := by
  rintro ⟨t, ht, hp⟩
  exact ⟨t, ht, hpq t hp⟩

/-- Monotonicity for `Always`, antitone in `P`. -/
theorem always_mono {P Q : State → Prop} (hpq : ∀ t, P t → Q t)
    (cfg : Config) (s : State) (es : List Event) :
    Always P cfg s es → Always Q cfg s es := by
  intro h t ht
  exact hpq t (h t ht)

/-- The initial state is in the trace. -/
theorem states_contains_initial (cfg : Config) (s : State) (es : List Event) :
    s ∈ states cfg s es := by
  cases es <;> simp [states]

/-- The final (fold) state is in the trace. -/
theorem states_contains_last (cfg : Config) (s : State) :
    ∀ es, es.foldl (step cfg) s ∈ states cfg s es
  | [] => by simp [states]
  | e :: es => by
    simp only [states, List.foldl_cons, List.mem_cons]
    exact Or.inr (states_contains_last cfg (step cfg s e) es)

/-- `Always` implies the property holds at the final state. -/
theorem always_implies_last (P : State → Prop) (cfg : Config) (s : State)
    (es : List Event) (h : Always P cfg s es) :
    P (es.foldl (step cfg) s) :=
  h _ (states_contains_last cfg s es)

/-- `Always` implies the property holds at the initial state. -/
theorem always_implies_initial (P : State → Prop) (cfg : Config) (s : State)
    (es : List Event) (h : Always P cfg s es) : P s :=
  h _ (states_contains_initial cfg s es)

/-- Opening-persists restated temporally: starting from `.opened t`,
    while every event keeps the breaker "open at `t`", every visited
    state is `.opened t`. Derived from `step_opened_stays`. -/
theorem opened_persists_temporal (cfg : Config) (t : Nat) :
    ∀ pre : List Event, (∀ e ∈ pre, StaysOpen cfg t e) →
      Always (· = .opened t) cfg (.opened t) pre
  | [], _ => by intro u hu; simp [states] at hu; exact hu
  | e :: pre, h => by
    have hstay : step cfg (.opened t) e = .opened t :=
      step_opened_stays cfg t e (h e List.mem_cons_self)
    intro u hu
    simp only [states, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · rfl
    · have ih := opened_persists_temporal cfg t pre
        (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
      rw [hstay] at hu'
      exact ih u hu'

/-- Liveness restated temporally: under the recovery schedule, the
    `closed 0` state is eventually visited. Corollary of `liveness`. -/
theorem liveness_eventually (cfg : Config) (es pre mid : List Event)
    (t T T' : Nat)
    (h : run cfg es = .opened t)
    (hpre : ∀ e ∈ pre, StaysOpen cfg t e)
    (hT : t + cfg.timeout ≤ T)
    (hmid : ∀ e ∈ mid, NeutralHalfOpen e) :
    Eventually (· = .closed 0) cfg initial
      (es ++ pre ++ [Event.tick T] ++ mid ++ [Event.probeSuccess T']) := by
  have hrun := liveness cfg es pre mid t T T' h hpre hT hmid
  have hfold : (es ++ pre ++ [Event.tick T] ++ mid ++ [Event.probeSuccess T']).foldl
      (step cfg) initial = .closed 0 := by
    simpa [run] using hrun
  refine ⟨.closed 0, ?_, rfl⟩
  rw [← hfold]
  exact states_contains_last cfg initial _

end Trace
end CircuitBreaker
