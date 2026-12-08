# Insights

Findings from building the liveness variant, with measurements.
Toolchain: Lean 4.34.0 (leanprover/lean4:v4.34.0), arm64 macOS.

## 1. A specification bug caught: "successes close the breaker" is false

The natural English liveness statement — *"if n consecutive successes
follow an open state, the breaker transitions to closed"* — is
**unsatisfiable** in this model. The event alphabet distinguishes
`success` (ordinary traffic) from `probeSuccess` (the half-open
probe), and the transition function treats ordinary traffic as a no-op
in both `opened` and `halfOpen` states. The theorem
`successes_never_close` proves the negation for *every* n:

    run cfg (es ++ List.replicate n .success) = .opened t

Counterexample trace (also checked by evaluation in the module):
`[failure 10, failure 20, failure 30]` opens the breaker at t=30;
appending any number of `.success` events leaves the state at
`.opened 30`. Recovery exists only via the tick-then-probe protocol,
proved in `liveness`. A model whose "success" events never restore
service is exactly the kind of gap that testing misses (the breaker
*does* close in hand-written happy-path tests, which always use
probes) but a stated-and-failed theorem surfaces immediately.

## 2. Proof technique: the frozen-payload invariant

The transition function never rewrites `openedAt` while the breaker is
open: a premature tick returns `.opened openedAt`, not `.opened time`.
So along any stretch of "stays-open" events the open state's payload is
*frozen*, and the whole stretch acts as the identity function on
`.opened t`. Exploiting this (`step_opened_stays` →
`foldl_stays_open` → `opened_persists`) turns the liveness proof into
three rewrite chains with no trace induction at the top level:

- `liveness` proof body: 8 tactic lines.
- The same trick handles the half-open stretch (`NeutralHalfOpen`).
- Whole module: 254 lines, 15 theorems, zero `sorry`.

The alternative encoding — induction over the `Star` trace predicate
with a case split per event — was started and backed out: every step
case re-derives the same payload-equality fact that the frozen-payload
lemma gives once. (The `Star` predicate is still provided and proved
equivalent to `run`, since it is the right interface for reachability:
`Reaches` is a preorder by two 3-line proofs.)

## 3. Numbers: bounded model checking vs. exhaustive enumeration

For the instance `cfg₀ = ⟨3, 5⟩` with a 25-event alphabet
(`enumerateEvents 5`):

| unroll depth | distinct reachable states |
|---:|---:|
| 1 | 2 |
| 2 | 3 |
| 3 | 9 |
| 4 | 10 |
| 5 | 10 (saturated) |

Naive path enumeration at depth 6 visits 25^6 ≈ 2.4 × 10^8 schedules;
the dedup-by-state unrolling holds 10 states and saturates at depth 4,
where the kernel-checked `saturated` theorem certifies that one more
unrolling adds nothing. The unbounded guarantee `invariant_all_runs`
then costs one induction (`closed_set_sound`) on top of three
kernel-decided facts about the 10-element set.

## 4. Measurement: `decide` vs `decide +kernel`

Same saturation theorem (`(unroll cfg alphabet 5).map (·.state) =
reach`, 13-state instance, 33-event alphabet), whole-module build
times, warm cache, median of repeated runs:

- `by decide +kernel`: 563 ms
- `by decide` (elaborator whnf): 809 ms

≈1.4× wall-clock difference at this size (theorem-only: ~210 ms vs
~520 ms, ≈2.5×), and `+kernel` avoids the `maxRecDepth` pressure of
evaluating through the elaborator. At these state-space sizes both are
sub-second, so the choice is about robustness, not feasibility; the
kernel path is what the committed proofs use.

## 5. Negative result: what finite-trace liveness cannot say

A fairness statement ("if ticks past the timeout keep arriving, the
breaker eventually half-opens") quantifies over *infinite* suffixes of
an execution. Over finite `List Event` schedules there is no way to
state it without either (a) coinductive/infinite-trace semantics or
(b) moving the "keeps arriving" condition into an explicit hypothesis,
which is what `liveness` does. This is a real expressiveness boundary
of the model, not a proof-engineering inconvenience: the honest fix is
new machinery (streams + a temporal operator), not a cleverer tactic.
Documented in the module docstring and `VARIANT.md`.
