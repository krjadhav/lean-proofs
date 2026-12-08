# Variant: Liveness for the Circuit Breaker

## Choice

**Liveness, not just safety.** The baseline circuit breaker
(`LeanProofs/CircuitBreaker.lean`) proves safety only: the invariant
holds initially and is preserved by every step, and no reachable state
violates it. This variant adds progress properties in
`LeanProofs/CircuitBreakerLiveness.lean`:

- An inductive trace predicate `Star` over finite event schedules,
  proved equivalent to the fold-based `run`, plus `Reaches` as a
  preorder on states (`star_iff_foldl`, `reaches_refl`, `reaches_trans`).
- A **negative** liveness result: `successes_never_close` — no number
  of consecutive `success` events ever closes an open breaker.
- A **positive** liveness theorem: `liveness` — from any open state,
  any schedule that keeps the breaker undisturbed until a tick past
  the timeout and then probes successfully reaches `closed 0`, with
  arbitrarily long neutral stretches before the tick and between the
  tick and the probe.
- A safety dual: `opened_persists` — while open, the breaker stays
  open (with the same `openedAt`) until a tick past the timeout.
- Well-formed schedules: `WellFormed` (non-decreasing timestamps as
  `List.Pairwise`), a decidable checker `wellFormedB` proved
  equivalent (`wellFormedB_iff`), and `wellFormed_recovery` showing
  recovery schedules can always be chosen well-formed.

## Why this variant

- It extends the existing capstone directly, so every result composes
  with the already-proven safety theorems instead of standing beside
  them.
- It exposed a genuine specification gap (see `INSIGHT.md`): the most
  natural English statement of the liveness property — "enough
  consecutive successes close the breaker" — is *false* in this model,
  and the proof of its falsehood is a one-line corollary of the
  transition function's no-op rows.
- It has an honest expressiveness boundary worth documenting:
  classical fairness ("infinitely often" assumptions over infinite
  executions) cannot be stated over finite traces. The liveness proved
  here is per-schedule: the recovery events are explicit hypotheses,
  not fairness assumptions. That boundary is stated in the module
  docstring rather than papered over.

## What was deliberately not done

- No infinite-trace/coinductive semantics: the model is finite
  schedules, matching the executable `run`.
- No fairness axioms: a "weak fairness" encoding would require
  quantifying over infinite suffixes; the per-schedule statement is
  the strongest claim the model supports without new machinery.
