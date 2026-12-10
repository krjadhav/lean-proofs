# lean-proofs

Verified programs, verified compilers, and a verified-with-liveness
circuit-breaker state machine, written in core Lean 4 — no Mathlib.

```
lake build          # 22 modules, ~2.6 s cold, zero sorry
lake exe lean-proofs --version
lake exe cb-trace < schedule.txt
```

Lean toolchain: `leanprover/lean4:v4.34.0`.

## Modules

| module | what it proves |
|---|---|
| `Basic` | warm-up lemmas, `List`/`Nat` identities |
| `VerifiedCompiler` | arithmetic AST → stack-machine instructions, compilation correctness (`compile_correct`) |
| `StackMachine` | `Int`-stack VM: `run_append`, step effects, safety, equivalences |
| `VerifiedPrograms` | typed expressions + verified constant folding |
| `ClassicProofs` | `fib_sum`, infinitude of primes (self-contained `Nat.Prime`, `factorial`, `leastFactor`) |
| `CircuitBreaker` | transition function, invariant, uniformity, bounded model checking, saturation-based unbounded safety |
| `CircuitBreakerLiveness` | inductive trace predicate, `successes_never_close`, `opened_persists`, `liveness`, `WellFormed` with decidable checker |
| `TraceTemporal` | `Always`/`Eventually` over finite schedules; liveness and persistence restated temporally |

## Steps

1. **Toolchain.** Installed `elan`, pinned `lean4:v4.34.0`, `lake new`,
   flattened scaffold, verified empty-project build.
2. **Verified compiler.** `compile_correct : ∀ e, run (compile e) [] = [eval e]`.
   The proof unfolds the fold-over-concat identity for stack operations.
3. **Stack machine.** `Int`-stack VM with `run_append` and effect
   lemmas; proves `push`/arithmetic ops commute with execution order.
4. **Typed expressions.** `Expr α`, evaluator, and a constant-folding
   pass with a termination-measure proof.
5. **Classic proofs.** Fibonacci identities and Euclid's infinitude of
   primes on top of own `Prime`, `factorial`, `leastFactor`. Core Lean
   4.34 lacks Mathlib primitives, so the lemmas are ported locally;
   total ~80 lines.
6. **Circuit breaker (safety).** FSM with threshold trip, timeout
   half-open, probe-success close. Proves invariant preservation and
   `uniformity` (the transition function is a function of state kind,
   event kind, and two comparisons). Lifts bounded model checking to
   unbounded safety via a saturated reachable-state set
   (`invariant_all_runs`).
7. **Variant: liveness.** Extends the capstone with a per-schedule
   liveness theorem, a negative result (`successes_never_close`), and
   a decidable well-formedness check. `VARIANT.md` has the writeup.
8. **Benchmarks.** `./benches/run.sh` → `benches/results.csv` records
   per-module cold-build and per-theorem elaboration time for
   `decide` / `decide +kernel` / `native_decide` on five decidable
   theorems. `./benches/run_scaling.sh` → `benches/scaling.csv` for
   the scaling curve.
9. **Scaling curve.** Saturation check scaled from 10 to 205 states.
   `decide +kernel` ceilings between n=20 and n=50 (>60 s);
   `native_decide` holds sub-minute through n=100.
10. **Hand-proof comparison.** Alternative structural proof of
    `reach₀_inv` kept beside the `decide +kernel` one-liner. Measured
    outcome: hand proof is ≈24% slower; the explicit enumeration still
    needs kernel reduction to discover the state list. Negative
    result, kept in-repo for reproducibility.
11. **Differential testing.** `diff-test/` is a Rust mirror of
    `step`/`simulate` that compares full visited-state traces against
    the `cb-trace` CLI over random schedules. 100 000 traces across
    9 configurations, zero mismatches. See `diff-test/src/main.rs`.
12. **Temporal operators.** `LeanProofs/TraceTemporal.lean` defines
    `Always`/`Eventually` over finite event lists, with dualities and
    monotonicity. `liveness_eventually` restates the recovery theorem.

## Run the differential test

```
lake build
cargo build --release --manifest-path diff-test/Cargo.toml
./diff-test/target/release/cb-diff-test $(pwd)/.lake/build/bin/cb-trace 100000
```

Expected: `mismatches: 0`.

## Benchmarks

Reproducible:

```
./benches/run.sh            # per-theorem decide-variant timings
./benches/run_scaling.sh    # saturation scaling curve
```

Headline numbers (M3 Max, Lean 4.34.0):

- `native_decide` is 5-80× faster than `decide +kernel` at the
  capstone size; the kernel path is sub-second and robust.
- `decide +kernel` passes `reach₀_inv` without `maxRecDepth` bumps
  that the elaborator `decide` requires.
- Rust diff-test: 100 000 traces in ~0.95 s total (Lean side ~0.8 s,
  Rust side ~0.15 s), zero mismatches.
