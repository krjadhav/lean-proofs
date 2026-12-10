import LeanProofs.CircuitBreaker
open CircuitBreaker

/-- Hand-proof variant: enumerate reach₀ explicitly, case-split on
    membership, close each case by `simp` on the arithmetic literal. -/

def reachExplicit : List State :=
  [ .closed 0, .closed 1, .closed 2
  , .opened 0, .opened 1, .opened 2, .opened 3, .opened 4, .opened 5
  , .halfOpen ]

set_option maxRecDepth 2000 in
theorem reach_eq_explicit : reach₀ = reachExplicit := by decide +kernel

theorem bench : ∀ s ∈ reach₀, Invariant cfg₀ s := by
  rw [reach_eq_explicit]
  intro s hs
  simp only [reachExplicit, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Invariant, cfg₀]
