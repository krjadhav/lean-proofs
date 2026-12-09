import LeanProofs.CircuitBreaker
open CircuitBreaker
set_option maxRecDepth 100000 in
theorem bench : ∀ s ∈ reach₀, Invariant cfg₀ s := by
  decide
