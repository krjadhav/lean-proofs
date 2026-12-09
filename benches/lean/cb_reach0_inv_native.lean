import LeanProofs.CircuitBreaker
open CircuitBreaker
theorem bench : ∀ s ∈ reach₀, Invariant cfg₀ s := by
  native_decide
