import LeanProofs.CircuitBreaker
open CircuitBreaker
theorem bench :
    ∀ s ∈ reach₀, ∀ e ∈ alphabet₀, step cfg₀ s e ∈ reach₀ := by
  decide +kernel
