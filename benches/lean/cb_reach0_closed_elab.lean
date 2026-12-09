import LeanProofs.CircuitBreaker
open CircuitBreaker
set_option maxRecDepth 100000 in
theorem bench :
    ∀ s ∈ reach₀, ∀ e ∈ alphabet₀, step cfg₀ s e ∈ reach₀ := by
  decide
