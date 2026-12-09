import LeanProofs.CircuitBreaker
open CircuitBreaker
set_option maxRecDepth 100000 in
theorem bench :
    ∀ s ∈ reach₀, ∀ e ∈ alphabet₀,
      ¬(isOpen s ∧ isClosed (step cfg₀ s e)) := by
  decide
