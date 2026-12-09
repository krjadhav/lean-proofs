import LeanProofs.CircuitBreaker
open CircuitBreaker
theorem bench :
    ∀ s ∈ reach₀, ∀ e ∈ alphabet₀,
      ¬(isOpen s ∧ isClosed (step cfg₀ s e)) := by
  decide +kernel
