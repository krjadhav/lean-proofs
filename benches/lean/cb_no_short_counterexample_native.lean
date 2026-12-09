import LeanProofs.CircuitBreaker
open CircuitBreaker
theorem bench : bmc cfg₀ alphabet₀ (invariantB cfg₀) 6 = none := by
  native_decide
