import LeanProofs.CircuitBreaker
open CircuitBreaker
set_option maxRecDepth 100000 in
theorem bench : bmc cfg₀ alphabet₀ (invariantB cfg₀) 6 = none := by
  decide
