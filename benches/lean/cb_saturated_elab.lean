import LeanProofs.CircuitBreaker
open CircuitBreaker
set_option maxRecDepth 100000 in
theorem bench : (unroll cfg₀ alphabet₀ 5).map (·.state) = reach₀ := by
  decide
