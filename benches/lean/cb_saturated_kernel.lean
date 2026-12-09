import LeanProofs.CircuitBreaker
open CircuitBreaker
theorem bench : (unroll cfg₀ alphabet₀ 5).map (·.state) = reach₀ := by
  decide +kernel
