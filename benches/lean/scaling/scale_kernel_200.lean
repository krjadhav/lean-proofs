import LeanProofs.CircuitBreaker
open CircuitBreaker
def cfgN : Config := ⟨3, 200⟩
def alphabetN : List Event := enumerateEvents 200
def reachN : List State := (unroll cfgN alphabetN 4).map (·.state)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem bench : (unroll cfgN alphabetN 5).map (·.state) = reachN := by
  decide +kernel
