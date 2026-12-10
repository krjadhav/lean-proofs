import LeanProofs.CircuitBreaker
open CircuitBreaker
def cfgN : Config := ⟨3, 50⟩
def alphabetN : List Event := enumerateEvents 50
def reachN : List State := (unroll cfgN alphabetN 4).map (·.state)
theorem bench : (unroll cfgN alphabetN 5).map (·.state) = reachN := by
  native_decide
