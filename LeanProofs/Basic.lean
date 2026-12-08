/-- Demo entry point run by the `lean-proofs` executable. -/
def demo : IO Unit := do
  IO.println "lean-proofs: verified programs and state machines"
