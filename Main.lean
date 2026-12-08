import LeanProofs

/-- Read the project version from `lakefile.toml`, the source of truth. -/
def projectVersion : IO String := do
  let text ← IO.FS.readFile "lakefile.toml"
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.startsWith "version" then
      match line.splitOn "\"" with
      | [_, v, _] => return v
      | _ => pure ()
  return "unknown"

def main (args : List String) : IO Unit := do
  if args.contains "--version" || args.contains "-v" then
    IO.println s!"lean-proofs {← projectVersion}"
  else
    demo
