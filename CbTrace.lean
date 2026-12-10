import LeanProofs.CircuitBreaker
open CircuitBreaker

/-- JSON rendering of one state. -/
def stateJson (s : State) : String :=
  let body := match s with
    | .closed f => s!"\"state\": \"closed\", \"payload\": {f}"
    | .opened t => s!"\"state\": \"opened\", \"payload\": {t}"
    | .halfOpen => "\"state\": \"halfOpen\", \"payload\": 0"
  "{" ++ body ++ "}"

def traceJson (cfg : Config) (events : List Event) : String :=
  let states := simulate cfg events
  let items := states.map stateJson
  "[" ++ ", ".intercalate items ++ "]"

/-- Parse a schedule: event names consume their timestamp argument. -/
def parseSchedule : List String → Option (List Event)
  | [] => some []
  | "success" :: rest => (·.cons .success) <$> parseSchedule rest
  | "failure" :: t :: rest => String.toNat? t |>.bind
      fun t => (·.cons (.failure t)) <$> parseSchedule rest
  | "tick" :: t :: rest => String.toNat? t |>.bind
      fun t => (·.cons (.tick t)) <$> parseSchedule rest
  | "probeSuccess" :: t :: rest => String.toNat? t |>.bind
      fun t => (·.cons (.probeSuccess t)) <$> parseSchedule rest
  | "probeFailure" :: t :: rest => String.toNat? t |>.bind
      fun t => (·.cons (.probeFailure t)) <$> parseSchedule rest
  | _ => none

/-- One transition per input line: `config T O` sets the configuration,
    any other line is a space-separated event schedule whose visited-state
    trace is printed as JSON. Blank lines print `[]`. -/
def process (cfg : Config) (lines : List String) : List String × Config :=
  let rec go (cfg : Config) (acc : List String) : List String → List String × Config
    | [] => (acc.reverse, cfg)
    | line :: rest =>
      let toks := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
      match toks with
      | ["config", t, o] =>
        match String.toNat? t, String.toNat? o with
        | some t, some o => go ⟨t, o⟩ acc rest
        | _, _ => go cfg ("ERROR" :: acc) rest
      | [] => go cfg (traceJson cfg [] :: acc) rest
      | ["#"] => go cfg (traceJson cfg [] :: acc) rest
      | _ =>
        match parseSchedule toks with
        | some events => go cfg (traceJson cfg events :: acc) rest
        | none => go cfg ("ERROR" :: acc) rest
  go cfg [] lines

def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then break
    acc := acc ++ line
  pure acc

def main : IO Unit := do
  let input ← readAllStdin
  let lines := input.splitOn "\n" |>.filter (· ≠ "")
  let (out, _) := process ⟨3, 5⟩ lines
  for line in out do
    IO.println line
