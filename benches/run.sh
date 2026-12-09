#!/usr/bin/env bash
# Reproducible benchmark harness for lean-proofs.
#
# Usage: ./benches/run.sh
#
# Writes benches/results.csv with:
#   - per-module cold-build wall time (lake output, parsed)
#   - per-theorem elaboration time for each decide-variant bench file,
#     measured as median-of-N wall time of `lake env lean <file>` minus the
#     baseline file (imports only).
#
# Requires: elan/lake on PATH (lake env), python3 (timing only).

set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

RUNS="${RUNS:-3}"
OUT="benches/results.csv"
HW="$(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m)"
LEANV="$(lean --version | tr -d '\n')"

# 1. Cold rebuild; capture per-module times.
lake clean >/dev/null 2>&1
lake build > /tmp/bench_modules.txt 2>&1 || { echo "lake build FAILED"; cat /tmp/bench_modules.txt; exit 1; }

# 2. Per-theorem bench files.
python3 - "$RUNS" <<'PYEOF'
import subprocess, time, statistics, os, sys

runs = int(sys.argv[1])
lean_dir = "benches/lean"

def timed(path):
    ts = []
    for _ in range(runs):
        t0 = time.perf_counter()
        r = subprocess.run(["lake", "env", "lean", path],
                           capture_output=True, text=True)
        ts.append((time.perf_counter() - t0) * 1000)
        if r.returncode != 0:
            return None
    return statistics.median(ts)

base = timed(os.path.join(lean_dir, "cb_baseline.lean"))
rows = [("baseline", "imports only", base)]
for f in sorted(os.listdir(lean_dir)):
    if f == "cb_baseline.lean" or not f.endswith(".lean"):
        continue
    t = timed(os.path.join(lean_dir, f))
    rows.append((f[:-5], "ok", t))

with open("/tmp/bench_theorems.csv", "w") as fh:
    for name, status, t in rows:
        if t is None:
            fh.write(f"theorem,{name},FAIL\n")
        else:
            fh.write(f"theorem,{name},{t - base:.0f}\n")
PYEOF

# 3. Emit CSV.
{
  echo "# lean-proofs benchmark results"
  echo "# date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# hw: ${HW}"
  echo "# lean: ${LEANV}"
  echo "kind,name,elab_ms_over_baseline"
  grep -E "Built LeanProofs\.[A-Za-z]+ \(" /tmp/bench_modules.txt | \
    sed -E 's/^.*Built (LeanProofs\.[A-Za-z]+) \(([0-9.]+)(s|ms)\).*/\1,\2,\3/' | \
    awk -F, '{ms=$2; if ($3 == "s") ms=ms*1000; print "module,"$1","ms}' || true
  cat /tmp/bench_theorems.csv
} > "$OUT"

echo "wrote $OUT"
column -s, -t < "$OUT" | grep -v '^#'
