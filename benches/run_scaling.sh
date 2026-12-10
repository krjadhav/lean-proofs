#!/usr/bin/env bash
# Scaling curve for decide variants on the circuit-breaker saturation
# check. Usage: ./benches/run_scaling.sh
# Writes benches/scaling.csv. Ceiling per run: 60 s (recorded as CEIL).

set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

RUNS="${RUNS:-3}"
CEIL_S="${CEIL_S:-60}"
python3 benches/gen_scaling.py benches/lean/scaling

python3 - "$RUNS" "$CEIL_S" <<'PYEOF'
import subprocess, time, statistics, os, sys, csv

runs, ceil_s = int(sys.argv[1]), float(sys.argv[2])
lean_dir = "benches/lean/scaling"

def timed(path):
    ts = []
    for _ in range(runs):
        t0 = time.perf_counter()
        try:
            r = subprocess.run(["lake", "env", "lean", path],
                               capture_output=True, text=True, timeout=ceil_s)
        except subprocess.TimeoutExpired:
            return "CEIL"
        if r.returncode != 0:
            return "FAIL"
        ts.append((time.perf_counter() - t0) * 1000)
    return f"{statistics.median(ts):.0f}"

base_path = "benches/lean/cb_baseline.lean"
base = timed(base_path)

with open("benches/scaling.csv", "w", newline="") as fh:
    w = csv.writer(fh)
    w.writerow(["# lean-proofs scaling: saturation check at size n"])
    w.writerow(["# states = n + 5, alphabet = 4n + 5, depth 5, ceiling 60s"])
    w.writerow(["n", "states", "alphabet", "elab_ms", "kernel_ms", "native_ms"])
    for n in [5, 10, 20, 50, 100, 200]:
        row = [n, n + 5, 4 * n + 5]
        for variant in ["elab", "kernel", "native"]:
            t = timed(os.path.join(lean_dir, f"scale_{variant}_{n}.lean"))
            row.append(t if t in ("FAIL", "CEIL") else int(t) - int(base))
        w.writerow(row)
        print(row)
PYEOF
