#!/usr/bin/env python3
"""Generate scaling bench files for the saturation check at size n.

Instance at size n: Config <3, n>, alphabet = enumerateEvents n, so the
saturated reachable set has n + 5 states (closed 0..2, opened 0..n,
halfOpen) and the alphabet has 4n + 5 events. Depth 5 saturates for
every n >= timeout.
"""
import os
import sys

SIZES = [5, 10, 20, 50, 100, 200]
VARIANTS = {
    "kernel": ("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 10000000 in\n", "  decide +kernel"),
    "elab": ("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 10000000 in\n", "  decide"),
    "native": ("", "  native_decide"),
}

TMPL = """import LeanProofs.CircuitBreaker
open CircuitBreaker
def cfgN : Config := ⟨3, {n}⟩
def alphabetN : List Event := enumerateEvents {n}
def reachN : List State := (unroll cfgN alphabetN 4).map (·.state)
{option}theorem bench : (unroll cfgN alphabetN 5).map (·.state) = reachN := by
{tactic}
"""


def main(outdir):
    os.makedirs(outdir, exist_ok=True)
    for n in SIZES:
        for variant, (option, tactic) in VARIANTS.items():
            text = TMPL.format(n=n, option=option, tactic=tactic)
            with open(os.path.join(outdir, f"scale_{variant}_{n}.lean"), "w") as fh:
                fh.write(text)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "benches/lean/scaling")
