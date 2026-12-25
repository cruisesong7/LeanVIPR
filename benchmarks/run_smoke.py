#!/usr/bin/env python3
"""Check the local benchmark setup without running the timing suites."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LP = ROOT / "comparison/lp"
CHECKER = ".lake/build/bin/viprcheck"
GOOD = "examples/uns_knapsack.vipr"
BAD = "examples/audit/viprchk_cont_rnd.vipr"


def run(*cmd, cwd=ROOT, expected=0):
    print(f"\n[{cwd.name}] {' '.join(cmd)}", flush=True)
    code = subprocess.run(cmd, cwd=cwd).returncode
    if code != expected:
        raise SystemExit(f"{cmd[0]} exited with {code}, expected {expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpp", action="store_true", help="also check the valid file with viprchk")
    parser.add_argument("--scip", action="store_true", help="prove live goals with exact SCIP")
    parser.add_argument("--lp", action="store_true", help="run the pinned lp controls with SoPlex")
    args = parser.parse_args()
    for enabled, tool in [(True, "lake"), (args.cpp, "viprchk"),
                          (args.scip, "scip"), (args.lp, "soplex")]:
        if enabled and not shutil.which(tool):
            parser.error(f"{tool} is required on PATH")

    run("lake", "build", "viprcheck", "LeanVIPRTactic")
    run(CHECKER, "--native-mode", "full", GOOD)
    print("Expect NATIVE REJECT on the invalid rounding step.", flush=True)
    run(CHECKER, "--native-mode", "full", BAD, expected=2)
    with tempfile.TemporaryDirectory(prefix="vipr-smoke-") as proof_dir:
        run(CHECKER, "--kernel-mode", "reconstruct", GOOD, "--proof-dir", proof_dir)
    run("lake", "env", "lean", "examples/mip_cert_tests.lean")

    if args.cpp:
        run("viprchk", GOOD)
    if args.scip:
        run("lake", "env", "lean", "benchmarks/Smoke.lean")
    if args.lp:
        run("lake", "build", cwd=LP)
        # Re-elaborate the examples even when Lake has cached the build.
        for source in ["LpCompare.lean", "LpIndicator.lean", "LpFacility.lean"]:
            run("lake", "env", "lean", source, cwd=LP)
    print("\nBenchmark smoke checks passed.")


if __name__ == "__main__":
    main()
