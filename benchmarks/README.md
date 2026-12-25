# LeanVIPR benchmarks

Run commands from the repository root with Python 3 and [elan](https://github.com/leanprover/elan).
The checker takes a VIPR certificate and returns a verdict. The tactic tests start
from Lean goals and check the resulting proofs.

## Smoke test

```sh
lake exe cache get                 # fetch mathlib artifacts on a fresh checkout
python3 benchmarks/run_smoke.py
```

This builds LeanVIPR, checks a knapsack certificate natively and in the kernel,
and replays saved proofs without SCIP. **One `NATIVE REJECT` is expected** for
an invalid rounding step. The last line should be `Benchmark smoke checks passed.`

Add any combination of these flags for tools installed on `PATH`.

| Flag | Requires | What it checks |
|---|---|---|
| `--cpp` | [`viprchk`](new/README.md) | C++ accepts the same knapsack certificate |
| `--scip` | [Certifying exact SCIP](../docs/SCIP-SETUP.md) | Seven [Lean proofs](Smoke.lean), including a mixed facility bound and an SMT-LIB example |
| `--lp` | `soplex` and a writable cache | [Pinned Lean LP controls](../comparison/README.md), including expected failures |

```sh
python3 benchmarks/run_smoke.py --cpp --scip --lp
```

The LP project uses its own Lean toolchain. On the same facility goal, `mip`
proves that at least three sites must open and the pinned `lp` leaves the goal
open. After eliminating the rational variables by hand, `grind` proves the
resulting integer goal.

## Time the 26 bundled certificates

After the smoke test, run the following in one shell. The native and C++ runners
use `/usr/bin/time`. The optional [C++ pipeline](CORPUS.md#build-the-c-tools)
requires both `viprcomp` and `viprchk`. A fresh directory protects archived CSVs.

```sh
out="$(mktemp -d)"
echo "$out"
python3 benchmarks/run_compiled.py --output "$out/checker.csv"
# Optional C++ pipeline, with both tools on PATH
python3 benchmarks/run_cpp.py --completer "$(command -v viprcomp)" \
  --checker "$(command -v viprchk)" --output "$out/cpp.csv"
# Optional kernel replay, with a 300-second limit per case
python3 benchmarks/run_kernel.py --timeout 300 --output "$out/kernel.csv"
```

Expect 26 full native runs and 20 sliced infeasibility runs. Check each CSV's
`status` column. C++ completes weak rows before checking, so compare its
pipeline time with Lean's raw-file time. Kernel replay measures a separate task.

See the [corpus and historical results](CORPUS.md), [112 optional downloads](new/README.md)
(about 18 GB), and [CAV evaluation plan](TODO.md). The [smoke results](TODO.md#smoke-test-2026-12-25)
cover development cases only. The full study is pending.
