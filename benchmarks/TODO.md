# LeanVIPR evaluation plan for CAV

**Status** — [Smoke test completed](#smoke-test-2026-12-25). The full evaluation is pending. The smoke cases are development data and must stay out of the independent holdout.

**Central question** — When can a Lean user obtain a kernel-checked proof of a mixed-integer claim that existing tactics leave open, and what does that additional coverage cost?

Keep two scorecards. The checker benchmark starts with a certificate and ends with a verdict. The tactic benchmark starts with a Lean goal and ends with a checked proof.

**Coverage assessment.** The 26 local certificates are a useful pilot, but all 20 infeasibility cases come from ALU. The [LP comparison](../comparison/README.md) has three controls, two integer counterexamples and variants of one production model, plus a mixed facility goal. These illustrate specific limitations. They cannot estimate how often one tactic succeeds on new problems.

## Study design and priorities

| Question | Primary evidence | Where to report it |
|---|---|---|
| RQ1. Which goals become provable? | Paired kernel-checked successes on independent goals, including gains and losses against the union of baselines | Table 1, split by logic and family |
| RQ2. What accounts for the gain? | Fractional witnesses, tight integer bounds and paired changes to the encoding | Table 2 and two worked examples |
| RQ3. Where does proof time go? | End-to-end latency, saved-certificate replay, kernel checking and resource failures | Figure 1, cumulative proofs within time |
| RQ4. How does the checker scale? | Matched C++ and Lean runs on identical inputs, with and without completion, slicing and parallelism | Figure 2, paired runtimes and memory |
| RQ5. What does acceptance guarantee? | Theorem statements, trust assumptions, adversarial cases and minimized disagreements | Table 3 and a trust-boundary diagram |

- [ ] **Before tuning**, map the [earlier LeanVIPR study](https://hocdot.github.io/assets/papers/song2026leanvipr.pdf) to the proposed contributions. Mark native replay and slicing on the 26 certificates as prior work. Identify the new theorems and experiments for goal reflection, certificate agreement, verified encodings, parsing and kernel replay. Distinguish completeness of checking a derivation from completeness of proof search.
- [ ] **First priority** is RQ1–RQ3 with strong baselines, an independent test set and at least one end-to-end verification application. Keep the sequential C++ comparison and correctness audit in the core study. If resources are tight, defer extra parallel configurations and large-scale mutation counts first.

| Suite | Proposed scope | Role |
|---|---:|---|
| Existing Lean controls | Reuse the upstream LP suite, grouping scaling variants | Check the comparison on problems chosen by the LP authors |
| Controlled Lean problems | 80 across eight families, including a 16-case pilot | Explain capabilities and limits with existing examples and seeded synthesis |
| Independent SMT-LIB problems | Up to 50 QF_LIA and 50 QF_LRA. No direct QF_LIRA cases in the 2025 release | Test intact arithmetic formulas. Use MIPLIB for mixed models |
| Independent optimization models | Screen the 46 infeasible MIPLIB entries, sample up to 20 additional mixed optimization models and screen 29 Netlib LPs | Test real mixed models and pure LP controls independently of SMT-LIB |
| Verification applications | 2 case studies, each with a positive and a deliberately broken variant | Demonstrate use inside a larger proof |
| VIPR certificates | 26 local + 112 external entries before deduplication, then a separate Chvátal-8 stress test | Measure certificate replay and failures |
| Negative controls | 1 falsified sibling per controlled problem where constructible, plus the certificate audit suites | Check the harness and rejection behavior |

Report these suites separately. Repetitions, equivalent formulations, saved proofs, solver flags and scaling variants of one base model do not add independent observations. The targets are planning choices, not a statistical guarantee or a CAV requirement.

## 1. Fix the comparison protocol

- [ ] Record the machine, OS, toolchain versions, solver versions, checker commits, build flags and thread counts. Keep [leanprover/lp](../comparison/README.md) in its separately pinned Lake project and record its SoPlex JSON backend.
- [ ] Freeze case IDs, expected outcomes, timeout and memory limits before timing. Proposed limits are 60 s per tactic goal, 300 s for standalone kernel replay and 3,600 s for large native checker jobs. Use the same resource limits across competing tools within each experiment. Set the memory cap after the pilot and include child processes.
- [ ] Run each eligible case once for coverage. Use one warm-up and five timed repetitions on a subset chosen by source and input size before observing results. Rotate tool order with a fixed seed, use fresh processes and exclude builds and downloads. Include solver startup and kernel checking in end-to-end timings. Record an imports-only Lean run to expose startup overhead.
- [ ] Keep the 16 pilot cases out of held-out claims. Record the proposed machine-hour budget from pilot costs, freeze the final protocol and log later deviations. If a failure motivates a fix, retain the original result and label the rerun with its new commit.
- [ ] Save per-run wall time, CPU time, peak memory, outcome and error logs in a new results directory. Preserve the [existing measurements](results/README.md).
- [ ] Reconcile the historical [benchmark summary](CORPUS.md) and [results notes](results/README.md), which describe different Lean timings and C++ acceptance counts. Associate each CSV with its tool revisions, hardware and commands. Mark results with missing provenance as historical only.

## 1a. Where the new cases come from

Use existing problems for the main comparison. Synthesize cases to isolate specific mechanisms and control size. Only the first two rows below supply VIPR proof files directly. Lean propositions and optimization models require different preparation.

| Source | Available input | Planned use |
|---|---|---|
| [Current manifest](new/manifest.csv) and [SCIP VIPR experiments](https://github.com/scipopt/vipr/tree/master/experiments) | VIPR certificates | The 56 easy and 50 hard ZIB entries are already included in the 112. Do not count the upstream copy twice. |
| [Chvátal-8 proof archive](https://zenodo.org/records/21603128) | 4.9 GB compressed archive with a VIPR certificate per leaf and a partition log | New checker stress test. Treat leaves as dependent subproblems of one mathematical application. |
| [leanprover/lp-benchmark](https://github.com/leanprover/lp-benchmark) | Lean goals, including the textbook LP, box constraints and rational multipliers | Add `mip` to the same statements. Use the authors’ scaling and carrier sweeps as controls. |
| [MIPLIB 2017](https://miplib.zib.de/tag_collection.html) | 1,065 models in the collection, including the [240-instance benchmark set](https://miplib.zib.de/tag_benchmark.html) | Main source of external mixed-integer models. Use MPS to create Lean goals and independently to request new VIPR files. |
| [Netlib infeasible LPs](https://netlib.org/lp/infeas/) and [Chinneck's collections](https://github.com/JChinneck/InfeasibleLPs) | Compressed MPS or MPS | Pure LP contradictions. Start with Netlib. Extra sources include 21 classification models, 37 derived from Netlib and 20 synthetic stress cases. Group derivatives by parent. |
| [SMT-LIB 2025 non-incremental release](https://zenodo.org/records/16740866) | SMT-LIB scripts grouped by logic | Translate complete eligible formulas to Lean. Keep Boolean structure and strictness visible in the results. |
| [Promies's inequality collections](https://zenodo.org/records/10605373) | Conjunctions from SMT solving and neural network verification, plus random systems, in `.smt2`, `.ine` and Redlog | Optional LP study. These are projection tasks. Label any derived implications separately from the original tasks. |
| [CP 2026 VIPR supplementary data](https://zenodo.org/records/20057193) | Generators for four ILP families and result CSVs | Reuse public generators as a separate synthetic baseline. The release does not include the measured VIPR files. |

### Existing VIPR files and new certificate generation

- [ ] Inventory the Chvátal-8 archive by leaf ID, depth, certificate bytes, version, claim type and derivation rules before checking. Pilot one leaf per file-size quartile, then select up to 10 per quartile by a frozen seed. If practical, run all leaves separately. Checking leaves alone does not verify the partition or establish the whole conjecture.
- [ ] Check [format support](../docs/CLI.md#format-coverage) before timing. Distinguish complete v1.0 rows, supported `lin weak` rows and `lin incomplete` rows requiring external completion. Record the exact original and completed file hashes. Compatibility of the new archive is untested.
- [ ] For new MPS inputs, follow the [exact SCIP setup](../docs/SCIP-SETUP.md) and [SCIP proof-logging guidance](https://www.scipopt.org/doc/html/EXACT.php). Freeze settings, disable uncertified transformations and record raw proof status before any completion. Report models selected → attempted → certificate emitted → completed if needed → checked. Time each stage separately. A generation failure is not a checker failure.

### MIPLIB and Netlib selection for RQ1

- [ ] Freeze the [MIPLIB infeasible list](https://miplib.zib.de/tag_infeasible.html) and the Netlib index. Inventory all entries. For the first direct Lean comparison, propose at most 200 variables, 500 rows and 5,000 nonzeros per whole model. Record exclusions and keep large models for the checker study. Finalize limits using development cases only.
- [ ] Confirm the metadata screen against the frozen download. The public table gives **10 of 46** under these limits, of which **3 are mixed**. The other seven are `stein9inf`, `stein15inf`, `stein45inf`, `neos859080`, `enlight4`, `enlight9` and `p2m2p1m1p0n100`. This counts candidate models before checking file support or running a solver.
- [ ] Predeclare a larger stress tier up to 1,000 variables, 2,000 rows and 15,000 nonzeros, excluding the small tier. Three additional mixed candidates meet those limits in the same table — `dell`, `fhnw-binpack4-4` and `fhnw-binpack4-18`. Group the two bin-packing variants together.
- [ ] Use the candidates below to test the design on paper. If used to debug an importer, assign them to development before scoring. Infeasibility labels do not imply that the LP relaxation is feasible.

| MIPLIB candidate | Discrete variables | Continuous variables | Rows | Comparison |
|---|---:|---:|---:|---|
| [flugplinf](https://miplib.zib.de/instance_details_flugplinf.html) | 11 | 7 | 19 | Small mixed model |
| [g503inf](https://miplib.zib.de/instance_details_g503inf.html) | 24 | 24 | 41 | Binary and continuous |
| [misc05inf](https://miplib.zib.de/instance_details_misc05inf.html) | 74 | 62 | 301 | Larger mixed model |
| [stein9inf](https://miplib.zib.de/instance_details_stein9inf.html) | 9 | 0 | 14 | Pure binary control |
| [neos859080](https://miplib.zib.de/instance_details_neos859080.html) | 160 | 0 | 164 | Pure integer control |

- [ ] For optimization, filter the collection for nonempty discrete and continuous columns, known finite objectives and the two size tiers above. Select up to 10 per tier by rotating through model families in seeded order. Keep missing witnesses and failed solves in the accounting. Do not infer exact optimality from a rounded objective on the website.
- [ ] **Turn a mixed optimization problem into a provable inequality.** For a maximization model with independently established optimum `U`, use all original constraints as hypotheses and ask for `cᵀx ≤ U`, with any objective offset included. Withhold `U` in the discovery track. Supply neither the proof nor the optimizing assignment to the direct tactics. Reverse the inequalities for minimization.
- [ ] If a feasible LP point has value `L > U`, add a derived contradiction by requiring `cᵀx ≥ (U + L)/2`. The LP point still satisfies the new row, while the integer optimum rules it out. This tests integrality without strict real inequalities or a hand-picked epsilon. Label it as a derived sibling of the original model. Preserve zero-gap models as controls.
- [ ] Normalize MPS to sparse exact rows. Preserve default bounds, integer markers, fixed/free variables, ranges, objective offset and sense. Expand ranged rows into two inequalities. Log unsupported features. Check the normalized rows against a second reader. For whole-model Lean results, use integer variables for discrete decisions and real variables for continuous quantities.
- [ ] Assign relaxation labels independently after selection. For infeasibility, distinguish an LP contradiction from an integer contradiction with an exact feasible LP point. For optimization, require an attainable integer solution plus a certified bound and record any better fractional point. Leave unknown cases unclassified. Publish every stratum, including the easy LP cases.

### SMT-LIB inequalities for RQ1

The [SMT-LIB logic names](https://smt-lib.org/logics.shtml) allow Boolean combinations of inequalities. The 2025 single-query competition selected [4,825 QF_LIA](https://smt-comp.github.io/2025/results/qf_lia-single-query/), [595 QF_LRA](https://smt-comp.github.io/2025/results/qf_lra-single-query/) and [7 QF_LIRA](https://smt-comp.github.io/2025/results/qf_lira-single-query/) queries. The release inventory below is separate from those competition selections.

- [ ] Finish the structural inventory of the pinned 2025 release, especially QF_LIA. Record family, status, variables, arithmetic atoms, Boolean operators and strictness. Sample up to 50 eligible unsatisfiable cases each from integer and real arithmetic. Group MetiTarski chunks by parent problem and avoid treating them as independent applications. Keep QF_IDL and QF_RDL as optional controls.
- [ ] Keep all seven QF_LIRA scripts as a separate translation challenge. Until the translator handles their Boolean structure, report zero direct cases. Assess `ite`, Boolean variables, `xor` and `to_int` support before attempting this track. Do not drop guards or change integer casts to manufacture eligible inputs.
- [ ] **Track A — direct inequalities.** Parse one-query scripts with declarations, scoped `let` bindings and conjunctive affine assertions. Translate `Int`, `Real` and `to_real` to `ℤ`, `ℝ` and explicit casts. Preserve exact decimals, constant rational division, equality and strict comparisons. Do not silently accept integer `div`, `mod`, variable denominators or nonlinear products.
- [ ] **Track B — Boolean structure.** Keep supported disjunctions and disequalities intact and score them separately. Preserve all assertions. For general `ite`, Boolean guards or unsupported syntax, record an exclusion unless a semantics-preserving translation is available. Never flatten alternatives into a conjunction or cherry-pick inconsistent atoms.
- [ ] **Track C — derived inequalities.** From a satisfiable conjunction in `SMT-lib-deriv` or `NN-Verif`, choose a nonconstant objective by a fixed rule and ask for a certified upper bound. Require a finite bound and independent witness before calling it an attained optimum. Keep one parent ID per source, discard no failed attempts, and report this as a derived optimization task. Do not present it as solving the source quantifier-elimination problem.
- [ ] Split strict real cases from closed inequalities. For example, `x < 1 ∧ x ≥ 1` is inconsistent yet its closed relaxation is feasible. Preserve that failure mode in the direct track. Never approximate strictness by subtracting a fixed epsilon. See [the tactic's strictness policy](../docs/TACTIC.md).
- [ ] Group by source project and normalized formula before splitting. Use a fixed seed and round-robin sampling across source families and size bands. Exclude near-duplicates of development cases. Freeze IDs and checksums before trying any tactic. Keep all independent cases unseen during tuning.
- [ ] Translate each unsatisfiable formula into a Lean contradiction with the same typed hypotheses. Cross-check emitted coefficients, directions, casts and strictness against the source using an independent reader. Manually audit a sample from each logic and every apparent unique win. State that the formal result concerns the emitted Lean proposition.
- [ ] Pair a sample with satisfiable inputs with explicit models. Validate each model exactly and confirm the harness never records a proof of the corresponding false proposition. Report negative controls separately.

**Translation example** — This invented mixed case illustrates the mapping. It is excluded from the external suite.

```smt2
(set-logic QF_LIRA)
(declare-const x Int)
(declare-const y Real)
(assert (= (* 2.0 (to_real x)) (+ 1.0 (* 2.0 y))))
(assert (and (<= 0.0 y) (<= y (/ 1.0 4.0))))
(check-sat)
```

The paired Lean statement uses the same assertions. Each tactic receives the same goal.

```lean
example (x : ℤ) (y : ℝ) (h : 2 * (x : ℝ) = 1 + 2*y)
    (lo : 0 ≤ y) (hi : y ≤ 1/4) : False := by
  mip
```

The real relaxation admits `x = 1/2, y = 0`. The original requires an integer in `[1/2, 3/4]`. The [smoke fixture](Smoke.lean) proves this synthetic example with `mip`.

### Synthesis for RQ2 and RQ3

- [ ] Fill the [eight controlled families](#candidate-families-and-first-examples) with existing examples first. For each gap use a seeded generator with published parameter ranges and independent witnesses. Keep ten distinct base models per family as a target. Count each scaling curve once.
- [ ] Generate shared LP controls by choosing a feasible rational point, constructing inequalities with nonnegative slack there, and summing rows with nonnegative rational multipliers to obtain an implied bound. Save the multipliers. Include a tight case with a known equality point and a falsified version whose bound that point violates.
- [ ] Generate integrality gaps using odd cycles, bounded knapsacks and facility-opening models. Require a fractional point and an independent integer argument or exact small enumeration. Pair each model with its relaxation and a feasible or weakened sibling. Changing syntax, coefficients by uniform scaling or variable order is a robustness test, not a new model.

## 2. Compare LeanVIPR with the C++ VIPR checker

- [ ] Start with the [26 checked-in certificates](CORPUS.md) split into 20 infeasibility and 6 objective-range cases. Reuse [run_compiled.py](run_compiled.py) and [run_cpp.py](run_cpp.py).
- [ ] Cross-check both manifests for duplicate files and shared source problems. Report unique counts by family, claim type, file size and derivation count. Keep the three negative entries in the extended corpus out of accepted-file timing totals.
- [ ] **Raw input.** Compare single-threaded Lean `viprcheck` full replay with `viprcomp` followed by `viprchk` on the same raw files. Record C++ completion and checking time separately because the raw files contain `lin weak`.
- [ ] **Completed input.** Feed identical completed certificates to both checkers. Exclude completion from both timings and record any format incompatibilities.
- [ ] Check the applicability of the [SMT-based VIPR checker](https://github.com/hammurabi-mendes/vipr_checker) and [CakeML's VIPR checker](https://cakeml.org/checkers.html). Record accessible revisions, supported rules, certificate versions and proof guarantees. Where runnable, compare their common fragment. Document concrete blockers for the rest.
- [ ] Compare Lean full and sliced replay on infeasibility cases. Record total and retained derivation counts. Report [kernel reconstruction and full reduction](run_kernel.py) separately from native checking.
- [ ] Check [malformed](../examples/malformed/README.md) and [adversarial](../examples/audit/README.md) cases against expected verdicts. Investigate disagreements, distinguishing parse errors, rejected proofs, false accepts and crashes.
- [ ] Extend to the [112-case corpus](new/README.md) with [run_new.py](run_new.py). Compare Lean parallel replay with `viprchk_parallel` at matched worker counts and report CPU cost alongside elapsed time.

### Correctness and trust audit for RQ5

- [ ] Build a matrix from [the verification notes](../docs/VERIFICATION.md), [CLI modes](../docs/CLI.md) and [tactic pipeline](../docs/TACTIC.md). For each mode name the exact proposition or verdict, checked input, trusted runtime and permitted axioms. Explain the standalone file-to-AST boundary and how the tactic checks agreement with the reified Lean goal.
- [ ] Test a valid certificate against a changed goal, variable domain, objective direction and row coefficient. Pick changes with a concrete countermodel to the new claim. Require rejection or failure to prove it. Also test harmless variable renaming and row permutation where supported.
- [ ] Separate malformed syntax, invalid derivations, true claims with bad metadata and mathematically false claims. Record exit status **and** diagnostic text. For each suspected false accept, preserve a minimal file, exact counterexample and versioned logs. Recheck historical findings on a fresh upstream pin before attributing them to current releases.
- [ ] Extend [differential testing](difftest/difftest.py) with fixed seeds and a per-rule mutation matrix covering rounding, linear combinations, branch assumptions, unsplitting, solution cutoffs and objective direction. Include equivalent rewrites. Deduplicate by root cause. A mutation alone does not establish that a claim is false.

## 3. Compare Lean tactics on the same goals

- [ ] Build paired cases from [the tactic tests](../examples/mip_tactic_tests.lean) and [the LP harness](../comparison/lp/LpCompare.lean). Preserve variable domains, hypotheses and conclusions across projects. Score each goal individually, since a passing `#guard_msgs` test can represent an expected tactic failure.
- [ ] Compare `mip` with `lp`, `linarith`, `omega` and `grind` on identical propositions. Include `lia` where available. For optimization, score proving a supplied bound separately from discovering it with `mip_maximize` or `maximize`.
- [ ] Include [lean-smt](https://github.com/ufmg-smite/lean-smt) as a solver-backed baseline on supported arithmetic. Inspect proof reconstruction for holes. Include `nlinarith` on binary products. For pure 0–1 instances assess [PBLean](https://arxiv.org/abs/2602.08692) separately if a comparable encoding is available. Label native checking and account for any translation costs.
- [ ] Define two tracks before measurement. In the direct track give each tactic the same statement and no hints. In the assisted track allow a published, fixed preprocessing script per tactic, such as explicit case splits or cast normalization. Include script time, number of branches and extra lemmas. Give competitors equivalent linearized constraints when comparing search.
- [ ] Keep the pinned LP harness for reproducibility. Repeat the comparison with a separately pinned [current upstream LP](https://github.com/leanprover/lp) before making claims about current tactics. Check that each backend passes its own controls.
- [ ] Start with two cases per family (16 total) to validate the harness. Expand to ten per family (80 total, including the pilot). Vary problem structure and scale. Reserve at least two fresh instances per family before tuning. Keep failed and unsupported cases in the manifest.
- [ ] Measure end-to-end proof time including external solver calls. Separately measure `mip` replay from saved certificates and `+native` checking. Label the trust assumptions for each mode.

### Candidate families and first examples

The examples below are proposed comparisons. The mathematical witnesses predict where a plain LP relaxation loses information. The pilot covers only the cases listed in the smoke-test record.

| Family | Target | First cases and what to check |
|---|---:|---|
| Rational LP controls | 10 | Use the [textbook bound of 36](../comparison/lp/LpCompare.lean) and rational contradictions. Include strict inequalities where `linarith` may have an advantage. |
| Integer controls | 10 | Pair LP-infeasible integer systems with parity problems such as `2x = 1`. The latter admits `x = 1/2` over the rationals and is easy for `omega`. |
| Bounded knapsack | 10 | Use the [bounded equation](../comparison/lp/LpCompare.lean) `6x + 10y + 15z = 23`. The relaxation admits `(0, 4/5, 1)`. Vary weights, bounds and targets. |
| Thin integer polytopes | 10 | Start with [Pugh’s two strips](../examples/mip_tactic_tests.lean), which contain the rational point `(3/2, 1)`. Test `grind` and `lia` even when `omega` fails. |
| Mixed integer and rational | 10 | With integer `x` and rational `y`, take `2x = 1 + 2y` and `0 ≤ y ≤ 1/4`. This forces `1/2 ≤ x ≤ 3/4`. Add mixed capacity and lot-sizing cases. |
| Graph optimization | 10 | For four binary variables impose `xᵢ + xⱼ ≤ 1` for every pair. Prove `∑ xᵢ ≤ 1`. One selected vertex attains 1, while all halves attain 2 in the LP. Vary clique sizes and odd cycles. |
| Indicators and binary products | 10 | Compare the [production bound](../comparison/lp/LpIndicator.lean) of 19 with its big-M relaxation of `150/7`. Include the [binary product](../examples/mip_encoding_tests.lean) with optimum 2 and relaxed bound `12/5`. |
| Scheduling and disjunctions | 10 | Fit nonoverlapping jobs of lengths 2, 3 and 4 into 8 time units. Vary job durations, deadlines and ordering choices. Add [bounded disjunctions](../examples/mip_disjunction_tests.lean) and [pigeonhole](../examples/mip_cert_tests.lean) cases. |

### Priority example for a mixed-domain comparison

- [ ] **Facility opening.** Use four sites with binary opening decisions `zᵢ`. For each pair `i < j`, a customer needs one unit split between those sites. Give it a rational share `qᵢⱼ ∈ [0,1]` with `qᵢⱼ ≤ zᵢ` and `1 − qᵢⱼ ≤ zⱼ`. Ask each tactic to prove `z₁ + z₂ + z₃ + z₄ ≥ 3` directly.
- [ ] Check the witnesses. Two closed sites would leave their shared customer unserved. Opening three suffices by assigning each customer to an open endpoint. Setting all decisions and shares to one half satisfies the relaxation at cost 2. Even rounding the relaxed bound leaves a gap.
- [ ] Repeat after eliminating the shares by hand to obtain `zᵢ + zⱼ ≥ 1` for every pair. Compare direct and preprocessed results on the same case ID. This isolates mixed-domain reasoning from integer reasoning. Count the equivalent four-vertex graph formulation only once across families.

### A scalable separation to formalize

- [ ] Generalize the facility example to `n ≥ 2` sites, one customer for every unordered pair. Prove in Lean that the minimum number of open sites is `n − 1`. At most one site can be closed, and opening all except one gives a feasible assignment.
- [ ] Prove the relaxed minimum is exactly `n/2`. Every pair implies `zᵢ + zⱼ ≥ 1`. Summing counts each site `n − 1` times, giving `(n − 1) ∑ zᵢ ≥ n(n − 1)/2`. All halves attain equality. The additive gap is `n/2 − 1`, and rounding up the LP optimum is insufficient for every `n ≥ 4`.
- [ ] Separate the general mathematical proof from automatic tactic runs on concrete `n ∈ {3, 4, 5, 6, 8, 10, 12, 16}`. Generate the direct mixed formulation and its integer projection from one model. For each method plot the tightest certified bound, time and largest completed size. Keep the series as one model family.
- [ ] Limit the theoretical claim to weighted sums of the original relaxed rows. A fractional counterexample rules out that proof method. A tactic can still succeed through integer cuts, branching or preprocessing. Record such successes and inspect what changed.

### Evidence for a capability claim

- [ ] **Use the same theorem.** For infeasibility, supply hypotheses and goal `False`. For the production case, give both tactics the same integer variables, `0 ≤ z ≤ 1`, `0 ≤ x ≤ 10`, `x ≤ 10z`, `x + 4z ≤ 12` and target `3x − 5z ≤ 19`. The all-rational indicator variant changes the domain and belongs in a separate diagnostic.
- [ ] **Explain the gap.** For each integrality example, save a rational point satisfying every relaxed row and violating the target. For optimization, also supply an attainable integer solution. In production, `(z,x) = (6/7,60/7)` gives `150/7`, while `(1,8)` gives 19. This rules out a proof by weighted sums of those linear rows alone.
- [ ] **Separate modeling from proof strength.** Try the original indicator, product or disjunction first, then an equivalent hand-linearized formulation with the integer restrictions preserved. Track required manual steps and any auxiliary lemmas. Report a fractional relaxation as a different problem.
- [ ] **Check apparent wins.** Record direct success, success with preprocessing, unsupported input, failure to close, timeout and infrastructure error separately. Require a kernel-checked `mip` proof without `sorry` for headline examples. A timeout establishes only a result under the stated budget.
- [ ] **Report both directions.** List cases solved by `mip` alone, by each baseline alone, by both and by neither. Distinguish a win over `lp` from a win over every tested tactic. Report per-family counts and held-out results separately, without treating this targeted suite as a population sample.

## 4. Verification case studies

For each application, prove the surrounding theorem in Lean, isolate the arithmetic obligations and give every tactic the same obligations. Record human-supplied lemmas and case splits. Keep the broken variant as a counterexample with explicit feasible values.

- [ ] **Controller invariant.** Model a tank with rational level `0 ≤ h ≤ 10`, binary pump switch `z`, inflow `0 ≤ u ≤ 4`, and drain `0 ≤ d ≤ h`. Assume `z = 0 → u = 0` and `z = 1 → h ≤ 6`. Prove by induction that `h' = h + u − d` stays in range from every safe initial state. Use bound discovery for tight rational bounds. If the threshold becomes 7, the step `(h,z,u,d) = (7,1,4,0)` reaches 11.
- [ ] **Scheduling guarantee.** Prove a common deadline of 8 impossible for a single machine, nonnegative starts, durations 2, 3 and 4 and pairwise non-overlap. Prove tightness at 9 with starts `(0,2,5)`. Drop the non-overlap constraint between the first two jobs and exhibit starts `(0,0,3)` at deadline 8. Extend to release times and maintenance windows. Link repeated examples to the same controlled-suite ID.
- [ ] For at least one application, source a model or property from a published verification benchmark or independent Lean development. Cite the original, list simplifications and distinguish the external case from the two proposed illustrations. If that is infeasible, limit the claim to demonstrations on constructed applications.

## 5. Explain performance with paired experiments

| Change one factor | Keep fixed | Measure |
|---|---|---|
| Direct `mip` vs saved-certificate replay | Goal, certificate and kernel mode | Solver calls, certificate bytes, wall time, peak memory |
| Kernel vs `+native` replay | Goal and saved certificate | Time, completions and extra axioms |
| Automatic disjunction encoding vs `mip -encodeDisjunctions` | Bounded disjunctive goal | Branches, solver calls, proof time, split-cap failures |
| Supplied bound vs bound discovery | [Production model](../examples/mip_production_example.lean) and objective | Proof success and bound quality under strict-inequality relaxation |
| Sliced vs full checking | Infeasibility certificate, one worker, same checking mode | Retained steps, fallback count, time and peak memory |
| One vs multiple replay workers | Input and replay mode | Wall time, total CPU, memory and identical verdicts |

- [ ] Instrument reflection, solver invocation, parsing, agreement checks and proof checking where separable. Report combined stages where instrumentation cannot isolate them. Verify saved-certificate replay on a machine without SCIP.
- [ ] Freeze scaling series such as 2, 4, 6, 7, 8 and 10 bounded disjunctions. Include sizes on both sides of the existing split limit. Distinguish a configured refusal from a timeout. For checker scaling, stratify by derivations, coefficient bit lengths, file size and retained fraction.
- [ ] For small examples, repeat measurements in a warm Lean process as a secondary analysis. For the primary comparison keep startup and import costs visible, particularly across different Lean versions.

## 6. Analysis and reporting

- [ ] Publish a checker table with verdict agreement, median time, peak memory and throughput by certificate family, plus a tactic table with goals proved, timeouts, unsupported cases and bound quality.
- [ ] Report paired speed ratios only for equivalent successful outcomes. Include all attempted cases in coverage totals, show run-to-run variation and link each discrepancy to a reproducible input.
- [ ] Make the main coverage table auditable. For each family report eligible, translated, attempted, kernel-proved, native-only, unsupported, timeout, memory limit, other failure and infrastructure error counts. Use one terminal outcome per attempt. Publish both full-suite and common-supported-fragment denominators.
- [ ] For each baseline and their union, report both solved, only `mip`, only baseline and neither. Compute the incremental coverage from adding `mip` to the union. Treat the union as an oracle for coverage, never as a timed single tactic. If only modeling support improves, state that explicitly.
- [ ] On the independent suite, report the paired difference in proof rates and a 95% interval by resampling source families together with their paired outcomes, where enough independent families exist. Otherwise show family counts and leave-one-family-out sensitivity. Report family-weighted and instance-weighted results. Avoid population claims for curated examples.
- [ ] Show cumulative successes by wall-clock budget, including all unsolved cases in the denominator. Show median and interquartile range for repeated timings. Give the paired sample size beside every geometric mean ratio. Do not impute a timeout as a completed run.
- [ ] Inspect reversals. Include an example where another tactic outperforms `mip` if observed, such as a strict rational inequality, and an example where native replay scales beyond kernel replay. If the holdout shows no additional coverage, report that result and narrow the paper's claim.

## 7. Reproducibility and submission checklist

- [ ] Freeze an input manifest with case ID, parent model, source, license, hash, split, logic, dimensions, expected outcome and witness. Save a separate run table keyed by case, tactic, configuration, version and repetition. Preserve raw logs, generated Lean statements, certificates and axiom reports.
- [ ] Audit headline proofs with `#print axioms`. Permit only `propext`, `Classical.choice` and `Quot.sound` in the kernel track. Reject `sorryAx`, extra axioms and failed proof reconstruction from that track for every tool. Verify the theorem statement as well as the exit code.
- [ ] Prepare an offline smoke test covering one accepted and one rejected certificate, a shared LP control, a mixed-integer example and replay without SCIP. Provide separate commands for regenerating tables from frozen results and for rerunning the full study. List hardware, estimated time, storage, download hashes and licensing constraints for each path.
- [ ] Reproduce the smoke test and regenerate all figures in a clean environment. Map each paper claim to a theorem, case IDs or a table-generation command. Archive a versioned artifact after checking anonymity and redistribution requirements.
- [ ] Choose the submission category against the [CAV 2027 call](https://conferences.i-cav.org/2027/cfp/). For a regular paper, anonymize supplementary material and state artifact intent. For a tool paper, plan for mandatory [artifact evaluation](https://conferences.i-cav.org/2027/artifacts/) and at least the Functional badge unless exempted. Include the data-availability statement and AI declaration required by the [submission instructions](https://conferences.i-cav.org/2027/submission-instructions/).

## Smoke test 2026-12-25

**Decision** — Proceed with a pilot for the checker and direct tactics. Revise the SMT-LIB sampling assumptions first. This run tested feasibility. It established no speed comparisons or population success rates.

Environment was macOS arm64, LeanVIPR `e2edf61`, Lean 4.35.0, the separate LP project on Lean 4.33.1 with `lp-tactic` at `8663429`, SoPlex JSON backend `ce953f3`, [SCIP 10.1.1 and SoPlex 8.1.1](https://github.com/scipopt/scip/releases/tag/v10.1.1), Z3 4.15.3 and [VIPR C++ `99eec19`](https://github.com/scipopt/vipr/tree/99eec19). The solver suite and C++ tools were staged in temporary storage. The sequential checker and completer were compiled directly with Clang after CMake failed to fetch TBB. The LP backend used a writable `XDG_CACHE_HOME`.

| Check | Observed outcome |
|---|---|
| Native and kernel checking | Both accepted `uns_knapsack.vipr`. Reconstruction retained 23 of 32 steps. The kernel theorem used only the three standard axioms. C++ also accepted. |
| Negative control | Lean full replay rejected [continuous rounding](../examples/audit/viprchk_cont_rnd.vipr) with exit 2. The pinned C++ checker reported success with exit 0 despite the feasible point `x = 1/2`. This reproduces an existing regression on that revision. |
| External complete certificate | Both native checkers accepted the same [ZIB acc-0](https://www.zib.de/gleixner/vipr/acc-0.vipr.gz) range certificate. The compressed SHA-256 matched the manifest. |
| MIPLIB certificate generation | Exact SCIP produced 11,680 steps for [flugplinf](https://miplib.zib.de/instance_details_flugplinf.html). Lean accepted the raw file. `viprcomp --soplex=off --threads=1` completed 21 weak rows. Both native checkers accepted the same completed file. |
| MIPLIB through the tactic | A one-off translation of the 18 variables, 19 constraints and bounds into a feasibility goal succeeded with `mip +native`, a 20 s solver limit and 3 million heartbeats. That separate solve produced 5,240 steps and three extra native axioms. Kernel-only replay of this large goal remains untested. |
| Saved proof replay | [Existing replay tests](../examples/mip_cert_tests.lean) passed without SCIP on PATH, including stale and missing certificate checks and the explicitly native pigeonhole case. |
| Live Lean proofs | All seven declarations in [Smoke.lean](Smoke.lean) checked with only `propext`, `Classical.choice` and `Quot.sound`. The pinned LP harness passed its controls and expected failure assertions. |
| Facility opening | On the same direct `Int`/`Rat` goal, `mip` proved the bound 3. Individual runs of `lp`, `omega`, `linarith`, `lia` and `grind` failed to close it. After hand elimination of the rational shares, `grind` proved the projected integer bound. This demonstrates automation on this formulation. The other tactics may succeed with preprocessing. |

**SMT-LIB feasibility.** Both [2025 archives](https://zenodo.org/records/16740866) matched their published MD5 values. All seven QF_LIRA files came from LCTES, with five labeled unsatisfiable, one satisfiable and one unknown. Each contained `ite` and `or`. None fit the direct conjunction translator.

The QF_LRA archive contained 1,753 scripts. Of those, 546 were labeled unsatisfiable and at most 500,000 bytes each. A preliminary Z3 syntax-tree screen found 128 candidates consisting of conjunctions of affine comparisons, including negated order comparisons. All came from MetiTarski. These are candidates before deduplication and Lean translation. Z3 returned `unsat` for the original `polypaver-bench-exp-3d-chunk-0047.smt2`. Both `mip` and `linarith` proved its manually translated seven-conjunct goal. No general SMT-LIB or MPS importer was tested.

### Repeat the local checks

Follow the [quick start](README.md#smoke-test). Run `python3 benchmarks/run_smoke.py --cpp --scip --lp` for the local solver and checker controls. The runner excludes downloads, new MIPLIB certificate generation, archive screening and timing runs.

The [LP facility control](../comparison/lp/LpFacility.lean) checks the pinned diagnostic on the same statement as `facility` in [Smoke.lean](Smoke.lean). For other direct comparisons, copy the declaration into a temporary file with `import LeanVIPRTactic` and replace `mip` with one tactic per run. The projected control has a different statement.

Remaining pilot work includes QF_LIA screening, grouped sampling, automated translation with independent checks, a current upstream LP comparison, `lean-smt`, and Chvátal-8 compatibility. Keep the smoke cases out of the test split.
