# Tactic & Proof Automation Guide (`CslibFrontier/Tactic/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/build-and-files.md](../../policy/build-and-files.md),
and [manual/canonical-spines.md](../../manual/canonical-spines.md#registered-simp-scoped-grind-and-automation-attributes).

## Canonical Automation Surface

| Category | Modules | Tactics / Attributes |
|---|---|---|
| Complexity certificates | [PolyTime.lean](PolyTime.lean), [LogSpace.lean](LogSpace.lean), [Space.lean](Space.lean), [PPT.lean](PPT.lean), [RealizePPT.lean](RealizePPT.lean), [RealizeOraclePPT.lean](RealizeOraclePPT.lean) | `polytime`, `logspace`, `ppt`, `realize_ppt`, `@[program_certificate]`; Aesop rule sets `PolyTime`, `LogSpace`, `PPT`, `OraclePPT` |
| Word-RAM & memory | [Realize.lean](Realize.lean), [WramOmega.lean](WramOmega.lean), [Fits.lean](Fits.lean), [StrideOmega.lean](StrideOmega.lean), [UpdateSimp.lean](UpdateSimp.lean), [ValidProg.lean](ValidProg.lean) | `realize`, `wram_omega`, `fits`, `stride_omega`, `update_simp`, `valid_prog` (`@[wram_arith]`, `@[valid_prog]`) |
| Probabilistic & crypto | [PMFSwap.lean](PMFSwap.lean), [SuppCases.lean](SuppCases.lean), [UniformRelabel.lean](UniformRelabel.lean), [GameHop.lean](GameHop.lean), [Negligible.lean](Negligible.lean), [PRHL.lean](PRHL.lean) | `pmf_swap`, `supp_cases` (`supp_norm`), `uniform_relabel`, `game_hop`, `negligible` |
| Circuits, logic & arithmetic | [CircuitBound.lean](CircuitBound.lean), [FirstOrder.lean](FirstOrder.lean), [FOOperator.lean](FOOperator.lean), [LinarithCast.lean](LinarithCast.lean), [EncLen.lean](EncLen.lean), [SumRing.lean](SumRing.lean), [FinIndex.lean](FinIndex.lean), [ENNRealToReal.lean](ENNRealToReal.lean), [FinsetCard.lean](FinsetCard.lean) | `circuit_bound` (`circuit_simps`, `@[circuit_bound]`), `fo_simp`/`fo_qf`/`fo_reduction` (`fo_realize`, `FirstOrder`), `linarith_cast`, `enc_len`, `sum_ring`, `fin_index` (`fin_index_simps`), `ennreal_to_real` (`ennreal_toReal`) |

## Strict Rules for Adding or Changing Tactics

- **Highest fan-in in the repository:** `LinarithCast.lean` (1,050+ direct importers),
  `PolyTime.lean` (1,030+), `RealizePPT.lean` (1,010+), `EncLen.lean` (890+), `SuppCases.lean`
  (780+), `SumRing.lean` (600+), and `PMFSwap.lean` (460+) trigger massive rebuild cones if edited
  (check with [check_hub_impact.py](../../scripts/check_hub_impact.py)).
- **Separate `Init.lean` attribute registration from heavy imports:** Follow the
  `Tactic/<Name>/Init.lean` + `Tactic/<Name>.lean` split so leaf modules can tag lemmas with
  `@[circuit_bound]`, `@[program_certificate]`, or `register_simp_attr` without pulling in full
  elaboration machinery.
- **Prefer `scoped grind` over bespoke per-file macros:** Before writing a new tactic, check
  whether a 3-tier `scoped grind` API (`@[simp, scoped grind =]` for confluent normal forms,
  `@[scoped grind =]` for linear offsets/slices, `scoped grind_pattern` for inequalities) solves
  the goal cleanly.
- **Regression tests belong in `CslibFrontierTests/`:** Every new tactic, attribute, or macro must
  ship with focused positive and negative (`#guard_msgs`) tests in `CslibFrontierTests/`.
  Keep `Tactic/` free of `TimeM` or ad-hoc cost-monad tactics (`scripts/check_timem.py`).
- **Private tactic imports:** Unused plain `import CslibFrontier.Tactic.<Leaf>` lines are checked
  by `scripts/frontier_lint.py dead-code`; prune unused tactic imports after refactoring.

## Golden-Path Exemplars

- **Clean `Init` + engine split:** [CircuitBound/Init.lean](CircuitBound/Init.lean) +
  [CircuitBound.lean](CircuitBound.lean), and [Realize.lean](Realize.lean) (`Combinators`-parameterized
  lowering engine shared across `Realizes` and `RealizesBounded`).
