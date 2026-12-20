# Tactic Cookbook: The Five Proof-Automation Engines

Use this cookbook when writing or refactoring proofs in `CslibFrontier` to pick the right tactic
or registered `simp` / `scoped grind` attribute set instead of writing manual boilerplate. Every
tactic, command, module path, and attribute set below is verified against the current
`CslibFrontier/` source. For narrative architecture see the
[automation reference](design-and-assurance/automation.md); for canonical definitions and starter
tests see the [canonical spines index](canonical-spines.md).

## Quick goal-shape decision table

Match your current Lean goal to one of the five engines below, import the listed module, and try
the primary tactic before unfolding definitions by hand.

| Goal shape | Engine | Primary import | First tactic to try |
|---|---|---|---|
| `ComputableInPolyTime`, `ComputableInSpaceWithOutput`, logspace certificates | 1. Complexity & Realization | [Tactic/PolyTime.lean](../CslibFrontier/Tactic/PolyTime.lean) | `polytime [def1, def2]`, `space`, `logspace` |
| `IsPPT`, `IsPPTOn`, `IsOraclePPT`, `IsOraclePPTOn` | 1. Complexity & Realization | [Tactic/PPT.lean](../CslibFrontier/Tactic/PPT.lean) | `ppt [def1]`, `realize_ppt`, `realize_oracle_ppt` |
| `PolyBounded`, `Cslib.PolynomiallyBounded`, `u ≼ v` (`BigOLe`) | 1. Complexity & Realization | [BigOLe.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean) | `growth_poly`, `bigO` |
| `Game.advantage`, `Experiment.advantage`, `CloseTo` game hops | 2. Game-Hopping, pRHL & UC | [Tactic/GameHop.lean](../CslibFrontier/Tactic/GameHop.lean) | `game_trans`, `peel_binds`, `hybrid_step`, `until_bad`, `ro_reprogram` |
| Relational coupling / pRHL judgment on `PMF` | 2. Game-Hopping, pRHL & UC | [Tactic/PRHL.lean](../CslibFrontier/Tactic/PRHL.lean) | `rhl_step`, `rhl_bind`, `rhl_rnd`, `rhl_conseq`, `rhl_prob_le` |
| `PMF` sample reordering, uniform relabeling, support inversion | 2. Game-Hopping, pRHL & UC | [Tactic/PMFSwap.lean](../CslibFrontier/Tactic/PMFSwap.lean) | `pmf_swap`, `pmf_hoist`, `relabel_uniform`, `drop_uniform`, `supp_cases` |
| UC `Machine.runFrom` / `Machine.closeEval` / `StateT` stepping | 2. Game-Hopping, pRHL & UC | [UC/Norm.lean](../CslibFrontier/Crypto/Protocols/UC/Norm.lean) | `uc_norm [lemmas]`, `uc_norm! [lemmas]`, `simp only [uc_norm]` |
| `WP w c x Q`, `ExecWithin`, Word-RAM routine calls | 3. Word-RAM & Memory | [SymbolicExec.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec.lean) | `wram_exec`, `wram_call h with ...`, `wram_simp`, `ram_eval` |
| Word-RAM / `Memory.Prog` frame, bounds, address arithmetic | 3. Word-RAM & Memory | [Tactic/WramOmega.lean](../CslibFrontier/Tactic/WramOmega.lean) | `wram_omega`, `stride_omega`, `fits`, `update_simp`, `realize`, `valid_prog` |
| `Cslib.Crypto.Negligible f` | 4. Probability, Sums & Negligibility | [Tactic/Negligible.lean](../CslibFrontier/Tactic/Negligible.lean) | `negligible [defs]` |
| Finite `ℝ≥0∞` equality/inequality read in `ℝ` or `ℝ≥0` | 4. Probability, Sums & Negligibility | [Tactic/ENNRealToReal.lean](../CslibFrontier/Tactic/ENNRealToReal.lean) | `ennreal_to_real`, `ennreal_to_nnreal` |
| Mixed `ℕ`/`ℤ`/`ℚ`/`ℝ≥0`/`ℝ` linear or polynomial bound | 4. Probability, Sums & Negligibility | [Tactic/LinarithCast.lean](../CslibFrontier/Tactic/LinarithCast.lean) | `cast_linarith`, `cast_nlinarith` |
| `Finset.sum` ring equality or `Finset.card` Presburger bound | 4. Probability, Sums & Negligibility | [Tactic/SumRing.lean](../CslibFrontier/Tactic/SumRing.lean) | `sum_ring`, `finset_card` |
| Structure/inductive encoding & encoded-length arithmetic | 5. Asymptotics, Encodings & Logic | [Tactic/EncLen.lean](../CslibFrontier/Tactic/EncLen.lean) | `enc_structure`, `enc_inductive`, `enc_len` |
| `Real.log` / `Nat.log` / `Nat.clog` / `rpow` inequalities | 5. Asymptotics, Encodings & Logic | [Tactic/RealLog.lean](../CslibFrontier/Tactic/RealLog.lean) | `real_log`, `nat_log` |
| Polynomial / circuit / first-order / propositional bounds | 5. Asymptotics, Encodings & Logic | [Tactic/CircuitBound.lean](../CslibFrontier/Tactic/CircuitBound.lean) | `nat_degree`, `total_degree`, `degree`, `circuit_bound`, `fo_simp`, `lrat_tauto` |

## Engine 1: Complexity and Realization

Use Engine 1 to certify Turing-machine polynomial time, probabilistic polynomial time (PPT),
oracle-PPT reductions, explicit workspace/logspace certificates, and polynomial resource envelopes
without writing manual `ComputableInPolyTime.comp` chains.

| Tactic / command | Module | Syntax & options | Goal / effect |
|---|---|---|---|
| `polytime` | [Tactic/PolyTime.lean](../CslibFrontier/Tactic/PolyTime.lean) | `polytime [def₁, def₂]` | Synthesizes `ComputableInPolyTime` / plain polytime certificates using the `PolyTime` rule set |
| `@[program_certificate]` | [Tactic/PolyTime/Init.lean](../CslibFrontier/Tactic/PolyTime/Init.lean) | `@[program_certificate]` | Registers named efficiency certificates for `polytime` and `ppt` |
| `ppt` | [Tactic/PPT.lean](../CslibFrontier/Tactic/PPT.lean) | `ppt [def₁, def₂]` | Certifies closed or oracle PPT goals (`[PPT, PolyTime]` / `[OraclePPT, PPT, PolyTime]`) |
| `realize_ppt` | [Tactic/RealizePPT.lean](../CslibFrontier/Tactic/RealizePPT.lean) | `realize_ppt [def₁]` | Syntax-directed lowering of closed `ProbComp` programs to `IsPPT` / `IsPPTOn` certificates |
| `realize_oracle_ppt` | [Tactic/RealizeOraclePPT.lean](../CslibFrontier/Tactic/RealizeOraclePPT.lean) | `realize_oracle_ppt [def₁]`, `@[oracle_ppt]` | Syntax-directed oracle-PPT lowering for `IsOraclePPT` / `IsOraclePPTOn` goals |
| `space` | [Tactic/Space.lean](../CslibFrontier/Tactic/Space.lean) | `space [def₁]`, `space_discharge` | Composes `ComputableInSpaceWithOutput` workspace certificates and discharges side bounds |
| `logspace` | [Tactic/LogSpace.lean](../CslibFrontier/Tactic/LogSpace.lean) | `logspace` | Synthesizes plain logspace certificates using the `LogSpace` rule set |
| `growth_poly` | [ResourceBounds/Polynomial/Automation.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean) | `growth_poly [h]`, `@[growth_poly]` | Closes `PolyBounded` and `Cslib.PolynomiallyBounded` resource envelopes |
| `bigO` | [Complexity/BigOLe.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean) | `bigO` (scoped in `Turing.MultiTapeTM`) | Closes `u ≼ v` (`BigOLe`) asymptotic dominance bounds |

### Engine 1 recipes and pitfalls

- Pass every local helper definition that appears in the term as an unfold hint (`polytime [myStep, myWrap]` or `ppt [myGame]`); omitting a hint is the most common reason Aesop stalls or hits its rule limit.
- Before calling `polytime` or `ppt` on a term containing `Option` or `Sum` pattern matches, rewrite them with `option_match_to_elim` ([Tactic/OptionMatch.lean](../CslibFrontier/Tactic/OptionMatch.lean)) or `sum_match_to_elim` ([Tactic/SumMatch.lean](../CslibFrontier/Tactic/SumMatch.lean)).
- When a `ComputableInPolyTime` goal uses a custom record encoding that is definitionally equal to a pair encoding, bridge with `h.of_enc_eq fun _ => rfl` rather than proving a fresh machine construction.
- For reusable cross-file helpers, register certificates with `@[program_certificate]` or `@[oracle_ppt]` instead of repeating `[helper]` lists across callers.

## Engine 2: Cryptographic Game-Hopping, pRHL, and UC

Use Engine 2 for multi-hop security proofs, hybrid telescoping, identical-until-bad arguments, lazy
random-oracle reprogramming, relational couplings on `PMF`, and Universal Composability (UC)
execution normalization.

| Tactic / simp set | Module | Syntax & options | Goal / effect |
|---|---|---|---|
| `game_trans` | [Tactic/GameHop.lean](../CslibFrontier/Tactic/GameHop.lean) | `game_trans [G₁, G₂] using [h₁, h₂]` | Chains intermediate games via triangle inequality for `Game.advantage`, `Experiment.advantage`, `Experiment.succProbability`, or `CloseTo` |
| `peel_binds` | [Tactic/GameHop.lean](../CslibFrontier/Tactic/GameHop.lean) | `peel_binds x y _` | Strips shared leading `PMF.bind` and `Game.runStatelessOracle` draws on both sides of a hop |
| `hybrid_step` | [Tactic/GameHop/HybridStep.lean](../CslibFrontier/Tactic/GameHop/HybridStep.lean) | `hybrid_step k, n using h` | Telescopes an `n`-step hybrid argument into a single-index distinguishing bound |
| `until_bad` | [Tactic/GameHop/UntilBad.lean](../CslibFrontier/Tactic/GameHop/UntilBad.lean) | `until_bad bad using h` | Applies the identical-until-bad bound on `Game.advantage` or `CloseTo` |
| `ro_reprogram` | [Tactic/GameHop/ROReprogram.lean](../CslibFrontier/Tactic/GameHop/ROReprogram.lean) | `ro_reprogram q using h` | Performs lazy random-oracle commutation and single-query reprogramming hops |
| `rhl_*` | [Tactic/PRHL.lean](../CslibFrontier/Tactic/PRHL.lean) | `rhl_pure`, `rhl_bind`, `rhl_rnd`, `rhl_cond`, `rhl_conseq`, `rhl_prob_le`, `rhl_step` | EasyCrypt-style Probabilistic Relational Hoare Logic rules over `PMF` couplings |
| `pmf_swap`, `pmf_hoist` | [Tactic/PMFSwap.lean](../CslibFrontier/Tactic/PMFSwap.lean) | `pmf_swap [h] with x y`, `pmf_hoist (occ := k) t` | Commutes independent `PMF.bind` draws and hoists constant draws outward |
| `relabel_uniform`, `drop_uniform` | [Tactic/UniformRelabel.lean](../CslibFrontier/Tactic/UniformRelabel.lean) | `relabel_uniform e with x`, `drop_uniform with x` | Applies a bijection to a uniform draw or drops an unused uniform draw |
| `supp_cases` | [Tactic/SuppCases.lean](../CslibFrontier/Tactic/SuppCases.lean) | `supp_cases h` | Inverts `a ∈ (p >>= f).support` and `ProbComp.eval` support memberships |
| `uc_norm`, `uc_norm!` | [UC/Norm.lean](../CslibFrontier/Crypto/Protocols/UC/Norm.lean) | `uc_norm [lemmas] at h`, `uc_norm! [lemmas] at h`, `simp only [uc_norm]` | Steps UC `Machine.runFrom`, `Machine.closeEval`, `Machine.closeProgram`, `StateT.run`, and `ProbOracleComp.sample` without unfolding handlers |
| `pmf_norm` | [Probabilistic/Norm/Init.lean](../CslibFrontier/Languages/Probabilistic/Norm/Init.lean) | `simp only [pmf_norm]` | Normalizes `ProbComp.eval` and `PMF` monad notation into `PMF.bind`, `PMF.pure`, and `PMF.map` |
| `runWith_norm` | [Probabilistic/Oracle/Norm/Init.lean](../CslibFrontier/Languages/Probabilistic/Oracle/Norm/Init.lean) | `simp only [runWith_norm]` | Normalizes stateful oracle execution (`OracleComp.runWith`) |
| `interp_norm` | [Probabilistic/Oracle/InterpNorm/Init.lean](../CslibFrontier/Languages/Probabilistic/Oracle/InterpNorm/Init.lean) | `simp only [interp_norm]` | Normalizes oracle interpretation (`OracleComp.interpret`) |
| `supp_norm` | [Tactic/SuppCases/Init.lean](../CslibFrontier/Tactic/SuppCases/Init.lean) | `simp only [supp_norm]` | Normalizes support membership predicates for `PMF` and `OracleComp` |

### Engine 2 recipes and pitfalls

- Use `simp only [pmf_norm, runWith_norm, interp_norm]` to reduce `ProbComp` / `OracleComp` expressions (`OracleComp.evalWith`, `ProbComp.eval`) to `PMF` bind chains before applying `peel_binds`, `pmf_swap`, or `relabel_uniform`.
- In UC proofs, prefer `uc_norm [local_lemmas]` (backed by `@[uc_norm]` in [UC/Norm/Init.lean](../CslibFrontier/Crypto/Protocols/UC/Norm/Init.lean)), or `uc_norm! [local_lemmas]` when collapsing `erw` chains on `def`-wrapped machine state types.
- Keep game-hop side conditions explicit: if `until_bad` or `ro_reprogram` leaves an event equality, normalize support memberships with `supp_cases` and `simp only [supp_norm]` first.

## Engine 3: Word-RAM, Memory, and Data-Structure Execution

Use Engine 3 for Word-RAM symbolic execution, routine calls, disjoint memory framing, word-width
bounds (`Fits`), strided array indexing, and `Memory.Prog` / `StateTransitionSpec` realizations.

| Tactic / simp set | Module | Syntax & options | Goal / effect |
|---|---|---|---|
| `wram_exec`, `wram_simp`, `wram_bounded` | [WordRAM/SymbolicExec.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec.lean) | `wram_exec -split (disch := t) [h]`, `wram_simp [h] at l`, `wram_bounded` | Steps `WP w c x Q`, `ExecWithin`, and `Exec`; simplifies reads after writes; closes `y.Bounded w` |
| `wram_exec bounded` | [WordRAM/SymbolicExec/Bounded.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Bounded.lean) | `wram_exec bounded [h]` | Runs `wram_exec` while automatically maintaining boundedness side conditions |
| `wram_exec*`, `wram_simp*`, `regs_frame` | [WordRAM/SymbolicExec/Frame.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Frame.lean) | `wram_exec*`, `wram_simp*`, `regs_frame` | Frame-preserving symbolic execution and register preservation |
| `mem_frame`, `struct_frame` | [WordRAM/SymbolicExec/MemFrame.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/MemFrame.lean), [StructFrame.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/StructFrame.lean) | `mem_frame`, `struct_frame` | Discharges array-memory and packed-struct preservation goals |
| `wram_call` | [WordRAM/SymbolicExec/Call.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Call.lean) | `wram_call h [hints] with pats`, `wram_call h renamed hf with pats` | Applies a routine specification at a `WP` / `WP.Exact` call site |
| `wram_fold` | [WordRAM/SymbolicExec/ListLoop.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/ListLoop.lean) | `wram_fold` | Steps Word-RAM loops formulated as list folds |
| `ram_eval` | [WordRAM/Notation.lean](../CslibFrontier/Computability/WordRAM/Notation.lean) | `ram_eval n [p, h]` (scoped in `Cslib.WordRAM`) | Evaluates concrete straight-line steps (`@[ram_eval_simps]`) |
| `ram_keep` | [WordRAM/MemoryView.lean](../CslibFrontier/Computability/WordRAM/MemoryView.lean) | `ram_keep view using frame` (scoped in `Cslib.WordRAM`) | Preserves a block, list, or footprint view across stores outside its support |
| `framed_triple`, `framed_walk`, `region_simp`, `region_omega` | [WordRAM/Realization/FramedLoop.lean](../CslibFrontier/Computability/WordRAM/Realization/FramedLoop.lean) | `framed_triple`, `framed_walk`, `region_simp`, `region_omega` | Discharges framed-loop triples and disjoint memory-region obligations |
| `realize`, `realize_using` | [Tactic/Realize.lean](../CslibFrontier/Tactic/Realize.lean) | `realize [h] using [certs]` (scoped in `Cslib.WordRAM`) | Proves `Realizes B p input output safe work` for `Memory.Prog` clients |
| `proj_nf`, `realize_close_domain` | [Tactic/Realize/Goals.lean](../CslibFrontier/Tactic/Realize/Goals.lean) | `proj_nf`, `realize_close_domain` | Normalizes structure projections and closes `realize` domain obligations |
| `wram_omega` | [Tactic/WramOmega.lean](../CslibFrontier/Tactic/WramOmega.lean) | `wram_omega [h]`, `@[wram_arith]` ([WramOmega/Init.lean](../CslibFrontier/Tactic/WramOmega/Init.lean)) | Solves Word-RAM linear arithmetic over `@[wram_arith]` layout definitions |
| `stride_omega` | [Tactic/StrideOmega.lean](../CslibFrontier/Tactic/StrideOmega.lean) | `stride_omega [h]` | Solves strided product, division, and power-of-two address arithmetic |
| `fits` | [Tactic/Fits.lean](../CslibFrontier/Tactic/Fits.lean) | `fits [h]` | Closes `Fits w v` and `v < 2 ^ w` word-size bounds |
| `update_simp` | [Tactic/UpdateSimp.lean](../CslibFrontier/Tactic/UpdateSimp.lean) | `update_simp` | Simplifies nested `Function.update` / array-write lookups |
| `valid_prog` | [Tactic/ValidProg.lean](../CslibFrontier/Tactic/ValidProg.lean) | `valid_prog [h] with [r]`, `@[valid_prog]` ([ValidProg/Init.lean](../CslibFrontier/Tactic/ValidProg/Init.lean)) | Proves `Memory.Prog` history admissibility (`ValidHistory` / `ValidProg`) |
| `prog_cost` | [Tactic/ValidProg/Cost.lean](../CslibFrontier/Tactic/ValidProg/Cost.lean) | `prog_cost [h]` | Evaluates and bounds `memoryCost p s` across binds and conditionals |
| `fin_index` | [Tactic/FinIndex.lean](../CslibFrontier/Tactic/FinIndex.lean) | `fin_index [h]`, `simp only [fin_index_simps]` ([FinIndex/Init.lean](../CslibFrontier/Tactic/FinIndex/Init.lean)) | Resolves `Fin` equality/inequality goals by `.val` arithmetic |
| `wram_simps`, `region_simps`, `client_simps`, `succinct_param_simps` | [SymbolicExec/Init.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Init.lean), [FramedLoop/Init.lean](../CslibFrontier/Computability/WordRAM/Realization/FramedLoop/Init.lean), [ClientSimps/Init.lean](../CslibFrontier/DataStructure/StateTransition/ClientSimps/Init.lean), [SuccinctParamSimps.lean](../CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctParamSimps.lean) | `simp only [wram_simps]`, `simp only [region_simps]`, `simp only [client_simps]` | Domain normal-form `simp` sets for Word-RAM state, regions, `StateTransitionSpec` clients, and succinct-dictionary parameters |

### Engine 3 recipes and pitfalls

- Mark local layout/offset definitions with `@[wram_arith]` ([Tactic/WramOmega/Init.lean](../CslibFrontier/Tactic/WramOmega/Init.lean)) or `@[scoped grind =]` so `wram_omega` and `grind` unfold linear offsets without polluting global `simp`.
- Never attach `@[simp]` to machine step functions or transition tables; use `wram_exec` / `ram_eval` and explicit `simp only [wram_simps]` or `simp only [tm_step_simps]` ([Tactic/Step/Init.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Tactic/Step/Init.lean)).
- For succinct dictionaries over `DictParams × D`, use `realizeDict` and `dictSide` from [DataStructure/Dictionary/WordRAM/SuccinctProg.lean](../CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctProg.lean) with `simp only [succinct_param_simps]`.

## Engine 4: Probability, Measure, Sums, and Negligibility

Use Engine 4 to eliminate `ENNReal.toReal` / `NNReal` coercion boilerplate, close `Negligible`
bounds in cryptographic reductions, normalize finite sums, and prove Presburger cardinality bounds.

| Tactic / simp set | Module | Syntax & options | Goal / effect |
|---|---|---|---|
| `negligible` | [Tactic/Negligible.lean](../CslibFrontier/Tactic/Negligible.lean) | `negligible [defs] using h`, `negligible [defs] eventually h` | Closes `Cslib.Crypto.Negligible f` via `fun_prop` closure and pointwise/eventual upper bounds |
| `ennreal_to_real` | [Tactic/ENNRealToReal.lean](../CslibFrontier/Tactic/ENNRealToReal.lean) | `ennreal_to_real at h ⊢`, `ennreal_to_real using h`, `ennreal_to_real_side`, `simp only [ennreal_toReal]` ([Init.lean](../CslibFrontier/Tactic/ENNRealToReal/Init.lean)) | Translates finite `ℝ≥0∞` equalities and inequalities into `ℝ` |
| `ennreal_to_nnreal` | [Tactic/ENNRealToNNReal.lean](../CslibFrontier/Tactic/ENNRealToNNReal.lean) | `ennreal_to_nnreal`, `ennreal_to_nnreal using h`, `ennreal_to_nnreal_side` | Translates finite `ℝ≥0∞` goals into `ℝ≥0` |
| `cast_linarith`, `cast_nlinarith` | [Tactic/LinarithCast.lean](../CslibFrontier/Tactic/LinarithCast.lean) | `cast_linarith [h]`, `cast_nlinarith [h]` | Solves linear/polynomial bounds in an ordered field using `ℕ`/`ℤ`/`ℚ`/`ℚ≥0`/`ℝ≥0` facts |
| `sum_ring` | [Tactic/SumRing.lean](../CslibFrontier/Tactic/SumRing.lean) | `sum_ring [h]` | Ring normalization and reindexing for `Finset.sum` equalities |
| `finset_card` | [Tactic/FinsetCard.lean](../CslibFrontier/Tactic/FinsetCard.lean) | `finset_card [h]` | Presburger cardinality, quorum-intersection, and pigeonhole solver for `Finset.card` |
| `@[positivity_lemma]` | [Tactic/PositivityLemma.lean](../CslibFrontier/Tactic/PositivityLemma.lean) | `@[positivity_lemma]` | Registers domain sign/nonnegativity lemmas with Mathlib's `positivity` |

### Engine 4 recipes and pitfalls

- Pair `ennreal_to_real` with the canonical `PMF` bridge modules [Probability/PMF/ToReal.lean](../CslibFrontier/Probability/PMF/ToReal.lean), [Probability/PMF/ToMeasure.lean](../CslibFrontier/Probability/PMF/ToMeasure.lean), and [Probability/StatisticalDistance/TotalVariation.lean](../CslibFrontier/Probability/StatisticalDistance/TotalVariation.lean) instead of proving `(μ.toOuterMeasure s) ≠ ⊤` by hand.
- Use `cast_linarith` / `cast_nlinarith` whenever `linarith` fails solely because hypotheses live in `ℕ` or `ℝ≥0` while the goal lives in `ℝ`; avoid hand-chaining `Nat.cast_le`, `Nat.cast_add`, and `Nat.cast_mul`.
- For `Finset.sum` rearrangements with scalar factors, `sum_ring` replaces multi-step `Finset.mul_sum` / `Finset.sum_add_distrib` / `ring` scripts in one call.

## Engine 5: Asymptotics, Encodings, Polynomials, and Logic

Use Engine 5 for compound encoding definitions, encoded-length arithmetic, logarithmic/exponential
inequalities, polynomial and circuit degree/size bounds, first-order definability, and certified
propositional tautologies.

| Tactic / command | Module | Syntax & options | Goal / effect |
|---|---|---|---|
| `enc_structure`, `enc_inductive` | [Encodings/Structure.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean), [Inductive.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Inductive.lean) | `enc_structure eS : S where f₁ : e₁, ...` | Generates canonical framed encodings, round-trip lemmas, and length rules |
| `enc_len` | [Tactic/EncLen.lean](../CslibFrontier/Tactic/EncLen.lean) | `enc_len [h] at l ⊢`, `simp only [enc_component]` ([ComponentBounds/Init.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/ComponentBounds/Init.lean)) | Closes linear bounds on encoded string lengths |
| `real_log` | [Tactic/RealLog.lean](../CslibFrontier/Tactic/RealLog.lean) | `real_log [h]` | Log-space linear solver for positive real products, powers, exponentials, and logs |
| `nat_log` | [Tactic/NatLog.lean](../CslibFrontier/Tactic/NatLog.lean) | `nat_log` | Closes `Nat.log`, `Nat.clog`, `Nat.log2`, and `Nat.size` inequalities |
| `nat_degree` | [Tactic/NatDegree.lean](../CslibFrontier/Tactic/NatDegree.lean) | `nat_degree [h]` | Structural upper bounds on univariate `Polynomial.natDegree` and `Polynomial.degree` |
| `total_degree` | [Tactic/TotalDegree.lean](../CslibFrontier/Tactic/TotalDegree.lean) | `total_degree [h]` | Structural upper bounds on `MvPolynomial.totalDegree` |
| `degree` | [Tactic/Degree.lean](../CslibFrontier/Tactic/Degree.lean) | `degree [defs]`, `degree_discharge` | Degree certificates by composition |
| `circuit_bound` | [Tactic/CircuitBound.lean](../CslibFrontier/Tactic/CircuitBound.lean) | `circuit_bound [h]`, `simp only [circuit_simps]` ([CircuitBound/Init.lean](../CslibFrontier/Tactic/CircuitBound/Init.lean)) | Structural size/depth/fan-in bounds on circuits and formulas |
| `fo_simp` | [Tactic/FirstOrder/Simp.lean](../CslibFrontier/Tactic/FirstOrder/Simp.lean) | `fo_simp`, `simp only [fo_realize]` ([FirstOrder/Init.lean](../CslibFrontier/Tactic/FirstOrder/Init.lean)) | Simplifies first-order satisfaction and realization goals |
| `fo_qf`, `fo_iso_closed`, `fo_reduction` | [Tactic/FirstOrder.lean](../CslibFrontier/Tactic/FirstOrder.lean) | `fo_qf [defs]`, `fo_iso_closed`, `fo_reduction r` | Quantifier-free closure, isomorphism closure, and first-order reductions |
| `fo_definable`, `fo_wf` | [Tactic/FOOperator.lean](../CslibFrontier/Tactic/FOOperator.lean) | `fo_definable`, `fo_wf` | Certified synthesis of formulas with logical operators (`FODefinable` rule set) |
| `lrat_tauto`, `lrat_tauto?` | [Tactic/LRATTauto.lean](../CslibFrontier/Tactic/LRATTauto.lean) | `lrat_tauto`, `lrat_tauto? [h]` | Proves large propositional `Prop` tautologies via kernel-checked LRAT certificates |
| `option_match_to_elim`, `sum_match_to_elim` | [Tactic/OptionMatch.lean](../CslibFrontier/Tactic/OptionMatch.lean), [SumMatch.lean](../CslibFrontier/Tactic/SumMatch.lean) | `option_match_to_elim`, `sum_match_to_elim` | Rewrites `Option`/`Sum` pattern matches into eliminators before resource tactics |
| `decide_parse`, `check_nat_intervals`, `decide_step_band` | [Tactic/DecideParse.lean](../CslibFrontier/Tactic/DecideParse.lean), [CheckNatIntervals.lean](../CslibFrontier/Tactic/CheckNatIntervals.lean), [DecideStepBand.lean](../CslibFrontier/Tactic/DecideStepBand.lean) | `decide_parse`, `check_nat_intervals`, `decide_step_band` | Kernel-checked finite parsing, interval checks, and step-band verification |

### Engine 5 recipes and pitfalls

- For asymptotic `Filter.atTop`, `IsBigO`, `IsLittleO`, and `Cslib.CostIsBigO` goals, compose lemmas from [Foundations/Analysis/Asymptotics/Eventually.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/Eventually.lean), [GrowthDominance.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/GrowthDominance.lean), and [CostBound.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/CostBound.lean) with `filter_upwards` instead of destructuring `Filter.eventually_atTop` and merging `max N₁ N₂` thresholds manually.
- Use `real_log` for positive multiplicative/rpow bounds (such as `2 ^ a * n ^ b ≤ 2 ^ c`) before falling back to manual `Real.log_le_log` + `linarith` chains.
- Declare all multi-field domain encodings via `enc_structure` or `enc_inductive` so `enc_len` and `polytime` recognize component bounds automatically.

## Writing reusable domain automation (4-tier `simp` / `scoped grind` pattern)

When introducing a new domain abstraction or refactoring a subsystem, ship a clean 4-tier
automation interface rather than leaving callers with `unfold ...; omega` or `erw` chains:

1. **Confluent normal forms (`@[simp, scoped grind =]`):** encode/decode round-trips, `length_*`, `mem_*`, `*_zero` / `*_succ`, and concrete struct field projections.
2. **Linear offsets and conditional slices (`@[scoped grind =]` without `simp`):** keeps `simp` normal forms abstract while letting `grind` (E-graph + linear integer arithmetic) discharge index and offset obligations automatically.
3. **Inequality and range bounds (`scoped grind_pattern lem => f x`):** gives `grind` a clean E-matching trigger so derived bounds like `0 < N` fire from `2 ≤ N`.
4. **Domain-scoped rule sets (`register_simp_attr` in an `Init.lean` + `scoped grind`):** exposes `simp only [my_simps]` and `open scoped MyNs` across sibling files without polluting unrelated importers.

### Mandatory verification before pushing new attributes

- Run `#lint in CslibFrontier.Path.To.Module` using the exact module name (never a namespace, which checks zero declarations) so `simpNF`, `simpComm`, and `docBlame` report zero errors.
- Keep nonlinear definitions (such as `2 ^ k`), machine step functions, and `∀`-headed `abbrev` predicates untagged.
- Build every transitive downstream importer with `--wfail --iofail` and verify zero `maxHeartbeats` regressions.
- Check [troubleshooting](workflows/troubleshooting.md) and [TacticFailureNotes.lean](../CslibFrontierTests/TacticFailureNotes.lean) when a domain tactic emits a diagnostic hint.
