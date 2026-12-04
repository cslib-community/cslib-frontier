# Tactics, commands, and proof combinators

This maintained registry indexes every module under [`CslibFrontier/Tactic/`](../CslibFrontier/Tactic/)
together with the domain tactics, declaration commands, `simp` sets, and proof combinators
defined across `CslibFrontier/`. It supersedes the frozen
[automation reference chapter](design-and-assurance/automation.md#find-the-tactic-for-a-goal),
which remains useful for background examples and walkthroughs; the Lean source docstrings and
this registry are authoritative.

The **Module** column omits the common `CslibFrontier.` prefix and links directly to the Lean
file. Import `CslibFrontier.<Module>` to use an entry; when **Scope / Notes** names a
namespace (for example `scoped: Cslib.WordRAM`), also run `open <Namespace>` or
`open scoped <Namespace>`.

[`scripts/check_tactic_registry.py`](../scripts/check_tactic_registry.py) enforces in CI that
every top-level `CslibFrontier/Tactic/*.lean` module and every non-local domain tactic or
command module is recorded here with an existing, non-duplicate module path.

## Resource and complexity certificates

| Tactic / Command | Module | Goal / Use | Scope / Notes |
|---|---|---|---|
| `polytime`, `polytime [f, g]` | [`Tactic.PolyTime`](../CslibFrontier/Tactic/PolyTime.lean) | `ComputableInPolyTime f encIn encOut` via named certificates, `fun_prop`, and Aesop `[PolyTime]` | Unfolds `[f, g]`; prefers plain certificates without lowering to tidy form |
| `@[program_certificate h*]` | [`Tactic.PolyTime.Init`](../CslibFrontier/Tactic/PolyTime/Init.lean) | Registers a named `ComputableInPolyTime`, `ComputableInLogSpace`, `IsPPTOn`, or `IsPPT` theorem by head constant | Also registers with `fun_prop`; lightweight import for definition modules |
| `ppt`, `ppt [f, g]` | [`Tactic.PPT`](../CslibFrontier/Tactic/PPT.lean) | `IsPPTOn`, `IsPPT`, `IsOraclePPTOn`, `IsOraclePPT` via Aesop `[PPT, PolyTime]` and `[OraclePPT, PPT, PolyTime]` | Supports `do` notation, captured inputs, closed samplers, and bounded-growth loops |
| `realize_ppt`, `realize_ppt [f, g]` | [`Tactic.RealizePPT`](../CslibFrontier/Tactic/RealizePPT.lean) | Syntax-directed lowering of `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` | Deterministic alternative to `ppt` avoiding Aesop search blowups; flattens product matches |
| `logspace`, `logspace [f, g]` | [`Tactic.LogSpace`](../CslibFrontier/Tactic/LogSpace.lean) | `ComputableInLogSpace f encIn encOut` via `fun_prop` and Aesop `[LogSpace]` | Handles recomputation-based composition and bounded answer vectors |
| `space`, `space [f, g]`, `space_discharge` | [`Tactic.Space`](../CslibFrontier/Tactic/Space.lean) | `ComputableInSpace f encIn encOut S` with explicit workspace budget `S` | Uses budget-preserving `fun_prop` rules and abstracts local certificates |
| `degree`, `degree [f, g]`, `degree_discharge` | [`Tactic.Degree`](../CslibFrontier/Tactic/Degree.lean) | `ComputableInDegree f encIn encOut d e` preserving explicit time/space and output degrees | Rewrites option matches first, then runs `fun_prop` with degree arithmetic discharger |
| `option_match_to_elim` | [`Tactic.OptionMatch`](../CslibFrontier/Tactic/OptionMatch.lean) | Rewrites non-dependent `Option` matches, `Option.bind`, and `Option.any` to `Option.elim` | Run before `fun_prop` or resource automation on definitions written with `match`/`do` |
| `fun_prop` (with `ComputableInO` rules) | [`Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigO/FunPropLists.lean) | Joint time and charged-space bounds `ComputableInO f encIn encOut T S` | Follow with `ComputableInO.mono` to discharge target growth inequalities |
| `growth_poly`, `growth_poly [h]` | [`Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`](../CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean) | `PolyBounded size cost` and `Cslib.PolynomiallyBounded p` | Syntax-directed closure rules; extensible via `@[growth_poly]` (`Polynomial.Init`) |
| `bigO` | [`Computability.Machines.Turing.MultiTape.Complexity.BigOLe`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean) | `u ≼ v` (`BigOLe`) asymptotic domination up to constants | Scoped: `Turing.MultiTapeTM` |

## Encodings and arithmetic

| Tactic / Command | Module | Goal / Use | Scope / Notes |
|---|---|---|---|
| `enc_structure` (command) | [`Computability.Machines.Turing.MultiTape.Encodings.Structure`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean) | Declares framed field-tuple encoding `eS : S ↪ List Bool` plus projection/constructor certificates | Generates `degree`, `ComputableInO`, `ComputableInSpace`, and `ComputableInPolyTime` rules |
| `enc_inductive` (command) | [`Computability.Machines.Turing.MultiTape.Encodings.Inductive`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Inductive.lean) | Declares right-nested tagged-sum encoding `eT : T ↪ List Bool` for inductive types | Emits constructor/eliminator rules and length bounds |
| `derive_encoding` (command), `@[encoding_rule]` | [`Computability.Machines.Turing.MultiTape.Encodings.Derive`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Derive.lean) | Policy-driven inductive encoding derivation delegating to `enc_inductive` | Requires an explicit policy or `@[scoped encoding_rule]`; no hidden defaults |
| `word_enc_structure` (command) | [`Computability.WordRAM.Realization.Structure`](../CslibFrontier/Computability/WordRAM/Realization/Structure.lean) | Declares finite-register word encoding `eS : S ↪ (Fin k → ℕ)` for a structure | Mirrors `enc_structure` for Word-RAM `realize` records without hidden typeclasses |
| `enc_len`, `enc_len [l] at h ⊢` | [`Tactic.EncLen`](../CslibFrontier/Tactic/EncLen.lean) | Linear arithmetic bounds on encoded word lengths | Expands standard encodings with `simp only`, then closes with `omega` |
| `fits`, `fits [h]` | [`Tactic.Fits`](../CslibFrontier/Tactic/Fits.lean) | Word-size bounds `Fits w v` (`v < 2 ^ w`) and `Signed.Fits` | Unfolds `Fits` in goal and hypotheses, adds `0 < 2 ^ e`, then runs `omega` |
| `wram_omega`, `wram_omega [h]`, `wram_omega_silent` | [`Tactic.WramOmega`](../CslibFrontier/Tactic/WramOmega.lean) | Linear arithmetic over Word-RAM layout addresses, sizes, and step/cost parameters | Unfolds `@[wram_arith]` definitions lazily before running `omega` |
| `@[wram_arith]` | [`Tactic.WramOmega.Init`](../CslibFrontier/Tactic/WramOmega/Init.lean) | Marks closed-form Word-RAM arithmetic definitions/predicates for `wram_omega` | Lightweight import for layout/definition modules |
| `stride_omega`, `stride_omega [h]` | [`Tactic.StrideOmega`](../CslibFrontier/Tactic/StrideOmega.lean) | Nonlinear strided products `a * s`, division/mod `a / s`, and monotone `2 ^ e` bounds | Adds strided monotonicity, trichotomy, and power-of-two facts before `omega` |
| `cast_linarith`, `cast_nlinarith` | [`Tactic.LinarithCast`](../CslibFrontier/Tactic/LinarithCast.lean) | Linear or polynomial bounds in an ordered field (`ℝ`, `ℚ`) using `ℕ`/`ℤ` hypotheses | Casts `ℕ`/`ℤ` comparisons into the target field before `linarith`/`nlinarith` |
| `ennreal_to_real`, `ennreal_to_real using h`, `simp only [ennreal_toReal]` | [`Tactic.ENNRealToReal`](../CslibFrontier/Tactic/ENNRealToReal.lean) | Converts finite `ℝ≥0∞` comparisons (`≤`, `<`, `=`, `≠`) to `ℝ` and pushes `ENNReal.toReal` to leaves | Proves finiteness side conditions via `finiteness`; simp set `ennreal_toReal` |
| `@[positivity_lemma]` | [`Tactic.PositivityLemma`](../CslibFrontier/Tactic/PositivityLemma.lean) | Registers `0 < e`, `0 ≤ e`, or `e ≠ 0` lemmas with Mathlib's `positivity` | Automatically consulted by `positivity`, `gcongr`, `grw`, and `field_simp` |

## Word-RAM, memory, and machine execution

| Tactic / Command | Module | Goal / Use | Scope / Notes |
|---|---|---|---|
| `ram_eval`, `ram_eval n [p, h]` | [`Computability.WordRAM.Notation`](../CslibFrontier/Computability/WordRAM/Notation.lean) | Evaluates whole `ExecWithin w c x y T` or `Exec w c x y T` runs over the standard basis | Scoped: `Cslib.WordRAM`; also defines `ram[ … ]` notation and `ram_eval_simp_set_for` |
| `ram_exact_eval`, `ram_exact_eval n [p, h]` | [`Computability.WordRAM.ExactNotation`](../CslibFrontier/Computability/WordRAM/ExactNotation.lean) | Evaluates whole `ExecWithin` or `Exec` runs over `Basis.exact` | Scoped: `Cslib.WordRAM`; also defines `ram_exact[ … ]` notation |
| `wram_exec`, `wram_simp`, `wram_bounded` | [`Computability.WordRAM.SymbolicExec`](../CslibFrontier/Computability/WordRAM/SymbolicExec.lean) | Symbolically executes straight-line code and branches in `WP`/`WP.Exact`; simplifies reads (`wram_simp`); proves `Data.Bounded` (`wram_bounded`) | Stops at loops, random draws, and named subprograms; uses `wram_simps` |
| `wram_call h with pats`, `wram_call h renamed [hf] with pats` | [`Computability.WordRAM.SymbolicExec.Call`](../CslibFrontier/Computability/WordRAM/SymbolicExec/Call.lean) | Consumes a routine specification at a `WP` or `WP.Exact` goal without unfolding the callee | Handles direct, hinted, and register-renamed calls |
| `wram_call h canonical [hf] with pats` | [`Computability.WordRAM.SymbolicExec.CanonicalCall`](../CslibFrontier/Computability/WordRAM/SymbolicExec/CanonicalCall.lean) | Renamed `wram_call` keeping the caller state in canonical `small.extend bank caller` form | Infers `f.Injective` when omitted; peels leading `.seq` |
| `wram_call h framed [s] with pats` | [`Computability.WordRAM.SymbolicExec.Havoc`](../CslibFrontier/Computability/WordRAM/SymbolicExec/Havoc.lean) | Routine call preserving registers the callee never writes via `Data.havoc` | Avoids restating untouched caller registers in every routine contract |
| `wram_fold I over l cost C` | [`Computability.WordRAM.SymbolicExec.ListLoop`](../CslibFrontier/Computability/WordRAM/SymbolicExec/ListLoop.lean) | Applies list-consuming loop induction (`WP.loop_list`) with invariant `I` and per-step cost `C` | Automates loop-exit, body-entry, and inductive-step plumbing |
| `regs_frame`, `wram_exec*`, `wram_simp*` | [`Computability.WordRAM.SymbolicExec.Frame`](../CslibFrontier/Computability/WordRAM/SymbolicExec/Frame.lean) | Proves register equalities across chains of routine frames; `wram_exec*`/`wram_simp*` invoke `regs_frame` automatically | Traverses frame hypotheses and renamed calls without naming intermediate states |
| `mem_frame`, `mem_frame [h]` | [`Computability.WordRAM.SymbolicExec.MemFrame`](../CslibFrontier/Computability/WordRAM/SymbolicExec/MemFrame.lean) | Transports memory cell equations, `Set.EqOn`, and views across `Modifies` and store-free calls | Discharges address disjointness with `wram_omega` |
| `struct_frame`, `struct_frame h` | [`Computability.WordRAM.SymbolicExec.StructFrame`](../CslibFrontier/Computability/WordRAM/SymbolicExec/StructFrame.lean) | Transports mixed `Prop`-valued frame structures/conjunctions across state transitions | Combines `regs_frame`, `mem_frame`, `ram_keep`, and arithmetic preservation |
| `ram_keep view`, `ram_keep view using frame` | [`Computability.WordRAM.MemoryView`](../CslibFrontier/Computability/WordRAM/MemoryView.lean) | Preserves `HeapAssertion`, `Block.HoldsList`, and `Block.Realizes` views across disjoint stores | Scoped: `Cslib.WordRAM` |
| `wram_rand_exec`, `wram_rand_call` | [`Computability.WordRAM.Randomized.SymbolicExec`](../CslibFrontier/Computability/WordRAM/Randomized/SymbolicExec.lean) | Symbolic execution and routine calls for randomized Word-RAM (`WP.Rand`, `WP.RandWithin`, `WP.Dist`) | Extends `wram_exec`/`wram_call` to programs with `rand` instructions |
| `realize`, `realize [certs]`, `realize rewriting [lemmas]` | [`Tactic.Realize`](../CslibFrontier/Tactic/Realize.lean) | Certifies `Realizes B p input output safe work` for `Memory.Prog` clients | Scoped: `Cslib.WordRAM`; leaves fit, domain safety, and non-zero work goals |
| `realize` (`RealizesBounded` extension) | [`Computability.WordRAM.Realization.BoundedTactic`](../CslibFrontier/Computability/WordRAM/Realization/BoundedTactic.lean) | Extends `realize` to synthesize frontier-bounded `RealizesBounded` certificates directly | Scoped: `Cslib.WordRAM`; provides absorbed `iterate₀`/`while₀` rules |
| `FramedTriple`, `Modifies`, `Block` (combinators) | [`DataStructure.Memory.TripleFrame`](../CslibFrontier/DataStructure/Memory/TripleFrame.lean) | Compositional specification (`Memory.FramedTriple w s p c S Q`) bundling admissibility, cost, modifies-set, and postcondition | Preferred specification layer for `Memory.Prog` algorithms |
| `framed_triple`, `framed_walk`, `framed_close`, `region_omega`, `region_simp`, `region_prune` | [`Computability.WordRAM.Realization.FramedLoop`](../CslibFrontier/Computability/WordRAM/Realization/FramedLoop.lean) | Steps `Memory.FramedTriple` and realization-safe `iterate`/`while` loops through `do` blocks | Uses `region_simps`, `fits`, and `wram_omega` for region/disjointness side goals |
| `valid_prog`, `prog_cost` | [`Tactic.ValidProg`](../CslibFrontier/Tactic/ValidProg.lean) | Decomposes `ValidHistory`/`ValidProg` admissibility (`valid_prog`) and `memoryCost` bounds (`prog_cost`) on `Memory.Prog` | Extensible via `@[valid_prog]` (`Tactic.ValidProg.Init`) |
| `update_simp` | [`Tactic.UpdateSimp`](../CslibFrontier/Tactic/UpdateSimp.lean) | Linear-time simplification of chained and conditional `Function.update` lookups | Avoids exponential `split_ifs` blowup on guarded memory updates |
| `simp only [client_simps]` (simp set) | [`DataStructure.StateTransition.ClientSimps.Init`](../CslibFrontier/DataStructure/StateTransition/ClientSimps/Init.lean) | Splits `clientResult`, `clientState`, `clientHistory`, `totalCost`, `ValidHistory`, and `memoryCost` across binds | Populated in `DataStructure.StateTransition` and `Computability.WordRAM.Realization.Basic` |
| `realizeDict`, `realizeDictWith`, `dictSide` | [`DataStructure.Dictionary.WordRAM.SuccinctProg`](../CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctProg.lean) | Wraps `realize` for parameter-free succinct-dictionary programs over `DictParams × D` | Scoped: `Cslib.DataStructure.Dictionary.WordRAM.Succinct` |
| `CostBoundedStep`, `FastStateStep` (combinators) | [`DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame`](../CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctWhpFastBaseProg/Frame.lean) | Packages final state, result, cost bound, and validity for fast-mode `Memory.Prog` steps | Composes via `pure`/`bind`/`if` rules on `FastMemRep` |
| `tm_step`, `tm_step [h]` | [`Computability.Machines.Turing.MultiTape.Tactic.Step`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Tactic/Step.lean) | Proves multi-tape TM step and configuration equalities (`tm.step cfg = cfg'`) | Unfolds step and splits work-tape indices; uses `tm_step_simps` |
| `cp_step`, `cp_step [h]` | [`Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step`](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/LogSpace/CounterProgram/Step.lean) | Takes one step of `P.Reaches w Q (l, regs) s'` for a logspace counter program | Simplifies reached configurations using `cp_simps` |
| `pm_straight` | [`Computability.PointerMachine.Notation`](../CslibFrontier/Computability/PointerMachine/Notation.lean) | Executes loop-free straight-line pointer-machine `ExecWithin` goals | Scoped: `Cslib.PointerMachine`; also defines `pm[ … ]` notation |
| `pm_exec`, `pm_frame` | [`Computability.PointerMachine.SymbolicExec`](../CslibFrontier/Computability/PointerMachine/SymbolicExec.lean) | Symbolic execution (`pm_exec`) and unmodified-register/field preservation (`pm_frame`) for pointer machines | Scoped: `Cslib.PointerMachine`; uses `pm_simps` |

## Circuits and logic

| Tactic / Command | Module | Goal / Use | Scope / Notes |
|---|---|---|---|
| `circuit_bound`, `circuit_bound [h]`, `@[circuit_bound]`, `simp only [circuit_simps]` | [`Tactic.CircuitBound`](../CslibFrontier/Tactic/CircuitBound.lean) | Structural natural-number bounds `m ≤ b` (circuit depth, size, or cost) from registered `@[circuit_bound]` rules | Attribute and `circuit_simps` declared in `Tactic.CircuitBound.Init` |
| `synthesis_available`, `synthesis_step b using r` | [`Tactic.Synthesis`](../CslibFrontier/Tactic/Synthesis.lean) | Wire availability membership/inclusion (`synthesis_available`) and builder extension (`synthesis_step`) | Never introduces hidden gates; checks unions lazily at reducible transparency |
| `fo_qf`, `fo_iso_closed`, `fo_reduction I [h]`, `fo_simp` | [`Tactic.FirstOrder`](../CslibFrontier/Tactic/FirstOrder.lean) | Quantifier-freeness (`fo_qf`), isomorphism closure (`fo_iso_closed`), FO reductions (`fo_reduction`), and realization unfolding (`fo_simp`) | Uses Aesop `[FirstOrder]` and `fo_realize` (`fo_simp` also available in `Tactic.FirstOrder.Simp`) |
| `fo_definable`, `fo_wf [φ]` | [`Tactic.FOOperator`](../CslibFrontier/Tactic/FOOperator.lean) | Uniform operator definability (`Operator.Definable`) and explicit formula well-formedness (`fo_wf`) | Uses Aesop `[FODefinable]` |
| `lrat_tauto`, `lrat_tauto?` | [`Tactic.LRATTauto`](../CslibFrontier/Tactic/LRATTauto.lean) | Proves propositional `Prop` tautologies via kernel-checked LRAT certificates from the verified CDCL solver | Uses no `native_decide`; supports `lrat_tauto using cert` and `lrat_tauto?` |

## Probability and cryptography

| Tactic / Command | Module | Goal / Use | Scope / Notes |
|---|---|---|---|
| `simp only [pmf_norm]` (simp set) | [`Languages.Probabilistic.Norm`](../CslibFrontier/Languages/Probabilistic/Norm.lean) | Normalizes `ProbComp.eval` of `do` blocks into right-associated `PMF.bind`/`PMF.pure`/`PMF.map` | Attribute declared in `Languages.Probabilistic.Norm.Init` |
| `simp only [runWith_norm, pmf_norm]` (simp set) | [`Languages.Probabilistic.Oracle.Norm`](../CslibFrontier/Languages/Probabilistic/Oracle/Norm.lean) | Normalizes stateful `ProbOracleComp.runWith` and stateless `OracleComp.evalWith` oracle experiments | Stops cleanly at black-box adversary calls; declared in `Oracle.Norm.Init` |
| `simp only [interp_norm, pmf_norm]` (simp set) | [`Languages.Probabilistic.Oracle.InterpNorm`](../CslibFrontier/Languages/Probabilistic/Oracle/InterpNorm.lean) | Computes `(OracleComp.interpret handler program).run s` through concrete `do`-block programs | Companion to `runWith_norm`; declared in `Oracle.InterpNorm.Init` |
| `pmf_swap`, `pmf_hoist` | [`Tactic.PMFSwap`](../CslibFrontier/Tactic/PMFSwap.lean) | Equates distributions drawing independent samples in different orders (`pmf_swap`) or hoists a draw forward (`pmf_hoist`) | Matches draws by distribution; accepts custom commutation lemmas `[h]` |
| `relabel_uniform`, `drop_uniform` | [`Tactic.UniformRelabel`](../CslibFrontier/Tactic/UniformRelabel.lean) | Equates leading `uniformOfFintype` draws along a bijection (`relabel_uniform`) or peels unused leading binds (`drop_uniform`) | Collapses nested `Prod` uniform draws automatically |
| `supp_cases h`, `simp only [supp_norm]` | [`Tactic.SuppCases`](../CslibFrontier/Tactic/SuppCases.lean) | Inverts `h : x ∈ m.support` for `PMF` and `OracleComp.supportWith` into intermediate draws and equalities | Simp set `supp_norm` declared in `Tactic.SuppCases.Init` |
| `game_trans`, `peel_binds` | [`Tactic.GameHop`](../CslibFrontier/Tactic/GameHop.lean) | Splits advantage, success-probability, and `CloseTo` bounds across intermediate games (`game_trans`) and peels shared leading draws (`peel_binds`) | Handles `Game.advantage_comm`, `CloseTo.symm`, and `ℝ≥0 → ℝ` coercions |
| `negligible`, `negligible [f] using hle`, `negligible eventually hle` | [`Tactic.Negligible`](../CslibFrontier/Tactic/Negligible.lean) | Proves `Cslib.Crypto.Negligible f` via `fun_prop` closure rules and pointwise/eventual upper bounds | Unfolds `[f]` and normalizes unary polytime bounds and `1 / x` factors |
| `port_equiv`, `dec_structure`, `dec_inductive` (commands) | [`Crypto.Protocols.UC.PortCodec`](../CslibFrontier/Crypto/Protocols/UC/PortCodec.lean) | Derives total `Turing.MultiTapeTM.Decoder`s and bijective payload `Equiv`s for typed UC ports and states | Complements `enc_structure`/`enc_inductive` without projection chains |

## General proof tactics

| Tactic / Command | Module | Goal / Use | Scope / Notes |
|---|---|---|---|
| `fin_index`, `fin_index [h]`, `simp only [fin_index_simps]` | [`Tactic.FinIndex`](../CslibFrontier/Tactic/FinIndex.lean) | Equality, distinctness, and order comparisons on constructed/cast `Fin` indices | Rewrites with `fin_index_simps` (declared in `Tactic.FinIndex.Init`), then runs `omega` |
| `finset_card`, `finset_card [d, h]` | [`Tactic.FinsetCard`](../CslibFrontier/Tactic/FinsetCard.lean) | Quantifier-free Boolean algebra with Presburger arithmetic (BAPA) over `Finset` cardinalities, quorums, and pigeonhole witnesses | Unfolds `[d]`, reduces to Venn-diagram cells, and closes with `omega` |
| `commute_left [h₁, …]` | [`Tactic.CommuteLeft`](../CslibFrontier/Tactic/CommuteLeft.lean) | Moves commuting factors left across products using supplied `Commute` hypotheses | Normalizes products in rigidity and operator-algebra arguments |
| `unitary_mem` | [`Foundations.Algebra.Star.Unitary`](../CslibFrontier/Foundations/Algebra/Star/Unitary.lean) | Closes `u ∈ unitary R` for products of unitaries, stars, and `1` from local hypotheses | Supports quantified hypotheses `∀ a, X a ∈ unitary R` |

## Internal tactic helpers

The remaining top-level modules under `CslibFrontier/Tactic/` are internal metaprogramming
support libraries imported by the tactics above rather than user-facing tactics.

| Helper | Module | Role | Used by |
|---|---|---|---|
| `BindChain` | [`Tactic.BindChain`](../CslibFrontier/Tactic/BindChain.lean) | Shared normalization and independent-sample reordering for probabilistic bind chains | `Tactic.PMFSwap`, `Tactic.GameHop` |
| `CertificatePreparation` | [`Tactic.CertificatePreparation`](../CslibFrontier/Tactic/CertificatePreparation.lean) | Shared goal unfolding, `let`/encoding inlining, local certificate extraction, and encoding guards | `Tactic.PolyTime`, `Tactic.PPT`, `Tactic.LogSpace`, `Tactic.Space`, `Tactic.Degree` |
| `FailureNote` | [`Tactic.FailureNote`](../CslibFrontier/Tactic/FailureNote.lean) | Appends user-facing diagnostic hints to failed search tactics without hiding interrupts or timeouts | `Tactic.Degree`, `Tactic.LogSpace`, `Tactic.Space`, `Tactic.FirstOrder`, `Tactic.FOOperator`, `Tactic.FinsetCard` |

## Extensible simp sets and Aesop rule sets

Several tactics search registered `simp` sets or Aesop rule sets that domain modules extend
with their own lemmas:

- **Simp sets:** `wram_simps` (`wram_exec`, `wram_simp`), `ram_eval_simps` / `ram_exact_eval_simps` (`ram_eval`, `ram_exact_eval`), `region_simps` (`framed_triple`, `region_simp`), `client_simps`, `tm_step_simps` (`tm_step`), `cp_simps` (`cp_step`), `pm_simps` (`pm_exec`), `circuit_simps` (`circuit_bound`), `fo_realize` (`fo_simp`), `fin_index_simps` (`fin_index`), `ennreal_toReal` (`ennreal_to_real`), `supp_norm` (`supp_cases`), `pmf_norm`, `runWith_norm`, `interp_norm`.
- **Aesop rule sets:** `PolyTime`, `PPT`, `OraclePPT`, `LogSpace`, `FirstOrder`, `FODefinable`.
- **Custom attributes:** `@[program_certificate]`, `@[growth_poly]`, `@[encoding_rule]`, `@[wram_arith]`, `@[valid_prog]`, `@[circuit_bound]`, `@[positivity_lemma]`.
