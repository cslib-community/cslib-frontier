# Computability Guide (`CslibFrontier/Computability/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md),
[policy/taste.md](../../policy/taste.md), and
[canonical-spines.md](../../manual/canonical-spines.md). See also
[Circuit/AGENTS.md](Circuit/AGENTS.md) and [WordRAM/AGENTS.md](WordRAM/AGENTS.md).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| Machines & encodings | Upstream `Turing.MultiTapeTM` / `MultiTapeNTM`; [Structure.lean](Machines/Turing/MultiTape/Encodings/Structure.lean), [ResourceBounds.lean](Machines/Turing/MultiTape/ResourceBounds.lean), [PolyTime.lean](Machines/Turing/MultiTape/PolyTime.lean) | `enc_structure`, `enc_inductive`, `ComputableInO`, `ComputableInSpace`, `ComputableInPolyTime`, `ComputableInLogSpace` |
| Complexity classes | [P.lean](Complexity/Classes/P.lean), [NP.lean](Complexity/Classes/NP.lean), [Time/Basic.lean](Complexity/Classes/Time/Basic.lean), [Space.lean](Complexity/Classes/Space.lean), [BPP.lean](Complexity/Classes/BPP.lean), [BQP.lean](Complexity/Classes/BQP.lean) | `P`, `NP`, `DTIME`, `DSPACE`, `PSPACE`, `BPP`, `BQP`; `SAT_npComplete` ([Completeness.lean](Complexity/CookLevin/Completeness.lean)), `IP_eq_PSPACE` ([Shamir.lean](Complexity/Classes/IP/Shamir.lean)), `DTIME_subset_DSPACE_div_log_via_pebbling` ([HopcroftPaulValiant.lean](Complexity/Classes/Space/HopcroftPaulValiant.lean)) |
| Descriptive & catalytic | [ImmermanVardi.lean](Complexity/ImmermanVardi.lean), [Unordered.lean](Complexity/AbiteboulVianu/Unordered.lean), [Theorem7.lean](Complexity/Classes/CatalyticSpace/Theorem7.lean) | `lfpDefinable_iff_encodedLanguage_mem_P`, `forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE`, `CNSPACE_subset_CSPACEWithNLOracle` |
| Circuits & formulas | [Circuit/AGENTS.md](Circuit/AGENTS.md), [PartialKarchmerWigderson.lean](Circuit/Boolean/PartialKarchmerWigderson.lean), [AndreevCubic.lean](Circuit/Boolean/Formula/AndreevCubic.lean) | `Circuit.IsLogspaceUniform`, `Formula`, `sepFormulaDepth`, `andreev_almost_cubic_formulaSize_lower_bound` |
| BP, comm, query & automata | [BranchingProgram/Basic.lean](BranchingProgram/Basic.lean), [ViewProtocol.lean](Communication/ViewProtocol.lean), [QueryTree.lean](DecisionTree/QueryTree.lean), [OmegaHierarchy.lean](Automata/NA/OmegaHierarchy.lean) | `BranchingProgram`, `ViewProtocol`, `QueryTree`, `NA.{GenBuchi,CoBuchi,Parity,Rabin,Streett}` |

## Layering, Hubs & Automation

- **No `TimeM`:** Target `Turing.MultiTapeTM` or `Cslib.WordRAM` with explicit injective
  `enc : α ↪ List Bool` (`enc_structure` / `enc_inductive`). Compose plain certificates via
  `polytime` / `logspace` / `growth_poly` (`Tactic/PolyTime.lean`, `Tactic/LogSpace.lean`), never
  legacy tidy combinators.
- **High-fan-in hubs:** `Encodings/Structure.lean`, `PolyTime/{Nat/Binary,List,Nat,Plain}.lean`,
  `ResourceBounds/Polynomial/Automation.lean`, `WordRAM/Realization/FramedLoop.lean`, and
  `MultiTape/PolyTime.lean` carry hundreds of importers (verify with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)). Put new lemmas in focused leaves and
  demote proof-only `public import`s to `import`.
- **Simp & `scoped grind`:** Reuse `tm_step_simps`, `enc_component`, `cp_simps`, `circuit_simps`,
  `wram_simps`, and `region_simps`. Never put `@[simp]` on machine step functions.

## Golden-Path Exemplars

- **Clean characterization & concise case splits:** [EqualitySet.lean](Languages/EqualitySet.lean)
  (`Overflow`, `ofPair_eq_some_*_iff`, `step_append`) and
  [IntervalDecomposition.lean](Circuit/Arithmetic/Noncommutative/IntervalDecomposition.lean)
  (`BalancedInterval`, `card_balancedInterval_le`).
- **Focused splits & `scoped grind`:**
  [BorodinCookSorting.lean](BranchingProgram/BorodinCookSorting.lean) (`#18826`) and
  [Encodings/Bytes.lean](Machines/Turing/MultiTape/Encodings/Bytes.lean).
