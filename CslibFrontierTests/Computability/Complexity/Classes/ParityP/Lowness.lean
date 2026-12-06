/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.ParityP.Lowness
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
import CslibFrontier.Computability.Complexity.Classes.ParityP.Closure
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime

/-!
# Client checks for `⊕P` oracle self-lowness (`ParityP.Lowness`)

Non-vacuous concrete witnesses exercising all nine public theorems of
`CslibFrontier.Computability.Complexity.Classes.ParityP.Lowness` on `∅`, `Set.univ`, and the
`⊕P`-complete encoded oracle `encCNF '' ParitySAT`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.ParityP.Lowness

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

private theorem empty_mem_ParityP : (∅ : Set (List Bool)) ∈ ParityP encBits :=
  P_subset_ParityP ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩

private theorem univ_mem_ParityP : (Set.univ : Set (List Bool)) ∈ ParityP encBits :=
  P_subset_ParityP ⟨fun _ => true, ComputableInPolyTime.const true, fun _ => by simp⟩

/-- Trivial oracles `∅` and `Set.univ` collapse both `⊕P^A` and `P^A` to `⊕P`, and satisfy the
exact lowness equivalence `Low(⊕P) = ⊕P`. -/
theorem trivial_oracle_lowness :
    ParityPWithOracle (∅ : Set (List Bool)) encBits = ParityP encBits ∧
    ParityPWithOracle (Set.univ : Set (List Bool)) encBits = ParityP encBits ∧
    PWithOracle (Set.univ : Set (List Bool)) encBits ⊆ ParityP encBits ∧
    (Set.univ : Set (List Bool)) ∈ ParityPWithOracle (Set.univ : Set (List Bool)) encBits :=
  ⟨ParityPWithOracle_eq_ParityP_iff.mpr empty_mem_ParityP,
   ParityPWithOracle_eq_ParityP_of_mem_ParityP univ_mem_ParityP encBits,
   PWithOracle_subset_ParityP_of_mem_ParityP univ_mem_ParityP encBits,
   mem_ParityPWithOracle_self Set.univ⟩

/-- Nontrivial `⊕P`-complete oracle witness: `encCNF '' ParitySAT` lies in `⊕P`, collapses
`⊕P^(encCNF '' ParitySAT) = ⊕P`, and keeps `P^(encCNF '' ParitySAT) ⊆ ⊕P`. -/
theorem paritySAT_oracle_self_lowness :
    encCNF '' ParitySAT ∈ ParityP encBits ∧
    ParityPWithOracle (encCNF '' ParitySAT) encBits = ParityP encBits ∧
    PWithOracle (encCNF '' ParitySAT) encBits ⊆ ParityP encBits :=
  have hSAT : encCNF '' ParitySAT ∈ ParityP encBits :=
    mem_ParityP_image cnfDecoder ParitySAT_parityPComplete.1
  ⟨hSAT,
   ParityPWithOracle_eq_ParityP_of_mem_ParityP hSAT encBits,
   PWithOracle_subset_ParityP_of_mem_ParityP hSAT encBits⟩

/-- Union collapses `⋃ A ∈ ⊕P, ⊕P^A = ⊕P` and `⋃ A ∈ ⊕P, P^A = ⊕P`, relativized inclusion
`P^A ⊆ ⊕P^A`, and encoding transfer of `⊕P ⊆ P/poly` to `encCNF`. -/
theorem union_and_transfer_checks (h : ParityP encBits ⊆ PPolyOn encBits) :
    (⋃ A ∈ ParityP encBits, ParityPWithOracle A encBits) = ParityP encBits ∧
    (⋃ A ∈ ParityP encBits, PWithOracle A encBits) = ParityP encBits ∧
    PWithOracle (encCNF '' ParitySAT) encCNF ⊆ ParityPWithOracle (encCNF '' ParitySAT) encCNF ∧
    ParitySAT ∈ PPolyOn encCNF :=
  ⟨iUnion_ParityPWithOracle_ParityP encBits,
   iUnion_PWithOracle_ParityP,
   PWithOracle_subset_ParityPWithOracle (encCNF '' ParitySAT) encCNF,
   ParityP_subset_PPolyOn_of_encBits h encCNF ParitySAT_parityPComplete.1⟩

end CslibFrontierTests.Computability.Complexity.Classes.ParityP.Lowness
