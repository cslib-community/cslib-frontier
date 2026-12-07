/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.SelfReducibilityCollapse

/-!
# Tests for `Classes.BPP.SelfReducibilityCollapse`

Strict `module` client checks exercising the public Ko (1982), Zachos (1988), and
Impagliazzo–Wigderson (1997) collapse theorems and concrete oracle-simulation witnesses.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.SelfReducibilityCollapse

open Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine Turing.MultiTapePTM

/-! ### Concrete oracle-lowness and step-agreement witnesses -/

example : (∅ : Set (List Bool)) ∈ BPPWithOracle (∅ : Set (List Bool)) encBits :=
  BPP_subset_BPPWithOracle ∅ encBits (P_subset_BPP empty_mem_P)

example : BPPWithOracle (∅ : Set (List Bool)) encBits = BPP encBits :=
  BPPWithOracle_eq_BPP (P_subset_BPP empty_mem_P) encBits

example : BPPWithOracle (Set.univ : Set (List Bool)) encCNF = BPP encCNF :=
  BPPWithOracle_eq_BPP (P_subset_BPP univ_mem_P) encCNF

example :
    let machine : MultiTapePTM 0 Bool Unit Unit :=
      { initial := ()
        tr := fun _ _ _ _ _ => .query () () }
    let g₁ : List Bool → Bool := fun w => w.isEmpty
    let g₂ : List Bool → Bool := fun _ => true
    let init : FiniteConfig 0 Bool Unit Unit := FiniteConfig.init machine.initial []
    g₁ [true] ≠ g₂ [true] ∧
      (machine.answerStep (fun q => [g₂ q.2]))^[1] init =
        (machine.answerStep (fun q => [g₁ q.2]))^[1] init := by
  intro machine g₁ g₂ init
  refine ⟨by decide, iterate_answerStep_eq_of_forall_lt machine g₁ g₂ init 1 fun i hi => ?_⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  rfl

/-! ### Instantiations of the Ko (1982), Zachos (1988), and IW97 collapse endpoints -/

example (h : SAT ∈ BPP encCNF) : SAT ∈ RP encCNF ∧ NP encBits = RP encBits :=
  ⟨SAT_mem_RP_of_mem_BPP h, NP_eq_RP_of_SAT_mem_BPP h encBits⟩

example (h : NP encCNF ⊆ BPP encCNF) : NP encCNF = RP encCNF ∧ coNP encCNF = coRP encCNF :=
  ⟨NP_eq_RP_of_NP_subset_BPP h encCNF, coNP_eq_coRP_of_NP_subset_BPP h encCNF⟩

example (h : ∀ {β : Type} (encB : β ↪ List Bool), NP encB ⊆ BPP encB) :
    PH encBits = BPP encBits ∧
      (PH encCNF = SigmaP 2 encCNF ∧ PH encCNF = BPP encCNF ∧ NP encCNF = RP encCNF ∧
        coNP encCNF = coRP encCNF ∧ MA encCNF = BPP encCNF ∧ AM encCNF = BPP encCNF) :=
  ⟨PH_eq_BPP_of_NP_subset_BPP h encBits, collapse_lattice_of_NP_subset_BPP h encCNF⟩

example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits) {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (γ * n) ≤ Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (L.slice n))) :
    MA encBits = NP encBits :=
  MA_eq_NP_of_eventually_two_pow_le_complexity hL hγ hard encBits

end CslibFrontierTests.Computability.Complexity.Classes.BPP.SelfReducibilityCollapse
