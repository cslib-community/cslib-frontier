/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.BPP.PHCollapse
import CslibFrontier.Computability.Complexity.Classes.BPP.TruthTableDerandomization
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# BPP Oracle, PH Collapse, Truth-Table Derandomization, and PH Closure Tests

Ordinary-import client checks for `BPPWithOracle`, `PromiseBPPWithPromiseOracle`,
`PH_eq_BPP_of_NP_encBits_subset_BPP`, `mem_PH_of_exists_length`, `mem_PH_of_forall_length`, and
`BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard`.
-/

namespace Cslib.Complexity.BPP.Tests

open Cslib.Complexity Turing.MultiTapeTM

/-- `BPP` relative to the empty oracle language (in `P`) equals `BPP`. -/
example : BPPWithOracle (∅ : Set (List Bool)) encBits = BPP encBits := by
  have hempty : (∅ : Set (List Bool)) ∈ P encBits :=
    ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  exact BPPWithOracle_eq_BPP hempty encBits

/-- `BPPWithOracle` and `PromiseBPPWithPromiseOracle` complement closure and inclusions. -/
example {A : Set (List Bool)} {L : Set (List Bool)} (hL : L ∈ BPP encBits) :
    Lᶜ ∈ BPPWithOracle A encBits :=
  compl_mem_BPPWithOracle (BPP_subset_BPPWithOracle A encBits hL)

example {Q : PromiseProblem (List Bool)} {X : PromiseProblem (List Bool)}
    (hX : X ∈ PromiseBPP encBits) :
    Xᶜ ∈ PromiseBPPWithPromiseOracle Q encBits encBits :=
  compl_mem_PromiseBPPWithPromiseOracle
    (PromiseBPP_subset_PromiseBPPWithPromiseOracle Q encBits encBits hX)

/-- `NP encBits ⊆ BPP encBits` collapses `PH enc` to `BPP enc` for every encoding. -/
example {α : Type} (enc : α ↪ List Bool) (hNP : NP encBits ⊆ BPP encBits) :
    PH enc = BPP enc :=
  PH_eq_BPP_of_NP_encBits_subset_BPP hNP

/-- `NP_encBits_subset_BPP_iff` transfers bit-string containment to any encoding. -/
example {α : Type} (enc : α ↪ List Bool) (hNP : NP encBits ⊆ BPP encBits) :
    NP enc ⊆ BPP enc :=
  NP_encBits_subset_BPP_iff.mp hNP enc

/-- Computed-length existential and universal quantifier closure of `PH`. -/
example {C : Set (List Bool × List Bool)} (hC : C ∈ PH (encPair encBits encBits)) :
    {a : List Bool | ∃ w : List Bool, w.length = a.length ∧ (a, w) ∈ C} ∈ PH encBits ∧
    {a : List Bool | ∀ w : List Bool, w.length = a.length → (a, w) ∈ C} ∈ PH encBits := by
  have hlen : ComputableInPolyTime (fun a : List Bool => (encBits a).length) encBits encUnary :=
    ComputableInPolyTime.encoding_length encBits
  exact ⟨mem_PH_of_exists_length hlen hC, mem_PH_of_forall_length hlen hC⟩

/-- Checked caller for `BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard`. -/
example {B : Language Bool} {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ (γ * n) ≤
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single (B.slice n)))
    {α : Type} (enc : α ↪ List Bool) {A : Set α} (hA : A ∈ BPP enc) :
    PolyTimeTruthTableReducible enc encBits A B :=
  BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard hγ hard enc hA

end Cslib.Complexity.BPP.Tests
