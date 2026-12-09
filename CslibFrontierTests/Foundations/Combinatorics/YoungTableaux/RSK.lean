/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK
import Mathlib.Data.ZMod.Basic

/-!
# Tests, concrete witnesses, and axiom guards for `YoungTableaux.RSK`

Exercises computable partition shapes and conjugation, row bumping and unbumping, full RSK,
contingency-table RSK, dual RSK, permutation RSK, Viennot shadow-line transpose symmetry,
Frobenius–Young and involution enumeration identities, and all-`CommRing` Cauchy and dual Cauchy
Schur identities (including over the non-domain `ZMod 4`), plus `#guard_msgs` standard-axiom checks
for all 59 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.YoungTableaux.RSK

open Cslib.Combinatorics.RSK

/-! ### 1. Client-side `@[expose]` transparency, shapes, conjugation, SSYTs, and SYTs -/

example : [2, 2] ∈ partitionShapes 4 ∧ [2, 1, 1] ∈ partitionShapes 4 :=
  ⟨mem_partitionShapes_iff.mpr (by decide), mem_partitionShapes_iff.mpr (by decide)⟩

example : conjShape [3, 2, 1] = [3, 2, 1] ∧ conjShape [4, 1] = [2, 1, 1, 1] := by
  decide

example : conjShape (conjShape [3, 2, 1]) = [3, 2, 1] :=
  (conjShape_mem_and_involutive (N := 6)
    ⟨[3, 2, 1], mem_partitionShapes_iff.mpr (by decide)⟩).right

/-! ### 2. Computable bumping, unbumping, RSK, contingency, dual RSK, and perm RSK -/

example :
    bumpRow true (2 : ℕ) [1, 3, 4] = ([1, 2, 4], some 3) ∧
    unbumpRow true (3 : ℕ) [1, 2, 4] = some ([1, 3, 4], 2) := by
  decide

example : schenstedP ([2, 1, 3, 1] : List ℕ) = [[1, 1], [2, 3]] := by
  decide

example :
    let A : Matrix (Fin 2) (Fin 3) ℕ := ![![1, 0, 2], ![0, 1, 0]]
    have hA : ∑ i : Fin 2, ∑ j : Fin 3, A i j = 4 := by decide
    (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).fst.val = [3, 1] := by
  intro A hA
  have h := rskMatrixEquiv_eq_foldl_insert ⟨A, hA⟩
  rcases hres : rskMatrixEquiv 2 3 4 ⟨A, hA⟩ with ⟨lam, P, Q⟩
  rw [hres] at h
  have hc : ((matrixBiword A).foldl
      (fun (acc : List (List (Fin 3)) × List (List (Fin 2))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])).fst.map List.length = [3, 1] := by
    decide
  exact h.left.trans hc

example :
    let A : Matrix (Fin 2) (Fin 3) ℕ := ![![1, 0, 2], ![0, 1, 0]]
    have hA : ∑ i : Fin 2, ∑ j : Fin 3, A i j = 4 := by decide
    ssytCountWeight (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).snd.fst.val 2 = 2 ∧
    ssytCountWeight (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).snd.snd.val 0 = 3 := by
  intro A hA
  have hw := rskMatrixEquiv_weights ⟨A, hA⟩
  rcases hres : rskMatrixEquiv 2 3 4 ⟨A, hA⟩ with ⟨lam, P, Q⟩
  rw [hres] at hw
  exact ⟨(hw.left 2).trans (by decide), (hw.right 0).trans (by decide)⟩

example :
    let A : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 1], ![0, 1]]
    let ⟨lam, (P, Q)⟩ := rskContingencyEquiv (fun i : Fin 2 => ∑ j : Fin 2, A i j)
      (fun j : Fin 2 => ∑ i : Fin 2, A i j) ⟨A, fun _ => rfl, fun _ => rfl⟩
    lam.val.sum = 3 ∧
      (⟨lam, (P.val, Q.val)⟩ :
        Σ lam : PartitionShape (∑ i : Fin 2, ∑ j : Fin 2, A i j), SSYT lam.val 2 × SSYT lam.val 2) =
      rskMatrixEquiv 2 2 (∑ i : Fin 2, ∑ j : Fin 2, A i j) ⟨A, rfl⟩ := by
  intro A
  dsimp only
  refine ⟨?_, rskContingencyEquiv_eq_rskMatrixEquiv _ _ ⟨A, fun _ => rfl, fun _ => rfl⟩⟩
  have h := (mem_partitionShapes_iff.mp
    (rskContingencyEquiv (fun i : Fin 2 => ∑ j : Fin 2, A i j)
      (fun j : Fin 2 => ∑ i : Fin 2, A i j)
      ⟨A, fun _ => rfl, fun _ => rfl⟩).fst.property).right.right
  have hs : ∑ i : Fin 2, ∑ j : Fin 2, A i j = 3 := by decide
  exact h.trans hs

example :
    let B : Matrix (Fin 2) (Fin 3) Bool := ![![true, false, true], ![false, true, false]]
    have hB : (Finset.univ.filter fun p : Fin 2 × Fin 3 => B p.fst p.snd = true).card = 3 := by
      decide
    ssytCountWeight (dualRskMatrixEquiv 2 3 3 ⟨B, hB⟩).snd.fst.val 0 = 1 ∧
    ssytCountWeight (dualRskMatrixEquiv 2 3 3 ⟨B, hB⟩).snd.snd.val 0 = 2 := by
  intro B hB
  have hw := dualRskMatrixEquiv_weights ⟨B, hB⟩
  rcases hres : dualRskMatrixEquiv 2 3 3 ⟨B, hB⟩ with ⟨lam, P, Q⟩
  rw [hres] at hw
  exact ⟨(hw.left 0).trans (by decide), (hw.right 0).trans (by decide)⟩

/-! ### 3. Transpose symmetry, Frobenius–Young, involutions, and Cauchy identities -/

example :
    let A : Matrix (Fin 2) (Fin 3) ℕ := ![![1, 0, 2], ![0, 1, 0]]
    have hA : ∑ i : Fin 2, ∑ j : Fin 3, A i j = 4 := by decide
    rskMatrixEquiv 3 2 4 ⟨A.transpose, by
        simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA⟩ =
      ⟨(rskMatrixEquiv 2 3 4 ⟨A, hA⟩).fst, (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).snd.swap⟩ := by
  intro A hA
  exact rskMatrixEquiv_transpose A hA

example :
    (∑ lam : PartitionShape 4, (sytFinset lam.val).card ^ 2 = 24) ∧
    (∑ lam : PartitionShape 4, (sytFinset lam.val).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ * σ = 1).card) := by
  have h := frobenius_young_and_involution_card 4
  have hf : Nat.factorial 4 = 24 := by decide
  exact ⟨h.left.trans hf, h.right⟩

/-- Concrete binder-free involution witness on `S₃` via `Equiv.swap 0 1`. -/
theorem perm_involution_swap_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    (rskPermEquiv 3 σ).fst.val = [2, 1] ∧
    (rskPermEquiv 3 σ).snd.fst = (rskPermEquiv 3 σ).snd.snd := by
  intro σ
  have h := rskPermEquiv_eq_foldl_and_inv σ
  have hinv : σ * σ = 1 := Equiv.swap_mul_self (0 : Fin 3) 1
  have hshape : (((List.finRange 3).map fun i => (i, σ i)).foldl
      (fun (acc : List (List (Fin 3)) × List (List (Fin 3))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])).fst.map List.length = [2, 1] := by
    decide
  exact ⟨h.left.trans hshape, h.right.right.right.mp hinv⟩

example :
    ∑ lam : PartitionShape 2,
      MvPolynomial.rename Sum.inl (rskSchurPoly (ZMod 4) 2 lam.val) *
        MvPolynomial.rename Sum.inr (rskSchurPoly (ZMod 4) 2 lam.val) =
    ∑ A : { A : Matrix (Fin 2) (Fin 2) ℕ // ∑ i : Fin 2, ∑ j : Fin 2, A i j = 2 },
      (∏ j : Fin 2, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 4)) ^
          (∑ i : Fin 2, A.val i j)) *
        (∏ i : Fin 2, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 4)) ^
          (∑ j : Fin 2, A.val i j)) :=
  cauchy_schur_identity (ZMod 4) 2 2 2

example :
    ∑ d ∈ Finset.range (2 * 2 + 1),
      ∑ lam : PartitionShape d,
        MvPolynomial.rename Sum.inl (rskSchurPoly (ZMod 4) 2 (conjShape lam.val)) *
          MvPolynomial.rename Sum.inr (rskSchurPoly (ZMod 4) 2 lam.val) =
    ∏ i : Fin 2, ∏ j : Fin 2,
      (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 4)) *
        MvPolynomial.X (Sum.inr i)) :=
  (dual_cauchy_schur_identity (ZMod 4) 2 2 0).right

/-! ### 4. Exhaustive `#guard_msgs #print axioms` audit for all 59 public declarations -/

/--
info: 'Cslib.Combinatorics.RSK.partitionShapesAux' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms partitionShapesAux

/--
info: 'Cslib.Combinatorics.RSK.partitionShapes' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms partitionShapes

/--
info: 'Cslib.Combinatorics.RSK.mem_partitionShapes_iff' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_partitionShapes_iff

/--
info: 'Cslib.Combinatorics.RSK.PartitionShape' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionShape

/-- info: 'Cslib.Combinatorics.RSK.conjShape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms conjShape

/--
info: 'Cslib.Combinatorics.RSK.list_getElem_antitone_of_pairwise' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms list_getElem_antitone_of_pairwise

/--
info: 'Cslib.Combinatorics.RSK.lt_conjShape_getD_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_conjShape_getD_iff

/-- info: 'Cslib.Combinatorics.RSK.conjShape_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms conjShape_length

/--
info: 'Cslib.Combinatorics.RSK.list_sum_eq_sum_fin' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms list_sum_eq_sum_fin

/--
info: 'Cslib.Combinatorics.RSK.list_getElem_le_headD' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms list_getElem_le_headD

/--
info: 'Cslib.Combinatorics.RSK.conjShape_mem_and_involutive' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conjShape_mem_and_involutive

/-- info: 'Cslib.Combinatorics.RSK.ShapeCell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ShapeCell

/-- info: 'Cslib.Combinatorics.RSK.isSSYT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms isSSYT

/-- info: 'Cslib.Combinatorics.RSK.instDecidablePredIsSSYT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidablePredIsSSYT

/--
info: 'Cslib.Combinatorics.RSK.rskSsytFinset' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskSsytFinset

/--
info: 'Cslib.Combinatorics.RSK.SSYT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SSYT

/--
info: 'Cslib.Combinatorics.RSK.ssytCountWeight' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ssytCountWeight

/-- info: 'Cslib.Combinatorics.RSK.isSYT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms isSYT

/--
info: 'Cslib.Combinatorics.RSK.instDecidablePredIsSYT' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instDecidablePredIsSYT

/--
info: 'Cslib.Combinatorics.RSK.sytFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sytFinset

/--
info: 'Cslib.Combinatorics.RSK.SYT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SYT

/-- info: 'Cslib.Combinatorics.RSK.bumpRow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms bumpRow

/-- info: 'Cslib.Combinatorics.RSK.unbumpRow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms unbumpRow

/-- info: 'Cslib.Combinatorics.RSK.rskInsertStep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms rskInsertStep

/-- info: 'Cslib.Combinatorics.RSK.schenstedP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms schenstedP

/-- info: 'Cslib.Combinatorics.RSK.matrixBiword' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms matrixBiword

/-- info: 'Cslib.Combinatorics.RSK.rowRel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms rowRel

/-- info: 'Cslib.Combinatorics.RSK.colRel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms colRel

/-- info: 'Cslib.Combinatorics.RSK.instDecidableRowRel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableRowRel

/-- info: 'Cslib.Combinatorics.RSK.instDecidableColRel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms instDecidableColRel

/-- info: 'Cslib.Combinatorics.RSK.bumpIdx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms bumpIdx

/--
info: 'Cslib.Combinatorics.RSK.bumpRow_spec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bumpRow_spec

/-- info: 'Cslib.Combinatorics.RSK.IsPartitionList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IsPartitionList

/-- info: 'Cslib.Combinatorics.RSK.ValidTab' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ValidTab

/-- info: 'Cslib.Combinatorics.RSK.insertP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms insertP

/-- info: 'Cslib.Combinatorics.RSK.insertPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms insertPos

/--
info: 'Cslib.Combinatorics.RSK.rskInsertStep_fst' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskInsertStep_fst

/--
info: 'Cslib.Combinatorics.RSK.insertP_spec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms insertP_spec

/--
info: 'Cslib.Combinatorics.RSK.validTab_col_lt_of_lt' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms validTab_col_lt_of_lt

/-- info: 'Cslib.Combinatorics.RSK.castShapeCell' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms castShapeCell

/-- info: 'Cslib.Combinatorics.RSK.castShapeCell_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms castShapeCell_fst

/-- info: 'Cslib.Combinatorics.RSK.castShapeCell_snd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms castShapeCell_snd

/-- info: 'Cslib.Combinatorics.RSK.list_getElem_getElem_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms list_getElem_getElem_congr

/-- info: 'Cslib.Combinatorics.RSK.shapeCell_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms shapeCell_ext

/--
info: 'Cslib.Combinatorics.RSK.rskMatrixEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskMatrixEquiv

/--
info: 'Cslib.Combinatorics.RSK.instFintypeBoundedSumMatrix' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms instFintypeBoundedSumMatrix

/--
info: 'Cslib.Combinatorics.RSK.rskMatrixEquiv_eq_foldl_insert' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskMatrixEquiv_eq_foldl_insert

/--
info: 'Cslib.Combinatorics.RSK.rskMatrixEquiv_weights' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskMatrixEquiv_weights

/--
info: 'Cslib.Combinatorics.RSK.rskContingencyEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskContingencyEquiv

/--
info: 'Cslib.Combinatorics.RSK.rskContingencyEquiv_eq_rskMatrixEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskContingencyEquiv_eq_rskMatrixEquiv

/--
info: 'Cslib.Combinatorics.RSK.dualRskMatrixEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualRskMatrixEquiv

/--
info: 'Cslib.Combinatorics.RSK.dualRskMatrixEquiv_weights' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dualRskMatrixEquiv_weights

/--
info: 'Cslib.Combinatorics.RSK.rskPermEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskPermEquiv

/--
info: 'Cslib.Combinatorics.RSK.rskMatrixEquiv_transpose' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskMatrixEquiv_transpose

/--
info: 'Cslib.Combinatorics.RSK.rskPermEquiv_eq_foldl_and_inv' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskPermEquiv_eq_foldl_and_inv

/--
info: 'Cslib.Combinatorics.RSK.frobenius_young_and_involution_card' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frobenius_young_and_involution_card

/--
info: 'Cslib.Combinatorics.RSK.rskSchurPoly' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rskSchurPoly

/--
info: 'Cslib.Combinatorics.RSK.cauchy_schur_identity' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_schur_identity

/--
info: 'Cslib.Combinatorics.RSK.dual_cauchy_schur_identity' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dual_cauchy_schur_identity

end CslibFrontierTests.YoungTableaux.RSK
