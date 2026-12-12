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
# Tests and concrete witnesses for `YoungTableaux.RSK`

Exercises computable partition shapes and conjugation, row bumping and unbumping, full RSK,
contingency-table RSK, dual RSK, permutation RSK, Viennot shadow-line transpose symmetry,
Frobenius–Young and involution enumeration identities, and all-`CommRing` Cauchy and dual Cauchy
Schur identities (including over the non-domain `ZMod 4`).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.YoungTableaux.RSK

open Cslib.Combinatorics.YoungTableaux
open Cslib.Combinatorics.RSK

/-! ### 1. Client-side `@[expose]` transparency, shapes, conjugation, SSYTs, and SYTs -/

example : [2, 2] ∈ partitionShapes 4 ∧ [2, 1, 1] ∈ partitionShapes 4 := by
  refine ⟨mem_partitionShapes_iff.mpr ?_, mem_partitionShapes_iff.mpr ?_⟩
  · unfold IsPartitionList
    decide
  · unfold IsPartitionList
    decide

example : conjShape [3, 2, 1] = [3, 2, 1] ∧ conjShape [4, 1] = [2, 1, 1, 1] := by
  decide

example : conjShape (conjShape [3, 2, 1]) = [3, 2, 1] := by
  have hmem : [3, 2, 1] ∈ partitionShapes 6 := by
    apply mem_partitionShapes_iff.mpr
    unfold IsPartitionList
    decide
  exact (conjShape_mem_and_involutive (N := 6) ⟨[3, 2, 1], hmem⟩).right

/-! ### 2. Computable bumping, unbumping, RSK, contingency, dual RSK, and perm RSK -/

example :
    bumpRow true (2 : ℕ) [1, 3, 4] = ([1, 2, 4], some 3) ∧
    unbumpRow true (3 : ℕ) [1, 2, 4] = some ([1, 3, 4], 2) := by
  decide

example :
    insertP true ([[1, 3], [2]] : List (List ℕ)) 2 = [[1, 2], [2, 3]] ∧
    insertPos true ([[1, 3], [2]] : List (List ℕ)) 2 = (1, 1) ∧
    unbumpFromRow true 1 ([[1, 2], [2, 3]] : List (List ℕ)) = some ([[1, 3], [2]], 2) := by
  decide

example : schenstedP ([2, 1, 3, 1] : List ℕ) = [[1, 1], [2, 3]] := by
  decide

example :
    let A : Matrix (Fin 2) (Fin 3) ℕ := ![![1, 0, 2], ![0, 1, 0]]
    have hA : ∑ i : Fin 2, ∑ j : Fin 3, A i j = 4 := by decide
    (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).fst.val.rowLens = [3, 1] := by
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
    finSSYTCount (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).snd.fst.val 2 = 2 ∧
    finSSYTCount (rskMatrixEquiv 2 3 4 ⟨A, hA⟩).snd.snd.val 0 = 3 := by
  intro A hA
  have hw := rskMatrixEquiv_weights ⟨A, hA⟩
  rcases hres : rskMatrixEquiv 2 3 4 ⟨A, hA⟩ with ⟨lam, P, Q⟩
  rw [hres] at hw
  exact ⟨(hw.left 2).trans (by decide), (hw.right 0).trans (by decide)⟩

example :
    let A : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 1], ![0, 1]]
    let ⟨lam, (P, Q)⟩ := rskContingencyEquiv (fun i : Fin 2 => ∑ j : Fin 2, A i j)
      (fun j : Fin 2 => ∑ i : Fin 2, A i j) ⟨A, fun _ => rfl, fun _ => rfl⟩
    lam.val.card = 3 ∧
      (⟨lam, (P.val, Q.val)⟩ :
        Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin 2, ∑ j : Fin 2, A i j },
          FinSSYT lam.val 2 × FinSSYT lam.val 2) =
      rskMatrixEquiv 2 2 (∑ i : Fin 2, ∑ j : Fin 2, A i j) ⟨A, rfl⟩ := by
  intro A
  dsimp only
  refine ⟨?_, rskContingencyEquiv_eq_rskMatrixEquiv _ _ ⟨A, fun _ => rfl, fun _ => rfl⟩⟩
  have h := (rskContingencyEquiv (fun i : Fin 2 => ∑ j : Fin 2, A i j)
      (fun j : Fin 2 => ∑ i : Fin 2, A i j)
      ⟨A, fun _ => rfl, fun _ => rfl⟩).fst.property
  have hs : ∑ i : Fin 2, ∑ j : Fin 2, A i j = 3 := by decide
  exact h.trans hs

example :
    let B : Matrix (Fin 2) (Fin 3) Bool := ![![true, false, true], ![false, true, false]]
    have hB : (Finset.univ.filter fun p : Fin 2 × Fin 3 => B p.fst p.snd = true).card = 3 := by
      decide
    finSSYTCount (dualRskMatrixEquiv 2 3 3 ⟨B, hB⟩).snd.fst.val 0 = 1 ∧
    finSSYTCount (dualRskMatrixEquiv 2 3 3 ⟨B, hB⟩).snd.snd.val 0 = 2 := by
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
    (∑ lam : { lam : YoungDiagram // lam.card = 4 }, (sytFinset lam.val).card ^ 2 = 24) ∧
    (∑ lam : { lam : YoungDiagram // lam.card = 4 }, (sytFinset lam.val).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ * σ = 1).card) := by
  have h := frobenius_young_and_involution_card 4
  have hf : Nat.factorial 4 = 24 := by decide
  exact ⟨h.left.trans hf, h.right⟩

/-- Concrete binder-free involution witness on `S₃` via `Equiv.swap 0 1`. -/
theorem perm_involution_swap_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    (rskPermEquiv 3 σ).fst.val.rowLens = [2, 1] ∧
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
    ∑ lam : { lam : YoungDiagram // lam.card = 2 },
      MvPolynomial.rename Sum.inl (schurPoly (ZMod 4) 2 lam.val) *
        MvPolynomial.rename Sum.inr (schurPoly (ZMod 4) 2 lam.val) =
    ∑ A : { A : Matrix (Fin 2) (Fin 2) ℕ // ∑ i : Fin 2, ∑ j : Fin 2, A i j = 2 },
      (∏ j : Fin 2, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 4)) ^
          (∑ i : Fin 2, A.val i j)) *
        (∏ i : Fin 2, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 4)) ^
          (∑ j : Fin 2, A.val i j)) :=
  cauchy_schur_identity (ZMod 4) 2 2 2

example :
    ∑ d ∈ Finset.range (2 * 2 + 1),
      ∑ lam : { lam : YoungDiagram // lam.card = d },
        MvPolynomial.rename Sum.inl (schurPoly (ZMod 4) 2 lam.val.transpose) *
          MvPolynomial.rename Sum.inr (schurPoly (ZMod 4) 2 lam.val) =
    ∏ i : Fin 2, ∏ j : Fin 2,
      (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin 2 ⊕ Fin 2) (ZMod 4)) *
        MvPolynomial.X (Sum.inr i)) :=
  (dual_cauchy_schur_identity (ZMod 4) 2 2 0).right

end CslibFrontierTests.YoungTableaux.RSK
