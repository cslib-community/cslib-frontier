/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK

/-!
# Tests and concrete witnesses for `YoungTableaux.RSK`

Exercises computable row bumping and unbumping, full RSK, contingency-table RSK, dual RSK, and
permutation RSK on concrete matrices and involutions.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.YoungTableaux.RSK

open Cslib.Combinatorics.YoungTableaux
open Cslib.Combinatorics.RSK

/-! ### 1. Computable bumping, unbumping, RSK, contingency, dual RSK, and perm RSK -/

example :
    bumpRow true (2 : ℕ) [1, 3, 4] = ([1, 2, 4], some 3) ∧
    unbumpRow true (3 : ℕ) [1, 2, 4] = some ([1, 3, 4], 2) := by
  decide

example :
    insertP true ([[1, 3], [2]] : List (List ℕ)) 2 = [[1, 2], [2, 3]] ∧
    insertPos true ([[1, 3], [2]] : List (List ℕ)) 2 = (1, 1) ∧
    unbumpFromRow true 1 ([[1, 2], [2, 3]] : List (List ℕ)) = some ([[1, 3], [2]], 2) := by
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

/-! ### 2. Concrete permutation involution witness -/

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

end CslibFrontierTests.YoungTableaux.RSK
