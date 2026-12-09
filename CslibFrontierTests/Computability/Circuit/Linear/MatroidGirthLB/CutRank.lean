/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.CutRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for Systematic Matroid Cut-Rank Identities

Concrete witness checks for `CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.CutRank`
under a strict `module` import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.CutRank

open Cslib.Circuits.Linear.MatroidGirthLB

/-- Full-ground-set connectivity of `extendedHamming84` vanishes and `matroidColRank` is `4`. -/
example : matroidColRank extendedHamming84 Finset.univ = 4 ∧
    matroidConnectivity extendedHamming84 Finset.univ = 0 := by
  have hident := matroid_cut_rank_identities extendedHamming84 Finset.univ
  have hrank : matroidColRank extendedHamming84 Finset.univ = 4 :=
    matroidColRank_univ extendedHamming84
  have h01 :
      (extendedHamming84.submatrix
        (fun i : {i : Fin 4 //
          i ∈ (Finset.univ.filter (fun i : Fin 4 =>
            Sum.inl i ∈ (Finset.univ : Finset (Fin 4 ⊕ Fin 4))))ᶜ} => i.val)
        (fun j : {j : Fin 4 //
          j ∈ Finset.univ.filter (fun j : Fin 4 =>
            Sum.inr j ∈ (Finset.univ : Finset (Fin 4 ⊕ Fin 4)))} => j.val)) = 0 := by
    ext i
    exfalso
    have hi := i.property
    simp at hi
  have h02 :
      (extendedHamming84.submatrix
        (fun i : {i : Fin 4 //
          i ∈ Finset.univ.filter (fun i : Fin 4 =>
            Sum.inl i ∈ (Finset.univ : Finset (Fin 4 ⊕ Fin 4)))} => i.val)
        (fun j : {j : Fin 4 //
          j ∈ (Finset.univ.filter (fun j : Fin 4 =>
            Sum.inr j ∈ (Finset.univ : Finset (Fin 4 ⊕ Fin 4))))ᶜ} => j.val)) = 0 := by
    ext _ j
    exfalso
    have hj := j.property
    simp at hj
  dsimp only at hident
  rw [h01, h02, Matrix.rank_zero, Matrix.rank_zero, zero_add] at hident
  exact ⟨hrank, hident.2.1⟩

/-- For `M = 1` over `ZMod 2` and `A = {inl 0, inr 0}`, the cut-rank is `0` and the primal and
dual local subcodes fill `A` (`dim = 2`). -/
example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let A : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    matroidConnectivity M A = 0 ∧
      matroidConnectivity M Aᶜ = 0 ∧
      Module.finrank (ZMod 2) ↥(primalCode M ⊓ supportedOn A) +
        Module.finrank (ZMod 2) ↥(dualCode M ⊓ supportedOn A) = 2 := by
  intro M A
  have hident := matroid_cut_rank_identities M A
  dsimp only at hident
  have hcard : ({Sum.inl 0, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)).card = 2 := by decide
  have hm1 :
      M.submatrix
        (fun i : {i // i ∈ (Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A))ᶜ} => i.val)
        (fun j : {j // j ∈ Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A)} => j.val) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i
    · exact absurd hi (by decide)
    · fin_cases j
      · simp [M]
      · exact absurd hj (by decide)
  have hm2 :
      M.submatrix
        (fun i : {i // i ∈ Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A)} => i.val)
        (fun j : {j // j ∈ (Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A))ᶜ} => j.val) =
        0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i
    · fin_cases j
      · exact absurd hj (by decide)
      · simp [M]
    · exact absurd hi (by decide)
  rw [hm1, hm2, Matrix.rank_zero, Matrix.rank_zero, zero_add] at hident
  dsimp only [A] at hident ⊢
  rw [hcard] at hident
  omega

/-- For `M = ![![1, 1], ![1, 0]]` over `ZMod 2` and `A = {inl 0, inr 0}`, the cut-rank is `2`
and `matroidColRank M A = 2`. -/
example :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := ![![1, 1], ![1, 0]]
    let A : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    matroidColRank M A = 2 ∧ matroidConnectivity M A = 2 := by
  intro M A
  have hcol := matroidColRank_eq M A
  have hident := matroid_cut_rank_identities M A
  dsimp only at hcol hident
  have hY1 : (Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A)).card = 1 := by decide
  let S1 := (Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A))ᶜ
  let T1 := Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A)
  let S2 := Finset.univ.filter (fun i : Fin 2 => Sum.inl i ∈ A)
  let T2 := (Finset.univ.filter (fun j : Fin 2 => Sum.inr j ∈ A))ᶜ
  let e1 : {i // i ∈ S1} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨1, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by
        fin_cases i
        · exact absurd hi (by decide)
        · rfl
      right_inv := fun k => by fin_cases k; rfl }
  let e2 : {j // j ∈ T1} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun ⟨j, hj⟩ => by
        fin_cases j
        · rfl
        · exact absurd hj (by decide)
      right_inv := fun k => by fin_cases k; rfl }
  let e3 : {i // i ∈ S2} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by
        fin_cases i
        · rfl
        · exact absurd hi (by decide)
      right_inv := fun k => by fin_cases k; rfl }
  let e4 : {j // j ∈ T2} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨1, by decide⟩
      left_inv := fun ⟨j, hj⟩ => by
        fin_cases j
        · exact absurd hj (by decide)
        · rfl
      right_inv := fun k => by fin_cases k; rfl }
  have hm1 : (M.submatrix (fun i : {i // i ∈ S1} => i.val)
      (fun j : {j // j ∈ T1} => j.val)).rank = 1 := by
    rw [← Matrix.rank_reindex e1 e2]
    have hre : Matrix.reindex e1 e2
        (M.submatrix (fun i : {i // i ∈ S1} => i.val) (fun j : {j // j ∈ T1} => j.val)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      decide
    rw [hre, Matrix.rank_one, Fintype.card_fin]
  have hm2 : (M.submatrix (fun i : {i // i ∈ S2} => i.val)
      (fun j : {j // j ∈ T2} => j.val)).rank = 1 := by
    rw [← Matrix.rank_reindex e3 e4]
    have hre : Matrix.reindex e3 e4
        (M.submatrix (fun i : {i // i ∈ S2} => i.val) (fun j : {j // j ∈ T2} => j.val)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      decide
    rw [hre, Matrix.rank_one, Fintype.card_fin]
  dsimp only [S1, T1, S2, T2] at hm1 hm2
  omega

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.CutRank
