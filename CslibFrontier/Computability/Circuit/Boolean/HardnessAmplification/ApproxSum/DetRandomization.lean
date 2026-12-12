/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper-Hessenberg Determinant Randomization & Hoeffding `ApproxSum` Collapse

This module formalizes the `𝔽₂` Connected Matrix Determinant (`CMD`) randomizing-polynomial
machinery ([ChenRen2020], full version ECCC TR20-010, Section 2.9, Definition 2.18, p. 21, and
Appendix B, pp. 49–53; [ChenLuLyuOliveira2021], ICALP 2021, LIPIcs vol. 198, Section 2.2,
Definition 5, p. 51:11, and full version ECCC TR21-040, Section 2.2, p. 12; following the
randomizing-polynomial framework of [IshaiKushilevitz2002]) and its finite-sample Hoeffding
collapse from an average-case determinant approximator to a pointwise `ApproxSum`:

* **Perfect fiber randomization (`IsHessenberg`, `detHessenberg`, `randAct`,
  `randAct_bijective_fiber`, `card_detHessenberg_eq`)**: unit upper-triangular `L ∈ U_k(𝔽₂)` and
  column-shift `R_v` (`v ∈ 𝔽₂^{k-1}`) act freely and transitively on each determinant fiber of
  `k × k` binary upper-Hessenberg unit-subdiagonal matrices (`k ≥ 1`), matching [ChenRen2020]
  (ECCC TR20-010, Appendix B.2, Lemma B.1 and proof of Theorem 2.19, pp. 51–53; following
  [IshaiKushilevitz2002]).
* **Layered counting-DAG embedding (`dagPathCount_eq_detHessenberg`, `sym_eq_detHessenberg`)**:
  `dagPathCount_eq_detHessenberg` proves the DAG path-count determinant identity over `𝔽₂`
  ([ChenRen2020], ECCC TR20-010, Appendix B.1, proof of Theorem 2.20, pp. 50–51, crediting
  [IshaiKushilevitz2002]). `sym_eq_detHessenberg` is an original self-contained instantiation of
  this identity on an explicit `(m + 1) * (m + 1)` layered Hamming-weight counting DAG whose
  upper-triangular entries are constants or single literals (`x i`, `!x i`), computing any
  symmetric Boolean function on `m` bits (including `MAJ_m` and `EMAJ_m`).
* **Hoeffding collapse (`exists_approxSum_of_det_advantage`)**: self-contained finite-sample
  adaptation of [ChenRen2020] (ECCC TR20-010, Section 3, Lemma 3.1, pp. 22–23; cited in
  [ChenLuLyuOliveira2021], ICALP 2021, Section 3, p. 51:14, and ECCC TR21-040, Section 5.3, p. 34)
  via `Cslib.Probability.PMF.exists_samples_avg_close` ([Hoeffding1963], Section 2, Theorem 2,
  eq. (2.6), p. 16). Whereas [ChenRen2020], Lemma 3.1 assumes a `DCMD` approximator and applies the
  `CMD → DCMD` randomized projection with random bit-flipping, `exists_approxSum_of_det_advantage`
  works directly from a `(1 / 2 + γ)`-approximator `C` for `detHessenberg k` (`CMD`) via
  `randAct_bijective_fiber`, yielding a pointwise `ε`-accurate affine `ApproxSum` of `T` randomized
  copies of `C` with `ℓ₁`-norm at most `1 / γ`.

## Main definitions

* `Cslib.Circuits.Boolean.IsHessenberg`, `Cslib.Circuits.Boolean.UpperIdx`,
  `Cslib.Circuits.Boolean.hessenbergOfUpper`, `Cslib.Circuits.Boolean.detHessenberg`
* `Cslib.Circuits.Boolean.RandPair`, `Cslib.Circuits.Boolean.randActMat`,
  `Cslib.Circuits.Boolean.randAct`
* `Cslib.Circuits.Boolean.symDagEdge`, `Cslib.Circuits.Boolean.symDagUpper`

## Main results

* `Cslib.Circuits.Boolean.card_detHessenberg_eq`,
  `Cslib.Circuits.Boolean.randAct_bijective_fiber`,
  `Cslib.Circuits.Boolean.card_randAct_eq_card_fiber`
* `Cslib.Circuits.Boolean.dagPathCount_eq_detHessenberg`,
  `Cslib.Circuits.Boolean.sym_eq_detHessenberg`
* `Cslib.Circuits.Boolean.exists_approxSum_of_det_advantage`

## References

* [L. Chen, H. Ren, *Strong Average-Case Lower Bounds from Non-trivial Derandomization*,
  STOC 2020; full version ECCC TR20-010][ChenRen2020], Section 2.9 (Definition 2.18), Section 3
  (Lemma 3.1), and Appendix B (Theorems 2.19–2.20, Lemma B.1)
* [L. Chen, Z. Lu, X. Lyu, I. C. Oliveira, *Majority vs. Approximate Linear Sum and Average-Case
  Complexity Below NC¹*, ICALP 2021 (LIPIcs vol. 198, pp. 51:1–51:20) / ECCC TR21-040]
  [ChenLuLyuOliveira2021], Section 2.2 (Definition 5) and Section 3
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Section 2, Theorem 2 (eq. (2.6), p. 16)
* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*, ICALP 2002 (LNCS 2380, pp. 244–256)][IshaiKushilevitz2002]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString Matrix

/-! ### Upper-Hessenberg unit-subdiagonal binary matrices and `U_k × 𝔽₂^{k-1}` action -/

/-- Upper-Hessenberg unit-subdiagonal predicate for `k × k` matrices over `ZMod 2`:
zeros strictly below the subdiagonal (`j + 1 < i`) and `1`s on the subdiagonal (`i = j + 1`). -/
@[expose] def IsHessenberg {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  (∀ i j : Fin k, j.val + 1 < i.val → A i j = 0) ∧
  (∀ i j : Fin k, i.val = j.val + 1 → A i j = 1)

/-- The `k * (k + 1) / 2` upper-triangular index positions `{(i, j) | i ≤ j}` of a `k × k`
Hessenberg matrix. -/
abbrev UpperIdx (k : ℕ) := { p : Fin k × Fin k // p.1.val ≤ p.2.val }

/-- Reconstruct a `k × k` upper-Hessenberg unit-subdiagonal binary matrix from its upper-triangular
bits `u : UpperIdx k → Bool`. -/
@[expose] def hessenbergOfUpper {k : ℕ} (u : UpperIdx k → Bool) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : i.val ≤ j.val then (if u ⟨(i, j), h⟩ then 1 else 0)
    else if i.val = j.val + 1 then 1
    else 0

/-- Extract the upper-triangular bits of a `k × k` matrix over `ZMod 2`. -/
@[expose] def upperOfMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    UpperIdx k → Bool :=
  fun ⟨(i, j), _⟩ => decide (A i j = 1)

theorem isHessenberg_hessenbergOfUpper {k : ℕ} (u : UpperIdx k → Bool) :
    IsHessenberg (hessenbergOfUpper u) := by
  refine ⟨fun i j hlt => ?_, fun i j heq => ?_⟩
  · have h1 : ¬ i.val ≤ j.val := by omega
    have h2 : i.val ≠ j.val + 1 := by omega
    simp only [hessenbergOfUpper, Matrix.of_apply, h1, ↓reduceDIte]
    simp only [h2, ↓reduceIte]
  · have h1 : ¬ i.val ≤ j.val := by omega
    simp only [hessenbergOfUpper, Matrix.of_apply, h1, ↓reduceDIte]
    simp only [heq, ↓reduceIte]

theorem hessenbergOfUpper_upperOfMatrix {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hA : IsHessenberg A) :
    hessenbergOfUpper (upperOfMatrix A) = A := by
  ext i j
  simp only [hessenbergOfUpper, upperOfMatrix, Matrix.of_apply]
  by_cases hle : i.val ≤ j.val
  · rw [dite_eq_left hle]
    rcases ZMod.eq_zero_or_one (A i j) with h | h <;> simp [h]
  · by_cases heq : i.val = j.val + 1
    · rw [dite_eq_right hle, ite_eq_left heq, hA.2 i j heq]
    · rw [dite_eq_right hle, ite_eq_right heq, hA.1 i j (by omega)]

theorem upperOfMatrix_hessenbergOfUpper {k : ℕ} (u : UpperIdx k → Bool) :
    upperOfMatrix (hessenbergOfUpper u) = u := by
  funext ⟨⟨i, j⟩, hij⟩
  simp only [upperOfMatrix, hessenbergOfUpper, Matrix.of_apply, hij, ↓reduceDIte]
  cases u ⟨(i, j), hij⟩ <;> decide

/-- Boolean determinant function on the `k * (k + 1) / 2` upper-triangular bits of a `k × k`
upper-Hessenberg unit-subdiagonal binary matrix. -/
@[expose] def detHessenberg {k : ℕ} (u : UpperIdx k → Bool) : Bool :=
  decide ((hessenbergOfUpper u).det = 1)

/-- Strict upper-triangular indices `{(i, j) | i < j}` parameterizing unit upper-triangular
matrices `L ∈ U_k(𝔽₂)`. -/
abbrev StrictUpperIdx (k : ℕ) := { p : Fin k × Fin k // p.1.val < p.2.val }

/-- Randomizer pair `(L, v)` in `U_k(𝔽₂) × 𝔽₂^{k-1}` acting on `k × k` Hessenberg matrices. -/
abbrev RandPair (k : ℕ) := (StrictUpperIdx k → Bool) × (Fin (k - 1) → Bool)

/-- Unit upper-triangular matrix `L` from strict upper bits `ℓ`. -/
@[expose] def unitUpperMat {k : ℕ} (ℓ : StrictUpperIdx k → Bool) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val < j.val then (if ℓ ⟨(i, j), h⟩ then 1 else 0)
    else 0

/-- Column-shift matrix `R_v = I + ∑_{j < k - 1} v_j E_{j, k - 1}` (upper triangular with `1`s on
the diagonal). -/
@[expose] def colShiftMat {k : ℕ} (v : Fin (k - 1) → Bool) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : j.val = k - 1 ∧ i.val < k - 1 then (if v ⟨i.val, h.2⟩ then 1 else 0)
    else 0

/-- Action of `(L, v) ∈ U_k(𝔽₂) × 𝔽₂^{k-1}` on a `k × k` matrix `A`: `L * A * R_v`. -/
@[expose] def randActMat {k : ℕ} (r : RandPair k) (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  unitUpperMat r.1 * A * colShiftMat r.2

/-- Upper-triangular bit action induced by `randActMat`. -/
@[expose] def randAct {k : ℕ} (r : RandPair k) (u : UpperIdx k → Bool) : UpperIdx k → Bool :=
  upperOfMatrix (randActMat r (hessenbergOfUpper u))

private lemma det_unitUpperMat {k : ℕ} (ℓ : StrictUpperIdx k → Bool) :
    (unitUpperMat ℓ).det = 1 := by
  have hut : (unitUpperMat ℓ).BlockTriangular id := fun i j hij => by
    have hne : i ≠ j := ne_of_gt hij
    have hnotlt : ¬ i.val < j.val := not_lt.mpr hij.le
    simp only [unitUpperMat, Matrix.of_apply, hne, hnotlt, ↓reduceIte, ↓reduceDIte]
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => by simp only [unitUpperMat, Matrix.of_apply, ↓reduceIte]

private lemma det_colShiftMat {k : ℕ} (v : Fin (k - 1) → Bool) :
    (colShiftMat v).det = 1 := by
  have hut : (colShiftMat v).BlockTriangular id := fun i j hij => by
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (j.val = k - 1 ∧ i.val < k - 1) := by
      intro ⟨h1, h2⟩
      have : j.val < i.val := hij
      omega
    simp only [colShiftMat, Matrix.of_apply, hne, hnot, ↓reduceIte, ↓reduceDIte]
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => by simp only [colShiftMat, Matrix.of_apply, ↓reduceIte]

theorem det_randActMat {k : ℕ} (r : RandPair k) (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (randActMat r A).det = A.det := by
  simp only [randActMat, Matrix.det_mul, det_unitUpperMat, det_colShiftMat, one_mul, mul_one]

private theorem isHessenberg_unitUpper_mul {k : ℕ} (ℓ : StrictUpperIdx k → Bool)
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : IsHessenberg A) :
    IsHessenberg (unitUpperMat ℓ * A) := by
  refine ⟨fun i j hlt => ?_, fun i j heq => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hmi : m.val < i.val
    · have hne : i ≠ m := fun h => by subst h; omega
      have hnotlt : ¬ i.val < m.val := by omega
      simp only [unitUpperMat, Matrix.of_apply, hne, hnotlt, ↓reduceIte, ↓reduceDIte, zero_mul]
    · rw [hA.1 m j (by omega), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [unitUpperMat, Matrix.of_apply, ↓reduceIte, one_mul, hA.2 i j heq]
    · intro m _ hne
      by_cases hmi : m.val < i.val
      · have hnotlt : ¬ i.val < m.val := by omega
        simp only [unitUpperMat, Matrix.of_apply, hne.symm, hnotlt, ↓reduceIte, ↓reduceDIte,
          zero_mul]
      · rw [hA.1 m j (by have : m.val ≠ i.val := fun h => hne (Fin.ext h); omega), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private lemma mul_colShiftMat_lt {k : ℕ} (B : Matrix (Fin k) (Fin k) (ZMod 2))
    (v : Fin (k - 1) → Bool) (i j : Fin k) (hj : j.val < k - 1) :
    (B * colShiftMat v) i j = B i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [colShiftMat, Matrix.of_apply, ↓reduceIte, mul_one]
  · intro m _ hne
    have hnot : ¬ (j.val = k - 1 ∧ m.val < k - 1) := by omega
    simp only [colShiftMat, Matrix.of_apply, hne, hnot, ↓reduceIte, ↓reduceDIte, mul_zero]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

theorem isHessenberg_randActMat {k : ℕ} (r : RandPair k)
    {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : IsHessenberg A) :
    IsHessenberg (randActMat r A) := by
  have hB := isHessenberg_unitUpper_mul r.1 hA
  refine ⟨fun i j hlt => ?_, fun i j heq => ?_⟩
  · rw [randActMat, mul_colShiftMat_lt _ r.2 i j (by omega)]
    exact hB.1 i j hlt
  · rw [randActMat, mul_colShiftMat_lt _ r.2 i j (by omega)]
    exact hB.2 i j heq

theorem detHessenberg_randAct {k : ℕ} (r : RandPair k) (u : UpperIdx k → Bool) :
    detHessenberg (randAct r u) = detHessenberg u := by
  simp only [detHessenberg, randAct,
    hessenbergOfUpper_upperOfMatrix (isHessenberg_randActMat r (isHessenberg_hessenbergOfUpper u)),
    det_randActMat]

/-- The bottom-left `k × k` submatrix of any `(k + 1) × (k + 1)` Hessenberg matrix is unit
upper-triangular and therefore has determinant `1`. -/
private theorem det_hessenberg_submatrix {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)} (hA : IsHessenberg A) :
    (A.submatrix Fin.succ Fin.castSucc).det = 1 := by
  have hut : (A.submatrix Fin.succ Fin.castSucc).BlockTriangular id := fun i j hij =>
    hA.1 i.succ j.castSucc (by
      have : j.val < i.val := hij
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega)
  rw [Matrix.det_of_isUpperTriangular hut,
    Finset.prod_eq_one fun i _ => hA.2 i.succ i.castSucc rfl]

/-- The bottom-left `k × k` submatrix of any `(k + 1) × (k + 1)` Hessenberg matrix is invertible. -/
private lemma isUnit_hessenberg_submatrix {k : ℕ}
    {A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2)} (hA : IsHessenberg A) :
    IsUnit (A.submatrix Fin.succ Fin.castSucc) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_hessenberg_submatrix hA]
  exact isUnit_one

/-- Left multiplication by `unitUpperMat ℓ` is determined uniquely by columns `j < k - 1` of
`unitUpperMat ℓ * A` for any Hessenberg matrix `A`. -/
private theorem unitUpperMat_mul_eq_imp {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hA : IsHessenberg A) {ℓ₁ ℓ₂ : StrictUpperIdx k → Bool}
    (hcol : ∀ i j : Fin k, j.val < k - 1 →
      (unitUpperMat ℓ₁ * A) i j = (unitUpperMat ℓ₂ * A) i j) :
    ℓ₁ = ℓ₂ := by
  cases k with
  | zero =>
    funext ⟨⟨i, _⟩, _⟩
    exact i.elim0
  | succ k' =>
    obtain ⟨U, hU⟩ := isUnit_hessenberg_submatrix hA
    have hrow (i : Fin (k' + 1)) :
        (fun r : Fin k' => unitUpperMat ℓ₁ i r.succ) =
          fun r : Fin k' => unitUpperMat ℓ₂ i r.succ := by
      have hmul : (fun r : Fin k' => unitUpperMat ℓ₁ i r.succ) ᵥ* U.val =
          (fun r : Fin k' => unitUpperMat ℓ₂ i r.succ) ᵥ* U.val := by
        funext j
        have hEq := hcol i j.castSucc j.isLt
        simp only [Matrix.mul_apply, Fin.sum_univ_succ] at hEq
        have h0 : unitUpperMat ℓ₁ i 0 = unitUpperMat ℓ₂ i 0 := by
          simp only [unitUpperMat, Matrix.of_apply, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
        rw [h0] at hEq
        simpa only [hU, Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using
          add_left_cancel hEq
      simpa only [Matrix.vecMul_vecMul, U.val_inv, Matrix.vecMul_one] using
        congrArg (· ᵥ* U.inv) hmul
    funext ⟨⟨i, j⟩, hij⟩
    cases j using Fin.cases with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ r =>
      have hu := congrFun (hrow i) r
      have hne : i ≠ r.succ := Fin.ne_of_lt hij
      simp only [unitUpperMat, Matrix.of_apply, hne, hij, ↓reduceIte, ↓reduceDIte] at hu
      cases h1 : ℓ₁ ⟨(i, r.succ), hij⟩ <;> cases h2 : ℓ₂ ⟨(i, r.succ), hij⟩ <;>
        simp only [h1, h2, ↓reduceIte] at hu ⊢
      · exact absurd hu (by decide)
      · exact absurd hu (by decide)

/-- Right multiplication by `colShiftMat v` is injective on any Hessenberg matrix `B`. -/
private theorem mul_colShiftMat_injective {k : ℕ} {B : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hB : IsHessenberg B) :
    Function.Injective (fun v : Fin (k - 1) → Bool => B * colShiftMat v) := by
  intro v₁ v₂ heq
  cases k with
  | zero =>
    funext j
    exact j.elim0
  | succ k' =>
    obtain ⟨U, hU⟩ := isUnit_hessenberg_submatrix hB
    let vec (v : Fin k' → Bool) : Fin k' → ZMod 2 := fun m => if v m then 1 else 0
    have hmul : U.val *ᵥ vec v₁ = U.val *ᵥ vec v₂ := by
      funext i
      have hEq := congrFun (congrFun heq i.succ) (Fin.last k')
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc] at hEq
      have hlast (v : Fin (k' + 1 - 1) → Bool) :
          colShiftMat (k := k' + 1) v (Fin.last k') (Fin.last k') = 1 := by
        simp only [colShiftMat, Matrix.of_apply, ↓reduceIte]
      have hcol (v : Fin (k' + 1 - 1) → Bool) (m : Fin k') :
          colShiftMat (k := k' + 1) v m.castSucc (Fin.last k') = vec v m := by
        have hne : m.castSucc ≠ Fin.last k' := Fin.castSucc_ne_last m
        have hcond : (Fin.last k').val = k' + 1 - 1 ∧ m.castSucc.val < k' + 1 - 1 := ⟨rfl, m.isLt⟩
        rw [colShiftMat, Matrix.of_apply, ite_eq_right hne, dite_eq_left hcond]
        rfl
      simp only [hlast, hcol] at hEq
      simpa only [hU, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using
        add_right_cancel hEq
    have hvec : vec v₁ = vec v₂ := by
      simpa only [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec] using
        congrArg (U.inv *ᵥ ·) hmul
    funext m
    have hm := congrFun hvec m
    cases h1 : v₁ m <;> cases h2 : v₂ m <;> simp only [vec, h1, h2, ↓reduceIte] at hm ⊢
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)

/-- **Freeness (injectivity) of the `U_k × 𝔽₂^{k-1}` action** on any Hessenberg matrix `A`. -/
private theorem randActMat_injective {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hA : IsHessenberg A) :
    Function.Injective (fun r : RandPair k => randActMat r A) := by
  rintro ⟨ℓ₁, v₁⟩ ⟨ℓ₂, v₂⟩ heq
  have hℓ : ℓ₁ = ℓ₂ := unitUpperMat_mul_eq_imp hA fun i j hj => by
    have h1 := congrFun (congrFun heq i) j
    simpa only [randActMat, mul_colShiftMat_lt _ _ i j hj] using h1
  subst hℓ
  have hv : v₁ = v₂ := mul_colShiftMat_injective (isHessenberg_unitUpper_mul ℓ₁ hA) heq
  rw [hv]

private lemma card_upperIdx_eq_succ_strictUpperIdx (k : ℕ) :
    Fintype.card (UpperIdx k) = Fintype.card (StrictUpperIdx k) + k := by
  have heq : (univ.filter fun p : Fin k × Fin k => p.1.val ≤ p.2.val) =
      (univ.filter fun p : Fin k × Fin k => p.1.val < p.2.val) ∪
        (univ.image fun i : Fin k => (i, i)) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨i, rfl, Fin.ext heq⟩
    · rintro (hlt | ⟨a, rfl, rfl⟩)
      · exact hlt.le
      · exact le_rfl
  have hdisj : Disjoint (univ.filter fun p : Fin k × Fin k => p.1.val < p.2.val)
      (univ.image fun i : Fin k => (i, i)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_filter] at hp1
    rcases mem_image.mp hp2 with ⟨i, _, rfl⟩
    exact lt_irrefl _ hp1.2
  have hinj : Function.Injective (fun i : Fin k => (i, i)) := fun _ _ h => (Prod.mk.inj h).1
  rw [Fintype.card_subtype, Fintype.card_subtype, heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma two_mul_card_randPair {k : ℕ} (hk : 1 ≤ k) :
    2 * Fintype.card (RandPair k) = Fintype.card (UpperIdx k → Bool) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, card_upperIdx_eq_succ_strictUpperIdx k,
    ← mul_assoc, ← pow_succ', ← pow_add]
  congr 1
  omega

/-- Canonical zero-determinant Hessenberg matrix `C₀` (last column is zero for `k ≥ 1`). -/
private def canonicalHessenbergZero (k : ℕ) : UpperIdx k → Bool := fun _ => false

/-- Canonical unit-determinant Hessenberg matrix `C₁` (cyclic permutation matrix: `1` at
`(0, k - 1)` and on subdiagonal `(i + 1, i)`). -/
private def canonicalHessenbergOne (k : ℕ) : UpperIdx k → Bool :=
  fun p => decide (p.val.1.val = 0 ∧ p.val.2.val = k - 1)

private theorem detHessenberg_canonicalZero {k : ℕ} (hk : 1 ≤ k) :
    detHessenberg (canonicalHessenbergZero k) = false := by
  simp only [detHessenberg, decide_eq_false_iff_not]
  have hcol : ∀ i : Fin k,
      hessenbergOfUpper (canonicalHessenbergZero k) i ⟨k - 1, by omega⟩ = 0 := fun i => by
    have hle : i.val ≤ k - 1 := by omega
    simp only [hessenbergOfUpper, canonicalHessenbergZero, Matrix.of_apply, hle, ↓reduceDIte,
      Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ hcol]
  decide

private theorem detHessenberg_canonicalOne {k : ℕ} (hk : 1 ≤ k) :
    detHessenberg (canonicalHessenbergOne k) = true := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [detHessenberg, decide_eq_true_eq]
    set A := hessenbergOfUpper (canonicalHessenbergOne (k' + 1))
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single_of_mem (Fin.last k') (Finset.mem_univ _)]
    · have hsign : (-1 : ZMod 2) ^ (Fin.last k' : Fin (k' + 1)).val = 1 := by
        rw [show (-1 : ZMod 2) = 1 by decide, one_pow]
      have h0 : A 0 (Fin.last k') = 1 := by
        simp [A, hessenbergOfUpper, canonicalHessenbergOne]
      rw [hsign, h0, one_mul, one_mul, Fin.succAbove_last]
      exact det_hessenberg_submatrix (isHessenberg_hessenbergOfUpper _)
    · intro j _ hj
      have h0 : A 0 j = 0 := by
        have hne : j.val ≠ k' := fun h => hj (Fin.ext h)
        simp [A, hessenbergOfUpper, canonicalHessenbergOne, hne]
      simp [h0]

/-- **Exact `CMD` determinant fiber cardinality** ([ChenRen2020], full version ECCC TR20-010,
Appendix B.2, proof of Theorem 2.19, pp. 52–53; following [IshaiKushilevitz2002]): for every
`k ≥ 1`, exactly half of all `2 ^ (k * (k + 1) / 2)` upper-Hessenberg unit-subdiagonal binary
matrices have determinant `0` and half have determinant `1`. -/
theorem card_detHessenberg_eq {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    #{v : UpperIdx k → Bool | detHessenberg v = b} = Fintype.card (RandPair k) := by
  have hinj (u : UpperIdx k → Bool) : Function.Injective (fun r : RandPair k => randAct r u) := by
    intro r₁ r₂ h
    apply randActMat_injective (isHessenberg_hessenbergOfUpper u)
    have h1 := congrArg hessenbergOfUpper h
    simpa only [randAct, hessenbergOfUpper_upperOfMatrix
      (isHessenberg_randActMat _ (isHessenberg_hessenbergOfUpper u))] using h1
  have hge (b' : Bool) :
      Fintype.card (RandPair k) ≤ #{v : UpperIdx k → Bool | detHessenberg v = b'} := by
    let u₀ : UpperIdx k → Bool :=
      if b' then canonicalHessenbergOne k else canonicalHessenbergZero k
    have hu₀ : detHessenberg u₀ = b' := by
      cases b'
      · exact detHessenberg_canonicalZero hk
      · exact detHessenberg_canonicalOne hk
    have hsub : Finset.univ.image (fun r : RandPair k => randAct r u₀) ⊆
        Finset.univ.filter fun v => detHessenberg v = b' := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (detHessenberg_randAct r u₀).trans hu₀⟩
    calc Fintype.card (RandPair k) = (Finset.univ.image fun r : RandPair k => randAct r u₀).card :=
          (Finset.card_image_of_injective Finset.univ (hinj u₀)).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum : #{v : UpperIdx k → Bool | detHessenberg v = true} +
      #{v : UpperIdx k → Bool | detHessenberg v = false} = 2 * Fintype.card (RandPair k) := by
    rw [two_mul_card_randPair hk]
    simpa only [Bool.not_eq_true, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (UpperIdx k → Bool)))
        (fun v => detHessenberg v = true)
  have h0 := hge false
  have h1 := hge true
  cases b <;> omega

/-- **Perfect uniformity of `CMD` determinant randomization** ([ChenRen2020], full version ECCC
TR20-010, Appendix B.2, Lemma B.1 and proof of Theorem 2.19, pp. 51–53; following
[IshaiKushilevitz2002]): for every `k ≥ 1` and every `u : UpperIdx k → Bool`, the map
`r ↦ randAct r u` is a bijection from `RandPair k` onto the determinant fiber
`{v | detHessenberg v = detHessenberg u}`. -/
theorem randAct_bijective_fiber {k : ℕ} (hk : 1 ≤ k) (u : UpperIdx k → Bool) :
    Function.Bijective
      (fun r : RandPair k => (⟨randAct r u, detHessenberg_randAct r u⟩ :
        {v : UpperIdx k → Bool // detHessenberg v = detHessenberg u})) := by
  have hinj : Function.Injective
      (fun r : RandPair k => (⟨randAct r u, detHessenberg_randAct r u⟩ :
        {v : UpperIdx k → Bool // detHessenberg v = detHessenberg u})) := by
    intro r₁ r₂ h
    apply randActMat_injective (isHessenberg_hessenbergOfUpper u)
    have h1 := congrArg (fun x => hessenbergOfUpper x.val) h
    simpa only [randAct, hessenbergOfUpper_upperOfMatrix
      (isHessenberg_randActMat _ (isHessenberg_hessenbergOfUpper u))] using h1
  have hcard : Fintype.card (RandPair k) =
      Fintype.card {v : UpperIdx k → Bool // detHessenberg v = detHessenberg u} := by
    rw [Fintype.card_subtype]
    exact (card_detHessenberg_eq hk (detHessenberg u)).symm
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Under `randAct`, the acceptance count of any predictor `C` on `r ↦ randAct r u` equals its
acceptance count on the determinant fiber of `u`. -/
theorem card_randAct_eq_card_fiber {k : ℕ} (hk : 1 ≤ k)
    (C : (UpperIdx k → Bool) → Bool) (u : UpperIdx k → Bool) :
    #{r : RandPair k | C (randAct r u) = true} =
      #{v : UpperIdx k → Bool | detHessenberg v = detHessenberg u ∧ C v = true} := by
  let e := Equiv.ofBijective _ (randAct_bijective_fiber hk u)
  refine Finset.card_bij (fun r _ => randAct r u) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, detHessenberg_randAct r u, hr.2⟩
  · intro r₁ _ r₂ _ h
    exact e.injective (Subtype.ext h)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨r, hr⟩ := e.surjective ⟨v, hv.2.1⟩
    have hval : randAct r u = v := congrArg Subtype.val hr
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hval ▸ hv.2.2⟩, hval⟩

/-! ### Layered DAG embedding of every symmetric Boolean function into `detHessenberg` -/

/-- **DAG path-count determinant identity over `𝔽₂`** ([ChenRen2020], full version ECCC TR20-010,
Appendix B.1, proof of Theorem 2.20, pp. 50–51, crediting [IshaiKushilevitz2002]): for any strictly
upper-triangular `(k + 1) × (k + 1)` DAG adjacency matrix `E` over `ZMod 2` and any path-count
vector `P` satisfying `(1 - E) *ᵥ P = Pi.single (Fin.last k) 1`, the source value `P 0` equals the
determinant of the `k × k` Hessenberg matrix `M r c = (1 - E) r.castSucc c.succ`. -/
theorem dagPathCount_eq_detHessenberg {k : ℕ}
    (E : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2))
    (hE : ∀ i j : Fin (k + 1), j.val ≤ i.val → E i j = 0)
    (P : Fin (k + 1) → ZMod 2)
    (hP : (1 - E) *ᵥ P = Pi.single (Fin.last k) 1) :
    let u : UpperIdx k → Bool := fun ⟨(i, j), _⟩ => decide (E i.castSucc j.succ = 1)
    P 0 = (hessenbergOfUpper u).det := by
  intro u
  set A : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := 1 - E
  have hA_ut : A.BlockTriangular id := fun i j hij => by
    have hne : i ≠ j := ne_of_gt hij
    simp only [A, Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, hE i j (le_of_lt hij),
      sub_zero]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hA_ut]
    exact Finset.prod_eq_one fun i _ => by
      simp only [A, Matrix.sub_apply, Matrix.one_apply_eq, hE i i le_rfl, sub_zero]
  have hcramer : P 0 = A.cramer (Pi.single (Fin.last k) 1) 0 := by
    have h1 : A.cramer (A *ᵥ P) = A.det • P := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 0
    rw [hP, hA_det, Pi.smul_apply, one_smul] at h2
    exact h2.symm
  rw [hcramer, Matrix.cramer_apply, Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last k)]
  · have hsign : ((-1 : ZMod 2) ^ (Fin.last k : Fin (k + 1)).val) = 1 := by
      rw [show (-1 : ZMod 2) = 1 by decide, one_pow]
    have hcol0 : A.updateCol 0 (Pi.single (Fin.last k) 1) (Fin.last k) 0 = 1 := by
      simp only [Matrix.updateCol_self, Pi.single_eq_same]
    have hsub :
        (A.updateCol 0 (Pi.single (Fin.last k) 1)).submatrix (Fin.last k).succAbove Fin.succ =
        hessenbergOfUpper u := by
      ext r c
      have hne : c.succ ≠ 0 := Fin.succ_ne_zero c
      simp only [Matrix.submatrix_apply, Matrix.updateCol_ne hne, Fin.succAbove_last, A,
        Matrix.sub_apply, hessenbergOfUpper, Matrix.of_apply, u]
      by_cases hle : r.val ≤ c.val
      · have hne' : r.castSucc ≠ c.succ := by fin_index
        simp only [hle, ↓reduceDIte, Matrix.one_apply, hne', ↓reduceIte, zero_sub]
        rcases ZMod.eq_zero_or_one (E r.castSucc c.succ) with hv | hv <;> simp [hv]
      · by_cases heq : r.val = c.val + 1
        · have heq' : r.castSucc = c.succ := Fin.ext (by simp [heq])
          rw [dite_eq_right hle, ite_eq_left heq, heq', Matrix.one_apply_eq,
            hE _ _ le_rfl, sub_zero]
        · have hne' : r.castSucc ≠ c.succ := by fin_index
          have hgt : c.succ.val ≤ r.castSucc.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            omega
          rw [dite_eq_right hle, ite_eq_right heq, Matrix.one_apply_ne hne', hE _ _ hgt, sub_zero]
    rw [hsign, hcol0, hsub, one_mul, one_mul]
  · intro i _ hi
    simp only [Matrix.updateCol_self, Pi.single_eq_of_ne hi, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Single-literal edge predicate of the layered counting DAG for a symmetric Boolean function
`symFn : Fin (m + 1) → Bool` on `x : BitString m` from node `r` to node `tgt`. -/
@[expose] def symDagEdge {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m)
    (r tgt : ℕ) : Bool :=
  let step := r / (m + 1)
  let cnt := r % (m + 1)
  if hstep : step < m then
    if tgt = (step + 1) * (m + 1) + cnt then !(x ⟨step, hstep⟩)
    else if cnt < m ∧ tgt = (step + 1) * (m + 1) + (cnt + 1) then x ⟨step, hstep⟩
    else false
  else if tgt = (m + 1) * (m + 1) then
    symFn ⟨cnt, Nat.mod_lt _ (Nat.succ_pos m)⟩
  else false

/-- Layered counting-DAG upper-triangular bits on `k = (m + 1) * (m + 1)` dimensions computing any
symmetric Boolean function `symFn : Fin (m + 1) → Bool` on `x : BitString m` via `detHessenberg`.
Every bit of `symDagUpper symFn x` is either a constant (`false`/`true`) or a single literal
(`x i` or `!x i`). -/
@[expose] def symDagUpper {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    UpperIdx ((m + 1) * (m + 1)) → Bool :=
  fun ⟨⟨r, c⟩, _⟩ => symDagEdge symFn x r.val (c.val + 1)

/-- Adjacency matrix of the layered counting DAG on `(m + 1) * (m + 1) + 1` vertices over
`ZMod 2`. -/
private def symDagMatrix {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    Matrix (Fin ((m + 1) * (m + 1) + 1)) (Fin ((m + 1) * (m + 1) + 1)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val < (m + 1) * (m + 1) ∧ symDagEdge symFn x i.val j.val then 1 else 0

/-- Suffix Hamming weight of `x : BitString m` from coordinate `s` onward. -/
private def symDagSuffWt {m : ℕ} (x : BitString m) (s : ℕ) : ℕ :=
  ∑ t : Fin m, if s ≤ t.val then (x t).toNat else 0

private lemma symDagSuffWt_step {m : ℕ} (x : BitString m) {s : ℕ} (hs : s < m) :
    symDagSuffWt x s = (x ⟨s, hs⟩).toNat + symDagSuffWt x (s + 1) := by
  dsimp only [symDagSuffWt]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨s, hs⟩)]
  simp only [le_refl, ↓reduceIte]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨s, hs⟩)]
  simp only [show ¬ s + 1 ≤ s by omega, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hne : t.val ≠ s := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
  by_cases h1 : s ≤ t.val
  · simp only [h1, show s + 1 ≤ t.val by omega, ↓reduceIte]
  · simp only [h1, show ¬ s + 1 ≤ t.val by omega, ↓reduceIte]

/-- Output value in `ZMod 2` of `symFn` at running Hamming weight `t` (`0` if `m < t`). -/
private def symDagVal {m : ℕ} (symFn : Fin (m + 1) → Bool) (t : ℕ) : ZMod 2 :=
  if h : t ≤ m then if symFn ⟨t, Nat.lt_succ_of_le h⟩ then 1 else 0 else 0

/-- Path-count vector on the layered counting DAG for `symFn` and `x`. -/
private def symDagPathCount {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    Fin ((m + 1) * (m + 1) + 1) → ZMod 2 := fun i =>
  if i.val < (m + 1) * (m + 1) then
    symDagVal symFn (i.val % (m + 1) + symDagSuffWt x (i.val / (m + 1)))
  else 1

/-- `symDagMatrix` is strictly upper-triangular. -/
private theorem symDagMatrix_strictUpper {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m)
    (i j : Fin ((m + 1) * (m + 1) + 1)) (hji : j.val ≤ i.val) :
    symDagMatrix symFn x i j = 0 := by
  simp only [symDagMatrix, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  intro hi
  have hdiv : i.val / (m + 1) * (m + 1) + i.val % (m + 1) = i.val := by
    rw [mul_comm]
    exact Nat.div_add_mod i.val (m + 1)
  have hmod := Nat.mod_lt i.val (Nat.succ_pos m)
  dsimp only [symDagEdge]
  by_cases hstep : i.val / (m + 1) < m
  · have hmul : (i.val / (m + 1) + 1) * (m + 1) = i.val / (m + 1) * (m + 1) + (m + 1) :=
      Nat.add_one_mul _ _
    have hne1 : j.val ≠ (i.val / (m + 1) + 1) * (m + 1) + i.val % (m + 1) := by omega
    have hne2 : ¬ (i.val % (m + 1) < m ∧
        j.val = (i.val / (m + 1) + 1) * (m + 1) + (i.val % (m + 1) + 1)) := by
      rintro ⟨_, h⟩
      omega
    simp only [hstep, hne1, hne2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
  · have hne : j.val ≠ (m + 1) * (m + 1) := by omega
    simp only [hstep, hne, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]

/-- In layers `r / (m + 1) < m`, node `r` has a unique outgoing edge in the counting DAG—to
`(r / (m + 1) + 1) * (m + 1) + (r % (m + 1) + (x step).toNat)`—precisely when that running count
stays within `m`. -/
private theorem symDagEdge_eq_true_iff_of_div_lt {m : ℕ} (symFn : Fin (m + 1) → Bool)
    (x : BitString m) {r tgt : ℕ} (hstep : r / (m + 1) < m) :
    symDagEdge symFn x r tgt = true ↔
      r % (m + 1) + (x ⟨r / (m + 1), hstep⟩).toNat ≤ m ∧
      tgt = (r / (m + 1) + 1) * (m + 1) + (r % (m + 1) + (x ⟨r / (m + 1), hstep⟩).toNat) := by
  have hmod : r % (m + 1) ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt r (Nat.succ_pos m))
  simp only [symDagEdge, hstep, ↓reduceDIte]
  cases hx : x ⟨r / (m + 1), hstep⟩
  · simp only [Bool.not_false, Bool.toNat_false, add_zero, hmod, true_and]
    split_ifs with h1 <;> simp [h1]
  · simp only [Bool.not_true, Bool.toNat_true]
    split_ifs with h1 h2
    · exact ⟨False.elim, fun ⟨_, heq⟩ => by omega⟩
    · exact ⟨fun _ => ⟨by omega, h2.2⟩, fun _ => rfl⟩
    · exact ⟨False.elim, fun ⟨hle, heq⟩ => absurd ⟨by omega, heq⟩ h2⟩

/-- `symDagPathCount` satisfies the DAG path-count recurrence
`(1 - symDagMatrix symFn x) *ᵥ symDagPathCount symFn x = Pi.single (Fin.last _) 1`. -/
private theorem one_sub_symDagMatrix_mulVec_pathCount {m : ℕ} (symFn : Fin (m + 1) → Bool)
    (x : BitString m) :
    (1 - symDagMatrix symFn x) *ᵥ symDagPathCount symFn x =
      Pi.single (Fin.last ((m + 1) * (m + 1))) 1 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
  by_cases hi : i.val < (m + 1) * (m + 1)
  · rw [Pi.single_eq_of_ne (Fin.ne_of_lt hi), sub_eq_zero]
    have hzero (j : Fin ((m + 1) * (m + 1) + 1)) (he : symDagEdge symFn x i.val j.val = false) :
        symDagMatrix symFn x i j * symDagPathCount symFn x j = 0 := by
      simp only [symDagMatrix, Matrix.of_apply, hi, he, Bool.false_eq_true, and_false, ↓reduceIte,
        zero_mul]
    set step := i.val / (m + 1)
    set cnt := i.val % (m + 1)
    have hcnt_le : cnt ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt i.val (Nat.succ_pos m))
    by_cases hstep : step < m
    · set b := (x ⟨step, hstep⟩).toNat
      have hstep_mul : (step + 1) * (m + 1) + m < (m + 1) * (m + 1) := by
        have h1 : (step + 1) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hstep
        have h2 : m * (m + 1) + (m + 1) = (m + 1) * (m + 1) := by ring
        omega
      by_cases hcb : cnt + b ≤ m
      · let j' : Fin ((m + 1) * (m + 1) + 1) := ⟨(step + 1) * (m + 1) + (cnt + b), by omega⟩
        have hstep' : j'.val / (m + 1) = step + 1 := by
          simp only [j', Nat.add_comm ((step + 1) * (m + 1)),
            Nat.add_mul_div_right _ _ (Nat.succ_pos m),
            Nat.div_eq_of_lt (by omega : cnt + b < m + 1), zero_add]
        have hcnt' : j'.val % (m + 1) = cnt + b := by
          simp only [j', Nat.add_comm ((step + 1) * (m + 1)), Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega : cnt + b < m + 1)]
        rw [Finset.sum_eq_single_of_mem j' (Finset.mem_univ _)]
        · have hedge : symDagEdge symFn x i.val j'.val = true :=
            (symDagEdge_eq_true_iff_of_div_lt symFn x hstep).mpr ⟨hcb, rfl⟩
          have hj'_lt : j'.val < (m + 1) * (m + 1) := by
            dsimp only [j']
            omega
          simp only [symDagMatrix, Matrix.of_apply, hi, hedge, and_self, ↓reduceIte, one_mul,
            symDagPathCount, hj'_lt, hstep', hcnt']
          congr 1
          rw [symDagSuffWt_step x hstep]
          omega
        · exact fun j _ hjne => hzero j <| by
            rw [Bool.eq_false_iff, ne_eq, symDagEdge_eq_true_iff_of_div_lt symFn x hstep]
            exact fun ⟨_, heq⟩ => hjne (Fin.ext heq)
      · rw [Finset.sum_eq_zero fun j _ => hzero j <| by
          rw [Bool.eq_false_iff, ne_eq, symDagEdge_eq_true_iff_of_div_lt symFn x hstep]
          exact fun ⟨hle, _⟩ => hcb hle]
        simp only [symDagPathCount, hi, ↓reduceIte, symDagVal]
        refine dite_eq_right ?_
        rw [symDagSuffWt_step x hstep]
        omega
    · have hstep_eq : i.val / (m + 1) = m := by
        have h1 : step * (m + 1) ≤ i.val := Nat.mul_comm step (m + 1) ▸ Nat.mul_div_le i.val (m + 1)
        have h2 : step < m + 1 := by nlinarith
        omega
      have hsuff_m : symDagSuffWt x m = 0 :=
        Finset.sum_eq_zero fun t _ => by simp only [show ¬ m ≤ t.val by omega, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem (Fin.last ((m + 1) * (m + 1))) (Finset.mem_univ _)]
      · have hedge : symDagEdge symFn x i.val ((m + 1) * (m + 1)) =
            symFn ⟨cnt, Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
          simp only [symDagEdge, show ¬ i.val / (m + 1) < m from hstep, ↓reduceDIte, ↓reduceIte]
          rfl
        have hcnt_le' : i.val % (m + 1) ≤ m := hcnt_le
        simp only [symDagMatrix, Matrix.of_apply, hi, Fin.val_last, hedge, true_and,
          symDagPathCount, lt_irrefl, ↓reduceIte, mul_one, symDagVal, hstep_eq, hsuff_m, add_zero,
          hcnt_le', ↓reduceDIte]
        rfl
      · exact fun j _ hjne => hzero j <| by
          have hne : j.val ≠ (m + 1) * (m + 1) := by
            simpa only [Fin.val_last] using Fin.val_ne_of_ne hjne
          simp only [symDagEdge, show ¬ i.val / (m + 1) < m from hstep, ↓reduceDIte, hne,
            ↓reduceIte]
  · have hi_eq : i = Fin.last ((m + 1) * (m + 1)) :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp hi))
    subst hi_eq
    rw [Pi.single_eq_same, Finset.sum_eq_zero fun j _ => by
      rw [symDagMatrix_strictUpper _ _ _ _ (Nat.lt_succ_iff.mp j.isLt), zero_mul], sub_zero]
    simp only [symDagPathCount, Fin.val_last, lt_irrefl, ↓reduceIte]

/-- **Layered counting-DAG embedding of symmetric Boolean functions into `detHessenberg`**: an
original self-contained `(m + 1) * (m + 1)` instantiation of `dagPathCount_eq_detHessenberg`
(illustrating the `⊕L`-hardness projection of [ChenRen2020], ECCC TR20-010, Appendix B.1,
Theorem 2.20, pp. 50–51) showing that every symmetric Boolean function on `m` bits (including
`MAJ_m` and `EMAJ_m`) equals `detHessenberg (symDagUpper symFn x)`. -/
theorem sym_eq_detHessenberg {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ =
      detHessenberg (symDagUpper symFn x) := by
  have hdag := dagPathCount_eq_detHessenberg (symDagMatrix symFn x)
    (symDagMatrix_strictUpper symFn x) (symDagPathCount symFn x)
    (one_sub_symDagMatrix_mulVec_pathCount symFn x)
  have hu_eq : (fun p : UpperIdx ((m + 1) * (m + 1)) =>
      decide (symDagMatrix symFn x p.val.1.castSucc p.val.2.succ = 1)) =
      symDagUpper symFn x := by
    funext ⟨⟨r, c⟩, _⟩
    simp only [symDagMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ, r.isLt, true_and,
      symDagUpper]
    cases symDagEdge symFn x r.val (c.val + 1) <;> decide
  have hsuff0 : symDagSuffWt x 0 = weight x := by
    rw [weight_eq_sum_toNat]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Nat.zero_le, ↓reduceIte]
  have hP0 : symDagPathCount symFn x 0 =
      if symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ then 1 else 0 := by
    simp only [symDagPathCount, Fin.val_zero, Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m),
      ↓reduceIte, Nat.zero_div, Nat.zero_mod, zero_add, hsuff0, symDagVal, weight_le_length x,
      ↓reduceDIte]
  rw [hu_eq, hP0] at hdag
  rw [detHessenberg, ← hdag]
  cases symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ <;> decide

/-! ### `(1/2 + γ)`-determinant-approximator to pointwise `ApproxSum` collapse -/

/-- **Unconditional `(1/2 + γ)`-determinant-approximator to pointwise `ε`-accurate `ApproxSum`
collapse** (self-contained finite-sample adaptation of [ChenRen2020], full version ECCC TR20-010,
Section 3, Lemma 3.1, pp. 22–23; also cited in [ChenLuLyuOliveira2021], ICALP 2021, Section 3,
p. 51:14, and ECCC TR21-040, Section 5.3, p. 34; using
`Cslib.Probability.PMF.exists_samples_avg_close` after [Hoeffding1963], Section 2, Theorem 2,
eq. (2.6)): if a Boolean function `C` on
`UpperIdx k → Bool` (`k ≥ 1`) agrees with `detHessenberg` on at least a `1 / 2 + γ` fraction
(`γ > 0`) of all `2 ^ (k * (k + 1) / 2)` matrices, then for every finite index type `X`, family
`M : X → (UpperIdx k → Bool)`, and `ε > 0`, `1 ≤ T` with
`2 * |X| * exp (-2 * T * (2 * γ * ε) ^ 2) < 1`, there exist `T` fixed randomizers
`rs : Fin T → RandPair k` and explicit scalars `c₀, c₁ : ℝ` with `|c₀| + T * |c₁| ≤ 1 / γ` such
that `G(x) = c₀ + ∑ t, c₁ * (C (randAct (rs t) (M x))).toNat` approximates `detHessenberg (M x)`
within `< ε` on every input `x : X`. Unlike [ChenRen2020], Lemma 3.1 (which assumes a `DCMD`
approximator and flips a random bit `r₀` under the `CMD → DCMD` projection), this version acts
directly on a `CMD` (`detHessenberg`) approximator via `randAct_bijective_fiber`. -/
theorem exists_approxSum_of_det_advantage {X : Type*} [Fintype X] {k : ℕ} (hk : 1 ≤ k)
    (C : (UpperIdx k → Bool) → Bool) {γ : ℝ} (hγ : 0 < γ)
    (hagree : (1 / 2 + γ) * (Fintype.card (UpperIdx k → Bool) : ℝ) ≤
      (#{u : UpperIdx k → Bool | C u = detHessenberg u} : ℝ))
    (M : X → (UpperIdx k → Bool))
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (hunion : 2 * (Fintype.card X : ℝ) * Real.exp (-2 * (T : ℝ) * (2 * γ * ε) ^ 2) < 1) :
    ∃ (rs : Fin T → RandPair k) (c₀ c₁ : ℝ),
      |c₀| + (T : ℝ) * |c₁| ≤ 1 / γ ∧
      ∀ x : X,
        |c₀ + (∑ t : Fin T, c₁ * ((C (randAct (rs t) (M x))).toNat : ℝ)) -
          ((detHessenberg (M x)).toNat : ℝ)| < ε := by
  classical
  set N_R : ℕ := Fintype.card (RandPair k)
  have hNR_pos : (0 : ℝ) < (N_R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set p₀ : ℝ := (#{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = true} : ℝ) / (N_R : ℝ)
  set p₁ : ℝ := (#{u : UpperIdx k → Bool | detHessenberg u = true ∧ C u = true} : ℝ) / (N_R : ℝ)
  have hgap : 2 * γ ≤ p₁ - p₀ := by
    have hsplit : #{u : UpperIdx k → Bool | C u = detHessenberg u} =
        #{u : UpperIdx k → Bool | detHessenberg u = true ∧ C u = true} +
        #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = false} := by
      rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun u =>
        C u = detHessenberg u) (fun u => detHessenberg u = true)]
      congr 1
      all_goals
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases detHessenberg u <;> cases C u <;> decide
    have hfalse_tot : #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = true} +
        #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = false} = N_R := by
      dsimp only [N_R]
      rw [← card_detHessenberg_eq hk false, ← Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun u => detHessenberg u = false) (fun u => C u = true)]
      simp only [Finset.filter_filter, Bool.not_eq_true]
    have htot_card : (Fintype.card (UpperIdx k → Bool) : ℝ) = 2 * (N_R : ℝ) := by
      exact_mod_cast (two_mul_card_randPair hk).symm
    have hsplitR : (#{u : UpperIdx k → Bool | C u = detHessenberg u} : ℝ) =
        (#{u : UpperIdx k → Bool | detHessenberg u = true ∧ C u = true} : ℝ) +
        (#{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = false} : ℝ) := by
      exact_mod_cast hsplit
    have hfalseR : (#{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = true} : ℝ) +
        (#{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = false} : ℝ) = (N_R : ℝ) := by
      exact_mod_cast hfalse_tot
    rw [htot_card, hsplitR] at hagree
    dsimp only [p₁, p₀]
    rw [← sub_div, le_div_iff₀ hNR_pos]
    linarith
  have hgap_pos : 0 < p₁ - p₀ := by linarith
  have hp0_nn : 0 ≤ p₀ := by positivity
  have hp0_le1 : p₀ ≤ 1 := by
    dsimp only [p₀, N_R]
    rw [div_le_one hNR_pos]
    have hsub : #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = true} ≤
        #{u : UpperIdx k → Bool | detHessenberg u = false} :=
      Finset.card_le_card fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
    exact_mod_cast hsub.trans_eq (card_detHessenberg_eq hk false)
  have hmean (x : X) :
      (#{r : RandPair k | C (randAct r (M x)) = true} : ℝ) / (N_R : ℝ) =
        if detHessenberg (M x) then p₁ else p₀ := by
    rw [card_randAct_eq_card_fiber hk C (M x)]
    cases detHessenberg (M x) <;> rfl
  have hunion' : 2 * (Fintype.card X : ℝ) *
      Real.exp (-2 * (T : ℝ) * ((p₁ - p₀) * ε) ^ 2) < 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans_lt hunion
    have hsq : (2 * γ * ε) ^ 2 ≤ ((p₁ - p₀) * ε) ^ 2 := by gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  obtain ⟨rs, hrs⟩ := Cslib.Probability.PMF.exists_samples_avg_close
    (fun x r => C (randAct r (M x))) hT (mul_pos hgap_pos hε).le hunion'
  let c₀ : ℝ := -p₀ / (p₁ - p₀)
  let c₁ : ℝ := 1 / ((T : ℝ) * (p₁ - p₀))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨rs, c₀, c₁, ?_, fun x => ?_⟩
  · have hc₀ : |c₀| = p₀ / (p₁ - p₀) := by
      rw [abs_div, abs_neg, abs_of_nonneg hp0_nn, abs_of_pos hgap_pos]
    have hc₁ : (T : ℝ) * |c₁| = 1 / (p₁ - p₀) := by
      dsimp only [c₁]
      rw [abs_of_pos (by positivity)]
      field_simp [hT_pos.ne', hgap_pos.ne']
    rw [hc₀, hc₁, ← add_div]
    calc (p₀ + 1) / (p₁ - p₀) ≤ 2 / (p₁ - p₀) := by
          gcongr
          linarith
      _ ≤ 2 / (2 * γ) := by gcongr
      _ = 1 / γ := by field_simp [hγ.ne']
  · have hx := hrs x
    rw [hmean x] at hx
    have hsum_eq : c₀ + (∑ t : Fin T, c₁ * ((C (randAct (rs t) (M x))).toNat : ℝ)) -
        ((detHessenberg (M x)).toNat : ℝ) =
        ((∑ t : Fin T, ((C (randAct (rs t) (M x))).toNat : ℝ)) / (T : ℝ) -
          (if detHessenberg (M x) then p₁ else p₀)) / (p₁ - p₀) := by
      rw [← Finset.mul_sum]
      dsimp only [c₀, c₁]
      cases detHessenberg (M x) <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
          Bool.false_eq_true, ↓reduceIte] <;>
        field_simp [hT_pos.ne', hgap_pos.ne'] <;> ring
    rw [hsum_eq, abs_div, abs_of_pos hgap_pos, div_lt_iff₀ hgap_pos]
    simpa only [mul_comm ε (p₁ - p₀)] using hx

end Cslib.Circuits.Boolean
