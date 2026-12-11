/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Tactic.FinIndex
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ishai–Kushilevitz Determinant Randomization & Hoeffding `ApproxSum` Collapse

This module formalizes the Ishai–Kushilevitz randomizing-polynomial machinery for `𝔽₂`
determinants ([IshaiKushilevitz2002]) and its finite-sample Hoeffding collapse from an
average-case determinant approximator to a pointwise `ApproxSum` ([Hoeffding1963], [ChenRen2020],
[ChenLuLyuOliveira2021]):

* **Perfect fiber randomization (`IsHessenberg`, `detHessenberg`, `randAct`,
  `randAct_bijective_fiber`, `card_detHessenberg_eq`)**: unit upper-triangular `L ∈ U_k(𝔽₂)` and
  column-shift `R_v` (`v ∈ 𝔽₂^{k-1}`) act freely and transitively on each determinant fiber of
  `k × k` binary upper-Hessenberg unit-subdiagonal matrices (`k ≥ 1`).
* **Layered counting-DAG embedding (`dagPathCount_eq_detHessenberg`, `sym_eq_detHessenberg`)**:
  every symmetric Boolean function on `m` bits (including `MAJ_m` and `EMAJ_m`) equals
  `detHessenberg (symDagUpper symFn x)` for a layered DAG of dimension `(m + 1) * (m + 1)` whose
  upper-triangular entries are constants or single literals (`x i`, `!x i`).
* **Hoeffding collapse (`sum_exp_sub_mean_le`, `card_abs_avg_sub_mean_ge_le`,
  `exists_samples_avg_close`, `exists_approxSum_of_det_advantage`)**: any `(1 / 2 + γ)`-approximator
  `C` for `detHessenberg k` yields a pointwise `ε`-accurate real linear combination (`ApproxSum`) of
  `T` randomized copies of `C` with `L₁`-norm at most `1 / γ`.

## Main definitions

* `Cslib.Circuits.Boolean.IsHessenberg`, `Cslib.Circuits.Boolean.UpperIdx`,
  `Cslib.Circuits.Boolean.hessenbergOfUpper`, `Cslib.Circuits.Boolean.detHessenberg`
* `Cslib.Circuits.Boolean.RandPair`, `Cslib.Circuits.Boolean.randActMat`,
  `Cslib.Circuits.Boolean.randAct`
* `Cslib.Circuits.Boolean.symDagEdge`, `Cslib.Circuits.Boolean.symDagUpper`,
  `Cslib.Circuits.Boolean.symDagMatrix`, `Cslib.Circuits.Boolean.symDagPathCount`

## Main results

* `Cslib.Circuits.Boolean.randActMat_injective`, `Cslib.Circuits.Boolean.card_detHessenberg_eq`,
  `Cslib.Circuits.Boolean.randAct_bijective_fiber`
* `Cslib.Circuits.Boolean.dagPathCount_eq_detHessenberg`,
  `Cslib.Circuits.Boolean.sym_eq_detHessenberg`
* `Cslib.Circuits.Boolean.exists_samples_avg_close`,
  `Cslib.Circuits.Boolean.exists_approxSum_of_det_advantage`

## References

* [L. Chen, H. Ren, *Strong Average-Case Circuit Lower Bounds from Non-trivial Derandomization*,
  STOC 2020][ChenRen2020]
* [L. Chen, Z. Lu, X. Lyu, I. C. Oliveira, *Majority vs. Approximate Linear Sum and Average-Case
  Complexity Below NC¹*, ICALP 2021][ChenLuLyuOliveira2021]
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963]
* [Y. Ishai, E. Kushilevitz, *Perfect Constant-Round Secure Computation via Perfect Randomizing
  Polynomials*, ICALP 2002][IshaiKushilevitz2002]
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

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hessenbergOfUpper_upperOfMatrix {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hA : IsHessenberg A) :
    hessenbergOfUpper (upperOfMatrix A) = A := by
  ext i j
  simp only [hessenbergOfUpper, upperOfMatrix, Matrix.of_apply]
  by_cases hle : i.val ≤ j.val
  · rw [dite_eq_left hle]
    rcases zmod2_eq_zero_or_one (A i j) with h | h <;> simp [h]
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

theorem isHessenberg_unitUpper_mul {k : ℕ} (ℓ : StrictUpperIdx k → Bool)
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

/-- Left multiplication by `unitUpperMat ℓ` is determined uniquely by columns `j < k - 1` of
`unitUpperMat ℓ * A` for any Hessenberg matrix `A`. -/
theorem unitUpperMat_mul_eq_imp {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : IsHessenberg A)
    {ℓ₁ ℓ₂ : StrictUpperIdx k → Bool}
    (hcol : ∀ i j : Fin k, j.val < k - 1 →
      (unitUpperMat ℓ₁ * A) i j = (unitUpperMat ℓ₂ * A) i j) :
    ℓ₁ = ℓ₂ := by
  suffices hall : ∀ m : ℕ, ∀ (hm : m < k) (i : Fin k) (him : i.val < m),
      ℓ₁ ⟨(i, ⟨m, hm⟩), him⟩ = ℓ₂ ⟨(i, ⟨m, hm⟩), him⟩ by
    funext ⟨⟨i, m⟩, him⟩
    exact hall m.val m.isLt i him
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm i him
    have hm1 : m - 1 < k := by omega
    have hEq := hcol i ⟨m - 1, hm1⟩ (by dsimp only; omega)
    simp only [Matrix.mul_apply] at hEq
    have hsplit (ℓ : StrictUpperIdx k → Bool) :
        ∑ r : Fin k, unitUpperMat ℓ i r * A r ⟨m - 1, hm1⟩ =
          unitUpperMat ℓ i ⟨m, hm⟩ +
            ∑ r ∈ Finset.univ.erase ⟨m, hm⟩, unitUpperMat ℓ i r * A r ⟨m - 1, hm1⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, hm⟩),
        hA.2 ⟨m, hm⟩ ⟨m - 1, hm1⟩ (by dsimp only; omega), mul_one]
    rw [hsplit ℓ₁, hsplit ℓ₂] at hEq
    have hrest :
        ∑ r ∈ Finset.univ.erase ⟨m, hm⟩, unitUpperMat ℓ₁ i r * A r ⟨m - 1, hm1⟩ =
        ∑ r ∈ Finset.univ.erase ⟨m, hm⟩, unitUpperMat ℓ₂ i r * A r ⟨m - 1, hm1⟩ := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≠ ⟨m, hm⟩ := (Finset.mem_erase.mp hr).1
      by_cases hgt : m < r.val
      · rw [hA.1 r ⟨m - 1, hm1⟩ (by dsimp only; omega), mul_zero, mul_zero]
      · have hrlt : r.val < m := by
          have : r.val ≠ m := fun h => hrm (Fin.ext h)
          omega
        by_cases hir : i = r
        · subst hir
          simp only [unitUpperMat, Matrix.of_apply, ↓reduceIte]
        · by_cases hilt : i.val < r.val
          · simp only [unitUpperMat, Matrix.of_apply, hir, hilt, ↓reduceIte, ↓reduceDIte]
            rw [ih r.val hrlt r.isLt i hilt]
          · simp only [unitUpperMat, Matrix.of_apply, hir, hilt, ↓reduceIte, ↓reduceDIte]
    rw [hrest] at hEq
    have hu := add_right_cancel hEq
    have hne : i ≠ ⟨m, hm⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp only [unitUpperMat, Matrix.of_apply, hne, him, ↓reduceIte, ↓reduceDIte] at hu
    cases h1 : ℓ₁ ⟨(i, ⟨m, hm⟩), him⟩ <;> cases h2 : ℓ₂ ⟨(i, ⟨m, hm⟩), him⟩ <;>
      simp only [h1, h2, ↓reduceIte] at hu ⊢
    · exact absurd hu (by decide)
    · exact absurd hu (by decide)

/-- Right multiplication by `colShiftMat v` is injective on any Hessenberg matrix `B`. -/
theorem mul_colShiftMat_injective {k : ℕ} {B : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hB : IsHessenberg B) :
    Function.Injective (fun v : Fin (k - 1) → Bool => B * colShiftMat v) := by
  intro v₁ v₂ heq
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · funext j
    exact j.elim0
  · set last : Fin k := ⟨k - 1, by omega⟩
    have hlast : ∀ i : Fin k, (B * colShiftMat v₁) i last = (B * colShiftMat v₂) i last :=
      fun i => congrFun (congrFun heq i) last
    suffices hdown : ∀ d : ℕ, ∀ (hd : d < k - 1),
        v₁ ⟨k - 2 - d, by omega⟩ = v₂ ⟨k - 2 - d, by omega⟩ by
      funext j
      have hstep := hdown (k - 2 - j.val) (by omega)
      have hidx : (⟨k - 2 - (k - 2 - j.val), by omega⟩ : Fin (k - 1)) = j :=
        Fin.ext (by dsimp only; omega)
      rwa [hidx] at hstep
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      set row : Fin k := ⟨k - 1 - d, by omega⟩
      set col : Fin k := ⟨k - 2 - d, by omega⟩
      have hEq := hlast row
      simp only [Matrix.mul_apply] at hEq
      have hcol_lt : col.val < k - 1 := by dsimp only [col]; omega
      have hsplit (v : Fin (k - 1) → Bool) :
          ∑ m : Fin k, B row m * colShiftMat v m last =
            (if v ⟨col.val, hcol_lt⟩ then 1 else 0) +
              ∑ m ∈ Finset.univ.erase col, B row m * colShiftMat v m last := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col),
          hB.2 row col (by dsimp only [row, col]; omega), one_mul]
        have h2 : col ≠ last := fun h => by
          have := congrArg Fin.val h
          dsimp only [col, last] at this
          omega
        have h3 : last.val = k - 1 ∧ col.val < k - 1 := ⟨rfl, hcol_lt⟩
        simp only [colShiftMat, Matrix.of_apply, h2, h3, ↓reduceIte, and_self, ↓reduceDIte]
      rw [hsplit v₁, hsplit v₂] at hEq
      have hrest :
          ∑ m ∈ Finset.univ.erase col, B row m * colShiftMat v₁ m last =
          ∑ m ∈ Finset.univ.erase col, B row m * colShiftMat v₂ m last := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hne : m ≠ col := (Finset.mem_erase.mp hm).1
        by_cases hmlt : m.val < col.val
        · rw [hB.1 row m (by dsimp only [row, col] at hmlt ⊢; omega), zero_mul, zero_mul]
        · by_cases hmlast : m = last
          · subst hmlast
            simp only [colShiftMat, Matrix.of_apply, ↓reduceIte]
          · have hm_lt : m.val < k - 1 := by
              have : m.val ≠ k - 1 := fun h => hmlast (Fin.ext h)
              omega
            have hcond : last.val = k - 1 ∧ m.val < k - 1 := ⟨rfl, hm_lt⟩
            have hd' : k - 2 - m.val < d := by
              have : m.val ≠ k - 2 - d := fun h => hne (Fin.ext h)
              dsimp only [col] at hmlt
              omega
            have hih := ih (k - 2 - m.val) hd' (by omega)
            have hidx : (⟨k - 2 - (k - 2 - m.val), by omega⟩ : Fin (k - 1)) = ⟨m.val, hm_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx] at hih
            simp only [colShiftMat, Matrix.of_apply, hmlast, hcond, ↓reduceIte, hih]
      rw [hrest] at hEq
      have hu := add_right_cancel hEq
      have hce : (⟨col.val, hcol_lt⟩ : Fin (k - 1)) = ⟨k - 2 - d, by omega⟩ := Fin.ext rfl
      rw [hce] at hu
      cases h1 : v₁ ⟨k - 2 - d, by omega⟩ <;> cases h2 : v₂ ⟨k - 2 - d, by omega⟩ <;>
        simp only [h1, h2, ↓reduceIte] at hu ⊢
      · exact absurd hu (by decide)
      · exact absurd hu (by decide)

/-- **Freeness (injectivity) of the `U_k × 𝔽₂^{k-1}` action** on any Hessenberg matrix `A`. -/
theorem randActMat_injective {k : ℕ} {A : Matrix (Fin k) (Fin k) (ZMod 2)} (hA : IsHessenberg A) :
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
@[expose] def canonicalHessenbergZero (k : ℕ) : UpperIdx k → Bool := fun _ => false

/-- Canonical unit-determinant Hessenberg matrix `C₁` (cyclic permutation matrix: `1` at
`(0, k - 1)` and on subdiagonal `(i + 1, i)`). -/
@[expose] def canonicalHessenbergOne (k : ℕ) : UpperIdx k → Bool :=
  fun p => decide (p.val.1.val = 0 ∧ p.val.2.val = k - 1)

theorem detHessenberg_canonicalZero {k : ℕ} (hk : 1 ≤ k) :
    detHessenberg (canonicalHessenbergZero k) = false := by
  simp only [detHessenberg, decide_eq_false_iff_not]
  have hcol : ∀ i : Fin k,
      hessenbergOfUpper (canonicalHessenbergZero k) i ⟨k - 1, by omega⟩ = 0 := fun i => by
    have hle : i.val ≤ k - 1 := by omega
    simp only [hessenbergOfUpper, canonicalHessenbergZero, Matrix.of_apply, hle, ↓reduceDIte,
      Bool.false_eq_true, ↓reduceIte]
  rw [Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ hcol]
  decide

theorem detHessenberg_canonicalOne {k : ℕ} (hk : 1 ≤ k) :
    detHessenberg (canonicalHessenbergOne k) = true := by
  simp only [detHessenberg, decide_eq_true_eq]
  let σ : Equiv.Perm (Fin k) :=
    { toFun := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩
      left_inv := fun j => Fin.ext (by
        dsimp only
        by_cases hj : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hj, show j.val + 1 + k - 1 = j.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · rw [show j.val + 1 = k by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          omega)
      right_inv := fun i => Fin.ext (by
        dsimp only
        by_cases hi : i.val = 0
        · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
            show k - 1 + 1 = k by omega, Nat.mod_self]
        · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < k), show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]) }
  have hσ_eq (i j : Fin k) : (i = σ j) ↔ (i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val = k - 1)) := by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [σ, Equiv.coe_fn_mk] at hv
      by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hj] at hv
        exact Or.inl hv
      · rw [show j.val + 1 = k by omega, Nat.mod_self] at hv
        exact Or.inr ⟨hv, by omega⟩
    · rintro (h | ⟨hi0, hjk⟩)
      · exact Fin.ext (by simp only [σ, Equiv.coe_fn_mk]; rw [← h, Nat.mod_eq_of_lt i.isLt])
      · exact Fin.ext (by
          simp only [σ, Equiv.coe_fn_mk]
          rw [show j.val + 1 = k by omega, Nat.mod_self, hi0])
  have hmat : hessenbergOfUpper (canonicalHessenbergOne k) =
      (1 : Matrix (Fin k) (Fin k) (ZMod 2)).submatrix id σ := by
    ext i j
    simp only [hessenbergOfUpper, canonicalHessenbergOne, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    by_cases hle : i.val ≤ j.val
    · rw [dite_eq_left hle]
      by_cases hc : i.val = 0 ∧ j.val = k - 1
      · simp only [hc, and_self, decide_true, ↓reduceIte]
        rw [ite_eq_left ((hσ_eq i j).mpr (Or.inr hc))]
      · have hne : i ≠ σ j := fun h => by
          rcases (hσ_eq i j).mp h with h1 | h2
          · omega
          · exact hc h2
        simp only [hc, decide_false, Bool.false_eq_true, hne, ↓reduceIte]
    · by_cases heq : i.val = j.val + 1
      · rw [dite_eq_right hle, ite_eq_left heq, ite_eq_left ((hσ_eq i j).mpr (Or.inl heq))]
      · have hne : i ≠ σ j := fun h => by
          rcases (hσ_eq i j).mp h with h1 | h2
          · exact heq h1
          · omega
        rw [dite_eq_right hle, ite_eq_right heq, ite_eq_right hne]
  rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Exact Ishai–Kushilevitz fiber cardinality (`card_detHessenberg_eq`)**: for every `k ≥ 1`,
exactly half of all `2 ^ (k * (k + 1) / 2)` upper-Hessenberg unit-subdiagonal binary matrices have
determinant `0` and half have determinant `1`. -/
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

/-- **Perfect uniformity of Ishai–Kushilevitz determinant randomization**: for every `k ≥ 1` and
every `u : UpperIdx k → Bool`, the map `r ↦ randAct r u` is a bijection from `RandPair k` onto the
determinant fiber `{v | detHessenberg v = detHessenberg u}`. -/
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

/-- For any strictly upper-triangular `(k + 1) × (k + 1)` DAG adjacency matrix `E` over `ZMod 2`
and any path-count vector `P` satisfying `(1 - E) *ᵥ P = Pi.single (Fin.last k) 1`, the source
value `P 0` equals the determinant of the `k × k` Hessenberg matrix
`M r c = (1 - E) r.castSucc c.succ`. -/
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
        rcases zmod2_eq_zero_or_one (E r.castSucc c.succ) with hv | hv <;> simp [hv]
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
@[expose] def symDagMatrix {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    Matrix (Fin ((m + 1) * (m + 1) + 1)) (Fin ((m + 1) * (m + 1) + 1)) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val < (m + 1) * (m + 1) ∧ symDagEdge symFn x i.val j.val then 1 else 0

/-- Suffix Hamming weight of `x : BitString m` from coordinate `s` onward. -/
@[expose] def symDagSuffWt {m : ℕ} (x : BitString m) (s : ℕ) : ℕ :=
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

/-- Path-count vector on the layered counting DAG for `symFn` and `x`. -/
@[expose] def symDagPathCount {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m) :
    Fin ((m + 1) * (m + 1) + 1) → ZMod 2 := fun i =>
  if i.val < (m + 1) * (m + 1) then
    let step := i.val / (m + 1)
    let cnt := i.val % (m + 1)
    if htot : cnt + symDagSuffWt x step ≤ m then
      if symFn ⟨cnt + symDagSuffWt x step, Nat.lt_succ_of_le htot⟩ then 1 else 0
    else 0
  else 1

/-- `symDagMatrix` is strictly upper-triangular. -/
theorem symDagMatrix_strictUpper {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m)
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
theorem symDagEdge_eq_true_iff_of_div_lt {m : ℕ} (symFn : Fin (m + 1) → Bool) (x : BitString m)
    {r tgt : ℕ} (hstep : r / (m + 1) < m) :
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
theorem one_sub_symDagMatrix_mulVec_pathCount {m : ℕ} (symFn : Fin (m + 1) → Bool)
    (x : BitString m) :
    (1 - symDagMatrix symFn x) *ᵥ symDagPathCount symFn x =
      Pi.single (Fin.last ((m + 1) * (m + 1))) 1 := by
  let k := (m + 1) * (m + 1)
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.val < k
  · have hne_last : i ≠ Fin.last k := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_last] at this
      omega
    rw [Pi.single_eq_of_ne hne_last]
    have hsub : ∑ j : Fin (k + 1), (1 - symDagMatrix symFn x) i j * symDagPathCount symFn x j =
        symDagPathCount symFn x i -
          ∑ j : Fin (k + 1), symDagMatrix symFn x i j * symDagPathCount symFn x j := by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsub, sub_eq_zero]
    let step := i.val / (m + 1)
    let cnt := i.val % (m + 1)
    have hcnt_le : cnt ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt i.val (Nat.succ_pos m))
    by_cases hstep : step < m
    · let b := (x ⟨step, hstep⟩).toNat
      have hstep_mul : (step + 1) * (m + 1) + m < k := by
        have h1 : (step + 1) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ hstep
        have h2 : m * (m + 1) + (m + 1) = k := by dsimp only [k]; ring
        omega
      by_cases hcb : cnt + b ≤ m
      · let j' : Fin (k + 1) := ⟨(step + 1) * (m + 1) + (cnt + b), by omega⟩
        have hstep' : j'.val / (m + 1) = step + 1 := by
          dsimp only [j']
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos m),
            Nat.div_eq_of_lt (by omega : cnt + b < m + 1), zero_add]
        have hcnt' : j'.val % (m + 1) = cnt + b := by
          dsimp only [j']
          rw [Nat.add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega : cnt + b < m + 1)]
        have hsum_j' : ∑ j : Fin (k + 1), symDagMatrix symFn x i j * symDagPathCount symFn x j =
            symDagPathCount symFn x j' := by
          rw [Finset.sum_eq_single j']
          · have hedge : symDagEdge symFn x i.val j'.val = true :=
              (symDagEdge_eq_true_iff_of_div_lt symFn x hstep).mpr ⟨hcb, rfl⟩
            simp only [symDagMatrix, Matrix.of_apply, show i.val < (m + 1) * (m + 1) from hi,
              hedge, and_self, ↓reduceIte, one_mul]
          · intro j _ hjne
            have hedge : symDagEdge symFn x i.val j.val = false := by
              rw [Bool.eq_false_iff, ne_eq, symDagEdge_eq_true_iff_of_div_lt symFn x hstep]
              exact fun ⟨_, heq⟩ => hjne (Fin.ext heq)
            simp only [symDagMatrix, Matrix.of_apply, show i.val < (m + 1) * (m + 1) from hi,
              hedge, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul]
          · intro h
            exact absurd (Finset.mem_univ j') h
        rw [hsum_j']
        have hj'_lt : j'.val < (m + 1) * (m + 1) := by dsimp only [j']; omega
        have hwt : cnt + symDagSuffWt x step = (cnt + b) + symDagSuffWt x (step + 1) := by
          rw [symDagSuffWt_step x hstep]
          dsimp only [b]
          omega
        simp only [symDagPathCount, show i.val < (m + 1) * (m + 1) from hi, hj'_lt, ↓reduceIte,
          hstep', hcnt']
        change (if htot : cnt + symDagSuffWt x step ≤ m then
            if symFn ⟨cnt + symDagSuffWt x step, Nat.lt_succ_of_le htot⟩ then (1 : ZMod 2) else 0
          else 0) = _
        simp only [hwt]
      · have hsum0 : ∑ j : Fin (k + 1), symDagMatrix symFn x i j * symDagPathCount symFn x j = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hedge : symDagEdge symFn x i.val j.val = false := by
              rw [Bool.eq_false_iff, ne_eq, symDagEdge_eq_true_iff_of_div_lt symFn x hstep]
              exact fun ⟨hle, _⟩ => hcb hle
            simp only [symDagMatrix, Matrix.of_apply, show i.val < (m + 1) * (m + 1) from hi,
              hedge, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul]
        rw [hsum0]
        have hgt : ¬ cnt + symDagSuffWt x step ≤ m := by
          rw [symDagSuffWt_step x hstep]
          dsimp only [b] at hcb
          omega
        simp only [symDagPathCount, show i.val < (m + 1) * (m + 1) from hi, ↓reduceIte]
        change (if htot : cnt + symDagSuffWt x step ≤ m then _ else 0) = 0
        rw [dite_eq_right hgt]
    · have hstep_eq : step = m := by
        have h1 : step * (m + 1) ≤ i.val := by
          rw [mul_comm]
          exact Nat.mul_div_le i.val (m + 1)
        have h2 : step < m + 1 := by
          have hik : i.val < (m + 1) * (m + 1) := hi
          nlinarith
        omega
      have hsuff_m : symDagSuffWt x m = 0 :=
        Finset.sum_eq_zero fun t _ => by simp only [show ¬ m ≤ t.val by omega, ↓reduceIte]
      have hsum_last : ∑ j : Fin (k + 1), symDagMatrix symFn x i j * symDagPathCount symFn x j =
          if symFn ⟨cnt, Nat.mod_lt _ (Nat.succ_pos m)⟩ then 1 else 0 := by
        rw [Finset.sum_eq_single (Fin.last k)]
        · have hedge : symDagEdge symFn x i.val ((m + 1) * (m + 1)) =
              symFn ⟨cnt, Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
            simp only [symDagEdge, show ¬ i.val / (m + 1) < m from hstep, ↓reduceDIte, ↓reduceIte]
            rfl
          simp only [symDagMatrix, Matrix.of_apply, show i.val < (m + 1) * (m + 1) from hi,
            Fin.val_last, k, hedge, true_and, symDagPathCount, lt_irrefl, ↓reduceIte, mul_one]
        · intro j _ hjne
          have hne : j.val ≠ (m + 1) * (m + 1) := fun h => hjne (Fin.ext h)
          have hedge : symDagEdge symFn x i.val j.val = false := by
            simp only [symDagEdge, show ¬ i.val / (m + 1) < m from hstep, ↓reduceDIte,
              hne, ↓reduceIte]
          simp only [symDagMatrix, Matrix.of_apply, show i.val < (m + 1) * (m + 1) from hi,
            hedge, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum_last]
      simp only [symDagPathCount, show i.val < (m + 1) * (m + 1) from hi, ↓reduceIte]
      have htot : cnt + symDagSuffWt x step ≤ m := by
        rw [hstep_eq, hsuff_m, add_zero]
        exact hcnt_le
      change (if h : cnt + symDagSuffWt x step ≤ m then
          if symFn ⟨cnt + symDagSuffWt x step, Nat.lt_succ_of_le h⟩ then (1 : ZMod 2) else 0
        else 0) = _
      rw [dite_eq_left htot]
      have hfin : (⟨cnt + symDagSuffWt x step, Nat.lt_succ_of_le htot⟩ : Fin (m + 1)) =
          ⟨cnt, Nat.mod_lt _ (Nat.succ_pos m)⟩ :=
        Fin.ext (by dsimp only; rw [hstep_eq, hsuff_m, add_zero])
      rw [hfin]
  · have hi_eq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hi_eq
    rw [Pi.single_eq_same, Finset.sum_eq_single (Fin.last k)]
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, symDagMatrix_strictUpper _ _ _ _ le_rfl,
        sub_zero, one_mul, symDagPathCount, Fin.val_last, k, lt_irrefl, ↓reduceIte]
    · intro j _ hjne
      have hle : j.val ≤ (Fin.last k).val := by simp only [Fin.val_last]; omega
      simp only [Matrix.sub_apply, Matrix.one_apply, hjne.symm, ↓reduceIte,
        symDagMatrix_strictUpper _ _ _ _ hle, sub_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Every symmetric Boolean function on `m` bits (including `MAJ_m` and `EMAJ_m`) equals
`detHessenberg (symDagUpper symFn x)`** ([IshaiKushilevitz2002]). -/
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
  have h0lt : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
  have h0w : 0 + symDagSuffWt x 0 ≤ m := by
    rw [zero_add, hsuff0]
    exact weight_le_length x
  have hP0 : symDagPathCount symFn x 0 =
      if symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ then 1 else 0 := by
    simp only [symDagPathCount, Fin.val_zero, h0lt, ↓reduceIte, Nat.zero_div, Nat.zero_mod, h0w,
      ↓reduceDIte]
    have hfn : symFn ⟨0 + symDagSuffWt x 0, Nat.lt_succ_of_le h0w⟩ =
        symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ :=
      congrArg symFn (Fin.ext (by dsimp only; rw [zero_add, hsuff0]))
    rw [hfn]
  rw [hu_eq, hP0] at hdag
  rw [detHessenberg, ← hdag]
  cases symFn ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ <;> decide

/-! ### Finite-sample Hoeffding union bound & `(1/2 + γ)`-det to `ApproxSum` collapse -/

/-- **Finite-sample Hoeffding MGF bound** ([Hoeffding1963]): for any Boolean predicate
`f : Ω → Bool` on a nonempty finite space `Ω` with mean `p = #{r | f r = true} / |Ω|`, the `T`-fold
i.i.d. sum satisfies
`∑ rs, exp (s * (∑ t, (f (rs t)).toNat - T * p)) ≤ |Ω| ^ T * exp (T * s ^ 2 / 8)`. -/
theorem sum_exp_sub_mean_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Bool) (T : ℕ) (s : ℝ) :
    let p : ℝ := (#{r : Ω | f r = true} : ℝ) / (Fintype.card Ω : ℝ)
    ∑ rs : Fin T → Ω, Real.exp (s * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)) ≤
      (Fintype.card Ω : ℝ) ^ T * Real.exp ((T : ℝ) * s ^ 2 / 8) := by
  classical
  intro p
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hΩ_pos]
    exact_mod_cast (Finset.card_filter_le (univ : Finset Ω) _).trans_eq Finset.card_univ
  have hone : ∑ r : Ω, Real.exp (s * (((f r).toNat : ℝ) - p)) ≤
      (Fintype.card Ω : ℝ) * Real.exp (s ^ 2 / 8) := by
    have hsplit : ∑ r : Ω, Real.exp (s * (((f r).toNat : ℝ) - p)) =
        (#{r : Ω | f r = true} : ℝ) * Real.exp (s * (1 - p)) +
        (#{r : Ω | f r ≠ true} : ℝ) * Real.exp (-s * p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset Ω) (fun r => f r = true)]
      congr 1
      · calc ∑ r with f r = true, Real.exp (s * (((f r).toNat : ℝ) - p))
            = ∑ _r with f _r = true, Real.exp (s * (1 - p)) :=
              Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]; simp
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      · calc ∑ r with ¬ f r = true, Real.exp (s * (((f r).toNat : ℝ) - p))
            = ∑ _r with ¬ f _r = true, Real.exp (-s * p) :=
              Finset.sum_congr rfl fun r hr => by
                rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hr).2, Bool.toNat_false,
                  Nat.cast_zero, zero_sub, mul_neg, neg_mul]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcomp : (#{r : Ω | f r ≠ true} : ℝ) = (Fintype.card Ω : ℝ) * (1 - p) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω))
        (fun r => f r = true)
      rw [Finset.card_univ] at htot
      have htotR : (#{r : Ω | f r = true} : ℝ) + (#{r : Ω | f r ≠ true} : ℝ) =
          (Fintype.card Ω : ℝ) := by exact_mod_cast htot
      dsimp only [p]
      field_simp [hΩ_pos.ne']
      linarith
    have htrue : (#{r : Ω | f r = true} : ℝ) = (Fintype.card Ω : ℝ) * p := by
      dsimp only [p]
      field_simp [hΩ_pos.ne']
    rw [hsplit, htrue, hcomp]
    have hrew : (Fintype.card Ω : ℝ) * p * Real.exp (s * (1 - p)) +
        (Fintype.card Ω : ℝ) * (1 - p) * Real.exp (-s * p) =
        (Fintype.card Ω : ℝ) * ((1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p))) := by
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (Cslib.one_sub_mul_exp_add_mul_exp_le hp0 hp1 s) hΩ_pos.le
  have hprod_eq :
      ∑ rs : Fin T → Ω, Real.exp (s * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)) =
        (∑ r : Ω, Real.exp (s * (((f r).toNat : ℝ) - p))) ^ T := by
    have hfactor : ∀ rs : Fin T → Ω,
        Real.exp (s * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)) =
          ∏ t : Fin T, Real.exp (s * (((f (rs t)).toNat : ℝ) - p)) := fun rs => by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun rs _ => hfactor rs,
      ← Fintype.prod_sum (fun (_ : Fin T) (r : Ω) =>
        Real.exp (s * (((f r).toNat : ℝ) - p))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_eq]
  calc (∑ r : Ω, Real.exp (s * (((f r).toNat : ℝ) - p))) ^ T
      ≤ ((Fintype.card Ω : ℝ) * Real.exp (s ^ 2 / 8)) ^ T :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hone T
    _ = (Fintype.card Ω : ℝ) ^ T * Real.exp ((T : ℝ) * s ^ 2 / 8) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 2
        ring

/-- **Finite-sample two-sided Hoeffding tail bound** ([Hoeffding1963]): the number of `T`-tuples
whose empirical average of `f : Ω → Bool` deviates from the true mean `p` by at least `δ > 0` is
at most `2 * |Ω| ^ T * exp (-2 * T * δ ^ 2)`. -/
theorem card_abs_avg_sub_mean_ge_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Bool) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    let p : ℝ := (#{r : Ω | f r = true} : ℝ) / (Fintype.card Ω : ℝ)
    (#{rs : Fin T → Ω | δ ≤ |(∑ t : Fin T, ((f (rs t)).toNat : ℝ)) / (T : ℝ) - p|} : ℝ) ≤
      2 * (Fintype.card Ω : ℝ) ^ T * Real.exp (-2 * (T : ℝ) * δ ^ 2) := by
  classical
  intro p
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let S_all : Finset (Fin T → Ω) := Finset.univ.filter fun rs =>
    δ ≤ |(∑ t : Fin T, ((f (rs t)).toNat : ℝ)) / (T : ℝ) - p|
  let S_side (σ : ℝ) : Finset (Fin T → Ω) := Finset.univ.filter fun rs =>
    (T : ℝ) * δ ≤ σ * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)
  have hone_side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ((S_side σ).card : ℝ) ≤ (Fintype.card Ω : ℝ) ^ T * Real.exp (-2 * (T : ℝ) * δ ^ 2) := by
    set s : ℝ := 4 * δ * σ
    have hs2 : s ^ 2 = 16 * δ ^ 2 := by
      rcases hσ with rfl | rfl <;> dsimp only [s] <;> ring
    have hmarkov : ((S_side σ).card : ℝ) * Real.exp (4 * (T : ℝ) * δ ^ 2) ≤
        ∑ rs : Fin T → Ω,
          Real.exp (s * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)) := by
      calc ((S_side σ).card : ℝ) * Real.exp (4 * (T : ℝ) * δ ^ 2)
          = ∑ _rs ∈ S_side σ, Real.exp (4 * (T : ℝ) * δ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ rs ∈ S_side σ,
            Real.exp (s * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)) := by
          refine Finset.sum_le_sum fun rs hrs => Real.exp_le_exp.mpr ?_
          have hge := (Finset.mem_filter.mp hrs).2
          have heq : s * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p) =
              4 * δ * (σ * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p)) := by
            dsimp only [s]
            ring
          rw [heq]
          have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 4 * δ)
          linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.exp_pos _).le
    have hcomb := hmarkov.trans (sum_exp_sub_mean_le f T s)
    rw [hs2] at hcomb
    rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at hcomb
    refine hcomb.trans_eq ?_
    congr 2
    ring
  have hsub : S_all ⊆ S_side 1 ∪ S_side (-1) := by
    intro rs hrs
    simp only [S_all, S_side, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hrs ⊢
    have hmul : (T : ℝ) * δ ≤ |(∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p| := by
      calc (T : ℝ) * δ
          ≤ (T : ℝ) * |(∑ t : Fin T, ((f (rs t)).toNat : ℝ)) / (T : ℝ) - p| :=
            mul_le_mul_of_nonneg_left hrs hT_pos.le
        _ = |(T : ℝ) * ((∑ t : Fin T, ((f (rs t)).toNat : ℝ)) / (T : ℝ) - p)| := by
            rw [abs_mul, abs_of_pos hT_pos]
        _ = |(∑ t : Fin T, ((f (rs t)).toNat : ℝ)) - (T : ℝ) * p| := by
            congr 1
            rw [mul_sub, mul_div_cancel₀ _ hT_pos.ne']
    rcases le_abs.mp hmul with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hcard_le : (S_all.card : ℝ) ≤ ((S_side 1).card : ℝ) + ((S_side (-1)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change (S_all.card : ℝ) ≤ _
  linarith [hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]

/-- **Finite-sample two-sided Hoeffding union bound** ([Hoeffding1963]): given a finite index type
`X`, a nonempty finite sample space `Ω`, a predicate `F : X → Ω → Bool` with true means
`μ x = #{r | F x r = true} / |Ω|`, and `T : ℕ`, `δ > 0` satisfying
`2 * |X| * Real.exp (-2 * T * δ ^ 2) < 1`, there exist `T` deterministic samples `rs : Fin T → Ω`
such that the empirical average of `F x` over `rs` approximates `μ x` within `< δ` simultaneously
for every `x : X`. -/
theorem exists_samples_avg_close {X Ω : Type*} [Fintype X] [Fintype Ω] [Nonempty Ω]
    (F : X → Ω → Bool) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    (hunion : 2 * (Fintype.card X : ℝ) * Real.exp (-2 * (T : ℝ) * δ ^ 2) < 1) :
    ∃ rs : Fin T → Ω, ∀ x : X,
      |(∑ t : Fin T, ((F x (rs t)).toNat : ℝ)) / (T : ℝ) -
        (#{r : Ω | F x r = true} : ℝ) / (Fintype.card Ω : ℝ)| < δ := by
  classical
  have hΩT_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ T :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) T
  set bad := Finset.univ.biUnion fun x : X =>
    Finset.univ.filter fun rs : Fin T → Ω =>
      δ ≤ |(∑ t : Fin T, ((F x (rs t)).toNat : ℝ)) / (T : ℝ) -
        (#{r : Ω | F x r = true} : ℝ) / (Fintype.card Ω : ℝ)|
  have hbad_lt : (#bad : ℝ) < (Fintype.card Ω : ℝ) ^ T := by
    have hbu : (#bad : ℝ) ≤ ∑ x : X,
        (#{rs : Fin T → Ω | δ ≤ |(∑ t : Fin T, ((F x (rs t)).toNat : ℝ)) / (T : ℝ) -
          (#{r : Ω | F x r = true} : ℝ) / (Fintype.card Ω : ℝ)|} : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr Finset.card_biUnion_le
    set E := Real.exp (-2 * (T : ℝ) * δ ^ 2)
    have hsum_le : ∑ x : X,
        (#{rs : Fin T → Ω | δ ≤ |(∑ t : Fin T, ((F x (rs t)).toNat : ℝ)) / (T : ℝ) -
          (#{r : Ω | F x r = true} : ℝ) / (Fintype.card Ω : ℝ)|} : ℝ) ≤
        (2 * (Fintype.card X : ℝ) * E) * (Fintype.card Ω : ℝ) ^ T := by
      calc _ ≤ ∑ _x : X, (2 * (Fintype.card Ω : ℝ) ^ T * E) :=
            Finset.sum_le_sum fun x _ => card_abs_avg_sub_mean_ge_le (F x) hT hδ
        _ = (2 * (Fintype.card X : ℝ) * E) * (Fintype.card Ω : ℝ) ^ T := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact (hbu.trans hsum_le).trans_lt
      ((mul_lt_mul_of_pos_right hunion hΩT_pos).trans_eq (one_mul _))
  have hbad_lt_nat : #bad < (Finset.univ : Finset (Fin T → Ω)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast hbad_lt
  obtain ⟨rs, _, hrs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt_nat
  refine ⟨rs, fun x => ?_⟩
  by_contra hge
  push Not at hge
  exact hrs_not (Finset.mem_biUnion.mpr
    ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨Finset.mem_univ rs, hge⟩⟩)

/-- **Unconditional `(1/2 + γ)`-determinant-approximator to pointwise `ε`-accurate `ApproxSum`
collapse** (following [IshaiKushilevitz2002], [ChenRen2020], [ChenLuLyuOliveira2021]):
if a Boolean function `C` on `UpperIdx k → Bool` (`k ≥ 1`) agrees with `detHessenberg` on at least
a `1 / 2 + γ` fraction (`γ > 0`) of all `2 ^ (k * (k + 1) / 2)` matrices, then for every family
`M : BitString n → (UpperIdx k → Bool)` and every `ε > 0`, `T : ℕ` with `1 ≤ T` and
`2 * 2 ^ n * exp (-2 * T * (2 * γ * ε) ^ 2) < 1`, there exist `T` fixed randomizers
`rs : Fin T → RandPair k` and explicit scalars `c₀, c₁ : ℝ` with `|c₀| + T * |c₁| ≤ 1 / γ` such
that the pure linear combination `G(x) = c₀ + ∑ t, c₁ * (C (randAct (rs t) (M x))).toNat`
approximates `detHessenberg (M x)` within `< ε` on every input `x : BitString n`. -/
theorem exists_approxSum_of_det_advantage {k n : ℕ} (hk : 1 ≤ k)
    (C : (UpperIdx k → Bool) → Bool) {γ : ℝ} (hγ : 0 < γ)
    (hagree : (1 / 2 + γ) * (Fintype.card (UpperIdx k → Bool) : ℝ) ≤
      (#{u : UpperIdx k → Bool | C u = detHessenberg u} : ℝ))
    (M : BitString n → (UpperIdx k → Bool))
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε)
    (hunion : 2 * ((2 : ℝ) ^ n) * Real.exp (-2 * (T : ℝ) * (2 * γ * ε) ^ 2) < 1) :
    ∃ (rs : Fin T → RandPair k) (c₀ c₁ : ℝ),
      |c₀| + (T : ℝ) * |c₁| ≤ 1 / γ ∧
      ∀ x : BitString n,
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
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases detHessenberg u <;> cases C u <;> decide
      · rw [Finset.disjoint_left]
        intro u h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact Bool.noConfusion (h1.2.1.symm.trans h2.2.1)
    have hfalse_tot : #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = true} +
        #{u : UpperIdx k → Bool | detHessenberg u = false ∧ C u = false} = N_R := by
      dsimp only [N_R]
      rw [← card_detHessenberg_eq hk false, ← Finset.card_union_of_disjoint]
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases detHessenberg u <;> cases C u <;> decide
      · rw [Finset.disjoint_left]
        intro u h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact Bool.noConfusion (h1.2.2.symm.trans h2.2.2)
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
    dsimp only [p₀]
    rw [div_le_one hNR_pos]
    have hsub :
        Finset.univ.filter (fun u : UpperIdx k → Bool => detHessenberg u = false ∧ C u = true) ⊆
        Finset.univ.filter (fun u : UpperIdx k → Bool => detHessenberg u = false) :=
      fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_detHessenberg_eq hk false)
  have hmean (x : BitString n) :
      (#{r : RandPair k | C (randAct r (M x)) = true} : ℝ) / (N_R : ℝ) =
        if detHessenberg (M x) then p₁ else p₀ := by
    rw [card_randAct_eq_card_fiber hk C (M x)]
    cases detHessenberg (M x) <;> rfl
  have hunion' : 2 * (Fintype.card (BitString n) : ℝ) *
      Real.exp (-2 * (T : ℝ) * ((p₁ - p₀) * ε) ^ 2) < 1 := by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    have hsq : (2 * γ * ε) ^ 2 ≤ ((p₁ - p₀) * ε) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
    have hexp : Real.exp (-2 * (T : ℝ) * ((p₁ - p₀) * ε) ^ 2) ≤
        Real.exp (-2 * (T : ℝ) * (2 * γ * ε) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_lt hunion
  obtain ⟨rs, hrs⟩ := exists_samples_avg_close (fun x r => C (randAct r (M x))) hT
    (mul_pos hgap_pos hε) hunion'
  let c₀ : ℝ := -p₀ / (p₁ - p₀)
  let c₁ : ℝ := 1 / ((T : ℝ) * (p₁ - p₀))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨rs, c₀, c₁, ?_, fun x => ?_⟩
  · have hc₀ : |c₀| = p₀ / (p₁ - p₀) := by
      dsimp only [c₀]
      rw [abs_div, abs_neg, abs_of_nonneg hp0_nn, abs_of_pos hgap_pos]
    have hc₁ : (T : ℝ) * |c₁| = 1 / (p₁ - p₀) := by
      dsimp only [c₁]
      rw [abs_of_pos (by positivity)]
      field_simp [hT_pos.ne', hgap_pos.ne']
    rw [hc₀, hc₁, ← add_div]
    calc (p₀ + 1) / (p₁ - p₀) ≤ 2 / (p₁ - p₀) := by gcongr; linarith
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
