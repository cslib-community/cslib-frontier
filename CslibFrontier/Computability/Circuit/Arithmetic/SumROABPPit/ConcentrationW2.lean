/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.MatrixRank
import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Sharp Width-2 Freezing-Stable Strong Concentration over All Fields

This module proves sharp width-2 freezing-stable strong support concentration over **every** field
`K` (finite, infinite, positive characteristic including `ZMod 2`, and imperfect fields such as
`FractionRing (ZMod p)[X]`), descending from the infinite field `FractionRing K[X]` via
`isStronglyConcentratedMat_iff_map` and `rank_eval_eq_genericRank_baseChange`, and using only
division-free factorization `A i₀ j₀ • A = col j₀ ⊗ row i₀` from `MatrixRank` (no
`MvPowerSeries`, `AlgebraicClosure`, or `ringKrullDim`).

## Main results

* `invertible_w2_row_conc`, `invertible_w2_col_conc`: strong `1`-concentration of width-2 row and
  column products over an invertible shifted frozen interval.
* `isStronglyConcentratedMat_disjoint_outer_w2`: strong `2`-concentration of a disjoint invertible
  outer product `(UL * col) ⊗ (row * UR)`.
* `strong_four_concentration_interval_w2`: freezing-stable strong `4`-concentration of every
  shifted interval over every field `K`.
* `strong_four_concentration_of_preservesAllPaddedRanks`: bridge from `PreservesAllPaddedRanks`
  to interval strong `4`-concentration.
* `strong_two_concentration_prefix_w2`: freezing-stable strong `2`-concentration of every shifted
  prefix row vector over every field `K`.
* `strong_two_concentration_suffix_w2`: freezing-stable strong `2`-concentration of every shifted
  suffix column vector over every field `K` (via reversed-order transposition).
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### §1. Elementary Specialization, Support, and Shift-Freeze Helpers -/

private theorem exists_support_subset_of_aeval_ne_zero {K : Type*} [Field K] {n : ℕ}
    {S : Finset (Fin n)} {g : MvPolynomial (Fin n) K} {σ : Fin n → MvPolynomial (Fin n) K}
    (hzero : ∀ i, i ∉ S → σ i = 0) (hne : MvPolynomial.aeval σ g ≠ 0) :
    ∃ τ : Fin n →₀ ℕ, τ.support ⊆ S ∧ g.coeff τ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  apply hne
  rw [MvPolynomial.as_sum g, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨i, hid, hiS⟩ := Finset.not_subset.mp fun h => mem_support_iff.mp hd (hall d h)
  rw [aeval_monomial, Finsupp.prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hid
    (by rw [hzero i hiS, zero_pow (Finsupp.mem_support_iff.mp hid)]))

private theorem eval_zero_aeval_eq {K : Type*} [Field K] {n : ℕ}
    {σ : Fin n → MvPolynomial (Fin n) K} (hσ : ∀ i, MvPolynomial.eval 0 (σ i) = 0)
    (f : MvPolynomial (Fin n) K) :
    MvPolynomial.eval 0 (MvPolynomial.aeval σ f) = MvPolynomial.eval 0 f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X f₁ k h1 => simp only [map_mul, aeval_X, eval_X, h1, hσ k, Pi.zero_apply]

private theorem eval_interval_singleton_eq {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (t : Fin n) :
    (P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a) =
      (P.layer t).map (Polynomial.eval (a (P.order t))) := by
  rw [P.intervalProd_singleton t]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval_eq_sum_range, map_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [algebraMap_eq]

private theorem isUnit_layer_eval_of_rank_two {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (t : Fin n)
    (hr : ((P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a)).rank = 2) :
    IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := by
  have hd := (rank_eq_full_iff_det_ne_zero _).mp hr
  rw [eval_interval_singleton_eq] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)

private theorem isUnit_intervalProd_eval_of_all_isUnit {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t))))) :
    IsUnit ((P.intervalProd p₀ q₀).map (MvPolynomial.eval a)) := by
  have h1 : (1 : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)).map (MvPolynomial.eval a) = 1 :=
    map_one (RingHom.mapMatrix (MvPolynomial.eval a))
  induction q₀ with
  | zero =>
    rw [show p₀ = 0 by omega, P.intervalProd_empty le_rfl, h1]
    exact isUnit_one
  | succ m ih =>
    by_cases hpe : p₀ = m + 1
    · rw [← hpe, P.intervalProd_empty le_rfl, h1]
      exact isUnit_one
    · rw [← P.intervalProd_mul (b := m) (by omega) (Nat.le_succ m),
        show (P.intervalProd p₀ m * P.intervalProd m (m + 1)).map (MvPolynomial.eval a) =
          (P.intervalProd p₀ m).map (MvPolynomial.eval a) *
            (P.intervalProd m (m + 1)).map (MvPolynomial.eval a) from
          map_mul (RingHom.mapMatrix (MvPolynomial.eval a)) _ _,
        eval_interval_singleton_eq P a ⟨m, by omega⟩]
      exact (ih (by omega) (by omega) fun t h1 h2 => hinv t h1 (by omega)).mul
        (hinv ⟨m, by omega⟩ (by dsimp; omega) (Nat.lt_succ_self m))

/-- A singular layer whose evaluated rank is `1` has a pivot nonzero at `0` witnessing the
division-free outer-product factorization `M i j • M = col j ⊗ row i`. -/
private theorem exists_shifted_pivot {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n)) (t : Fin n)
    (hr : genericRank (P.intervalProd t.val (t.val + 1)) = 1)
    (he : ((P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a)).rank = 1) :
    let M := shiftedFrozenInterval P a F₀ t.val (t.val + 1)
    ∃ i j, MvPolynomial.eval 0 (M i j) ≠ 0 ∧
      M i j • M = Matrix.of fun r s => M r j * M i s := by
  intro M
  obtain ⟨i, j, h⟩ : ∃ i j, MvPolynomial.eval 0 (M i j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hne := ((rank_one_iff_two_by_two _).mp he).left
    rw [← eval_zero_shiftedFrozenInterval P a F₀] at hne
    exact hne (Matrix.ext fun i j => hall i j)
  refine ⟨i, j, h, smul_eq_outer_of_det_zero M ?_ i j⟩
  change ((shiftFreeze a F₀).toRingHom.mapMatrix (P.intervalProd t.val (t.val + 1))).det = 0
  rw [← RingHom.map_det, ((genericRank_one_iff_two_by_two _).mp hr).right, map_zero]

private theorem shiftedFrozenInterval_mem_supported_range {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ p q q₀ : ℕ} (hp : p₀ ≤ p) (hq : q ≤ q₀) (i j : Fin w) :
    shiftedFrozenInterval P a F₀ p q i j ∈ MvPolynomial.supported K
      {v : Fin n | p₀ ≤ (P.order.symm v).val ∧ (P.order.symm v).val < q₀} := by
  rw [MvPolynomial.mem_supported]
  intro v hv
  obtain ⟨e, he, hev⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp (Finset.mem_coe.mp hv)
  obtain ⟨_, h1, h2⟩ := shiftedFrozenInterval_coeff_support P a F₀ p q (mem_support_iff.mp he) hev
  exact ⟨by omega, by omega⟩

private theorem shiftedFrozenInterval_singleton_mem_supported {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (t : Fin n)
    (i j : Fin w) :
    shiftedFrozenInterval P a F₀ t.val (t.val + 1) i j ∈
      MvPolynomial.supported K ({P.order t} : Set (Fin n)) := by
  refine MvPolynomial.supported_mono (fun v hv => ?_)
    (shiftedFrozenInterval_mem_supported_range P a F₀ le_rfl le_rfl i j)
  rcases hv with ⟨h1, h2⟩
  rw [Set.mem_singleton_iff, ← Equiv.apply_symm_apply P.order v]
  exact congrArg P.order (Fin.ext (by omega))

private theorem aeval_shiftedFrozenInterval_eq_self {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) {p q : ℕ}
    {σ : Fin n → MvPolynomial (Fin n) K}
    (hσ : ∀ v, v ∉ F₀ → p ≤ (P.order.symm v).val → (P.order.symm v).val < q → σ v = X v)
    (i j : Fin w) :
    MvPolynomial.aeval σ (shiftedFrozenInterval P a F₀ p q i j) =
      shiftedFrozenInterval P a F₀ p q i j := by
  refine (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨m, hm, hmv⟩ => ?_).trans
    (MvPolynomial.aeval_X_left_apply _)
  obtain ⟨hnF, h1, h2⟩ := shiftedFrozenInterval_coeff_support P a F₀ p q hm
    (Finsupp.mem_support_iff.mpr hmv)
  exact hσ v hnF h1 h2

private theorem contradict_dual_of_aeval_mul_eq {K : Type*} [Field K] {n a b : ℕ}
    {Λ : Matrix (Fin a) (Fin b) K →ₗ[K] K} {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) K)}
    {σ : Fin n → MvPolynomial (Fin n) K} {S₀ : Finset (Fin n)} {q G : MvPolynomial (Fin n) K}
    {sc : K} {τ₀ : Fin n →₀ ℕ} (hsc : sc ≠ 0) (hτ₀ : G.coeff τ₀ ≠ 0)
    (hσ : ∀ i ∉ S₀, σ i = 0 ∨ σ i = X i)
    (heq : q * MvPolynomial.aeval σ (applyDualMat Λ M) = C sc * G)
    (hΛ : ∀ τ : Fin n →₀ ℕ, τ.support.card ≤ (S₀ ∪ τ₀.support).card → Λ (matCoeff M τ) = 0) :
    False := by
  classical
  let kill := MvPolynomial.aeval (R := K) fun i : Fin n =>
    if i ∈ τ₀.support then (X i : MvPolynomial (Fin n) K) else 0
  have hk_ne : kill (MvPolynomial.aeval σ (applyDualMat Λ M)) ≠ 0 := fun hz => by
    have hk := congrArg kill heq
    rw [map_mul, map_mul, hz, mul_zero] at hk
    have hC_ne : kill (C sc) ≠ 0 := by simp [kill, hsc]
    have hkG : kill G = 0 := (mul_eq_zero.mp hk.symm).resolve_left hC_ne
    have hc := coeff_kill_outside τ₀.support G Finset.Subset.rfl
    rw [show MvPolynomial.aeval (fun i => if i ∈ τ₀.support then X i else 0) G = 0 from hkG] at hc
    exact hτ₀ hc.symm
  let σ' : Fin n → MvPolynomial (Fin n) K := fun i => kill (σ i)
  have hcomp : kill (MvPolynomial.aeval σ (applyDualMat Λ M)) =
      MvPolynomial.aeval σ' (applyDualMat Λ M) := by
    rw [← AlgHom.comp_apply]
    exact congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K =>
      f (applyDualMat Λ M)) (MvPolynomial.algHom_ext fun v => by simp [σ'])
  rw [hcomp] at hk_ne
  obtain ⟨τ, hτ_sub, hτ_ne⟩ := exists_support_subset_of_aeval_ne_zero
    (S := S₀ ∪ τ₀.support) (fun i hi => by
      have hiS : i ∉ S₀ := fun h => hi (Finset.mem_union_left _ h)
      have hiT : i ∉ τ₀.support := fun h => hi (Finset.mem_union_right _ h)
      rcases hσ i hiS with h0 | hX
      · simp [σ', h0]
      · dsimp only [σ', kill]
        rw [hX, aeval_X, ite_eq_right hiT]) hk_ne
  rw [coeff_applyDualMat] at hτ_ne
  exact hτ_ne (hΛ τ (Finset.card_le_card hτ_sub))

/-- Over an infinite field `K`, a division-free rank-1 pivot factorization `h • M = μ • Out` with
`eval 0 h ≠ 0`, `eval 0 μ ≠ 0`, a zero-middle substitution `zKeep` fixing `h` and `Out` and
restricting `μ` to the pivot variables `S₀`, and uniform strong `k`-concentration of `Out` under
every specialization of `S₀` implies strong `ℓ`-concentration of `M` for `S₀.card + k ≤ ℓ`. -/
private theorem isStronglyConcentratedMat_of_pivot_factorization {K : Type*} [Field K] [Infinite K]
    {n a b k ℓ : ℕ} (S₀ : Finset (Fin n)) (hℓ : S₀.card + k ≤ ℓ)
    {M Out : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) K)}
    {h μ : MvPolynomial (Fin n) K} (hfac : h • M = μ • Out)
    (hh0 : MvPolynomial.eval 0 h ≠ 0) (hμ0 : MvPolynomial.eval 0 μ ≠ 0)
    (zKeep : Fin n → MvPolynomial (Fin n) K)
    (hz0 : ∀ i, MvPolynomial.eval 0 (zKeep i) = 0)
    (hz_out : ∀ i ∉ S₀, zKeep i = 0 ∨ zKeep i = X i)
    (hzh : MvPolynomial.aeval zKeep h = h) (hzO : Out.map (MvPolynomial.aeval zKeep) = Out)
    (hzμ : MvPolynomial.aeval zKeep μ ∈ MvPolynomial.supported K (S₀ : Set (Fin n)))
    (hconc : ∀ pt : Fin n → K, IsStronglyConcentratedMat k
      (Out.map (MvPolynomial.aeval fun v => if v ∈ S₀ then C (pt v) else X v))) :
    IsStronglyConcentratedMat ℓ M := by
  classical
  rw [IsStronglyConcentratedMat, isStronglyConcentrated_iff_dual]
  intro Λ hΛ m
  by_contra hΛm
  have hΛ_ne : applyDualMat Λ M ≠ 0 := fun hz => hΛm (by rw [← coeff_applyDualMat, hz]; rfl)
  have hdual : h * applyDualMat Λ M = μ * applyDualMat Λ Out := by
    rw [← applyDualMat_smul, hfac, applyDualMat_smul]
  have hh_ne : h ≠ 0 := fun hz => hh0 (by rw [hz, map_zero])
  have hout_ne : applyDualMat Λ Out ≠ 0 := fun hz => by
    rw [hz, mul_zero] at hdual
    exact mul_ne_zero hh_ne hΛ_ne hdual
  set μz := MvPolynomial.aeval zKeep μ
  have hμz_ne : μz ≠ 0 := fun hz => hμ0 (by
    rw [← eval_zero_aeval_eq hz0 μ]
    exact (congrArg (MvPolynomial.eval 0) hz).trans (map_zero _))
  have hdual_z : h * MvPolynomial.aeval zKeep (applyDualMat Λ M) = μz * applyDualMat Λ Out := by
    have hz := congrArg (MvPolynomial.aeval zKeep) hdual
    rwa [map_mul, map_mul, hzh, aeval_applyDualMat Λ zKeep Out, hzO] at hz
  obtain ⟨pt, hpt⟩ : ∃ pt : Fin n → K, MvPolynomial.eval pt (μz * applyDualMat Λ Out) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero hμz_ne hout_ne (MvPolynomial.funext fun x => (hall x).trans (map_zero _).symm)
  rw [map_mul] at hpt
  let u := MvPolynomial.aeval (R := K) fun v : Fin n => if v ∈ S₀ then C (pt v) else X v
  have hμz_c : u μz = C (MvPolynomial.eval pt μz) :=
    aeval_eq_C_eval_of_mem_supported pt hzμ fun v hv => by simp [Finset.mem_coe.mp hv]
  have hμv_ne : MvPolynomial.eval pt μz ≠ 0 := left_ne_zero_of_mul hpt
  have hev_u : ∀ f : MvPolynomial (Fin n) K, MvPolynomial.eval pt (u f) = MvPolynomial.eval pt f :=
    fun f => by
      change ((MvPolynomial.eval pt).comp u.toRingHom) f = MvPolynomial.eval pt f
      congr 1
      refine MvPolynomial.ringHom_ext (fun r => by simp [u]) fun v => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, u, aeval_X]
      split_ifs <;> simp
  have hu_out_ne : applyDualMat Λ (Out.map u) ≠ 0 := fun hz =>
    right_ne_zero_of_mul hpt (by rw [← hev_u, aeval_applyDualMat, hz, map_zero])
  obtain ⟨τ₀, hτ₀_card, hτ₀_ne⟩ := exists_coeff_applyDualMat_ne_zero (hconc pt) hu_out_ne
  have hdual_u := congrArg u hdual_z
  rw [map_mul, map_mul, hμz_c, aeval_applyDualMat Λ _ Out] at hdual_u
  rw [← AlgHom.comp_apply u (MvPolynomial.aeval zKeep),
    show u.comp (MvPolynomial.aeval zKeep) = MvPolynomial.aeval (fun i => u (zKeep i)) from
      MvPolynomial.algHom_ext fun i => by simp] at hdual_u
  refine contradict_dual_of_aeval_mul_eq (S₀ := S₀) hμv_ne hτ₀_ne (fun i hi => ?_) hdual_u ?_
  · rcases hz_out i hi with h0 | hX
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (by simp [u, hX, hi])
  · intro τ hτ
    have hcard : (S₀ ∪ τ₀.support).card ≤ ℓ := (Finset.card_union_le _ _).trans (by omega)
    exact hΛ τ (hτ.trans hcard)

/-! ### §2. Invertible Width-2 Row/Column Concentration and Disjoint Outer Pairs -/

theorem invertible_w2_row_conc {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n)) {p₀ q₀ : ℕ}
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (row : Fin 2 → K) :
    IsStronglyConcentratedMat 1
      ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (row j)) *
        shiftedFrozenInterval P a F₀ p₀ q₀) := by
  have h1 : (Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (row j)) =
      (Matrix.of fun (_ : Fin 1) j => row j).map (C : K → MvPolynomial (Fin n) K) :=
    Matrix.ext fun _ _ => rfl
  rw [h1]
  exact isStronglyConcentrated_shiftedFrozenInterval_of_isUnit _ P a F₀ hinv

/-- Strong `1`-concentration of a width-2 column product over an invertible shifted frozen
interval (symmetric counterpart to `invertible_w2_row_conc` via transposition). -/
theorem invertible_w2_col_conc {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (col : Fin 2 → K) :
    IsStronglyConcentratedMat 1
      (shiftedFrozenInterval P a F₀ p₀ q₀ * (Matrix.of fun i (_ : Fin 1) => C (col i))) := by
  have hinv_tr : ∀ t : Fin n, n - q₀ ≤ t.val → t.val < n - p₀ →
      IsUnit ((P.transpose.layer t).map (Polynomial.eval (a (P.transpose.order t)))) := by
    intro t ht1 ht2
    have hu := hinv t.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    have hmat : (P.transpose.layer t).map (Polynomial.eval (a (P.transpose.order t))) =
        ((P.layer t.rev).map (Polynomial.eval (a (P.order t.rev)))).transpose :=
      Matrix.ext fun i j => by simp [UnknownOrderROABP.transpose, Matrix.transpose_apply]
    rwa [hmat, Matrix.det_transpose]
  have htr : shiftedFrozenInterval P a F₀ p₀ q₀ * (Matrix.of fun i (_ : Fin 1) => C (col i)) =
      ((Matrix.of fun (_ : Fin 1) j => C (col j)) *
        shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)).transpose := by
    rw [Matrix.transpose_mul]
    congr 1
    simp only [shiftedFrozenInterval, P.intervalProd_transpose hpq hq]
    exact Matrix.ext fun _ _ => rfl
  rw [htr]
  intro m
  have hcm : matCoeff ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (col j)) *
      shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)).transpose m =
      (matCoeff ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (col j)) *
      shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)) m).transpose :=
    Matrix.ext fun _ _ => rfl
  rw [hcm]
  refine Submodule.span_induction ?_ (by rw [Matrix.transpose_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [Matrix.transpose_add]; exact Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ hx)
    (invertible_w2_row_conc P.transpose a F₀ hinv_tr col m)
  rintro _ ⟨τ, hτ, rfl⟩
  exact Submodule.subset_span ⟨τ, hτ, rfl⟩

/-- The outer product `(UL * col) ⊗ (row * UR)` over disjoint invertible intervals `[p₀, tMin)`
and `(tMax, q₀)` is strongly `2`-concentrated over `K`. -/
theorem isStronglyConcentratedMat_disjoint_outer_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} {tMin tMax : Fin n} (htMin : p₀ ≤ tMin.val) (hmm : tMin.val ≤ tMax.val)
    (hinvL : ∀ t : Fin n, p₀ ≤ t.val → t.val < tMin.val →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (hinvR : ∀ t : Fin n, tMax.val + 1 ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (pV qV : Fin 2 → K) :
    IsStronglyConcentratedMat 2 (Matrix.of fun i j =>
      (shiftedFrozenInterval P a F₀ p₀ tMin.val *
        (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))) i 0 *
      ((Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
        shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀) 0 j) := by
  classical
  set p : Fin n → Prop := fun v => (P.order.symm v).val < tMin.val
  set colP : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) :=
    shiftedFrozenInterval P a F₀ p₀ tMin.val *
      (Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r))
  set rowQ : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
    (Matrix.of fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
      shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀
  have hcol_only : ∀ i m, (colP i 0).coeff m ≠ 0 → ∀ v, m v ≠ 0 → p v := fun i m hm v hmv => by
    simp only [colP, Matrix.mul_apply, Matrix.of_apply, coeff_sum] at hm
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [mul_comm, coeff_C_mul] at hk
    exact (shiftedFrozenInterval_coeff_support P a F₀ p₀ tMin.val (right_ne_zero_of_mul hk)
      (Finsupp.mem_support_iff.mpr hmv)).right.right
  have hrow_only : ∀ j m, (rowQ 0 j).coeff m ≠ 0 → ∀ v, m v ≠ 0 → ¬ p v := fun j m hm v hmv => by
    simp only [rowQ, Matrix.mul_apply, Matrix.of_apply, coeff_sum, coeff_C_mul] at hm
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hge := (shiftedFrozenInterval_coeff_support P a F₀ (tMax.val + 1) q₀
      (right_ne_zero_of_mul hk) (Finsupp.mem_support_iff.mpr hmv)).right.left
    simp only [p]
    omega
  have hprod_coeff : ∀ s : Fin n →₀ ℕ, matCoeff (Matrix.of fun i j => colP i 0 * rowQ 0 j) s =
      matCoeff colP (s.filter p) * matCoeff rowQ (s.filter fun v => ¬ p v) := fun s =>
    Matrix.ext fun i j => by
      simp only [matCoeff, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one]
      exact coeff_mul_of_disjoint_pred p (hcol_only i) (hrow_only j) s
  intro s
  rw [hprod_coeff s]
  refine Submodule.span_induction ?_ (by simpa only [Matrix.zero_mul] using Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by simpa only [Matrix.add_mul] using Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by simpa only [Matrix.smul_mul] using Submodule.smul_mem _ r hx)
    (invertible_w2_col_conc P a F₀ htMin (by omega) hinvL pV (s.filter p))
  rintro _ ⟨τL, hτL, rfl⟩
  refine Submodule.span_induction ?_ (by simpa only [Matrix.mul_zero] using Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by simpa only [Matrix.mul_add] using Submodule.add_mem _ hx hy)
    (fun r _ _ hx => by simpa only [Matrix.mul_smul] using Submodule.smul_mem _ r hx)
    (invertible_w2_row_conc P a F₀ hinvR qV (s.filter fun v => ¬ p v))
  rintro _ ⟨τR, hτR, rfl⟩
  rcases em (∃ i : Fin 2, (colP i 0).coeff τL ≠ 0) with ⟨i, hi⟩ | hL
  · rcases em (∃ j : Fin 2, (rowQ 0 j).coeff τR ≠ 0) with ⟨j, hj⟩ | hR
    · have hL_p := hcol_only i τL hi
      have hR_p := hrow_only j τR hj
      have hf1 : (τL + τR).filter p = τL := by
        rw [Finsupp.filter_add, (Finsupp.filter_eq_self_iff p τL).mpr hL_p,
          (Finsupp.filter_eq_zero_iff p τR).mpr fun v hv => by_contra fun h => hR_p v h hv,
          add_zero]
      have hf2 : (τL + τR).filter (fun v => ¬ p v) = τR := by
        rw [Finsupp.filter_add, (Finsupp.filter_eq_self_iff _ τR).mpr hR_p,
          (Finsupp.filter_eq_zero_iff _ τL).mpr fun v hv => by_contra fun h => hv (hL_p v h),
          zero_add]
      refine Submodule.subset_span ⟨τL + τR,
        (Finset.card_le_card Finsupp.support_add).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hτL hτR)), ?_⟩
      rw [hprod_coeff (τL + τR), hf1, hf2]
    · rw [show matCoeff rowQ τR = 0 from
          Matrix.ext fun i j => Fin.eq_zero i ▸ not_not.mp (not_exists.mp hR j), Matrix.mul_zero]
      exact Submodule.zero_mem _
  · rw [show matCoeff colP τL = 0 from
        Matrix.ext fun i j => Fin.eq_zero j ▸ not_not.mp (not_exists.mp hL i), Matrix.zero_mul]
    exact Submodule.zero_mem _

/-! ### §3. Sharp Width-2 Interval Strong `4`-Concentration -/

private theorem strong_four_concentration_interval_w2_infinite {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hpres : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      ((P.intervalProd p q).map (MvPolynomial.eval a)).rank = genericRank (P.intervalProd p q)) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
  classical
  set r := genericRank (P.intervalProd p₀ q₀)
  have hr_le : r ≤ 2 := Matrix.rank_le_height _
  by_cases hr0 : r = 0
  · rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = 0 by
      rw [shiftedFrozenInterval, (genericRank_eq_zero_iff _).mp hr0]
      exact Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]]
    exact isStronglyConcentratedMat_zero 4
  by_cases hr2 : r = 2
  · have hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
        IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht1 ht2 => by
      have hge := genericRank_intervalProd_le_singleton P ht1 ht2
      have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := Matrix.rank_le_height _
      exact isUnit_layer_eval_of_rank_two P a t
        ((hpres t.val (t.val + 1) ht1 (Nat.le_succ _) ht2).trans (by omega))
    have h1C : (1 : Matrix (Fin 2) (Fin 2) K).map (C : K → MvPolynomial (Fin n) K) = 1 :=
      map_one (RingHom.mapMatrix (C : K →+* MvPolynomial (Fin n) K))
    exact (show IsStronglyConcentratedMat 3 (shiftedFrozenInterval P a F₀ p₀ q₀) by
      rw [← Matrix.one_mul (shiftedFrozenInterval P a F₀ p₀ q₀), ← h1C]
      exact isStronglyConcentrated_shiftedFrozenInterval_of_isUnit _ P a F₀ hinv).mono (by decide)
  have hr1 : r = 1 := by omega
  have hev_full_ne : (P.intervalProd p₀ q₀).map (MvPolynomial.eval a) ≠ 0 :=
    ((rank_one_iff_two_by_two _).mp ((hpres p₀ q₀ le_rfl hpq le_rfl).trans hr1)).left
  set R1 : Finset (Fin n) := Finset.univ.filter fun t =>
    p₀ ≤ t.val ∧ t.val < q₀ ∧ genericRank (P.intervalProd t.val (t.val + 1)) = 1
  have hinv_not_R1 : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ → t ∉ R1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht1 ht2 hnot => by
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hge := genericRank_intervalProd_le_singleton P ht1 ht2
    have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := Matrix.rank_le_height _
    exact isUnit_layer_eval_of_rank_two P a t
      ((hpres t.val (t.val + 1) ht1 (Nat.le_succ _) ht2).trans (by have := hnot ht1 ht2; omega))
  have hR1_ne : R1.Nonempty := by_contra fun hempty => by
    have hu := isUnit_intervalProd_eval_of_all_isUnit P a hpq hq fun t h1 h2 =>
      hinv_not_R1 t h1 h2 ((Finset.not_nonempty_iff_eq_empty.mp hempty) ▸ Finset.notMem_empty t)
    have h2 := (isUnit_iff_rank_eq _).mp hu
    have h1 := (hpres p₀ q₀ le_rfl hpq le_rfl).trans hr1
    omega
  set tMin := R1.min' hR1_ne
  set tMax := R1.max' hR1_ne
  obtain ⟨htMin_ge, htMin_lt, htMin_r1⟩ := (Finset.mem_filter.mp (Finset.min'_mem R1 hR1_ne)).right
  obtain ⟨htMax_ge, htMax_lt, htMax_r1⟩ := (Finset.mem_filter.mp (Finset.max'_mem R1 hR1_ne)).right
  have hmm : tMin.val ≤ tMax.val := Finset.min'_le R1 tMax (Finset.max'_mem R1 hR1_ne)
  have hinvL : ∀ t : Fin n, p₀ ≤ t.val → t.val < tMin.val →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 =>
    hinv_not_R1 t h1 (by omega) fun hm => not_le.mpr h2 (Finset.min'_le R1 t hm)
  have hinvR : ∀ t : Fin n, tMax.val + 1 ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 =>
    hinv_not_R1 t (by omega) h2 fun hm => not_le.mpr h1 (Finset.le_max' R1 t hm)
  obtain ⟨iL, jL, hL0, hML_fac⟩ := exists_shifted_pivot P a F₀ tMin htMin_r1
    ((hpres tMin.val (tMin.val + 1) htMin_ge (Nat.le_succ _) htMin_lt).trans htMin_r1)
  set UL := shiftedFrozenInterval P a F₀ p₀ tMin.val
  set ML := shiftedFrozenInterval P a F₀ tMin.val (tMin.val + 1)
  set UR := shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀
  set x₁ := P.order tMin
  set x₂ := P.order tMax
  set S₀ : Finset (Fin n) := {x₁, x₂}
  have hML_supp : ∀ r c, ML r c ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) := fun r c =>
    MvPolynomial.supported_mono
      (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (by simp [S₀, x₁])))
      (shiftedFrozenInterval_singleton_mem_supported P a F₀ tMin r c)
  obtain ⟨h, μ, pL, qR, hfac, hh0, hμ0, hh_supp, hpL_supp, hqR_supp, hμ_supp⟩ :
      ∃ (h μ : MvPolynomial (Fin n) K) (pL qR : Fin 2 → MvPolynomial (Fin n) K),
        h • shiftedFrozenInterval P a F₀ p₀ q₀ = μ • Matrix.of (fun i j =>
          (UL * Matrix.of fun r (_ : Fin 1) => pL r) i 0 *
          (Matrix.of (fun (_ : Fin 1) c => qR c) * UR) 0 j) ∧
        MvPolynomial.eval 0 h ≠ 0 ∧ MvPolynomial.eval 0 μ ≠ 0 ∧
        h ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) ∧
        (∀ r, pL r ∈ MvPolynomial.supported K (S₀ : Set (Fin n))) ∧
        (∀ c, qR c ∈ MvPolynomial.supported K (S₀ : Set (Fin n))) ∧
        μ ∈ MvPolynomial.supported K
          {w : Fin n | tMin.val ≤ (P.order.symm w).val ∧ (P.order.symm w).val < tMax.val + 1} := by
    by_cases hsame : tMin = tMax
    · refine ⟨ML iL jL, 1, fun r => ML r jL, fun c => ML iL c, ?_, hL0, by simp,
        hML_supp iL jL, fun r => hML_supp r jL, fun c => hML_supp iL c, one_mem _⟩
      rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = UL * ML * UR by
        dsimp only [UL, ML, UR]
        rw [← hsame, shiftedFrozenInterval_mul P a F₀ htMin_ge (Nat.le_succ _),
          shiftedFrozenInterval_mul P a F₀ (by omega) htMin_lt],
        one_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, hML_fac]
      exact Matrix.ext fun i j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
        ring
    · have hlt : tMin.val < tMax.val := lt_of_le_of_ne hmm fun h => hsame (Fin.ext h)
      obtain ⟨iR, jR, hR0, hMR_fac⟩ := exists_shifted_pivot P a F₀ tMax htMax_r1
        ((hpres tMax.val (tMax.val + 1) htMax_ge (Nat.le_succ _) htMax_lt).trans htMax_r1)
      set MR := shiftedFrozenInterval P a F₀ tMax.val (tMax.val + 1)
      set Mmid := shiftedFrozenInterval P a F₀ (tMin.val + 1) tMax.val
      have hMR_supp : ∀ r c, MR r c ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) := fun r c =>
        MvPolynomial.supported_mono
          (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr (by simp [S₀, x₂])))
          (shiftedFrozenInterval_singleton_mem_supported P a F₀ tMax r c)
      let μ := (Matrix.of (fun (_ : Fin 1) c => ML iL c) * Mmid *
        Matrix.of (fun r (_ : Fin 1) => MR r jR)) 0 0
      have hfac' :
          (ML iL jL * MR iR jR) • shiftedFrozenInterval P a F₀ p₀ q₀ = μ • Matrix.of fun i j =>
          (UL * Matrix.of fun r (_ : Fin 1) => ML r jL) i 0 *
          (Matrix.of (fun (_ : Fin 1) c => MR iR c) * UR) 0 j := by
        rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = UL * ML * Mmid * MR * UR by
          dsimp only [UL, ML, Mmid, MR, UR]
          rw [shiftedFrozenInterval_mul P a F₀ htMin_ge (Nat.le_succ _),
            shiftedFrozenInterval_mul P a F₀ (by omega) hlt,
            shiftedFrozenInterval_mul P a F₀ (by omega) (Nat.le_succ _),
            shiftedFrozenInterval_mul P a F₀ (by omega) htMax_lt],
          show (ML iL jL * MR iR jR) • (UL * ML * Mmid * MR * UR) =
            UL * (ML iL jL • ML) * Mmid * (MR iR jR • MR) * UR from Matrix.ext fun i j => by
              simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
              ring,
          hML_fac, hMR_fac]
        exact Matrix.ext fun i j => by
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply,
            μ, Fin.sum_univ_two]
          ring
      refine ⟨ML iL jL * MR iR jR, μ, fun r => ML r jL, fun c => MR iR c, hfac',
        by rw [map_mul]; exact mul_ne_zero hL0 hR0, fun hz => hev_full_ne (by
          rw [← eval_zero_shiftedFrozenInterval P a F₀ p₀ q₀]
          refine Matrix.ext fun i j => ?_
          have hij := congrArg (MvPolynomial.eval 0) (congrFun (congrFun hfac' i) j)
          simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hz, zero_mul] at hij
          exact (mul_eq_zero.mp hij).resolve_left (mul_ne_zero hL0 hR0)),
        mul_mem (hML_supp iL jL) (hMR_supp iR jR), fun r => hML_supp r jL, fun c => hMR_supp iR c,
        by
          simp only [μ, Matrix.mul_apply, Matrix.of_apply]
          exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem
            (shiftedFrozenInterval_mem_supported_range P a F₀ le_rfl (by omega) iL l)
            (shiftedFrozenInterval_mem_supported_range P a F₀ (by omega) (by omega) l k))
            (shiftedFrozenInterval_mem_supported_range P a F₀ (by omega) le_rfl k jR)⟩
  let zMid : Fin n → MvPolynomial (Fin n) K := fun i =>
    if i ∈ S₀ then X i
    else if i ∉ F₀ ∧ ((P.order.symm i).val < tMin.val ∨ tMax.val < (P.order.symm i).val) then X i
    else 0
  have hzMid_fix : ∀ f ∈ MvPolynomial.supported K (S₀ : Set (Fin n)),
      MvPolynomial.aeval zMid f = f := fun f hf =>
    (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨d, hd, hdv⟩ => by
      have hv : v ∈ S₀ := Finset.mem_coe.mp (MvPolynomial.mem_supported.mp hf (Finset.mem_coe.mpr
        ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨d, mem_support_iff.mpr hd, Finsupp.mem_support_iff.mpr hdv⟩)))
      simp [zMid, hv]).trans (MvPolynomial.aeval_X_left_apply _)
  have hUL_z : ∀ i j, MvPolynomial.aeval zMid (UL i j) = UL i j :=
    aeval_shiftedFrozenInterval_eq_self P a F₀ fun v hnF _ hlt => by
      dsimp only [zMid]
      simp [hnF, hlt]
  have hUR_z : ∀ i j, MvPolynomial.aeval zMid (UR i j) = UR i j :=
    aeval_shiftedFrozenInterval_eq_self P a F₀ fun v hnF hge _ => by
      have hv : tMax.val < (P.order.symm v).val := by omega
      dsimp only [zMid]
      simp [hnF, hv]
  refine isStronglyConcentratedMat_of_pivot_factorization (k := 2) S₀
    (by have : S₀.card ≤ 2 := Finset.card_le_two; omega) hfac hh0 hμ0 zMid
    (fun i => by dsimp only [zMid]; split_ifs <;> simp)
    (fun i hi => by dsimp only [zMid]; rw [ite_eq_right hi]; split_ifs <;> simp)
    (hzMid_fix h hh_supp) (Matrix.ext fun i j => by
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.mul_apply, map_sum,
        hzMid_fix _ (hpL_supp _), hzMid_fix _ (hqR_supp _), hUL_z, hUR_z])
    (MvPolynomial.aeval_mem_of_mem_supported hμ_supp _ fun w hw => by
      dsimp only [zMid]
      by_cases hwS : w ∈ S₀
      · rw [ite_eq_left hwS]
        exact Algebra.subset_adjoin ⟨w, Finset.mem_coe.mpr hwS, rfl⟩
      · obtain ⟨hw1, hw2⟩ : tMin.val ≤ (P.order.symm w).val ∧
          (P.order.symm w).val < tMax.val + 1 := hw
        rw [ite_eq_right hwS, ite_eq_right (by rintro ⟨_, h1 | h2⟩ <;> omega)]
        exact zero_mem _)
    fun pt => by
      have hpL_u : ∀ r, MvPolynomial.aeval (fun v => if v ∈ S₀ then C (pt v) else X v) (pL r) =
          C (MvPolynomial.eval pt (pL r)) := fun r =>
        aeval_eq_C_eval_of_mem_supported pt (hpL_supp r) fun v hv => by simp [Finset.mem_coe.mp hv]
      have hqR_u : ∀ c, MvPolynomial.aeval (fun v => if v ∈ S₀ then C (pt v) else X v) (qR c) =
          C (MvPolynomial.eval pt (qR c)) := fun c =>
        aeval_eq_C_eval_of_mem_supported pt (hqR_supp c) fun v hv => by simp [Finset.mem_coe.mp hv]
      have hS₀_ord : ∀ v ∈ S₀,
          (P.order.symm v).val = tMin.val ∨ (P.order.symm v).val = tMax.val := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Or.inl (by simp [x₁])
        · exact Or.inr (by rw [Finset.mem_singleton.mp hv']; simp [x₂])
      have hUL_u : ∀ i j, MvPolynomial.aeval (fun v => if v ∈ S₀ then C (pt v) else X v)
          (UL i j) = UL i j :=
        aeval_shiftedFrozenInterval_eq_self P a F₀ fun v _ _ hlt =>
          ite_eq_right fun hv => by rcases hS₀_ord v hv with h | h <;> omega
      have hUR_u : ∀ i j, MvPolynomial.aeval (fun v => if v ∈ S₀ then C (pt v) else X v)
          (UR i j) = UR i j :=
        aeval_shiftedFrozenInterval_eq_self P a F₀ fun v _ hge _ =>
          ite_eq_right fun hv => by rcases hS₀_ord v hv with h | h <;> omega
      have heq : (Matrix.of fun i j => (UL * Matrix.of fun r (_ : Fin 1) => pL r) i 0 *
          (Matrix.of (fun (_ : Fin 1) c => qR c) * UR) 0 j).map
            (MvPolynomial.aeval fun v => if v ∈ S₀ then C (pt v) else X v) =
          Matrix.of fun i j =>
            (UL * Matrix.of fun r (_ : Fin 1) =>
              (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (pL r))) i 0 *
            (Matrix.of (fun (_ : Fin 1) c =>
              (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (qR c))) * UR) 0 j :=
        Matrix.ext fun i j => by
          simp only [Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.mul_apply, map_sum,
            hpL_u, hqR_u, hUL_u, hUR_u]
      rw [heq]
      exact isStronglyConcentratedMat_disjoint_outer_w2 P a F₀ htMin_ge hmm hinvL hinvR _ _

private theorem shiftFreeze_map_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (a : Fin n → K) (F₀ : Finset (Fin n)) (f : MvPolynomial (Fin n) K) :
    shiftFreeze (fun i => algebraMap K L (a i)) F₀ (MvPolynomial.map (algebraMap K L) f) =
      MvPolynomial.map (algebraMap K L) (shiftFreeze a F₀ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [shiftFreeze]
  | add f₁ f₂ h1 h2 => simp only [map_add, h1, h2]
  | mul_X f₁ k h1 =>
    rw [map_mul, map_mul, map_mul, map_mul, h1]
    congr 1
    simp only [map_X, shiftFreeze, aeval_X]
    split_ifs <;> simp

/-- **Sharp width-2 interval strong `4`-concentration (all fields `K`):** For every width-2
ROABP `P` over **any** field `K` (finite, infinite, positive characteristic, or imperfect), if
`a : Fin n → K` preserves the exact generic rank of every sub-interval of `[p₀, q₀)`, then
`shiftedFrozenInterval P a F₀ p₀ q₀` is strongly `4`-concentrated over `K` for every `F₀`. -/
theorem strong_four_concentration_interval_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hpres : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      ((P.intervalProd p q).map (MvPolynomial.eval a)).rank = genericRank (P.intervalProd p q)) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
  let L := FractionRing K[X]
  let aL : Fin n → L := fun i => algebraMap K L (a i)
  have hpresL : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      (((P.baseChange (E := L)).intervalProd p q).map (MvPolynomial.eval aL)).rank =
        genericRank ((P.baseChange (E := L)).intervalProd p q) := fun p q hp hpq' hq' => by
    rw [P.intervalProd_baseChange]
    exact (rank_eval_eq_genericRank_baseChange (L := L) (P.intervalProd p q) a).mpr
      (hpres p q hp hpq' hq')
  have : Infinite L := infinite_fracPoly K
  have hinf := strong_four_concentration_interval_w2_infinite (P.baseChange (E := L)) aL F₀
    hpq hq hpresL
  have hsf : shiftedFrozenInterval (P.baseChange (E := L)) aL F₀ p₀ q₀ =
      (shiftedFrozenInterval P a F₀ p₀ q₀).map (MvPolynomial.map (algebraMap K L)) :=
    Matrix.ext fun i j => by
      simp only [shiftedFrozenInterval, P.intervalProd_baseChange, Matrix.map_apply]
      exact shiftFreeze_map_algebraMap a F₀ _
  exact (isStronglyConcentratedMat_iff_map (L := L) _).mpr (hsf ▸ hinf)

/-- Convenience bridge: `PreservesAllPaddedRanks` implies strong `4`-concentration of every
unpadded interval `[p, q)` of a width-2 ROABP over any field `K`. -/
theorem strong_four_concentration_of_preservesAllPaddedRanks {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p q) := by
  refine strong_four_concentration_interval_w2 P a F₀ hpq hq fun p' q' _ hpq' hq' => ?_
  by_cases heq : p' = q'
  · subst heq
    rw [P.intervalProd_empty le_rfl, genericRank_one]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) K)).map (MvPolynomial.eval a) =
        1 := map_one (RingHom.mapMatrix (MvPolynomial.eval a))
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  · have h := hpres (p' + 1) q' (by omega) (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at h
    exact h

/-! ### §4. Sharp Width-2 Prefix & Suffix Strong `2`-Concentration -/

private theorem strong_two_concentration_prefix_w2_infinite {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenPrefix P a F₀ b) := by
  classical
  let prefMat : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
    Matrix.of fun _ j => shiftedFrozenPrefix P a F₀ b j
  suffices hmat : IsStronglyConcentratedMat 2 prefMat by
    intro m
    change (fun j => matCoeff prefMat m 0 j) ∈ _
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun r _ _ hx => Submodule.smul_mem _ r hx) (hmat m)
    rintro _ ⟨τ, hτ, rfl⟩
    exact Submodule.subset_span ⟨τ, hτ, rfl⟩
  have hpad_row : ∀ q ≤ n, ∀ j : Fin 2,
      P.paddedIntervalProd 0 q 0 j = ∑ i : Fin 2, C (P.leftVec i) * P.intervalProd 0 q i j := by
    intro q hq j
    cases q with
    | zero =>
      rw [P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.intervalProd_empty le_rfl]
      simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat, Matrix.one_apply]
    | succ q' =>
      rw [← P.paddedIntervalProd_mul (m := 0) le_rfl (Nat.succ_pos _),
        P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.paddedIntervalProd_eq_intervalProd hq]
      simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat, Matrix.mul_apply]
  by_cases hzero : genericRank (P.paddedIntervalProd 0 b) = 0
  · have hz := (genericRank_eq_zero_iff _).mp hzero
    rw [show prefMat = 0 from Matrix.ext fun _ j => by
      have h0 := congrArg (shiftFreeze a F₀) (show ∑ i : Fin 2, C (P.leftVec i) *
        P.intervalProd 0 b i j = 0 by rw [← hpad_row b hb j, hz]; rfl)
      rw [map_zero, map_sum] at h0
      simpa only [prefMat, Matrix.of_apply, shiftedFrozenPrefix, shiftedFrozenInterval, shiftFreeze,
        Matrix.map_apply, map_mul, aeval_C, algebraMap_eq, Matrix.zero_apply] using h0]
    exact isStronglyConcentratedMat_zero 2
  set R1 : Finset (Fin n) := Finset.univ.filter fun t =>
    t.val < b ∧ genericRank (P.intervalProd t.val (t.val + 1)) = 1
  have hinv_not_R1 : ∀ t : Fin n, t.val < b → t ∉ R1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht hnot => by
    have hfac := genericRank_paddedIntervalProd_le_sub P (Nat.zero_le (t.val + 1)) le_rfl ht
    rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at hfac
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := Matrix.rank_le_height _
    have hp := hpres (t.val + 1) (t.val + 1) le_rfl (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at hp
    exact isUnit_layer_eval_of_rank_two P a t (hp.trans (by have := hnot ht; omega))
  by_cases hR1 : R1.Nonempty
  · set tMax := R1.max' hR1
    obtain ⟨htMax_lt, htMax_r1⟩ := (Finset.mem_filter.mp (Finset.max'_mem R1 hR1)).right
    set MR := shiftedFrozenInterval P a F₀ tMax.val (tMax.val + 1)
    set UR := shiftedFrozenInterval P a F₀ (tMax.val + 1) b
    have hp_tMax := hpres (tMax.val + 1) (tMax.val + 1) le_rfl (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega), htMax_r1] at hp_tMax
    obtain ⟨iR, jR, hR0, hMR_fac⟩ := exists_shifted_pivot P a F₀ tMax htMax_r1 hp_tMax
    set hR := MR iR jR
    set uRow : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
      Matrix.of fun _ j => C (P.leftVec j)
    set Mleft := shiftedFrozenInterval P a F₀ 0 tMax.val
    set pR : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) := Matrix.of fun i _ => MR i jR
    set qR : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) := Matrix.of fun _ j => MR iR j
    set μ₀ := (uRow * Mleft * pR) 0 0
    have hfac_l : hR • (uRow * Mleft * MR) = μ₀ • qR := by
      rw [← Matrix.mul_smul, hMR_fac]
      refine Matrix.ext fun r j => ?_
      fin_cases r
      simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.of_apply, μ₀, pR, qR, Fin.sum_univ_two]
      ring
    have houter : hR • prefMat = μ₀ • (qR * UR) := by
      have hp : prefMat = uRow * Mleft * MR * UR := by
        rw [show prefMat = uRow * shiftedFrozenInterval P a F₀ 0 b from Matrix.ext fun _ _ => rfl,
          ← shiftedFrozenInterval_mul P a F₀ (Nat.zero_le (tMax.val + 1)) htMax_lt,
          ← shiftedFrozenInterval_mul P a F₀ (Nat.zero_le tMax.val) (Nat.le_succ _)]
        simp only [Mleft, MR, UR, Matrix.mul_assoc]
      rw [hp, ← Matrix.smul_mul, hfac_l, Matrix.smul_mul]
    have hμ0_ev0 : MvPolynomial.eval 0 μ₀ ≠ 0 := fun hz => by
      have hpad_ne : genericRank (P.paddedIntervalProd 0 (tMax.val + 1)) ≠ 0 := fun h0 =>
        hzero (Nat.eq_zero_of_le_zero
          ((genericRank_paddedIntervalProd_le_sub P le_rfl (Nat.zero_le _) htMax_lt).trans_eq h0))
      have hev_ne : (P.paddedIntervalProd 0 (tMax.val + 1)).map (MvPolynomial.aeval a) ≠ 0 :=
        fun h => hpad_ne (by
          rw [← hpres 0 (tMax.val + 1) (Nat.zero_le _) (by omega), h]
          exact Matrix.rank_eq_zero_iff.mpr rfl)
      apply hev_ne
      refine Matrix.ext fun i j => ?_
      fin_cases i
      · change MvPolynomial.eval a (P.paddedIntervalProd 0 (tMax.val + 1) 0 j) = 0
        rw [hpad_row (tMax.val + 1) (by omega) j, map_sum]
        have h0 := congrArg (MvPolynomial.eval 0) (congrFun (congrFun hfac_l 0) j)
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hz, zero_mul] at h0
        have heq0 := (mul_eq_zero.mp h0).resolve_left hR0
        rw [Matrix.mul_assoc, shiftedFrozenInterval_mul P a F₀ (Nat.zero_le tMax.val)
          (Nat.le_succ _)] at heq0
        simp only [Matrix.mul_apply, uRow, Matrix.of_apply, map_sum, map_mul, eval_C] at heq0 ⊢
        refine (Finset.sum_congr rfl fun k _ => congrArg (P.leftVec k * ·) ?_).trans heq0
        exact (congrFun (congrFun (eval_zero_shiftedFrozenInterval P a F₀ 0 (tMax.val + 1)) k)
          j).symm
      · rw [← P.paddedIntervalProd_mul (m := 0) le_rfl (Nat.succ_pos _),
          P.paddedIntervalProd_singleton ⟨0, by omega⟩]
        simp [UnknownOrderROABP.paddedLayer, UnknownOrderROABP.leftBoundaryMat, Matrix.mul_apply]
    set x₂ := P.order tMax
    let zL : Fin n → MvPolynomial (Fin n) K := fun i =>
      if i = x₂ then X i else if i ∉ F₀ ∧ tMax.val < (P.order.symm i).val then X i else 0
    have hMR_z : ∀ i j, MvPolynomial.aeval zL (MR i j) = MR i j :=
      aeval_shiftedFrozenInterval_eq_self P a F₀ fun v _ h1 h2 => by
        have hv : v = x₂ := by
          rw [← Equiv.apply_symm_apply P.order v]
          exact congrArg P.order (Fin.ext (by omega))
        simp [zL, hv]
    have hUR_z : ∀ i j, MvPolynomial.aeval zL (UR i j) = UR i j :=
      aeval_shiftedFrozenInterval_eq_self P a F₀ fun v hnF hge _ => by
        dsimp only [zL]
        rw [ite_eq_left (show v ∉ F₀ ∧ tMax.val < (P.order.symm v).val from ⟨hnF, hge⟩), ite_self]
    refine isStronglyConcentratedMat_of_pivot_factorization (k := 1) ({x₂} : Finset (Fin n))
      (by simp) houter hR0 hμ0_ev0 zL (fun i => by dsimp only [zL]; split_ifs <;> simp)
      (fun i hi => by
        dsimp only [zL]
        rw [ite_eq_right (fun hv => hi (Finset.mem_singleton.mpr hv))]
        split_ifs <;> simp)
      (hMR_z iR jR) (Matrix.ext fun i j => by
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, qR, Matrix.of_apply,
          hMR_z, hUR_z])
      (MvPolynomial.aeval_mem_of_mem_supported
        (s := {w : Fin n | 0 ≤ (P.order.symm w).val ∧ (P.order.symm w).val < tMax.val + 1})
        (by
          simp only [μ₀, Matrix.mul_apply, uRow, pR, Matrix.of_apply]
          exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem
            ((MvPolynomial.supported K _).algebraMap_mem _)
            (shiftedFrozenInterval_mem_supported_range P a F₀ le_rfl (by omega) l k))
            (shiftedFrozenInterval_mem_supported_range P a F₀ (Nat.zero_le _) le_rfl k jR))
        _ fun w hw => by
          dsimp only [zL]
          by_cases hw2 : w = x₂
          · rw [ite_eq_left hw2]
            exact Algebra.subset_adjoin ⟨w, Finset.mem_coe.mpr (Finset.mem_singleton.mpr hw2), rfl⟩
          · obtain ⟨_, hw2'⟩ : 0 ≤ (P.order.symm w).val ∧
              (P.order.symm w).val < tMax.val + 1 := hw
            rw [ite_eq_right hw2, ite_eq_right (by rintro ⟨_, hgt⟩; omega)]
            exact zero_mem _)
      fun pt => by
        have hMR_u : ∀ j, MvPolynomial.aeval (fun v =>
            if v ∈ ({x₂} : Finset (Fin n)) then C (pt v) else X v) (MR iR j) =
            C (MvPolynomial.eval pt (MR iR j)) := fun j =>
          aeval_eq_C_eval_of_mem_supported pt
            (shiftedFrozenInterval_singleton_mem_supported P a F₀ tMax iR j)
            fun v hv => by simp [x₂, Set.mem_singleton_iff.mp hv]
        have hUR_u : ∀ i j, MvPolynomial.aeval (fun v =>
            if v ∈ ({x₂} : Finset (Fin n)) then C (pt v) else X v) (UR i j) = UR i j :=
          aeval_shiftedFrozenInterval_eq_self P a F₀ fun v _ hge _ => by
            have hne : v ≠ x₂ := fun h => by subst h; simp [x₂] at hge
            simp [hne]
        have heq : (qR * UR).map (MvPolynomial.aeval fun v =>
            if v ∈ ({x₂} : Finset (Fin n)) then C (pt v) else X v) =
            (Matrix.of fun (_ : Fin 1) j =>
              (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (MR iR j))) * UR :=
          Matrix.ext fun i j => by
            simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, qR, Matrix.of_apply,
              hMR_u, hUR_u]
        rw [heq]
        exact invertible_w2_row_conc P a F₀ (fun t ht1 ht2 => hinv_not_R1 t ht2 fun hm =>
          not_le.mpr (show tMax < t from ht1) (Finset.le_max' R1 t hm)) _
  · rw [Finset.not_nonempty_iff_eq_empty] at hR1
    rw [show prefMat = (Matrix.of fun (_ : Fin 1) j => C (P.leftVec j)) *
      shiftedFrozenInterval P a F₀ 0 b from Matrix.ext fun _ _ => rfl]
    exact (invertible_w2_row_conc P a F₀
      (fun t _ ht => hinv_not_R1 t ht (hR1 ▸ Finset.notMem_empty t)) P.leftVec).mono (by decide)

/-- **Sharp width-2 prefix row-vector strong `2`-concentration (all fields `K`):** If `a`
preserves all padded interval generic ranks of a width-2 ROABP `P`, then for every frozen `F₀`
and `b ≤ n`, `shiftedFrozenPrefix P a F₀ b` is strongly `2`-concentrated over `K`. -/
theorem strong_two_concentration_prefix_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenPrefix P a F₀ b) := by
  let L := FractionRing K[X]
  let aL : Fin n → L := fun i => algebraMap K L (a i)
  have hpresL : PreservesAllPaddedRanks (P.baseChange (E := L)) aL := fun p q hpq hq => by
    rw [P.paddedIntervalProd_baseChange]
    exact (rank_eval_eq_genericRank_baseChange (L := L) (P.paddedIntervalProd p q) a).mpr
      (hpres p q hpq hq)
  have : Infinite L := infinite_fracPoly K
  have hinf := strong_two_concentration_prefix_w2_infinite (P.baseChange (E := L)) aL F₀ hb hpresL
  have hvec : shiftedFrozenPrefix (P.baseChange (E := L)) aL F₀ b =
      fun j => MvPolynomial.map (algebraMap K L) (shiftedFrozenPrefix P a F₀ b j) :=
    funext fun j => by
      simp only [shiftedFrozenPrefix, map_sum, map_mul, map_C, shiftedFrozenInterval,
        P.intervalProd_baseChange, Matrix.map_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (shiftFreeze_map_algebraMap a F₀ _)
  exact isStronglyConcentratedVec_of_map (L := L) (hvec ▸ hinf)

/-- **Sharp width-2 suffix column-vector strong `2`-concentration (all fields `K`):** By
reversed-order transposition, if `a` preserves all padded interval generic ranks of a width-2
ROABP `P`, then for every frozen `F₀` and `a₀ ≤ n`, `shiftedFrozenSuffix P a F₀ a₀` is strongly
`2`-concentrated over `K`. -/
theorem strong_two_concentration_suffix_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {a₀ : ℕ} (ha₀ : a₀ ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenSuffix P a F₀ a₀) := by
  have hpres_tr : PreservesAllPaddedRanks P.transpose a := fun p q hpq hq => by
    have hsub := P.paddedIntervalProd_transpose (p := n + 1 - q) (q := n + 1 - p)
      (by omega) (by omega)
    rw [show n + 1 - (n + 1 - p) = p by omega, show n + 1 - (n + 1 - q) = q by omega] at hsub
    rw [hsub]
    have h1 : ((P.paddedIntervalProd (n + 1 - q) (n + 1 - p)).transpose.map
        (MvPolynomial.aeval a)).rank =
        ((P.paddedIntervalProd (n + 1 - q) (n + 1 - p)).map (MvPolynomial.aeval a)).rank :=
      Matrix.rank_transpose _
    have h2 : genericRank (P.paddedIntervalProd (n + 1 - q) (n + 1 - p)).transpose =
        genericRank (P.paddedIntervalProd (n + 1 - q) (n + 1 - p)) := Matrix.rank_transpose _
    rw [h1, h2]
    exact hpres (n + 1 - q) (n + 1 - p) (by omega) (by omega)
  have hpref :=
    strong_two_concentration_prefix_w2 P.transpose a F₀ (b := n - a₀) (by omega) hpres_tr
  have heq : shiftedFrozenSuffix P a F₀ a₀ = shiftedFrozenPrefix P.transpose a F₀ (n - a₀) :=
    funext fun i => by
      simp only [shiftedFrozenSuffix, shiftedFrozenPrefix, shiftedFrozenInterval]
      have htr := P.intervalProd_transpose ha₀ le_rfl
      rw [Nat.sub_self] at htr
      rw [htr]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [UnknownOrderROABP.transpose, Matrix.map_apply, Matrix.transpose_apply, mul_comm]
  rwa [heq]

end Cslib.Circuits.Arithmetic.SumROABPPit
