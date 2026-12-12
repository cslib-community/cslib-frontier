/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleRange
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Slot Compression Unitary and Stability Lemma

This module constructs Zhandry's single-slot Householder compression involution `localDecomp` on
`ℂ^{Option Y}` and the single-slot compressed phase oracle `compPhaseStep`, proving the single-slot
recording error bound and the Master Single-Slot Compressed-Oracle Stability Lemma.

## Main definitions

* `Cslib.Crypto.QROM.uniformSome`, `Cslib.Crypto.QROM.decompDiff`: uniform superposition `|+⟩` over
  populated entries `some y` and the Householder reflection axis `|none⟩ - |+⟩`.
* `Cslib.Crypto.QROM.localDecomp`: single-slot Householder compression involution on `ℂ^{Option Y}`
  exchanging `|none⟩` and `|+⟩ = |Y|^{-1/2} ∑_y |some y⟩`.
* `Cslib.Crypto.QROM.phaseOpt`, `Cslib.Crypto.QROM.compPhaseStep`: diagonal phase unitary on
  `Option Y` and single-slot compressed phase oracle `localDecomp ∘ phaseOpt R u ∘ localDecomp`.

## Main results

* `Cslib.Crypto.QROM.norm_sq_projOutcomes_ne_localDecomp_ket_some`: single-slot recording error
  `‖P_{≠ some y} (localDecomp |some y⟩)‖² ≤ 2 / |Y|`.
* `Cslib.Crypto.QROM.norm_sq_projOutcomes_ne_compPhaseStep_ket_some`: off-diagonal transition bound
  `‖P_{≠ some y₀} (compPhaseStep R u |some y₀⟩)‖² ≤ 6 / |Y|` for `u ≠ 0`.
* `Cslib.Crypto.QROM.compPhaseStep_transition_norm_le`: Master Single-Slot Stability Lemma
  `‖P_P (compPhaseStep R u ψ)‖ ≤ √(6 * |F| / |Y|) * ‖ψ‖`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Single-slot compression unitary `localDecomp` -/

section LocalDecomp

variable (Y : Type*) [Fintype Y]

/-- Uniform superposition `|+⟩ = |Y|^{-1/2} ∑_{y : Y} |some y⟩` over populated database entries. -/
noncomputable def uniformSome : EuclideanSpace ℂ (Option Y) :=
  WithLp.toLp 2 fun d =>
    match d with
    | none => 0
    | some _ => (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)

/-- Value of `uniformSome Y` at `none`. -/
@[simp] theorem uniformSome_apply_none : (uniformSome Y).ofLp none = 0 := by rfl

/-- Value of `uniformSome Y` at `some y`. -/
@[simp] theorem uniformSome_apply_some (y : Y) :
    (uniformSome Y).ofLp (some y) = (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) := by rfl

/-- Squared norm of `uniformSome Y` is `1` for nonempty `Y`. -/
theorem norm_sq_uniformSome [Nonempty Y] : ‖uniformSome Y‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  simp only [uniformSome_apply_none, norm_zero, zero_pow two_ne_zero, zero_add,
    uniformSome_apply_some, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- `uniformSome Y` is a unit vector for nonempty `Y`. -/
theorem norm_uniformSome [Nonempty Y] : ‖uniformSome Y‖ = 1 := by
  nlinarith [norm_sq_uniformSome Y, norm_nonneg (uniformSome Y)]

variable [DecidableEq Y]

/-- `|none⟩` and `uniformSome Y` are orthogonal. -/
theorem inner_ket_none_uniformSome :
    inner ℂ (ket (none : Option Y)) (uniformSome Y) = 0 := by
  simp [ket, EuclideanSpace.inner_single_left]

/-- `uniformSome Y` and `|none⟩` are orthogonal. -/
theorem inner_uniformSome_ket_none :
    inner ℂ (uniformSome Y) (ket (none : Option Y)) = 0 := by
  rw [← inner_conj_symm, inner_ket_none_uniformSome, map_zero]

/-- Reflection axis `|none⟩ - |+⟩` of norm squared `2`. -/
noncomputable def decompDiff : EuclideanSpace ℂ (Option Y) :=
  ket (none : Option Y) - uniformSome Y

/-- `⟨decompDiff Y, decompDiff Y⟩ = 2`. -/
theorem inner_decompDiff_self [Nonempty Y] : inner ℂ (decompDiff Y) (decompDiff Y) = 2 := by
  rw [decompDiff, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_ket_none_uniformSome, inner_uniformSome_ket_none,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_ket, norm_uniformSome]
  norm_num

/-- **Zhandry's single-slot compression involution (`localDecomp`)**: the Householder reflection
`ψ ↦ ψ - ⟨|none⟩ - |+⟩, ψ⟩ • (|none⟩ - |+⟩)` exchanging `|none⟩ ↔ |+⟩` and fixing their orthogonal
complement. -/
noncomputable def localDecomp [Nonempty Y] :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) where
  toFun ψ := ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y
  invFun ψ := ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y
  map_add' ψ₁ ψ₂ := by
    rw [inner_add_right, add_smul]
    abel
  map_smul' c ψ := by
    simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
  left_inv ψ := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_decompDiff_self]
    module
  right_inv ψ := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_decompDiff_self]
    module
  norm_map' ψ := by
    have hd : ‖decompDiff Y‖ ^ 2 = 2 := by
      have h := congrArg RCLike.re (inner_decompDiff_self Y)
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re, RCLike.re_to_complex] at h
      simpa using h
    have hre : RCLike.re (inner ℂ ψ (inner ℂ (decompDiff Y) ψ • decompDiff Y)) =
        ‖inner ℂ (decompDiff Y) ψ‖ ^ 2 := by
      rw [inner_smul_right, RCLike.re_to_complex, ← inner_conj_symm ψ (decompDiff Y),
        Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y‖ ^ 2 = ‖ψ‖ ^ 2
    rw [@norm_sub_sq ℂ, norm_smul, mul_pow, hd, hre]
    ring

variable [Nonempty Y]

/-- Explicit formula for `localDecomp Y ψ`. -/
theorem localDecomp_apply_eq (ψ : EuclideanSpace ℂ (Option Y)) :
    localDecomp Y ψ = ψ - inner ℂ (decompDiff Y) ψ • decompDiff Y := by
  rfl

/-- `localDecomp Y` is its own inverse. -/
@[simp] theorem localDecomp_symm_eq : (localDecomp Y).symm = localDecomp Y := by
  rfl

/-- `localDecomp Y` is involutive. -/
@[simp] theorem localDecomp_involutive (ψ : EuclideanSpace ℂ (Option Y)) :
    localDecomp Y (localDecomp Y ψ) = ψ :=
  (localDecomp Y).left_inv ψ

/-- `localDecomp Y` is self-adjoint. -/
theorem inner_localDecomp (φ ψ : EuclideanSpace ℂ (Option Y)) :
    inner ℂ φ (localDecomp Y ψ) = inner ℂ (localDecomp Y φ) ψ := by
  simpa only [localDecomp_involutive] using (localDecomp Y).inner_map_map (localDecomp Y φ) ψ

/-- `localDecomp Y` maps `|none⟩` to `|+⟩`. -/
@[simp] theorem localDecomp_ket_none :
    localDecomp Y (ket (none : Option Y)) = uniformSome Y := by
  rw [localDecomp_apply_eq, decompDiff, inner_sub_left, inner_self_eq_norm_sq_to_K, norm_ket,
    inner_uniformSome_ket_none]
  simp only [map_one, one_pow, sub_zero, one_smul, sub_sub_cancel]

/-- `localDecomp Y` maps `|+⟩` to `|none⟩`. -/
@[simp] theorem localDecomp_uniformSome :
    localDecomp Y (uniformSome Y) = ket (none : Option Y) := by
  rw [← localDecomp_ket_none, localDecomp_involutive]

/-- `localDecomp Y` fixes any vector orthogonal to both `|none⟩` and `|+⟩`. -/
theorem localDecomp_of_orth {v : EuclideanSpace ℂ (Option Y)}
    (h1 : inner ℂ (ket (none : Option Y)) v = 0) (h2 : inner ℂ (uniformSome Y) v = 0) :
    localDecomp Y v = v := by
  rw [localDecomp_apply_eq, decompDiff, inner_sub_left, h1, h2, sub_self, zero_smul, sub_zero]

/-- Explicit action of `localDecomp Y` on `|some y⟩`. -/
theorem localDecomp_ket_some (y : Y) :
    localDecomp Y (ket (some y)) =
      ket (some y) + (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) • decompDiff Y := by
  have h1 : inner ℂ (ket (none : Option Y)) (ket (some y)) = 0 := by
    simp [ket, EuclideanSpace.inner_single_left]
  have h2 : inner ℂ (uniformSome Y) (ket (some y)) =
      (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) := by
    simp [ket, EuclideanSpace.inner_single_right]
  rw [localDecomp_apply_eq, decompDiff, inner_sub_left, h1, h2, zero_sub, neg_smul,
    sub_neg_eq_add]

/-- **Single-slot Zhandry Recording Error**: applying `localDecomp` to `|some y⟩` places squared
norm at most `2 / |Y|` on basis states other than `|some y⟩`. -/
theorem norm_sq_projOutcomes_ne_localDecomp_ket_some (y : Y) :
    ‖projOutcomes (· ≠ some y) (localDecomp Y (ket (some y)))‖ ^ 2 ≤
      2 / (Fintype.card Y : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_inv : ((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hcard.le]
  rw [norm_projOutcomes_sq, measureProb, sum_filter, Fintype.sum_option]
  have hnone :
      (if (none : Option Y) ≠ some y then
        ‖(localDecomp Y (ket (some y))).ofLp none‖ ^ 2 else 0) = (Fintype.card Y : ℝ)⁻¹ := by
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, localDecomp_ket_some,
      WithLp.ofLp_add, Pi.add_apply, ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      decompDiff, WithLp.ofLp_sub, Pi.sub_apply, uniformSome_apply_none, sub_zero, mul_one,
      zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq_inv]
  have hsome :
      ∑ y' : Y, (if some y' ≠ some y then
        ‖(localDecomp Y (ket (some y))).ofLp (some y')‖ ^ 2 else 0) ≤
        (Fintype.card Y : ℝ)⁻¹ := by
    have hterm (y' : Y) :
        (if some y' ≠ some y then
          ‖(localDecomp Y (ket (some y))).ofLp (some y')‖ ^ 2 else 0) ≤
          ((Fintype.card Y : ℝ)⁻¹) ^ 2 := by
      by_cases hy : y' = y
      · simp [hy]
      · simp only [ne_eq, Option.some.injEq, hy, not_false_eq_true, ↓reduceIte,
          localDecomp_ket_some, WithLp.ofLp_add, Pi.add_apply, ket_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, decompDiff, WithLp.ofLp_sub, Pi.sub_apply, reduceCtorEq,
          uniformSome_apply_some, zero_sub, mul_neg, zero_add, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        rw [← sq, hsq_inv]
    calc
      ∑ y' : Y, (if some y' ≠ some y then
          ‖(localDecomp Y (ket (some y))).ofLp (some y')‖ ^ 2 else 0)
          ≤ ∑ _y' : Y, ((Fintype.card Y : ℝ)⁻¹) ^ 2 := sum_le_sum fun y' _ => hterm y'
      _ = (Fintype.card Y : ℝ)⁻¹ := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp [hcard.ne']
  rw [hnone]
  linarith [show (2 : ℝ) / Fintype.card Y = (Fintype.card Y : ℝ)⁻¹ + (Fintype.card Y : ℝ)⁻¹ by
    ring]

end LocalDecomp

/-! ### Compressed phase step & Master Single-Slot Stability Lemma -/

section CompPhaseStep

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (R : QromRange Y)

/-- Diagonal phase unitary on `Option Y` for frequency `u : Y`: `none ↦ 1`, `some h ↦ R.char u h`.
-/
noncomputable def phaseOpt (u : Y) :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) where
  toFun ψ := WithLp.toLp 2 fun d =>
    match d with
    | none => ψ.ofLp none
    | some h => R.char u h * ψ.ofLp (some h)
  invFun ψ := WithLp.toLp 2 fun d =>
    match d with
    | none => ψ.ofLp none
    | some h => star (R.char u h) * ψ.ofLp (some h)
  map_add' ψ₁ ψ₂ := by
    ext d
    cases d <;> simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    ext d
    cases d
    · rfl
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv ψ := by
    ext d
    cases d with
    | none => rfl
    | some h =>
      change star (R.char u h) * (R.char u h * ψ.ofLp (some h)) = ψ.ofLp (some h)
      rw [← mul_assoc, R.star_char_mul_char, one_mul]
  right_inv ψ := by
    ext d
    cases d with
    | none => rfl
    | some h =>
      change R.char u h * (star (R.char u h) * ψ.ofLp (some h)) = ψ.ofLp (some h)
      rw [← mul_assoc, R.char_mul_star_char, one_mul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_option,
      Fintype.sum_option]
    congr 1
    exact sum_congr rfl fun h _ => by
      change ‖R.char u h * ψ.ofLp (some h)‖ ^ 2 = ‖ψ.ofLp (some h)‖ ^ 2
      simp only [norm_mul, R.norm_char, one_mul]

/-- Value of `phaseOpt R u ψ` at `none`. -/
@[simp] theorem phaseOpt_apply_none (u : Y) (ψ : EuclideanSpace ℂ (Option Y)) :
    (phaseOpt R u ψ).ofLp none = ψ.ofLp none := by rfl

/-- Value of `phaseOpt R u ψ` at `some h`. -/
@[simp] theorem phaseOpt_apply_some (u : Y) (ψ : EuclideanSpace ℂ (Option Y)) (h : Y) :
    (phaseOpt R u ψ).ofLp (some h) = R.char u h * ψ.ofLp (some h) := by rfl

/-- At frequency `u = 0`, `phaseOpt R 0` is the identity. -/
@[simp] theorem phaseOpt_zero (ψ : EuclideanSpace ℂ (Option Y)) :
    phaseOpt R 0 ψ = ψ := by
  ext d
  cases d with
  | none => rfl
  | some h => simp only [phaseOpt_apply_some, R.char_zero_left, one_mul]

/-- `phaseOpt R u` fixes `|none⟩`. -/
@[simp] theorem phaseOpt_ket_none (u : Y) :
    phaseOpt R u (ket (none : Option Y)) = ket (none : Option Y) := by
  ext d
  cases d with
  | none => rfl
  | some h => simp only [phaseOpt_apply_some, ket_apply, reduceCtorEq, ↓reduceIte, mul_zero]

/-- `phaseOpt R u` multiplies `|some h⟩` by `R.char u h`. -/
@[simp] theorem phaseOpt_ket_some (u h : Y) :
    phaseOpt R u (ket (some h)) = R.char u h • ket (some h) := by
  ext d
  cases d with
  | none => simp [ket_apply]
  | some h' => by_cases hh : h' = h <;> simp [hh, ket_apply]

/-- The inverse of `phaseOpt R u` is `phaseOpt R (-u)`. -/
theorem phaseOpt_symm_eq_neg (u : Y) : (phaseOpt R u).symm = phaseOpt R (-u) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  ext d
  cases d with
  | none => rfl
  | some h => exact congrArg (· * ψ.ofLp (some h)) (R.char_neg_left u h)

/-- Single-slot compressed phase oracle `localDecomp ∘ phaseOpt R u ∘ localDecomp`. -/
noncomputable def compPhaseStep (u : Y) :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) :=
  (localDecomp Y).trans ((phaseOpt R u).trans (localDecomp Y))

/-- Unfolding lemma for `compPhaseStep R u ψ`. -/
theorem compPhaseStep_eq (u : Y) (ψ : EuclideanSpace ℂ (Option Y)) :
    compPhaseStep R u ψ = localDecomp Y (phaseOpt R u (localDecomp Y ψ)) := by
  rfl

/-- At frequency `u = 0`, `compPhaseStep R 0` is the identity. -/
@[simp] theorem compPhaseStep_zero (ψ : EuclideanSpace ℂ (Option Y)) :
    compPhaseStep R 0 ψ = ψ := by
  simp only [compPhaseStep, LinearIsometryEquiv.trans_apply, phaseOpt_zero, localDecomp_involutive]

/-- The inverse of `compPhaseStep R u` is `compPhaseStep R (-u)`. -/
theorem compPhaseStep_symm_eq_neg (u : Y) :
    (compPhaseStep R u).symm = compPhaseStep R (-u) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (compPhaseStep R u).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [compPhaseStep, LinearIsometryEquiv.trans_apply, localDecomp_involutive]
  rw [← phaseOpt_symm_eq_neg, LinearIsometryEquiv.apply_symm_apply, localDecomp_involutive]

/-- Adjoint identity for `compPhaseStep`. -/
theorem inner_compPhaseStep (u : Y) (φ ψ : EuclideanSpace ℂ (Option Y)) :
    inner ℂ φ (compPhaseStep R u ψ) = inner ℂ (compPhaseStep R (-u) φ) ψ := by
  have h := (compPhaseStep R u).inner_map_map ((compPhaseStep R u).symm φ) ψ
  rw [LinearIsometryEquiv.apply_symm_apply, compPhaseStep_symm_eq_neg] at h
  exact h

private theorem inner_uniformSome_phaseOpt_uniformSome {u : Y} (hu : u ≠ 0) :
    inner ℂ (uniformSome Y) (phaseOpt R u (uniformSome Y)) = 0 := by
  let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp only [uniformSome_apply_none, inner_zero_left, zero_add]
  simp only [uniformSome_apply_some, phaseOpt_apply_some, RCLike.inner_apply', Complex.conj_ofReal]
  have hfac : ∑ h : Y, (c * (R.char u h * c)) = (c * c) * ∑ h : Y, R.char u h := by
    rw [mul_sum]; exact sum_congr rfl fun h _ => by ring
  change ∑ h : Y, (c * (R.char u h * c)) = 0
  rw [hfac, R.sum_char_eq_zero u hu, mul_zero]

private theorem compPhaseStep_ket_some_decomp {u : Y} (hu : u ≠ 0) (y₀ : Y) :
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    compPhaseStep R u (ket (some y₀)) =
      R.char u y₀ • ket (some y₀) +
        ((R.char u y₀ * c) • ket (none : Option Y) +
          ((1 - R.char u y₀) * c) • uniformSome Y -
          c • phaseOpt R u (uniformSome Y)) := by
  intro c
  let v : EuclideanSpace ℂ (Option Y) := phaseOpt R u (uniformSome Y)
  have hnone_v : inner ℂ (ket (none : Option Y)) v = 0 := by
    simp [v, ket, EuclideanSpace.inner_single_left]
  have hdecomp_v : localDecomp Y v = v :=
    localDecomp_of_orth Y hnone_v (inner_uniformSome_phaseOpt_uniformSome R hu)
  simp only [compPhaseStep, LinearIsometryEquiv.trans_apply]
  rw [localDecomp_ket_some, decompDiff, map_add, map_smul, map_sub, phaseOpt_ket_some,
    phaseOpt_ket_none]
  change localDecomp Y (R.char u y₀ • ket (some y₀) + c • (ket none - v)) = _
  rw [map_add, map_smul, map_smul, map_sub, localDecomp_ket_some, localDecomp_ket_none,
    hdecomp_v, decompDiff]
  change R.char u y₀ • (ket (some y₀) + c • (ket none - uniformSome Y)) +
      c • (uniformSome Y - v) =
    R.char u y₀ • ket (some y₀) +
      ((R.char u y₀ * c) • ket none + ((1 - R.char u y₀) * c) • uniformSome Y - c • v)
  module

/-- **Core Zhandry transition estimate**: for `u ≠ 0` and any `y₀ : Y`, the component of
`compPhaseStep R u |some y₀⟩` off the diagonal `d ≠ some y₀` has squared norm at most `6 / |Y|`. -/
theorem norm_sq_projOutcomes_ne_compPhaseStep_ket_some {u : Y} (hu : u ≠ 0) (y₀ : Y) :
    ‖projOutcomes (· ≠ some y₀) (compPhaseStep R u (ket (some y₀)))‖ ^ 2 ≤
      6 / (Fintype.card Y : ℝ) := by
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
  let v : EuclideanSpace ℂ (Option Y) := phaseOpt R u (uniformSome Y)
  let w : EuclideanSpace ℂ (Option Y) :=
    (R.char u y₀ * c) • ket (none : Option Y) + ((1 - R.char u y₀) * c) • uniformSome Y - c • v
  have hproj_diag : projOutcomes (· ≠ some y₀) (R.char u y₀ • ket (some y₀)) = 0 := by
    ext d; by_cases hd : d = some y₀ <;> simp [hd, ket_apply]
  have hproj_eq : projOutcomes (· ≠ some y₀) (compPhaseStep R u (ket (some y₀))) =
      projOutcomes (· ≠ some y₀) w := by
    rw [show compPhaseStep R u (ket (some y₀)) = R.char u y₀ • ket (some y₀) + w from
      compPhaseStep_ket_some_decomp R hu y₀, map_add, hproj_diag, zero_add]
  have hnone_v : inner ℂ (ket (none : Option Y)) v = 0 := by
    simp [v, ket, EuclideanSpace.inner_single_left]
  have huni_v : inner ℂ (uniformSome Y) v = 0 := inner_uniformSome_phaseOpt_uniformSome R hu
  have h12 : inner ℂ ((R.char u y₀ * c) • ket (none : Option Y))
      (((1 - R.char u y₀) * c) • uniformSome Y) = 0 := by
    simp [inner_smul_left, inner_smul_right, inner_ket_none_uniformSome]
  have h3 : inner ℂ ((R.char u y₀ * c) • ket (none : Option Y) +
      ((1 - R.char u y₀) * c) • uniformSome Y) (c • v) = 0 := by
    simp [inner_add_left, inner_smul_left, inner_smul_right, hnone_v, huni_v]
  have hw_sq : ‖w‖ ^ 2 =
      (1 + ‖1 - R.char u y₀‖ ^ 2 + 1) * (Fintype.card Y : ℝ)⁻¹ := by
    have hc_sq : ‖c‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
      simp only [c, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hcard.le]
    have hv_norm : ‖v‖ = 1 := by rw [(phaseOpt R u).norm_map, norm_uniformSome]
    dsimp only [w]
    rw [@norm_sub_sq ℂ, h3, map_zero, mul_zero, sub_zero, @norm_add_sq ℂ, h12, map_zero,
      mul_zero, add_zero, norm_smul, norm_smul, norm_smul, norm_ket, norm_uniformSome, hv_norm,
      mul_one, mul_one, mul_one, norm_mul, norm_mul, mul_pow, mul_pow, R.norm_char, one_pow,
      one_mul, hc_sq]
    ring
  have h1m : ‖1 - R.char u y₀‖ ≤ 2 :=
    (norm_sub_le (1 : ℂ) (R.char u y₀)).trans_eq (by rw [norm_one, R.norm_char]; norm_num)
  have hproj_le : ‖projOutcomes (· ≠ some y₀) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_projOutcomes_sq, ← measureProb_univ]
    exact measureProb_le_measureProb_univ w _
  rw [hproj_eq]
  refine hproj_le.trans ?_
  rw [hw_sq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (1 - R.char u y₀)]) (by positivity)

private theorem inner_projOutcomes_left_eq {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (φ ψ : EuclideanSpace ℂ ι) (hψ : ∀ x, ¬ p x → ψ.ofLp x = 0) :
    inner ℂ (projOutcomes p φ) ψ = inner ℂ φ ψ := by
  have hψ' : projOutcomes p ψ = ψ := by
    ext x
    simp only [projOutcomes_apply]
    split_ifs with hx
    · rfl
    · exact (hψ x hx).symm
  have hzero : inner ℂ (projOutcomes (fun x => ¬ p x) φ) ψ = 0 := by
    rw [← hψ']
    exact inner_projOutcomes_eq_zero (fun x => ¬ p x) p (fun _ h => h.1 h.2) φ ψ
  conv_rhs => rw [← projOutcomes_add_projOutcomes_not p φ, inner_add_left, hzero, add_zero]

private theorem compPhaseStep_transition_of_bad_sub
    (P : Option Y → Prop) [DecidablePred P] (F : Finset Y)
    (hbad_sub : ∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ P d)
    {u : Y} (hu : u ≠ 0) (ψ : EuclideanSpace ℂ (Option Y))
    (hsupp : ∀ d : Option Y, P d → ψ.ofLp d = 0) :
    ‖projOutcomes P (compPhaseStep R u ψ)‖ ≤
      Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_projOutcomes_sq, measureProb]
  have hsub : univ.filter P ⊆ F.image Option.some := fun d hd => by
    by_contra hnot
    exact hbad_sub d (fun y hy hdy => hnot (mem_image.mpr ⟨y, hy, hdy.symm⟩)) (mem_filter.mp hd).2
  have hterm (y₀ : Y) (hy₀ : ψ.ofLp (some y₀) = 0) :
      ‖(compPhaseStep R u ψ).ofLp (some y₀)‖ ^ 2 ≤ (6 / (Fintype.card Y : ℝ)) * ‖ψ‖ ^ 2 := by
    have hamp : (compPhaseStep R u ψ).ofLp (some y₀) =
        inner ℂ (projOutcomes (· ≠ some y₀) (compPhaseStep R (-u) (ket (some y₀)))) ψ := by
      have hket : (compPhaseStep R u ψ).ofLp (some y₀) =
          inner ℂ (ket (some y₀)) (compPhaseStep R u ψ) := by
        simp [ket, EuclideanSpace.inner_single_left]
      rw [hket, inner_compPhaseStep,
        inner_projOutcomes_left_eq (· ≠ some y₀) _ ψ (by simpa using hy₀)]
    rw [hamp]
    calc
      ‖inner ℂ (projOutcomes (· ≠ some y₀) (compPhaseStep R (-u) (ket (some y₀)))) ψ‖ ^ 2
          ≤ (‖projOutcomes (· ≠ some y₀) (compPhaseStep R (-u) (ket (some y₀)))‖ * ‖ψ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖projOutcomes (· ≠ some y₀) (compPhaseStep R (-u) (ket (some y₀)))‖ ^ 2 * ‖ψ‖ ^ 2 :=
        mul_pow _ _ 2
      _ ≤ (6 / (Fintype.card Y : ℝ)) * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (norm_sq_projOutcomes_ne_compPhaseStep_ket_some R (neg_ne_zero.mpr hu) y₀) (sq_nonneg _)
  calc
    ∑ d ∈ univ.filter P, ‖(compPhaseStep R u ψ).ofLp d‖ ^ 2
        ≤ ∑ _d ∈ univ.filter P, (6 / (Fintype.card Y : ℝ)) * ‖ψ‖ ^ 2 :=
      sum_le_sum fun d hd => by
        obtain ⟨y₀, _, rfl⟩ := mem_image.mp (hsub hd)
        exact hterm y₀ (hsupp _ (mem_filter.mp hd).2)
    _ ≤ (F.card : ℝ) * ((6 / (Fintype.card Y : ℝ)) * ‖ψ‖ ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
      have hcard_le : ((univ.filter P).card : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_image_le
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 6 * (F.card : ℝ) / (Fintype.card Y : ℝ) * ‖ψ‖ ^ 2 := by ring

/-- **Master Single-Slot Compressed-Oracle Stability Lemma**:
If `P : Option Y → Prop` is constant on `{d : Option Y | ∀ y ∈ F, d ≠ some y}`, then for every
frequency `u : Y` and every vector `ψ` supported on `{d | ¬ P d}`,
`‖projOutcomes P (compPhaseStep R u ψ)‖ ≤ √(6 * F.card / |Y|) * ‖ψ‖`. -/
theorem compPhaseStep_transition_norm_le
    (P : Option Y → Prop) [DecidablePred P] (F : Finset Y)
    (hstable :
      (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → ¬ P d) ∨
      (∀ d : Option Y, (∀ y ∈ F, d ≠ some y) → P d))
    (u : Y) (ψ : EuclideanSpace ℂ (Option Y))
    (hsupp : ∀ d : Option Y, P d → ψ.ofLp d = 0) :
    ‖projOutcomes P (compPhaseStep R u ψ)‖ ≤
      Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖ψ‖ := by
  by_cases hu : u = 0
  · subst hu
    have hzero : projOutcomes P (compPhaseStep R 0 ψ) = 0 := by
      ext d; rw [compPhaseStep_zero, projOutcomes_apply]
      by_cases hP : P d <;> simp [hP, hsupp]
    rw [hzero, norm_zero]; positivity
  · rcases hstable with hbad_sub | hgood_sub
    · exact compPhaseStep_transition_of_bad_sub R P F hbad_sub hu ψ hsupp
    · set φ := projOutcomes P (compPhaseStep R u ψ)
      have hφ_supp : ∀ d : Option Y, ¬ P d → φ.ofLp d = 0 := fun d hd => by simp [φ, hd]
      have hdual := compPhaseStep_transition_of_bad_sub R (fun d => ¬ P d) F
        (fun d hd hnd => hnd (hgood_sub d hd)) (neg_ne_zero.mpr hu) φ hφ_supp
      have hself : inner ℂ φ (compPhaseStep R u ψ) = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm, ← inner_projOutcomes_left_eq P (compPhaseStep R u ψ) φ hφ_supp,
          inner_conj_symm, inner_self_eq_norm_sq_to_K, ← map_pow]
        rfl
      have hsq : ‖φ‖ ^ 2 ≤
          Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ * ‖ψ‖ := by
        calc
          ‖φ‖ ^ 2 = ‖((‖φ‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          _ = ‖inner ℂ (projOutcomes (fun d => ¬ P d) (compPhaseStep R (-u) φ)) ψ‖ := by
            rw [← hself, inner_compPhaseStep,
              inner_projOutcomes_left_eq (fun d => ¬ P d) _ ψ (fun d hd => hsupp d (not_not.mp hd))]
          _ ≤ ‖projOutcomes (fun d => ¬ P d) (compPhaseStep R (-u) φ)‖ * ‖ψ‖ :=
            norm_inner_le_norm _ _
          _ ≤ Real.sqrt (6 * (F.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ * ‖ψ‖ :=
            mul_le_mul_of_nonneg_right hdual (norm_nonneg _)
      by_cases hφ : ‖φ‖ = 0
      · rw [hφ]; positivity
      · have hpos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ)
        nlinarith

end CompPhaseStep

/-! ### Non-vacuity witnesses -/

/-- Non-vacuous `BitString 3` (`|Y| = 8`) single-slot recording and stability bounds `< 1`, and
`ZMod 7` (`|Y| = 7`) off-diagonal transition bound `< 1`. -/
private example :
    ‖projOutcomes (· ≠ some (0 : BitString 3))
        (localDecomp (BitString 3) (ket (some 0)))‖ ^ 2 < 1 ∧
    ‖projOutcomes (· = some (0 : BitString 3))
        (compPhaseStep (bitStringQromRange 3) (fun _ => true)
          (ket (none : Option (BitString 3))))‖ < 1 ∧
    ‖projOutcomes (· ≠ some (0 : ZMod 7))
        (compPhaseStep (zModQromRange 7) 1 (ket (some 0)))‖ ^ 2 < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_sq_projOutcomes_ne_localDecomp_ket_some (BitString 3) 0
    have hc : (Fintype.card (BitString 3) : ℝ) = 8 := by norm_num [Cslib.BitString.card]
    rw [hc] at h
    linarith
  · have h := compPhaseStep_transition_norm_le (bitStringQromRange 3)
      (· = some (0 : BitString 3)) {0}
      (Or.inl fun d hd hEq => hd 0 (mem_singleton_self 0) hEq)
      (fun _ => true) (ket (none : Option (BitString 3)))
      (fun d hd => by subst hd; simp [ket_apply])
    have hc : (Fintype.card (BitString 3) : ℝ) = 8 := by norm_num [Cslib.BitString.card]
    have hlt : Real.sqrt (6 * (({0} : Finset (BitString 3)).card : ℝ) /
        (Fintype.card (BitString 3) : ℝ)) < 1 := by
      rw [card_singleton, hc]
      exact (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    rw [norm_ket, mul_one] at h
    exact h.trans_lt hlt
  · have h := norm_sq_projOutcomes_ne_compPhaseStep_ket_some (zModQromRange 7)
      (u := (1 : ZMod 7)) (by decide) (0 : ZMod 7)
    have hc : (Fintype.card (ZMod 7) : ℝ) = 7 := by norm_num [ZMod.card]
    rw [hc] at h
    linarith

end Cslib.Crypto.QROM
