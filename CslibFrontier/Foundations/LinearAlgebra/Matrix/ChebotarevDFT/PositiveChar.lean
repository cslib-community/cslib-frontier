/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-characteristic prime-DFT minor dichotomies

All-characteristic minor results for prime-order discrete Fourier transform matrices
`Matrix.rootDFTMatrix K p ζ`: complementary-minor duality, unconditional nonsingularity of border
minors (`k ≤ 2` or `p - 2 ≤ k`), unconditional total regularity for `n ∈ {1, 2, 3, 5}`, and the
complete `p = 7` characteristic-`2` dichotomy (`ringChar K ≠ 2`).

## Main results

* `Matrix.det_submatrix_rootDFTMatrix_prime_ne_zero_of_border`: border minors (`k ≤ 2` or
  `p - 2 ≤ k`) of prime `rootDFTMatrix K p ζ` are nonsingular over every field `K`.
* `Matrix.isTotallyRegular_rootDFTMatrix_small`: unconditional all-characteristic total regularity
  of `rootDFTMatrix K n ζ` for `n ∈ {1, 2, 3, 5}`.
* `Matrix.isTotallyRegular_rootDFTMatrix_seven_iff`: over any field `K`, `rootDFTMatrix K 7 ζ` is
  totally regular if and only if `ringChar K ≠ 2`.

## Implementation notes

* Complementary-minor duality (`det_submatrix_rootDFTMatrix_of_compl`) uses the Fourier inversion
  identity `DFT(ζ⁻¹) * DFT(ζ) = p • I` (where `p ≠ 0` in `K` by
  `Matrix.ringChar_ne_of_isPrimitiveRoot_prime`) to convert any kernel vector of a `k × k` minor
  into a kernel vector of the complementary `(p - k) × (p - k)` minor of `DFT(ζ⁻¹)`.
* At `p = 7`, every injective triple in `ZMod 7` is classified up to permutation as either an
  arithmetic progression (giving a Vandermonde minor) or an affine translate of the quadratic
  residue triple `{1, 2, 4}` (whose Fano-plane minor has norm `2 * 7`, vanishing iff `char K = 2`).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

section BorderAndSmall

variable {K : Type*} [Field K]

/-- Fourier inversion matrix identity `DFT(ζ⁻¹) * DFT(ζ) = p • I` for any primitive `p`-th root. -/
private theorem rootDFTMatrix_inv_mul {p : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    rootDFTMatrix K p ζ⁻¹ * rootDFTMatrix K p ζ = (p : K) • (1 : Matrix (Fin p) (Fin p) K) := by
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin p, rootDFTMatrix K p ζ⁻¹ i j * rootDFTMatrix K p ζ j l =
      ∑ j : Fin p, (ζ⁻¹) ^ (i.val * j.val) * ζ ^ (l.val * j.val) :=
    Finset.sum_congr rfl fun j _ => by simp only [rootDFTMatrix_apply, mul_comm j.val l.val]
  rw [hsum, sum_pow_inv_mul_pow_eq hζ i.isLt l.isLt]
  by_cases hil : i = l
  · subst hil
    simp
  · have hval : i.val ≠ l.val := fun h => hil (Fin.ext h)
    simp [Matrix.one_apply_ne hil, hval]

/-- Complementary-minor duality for prime-order DFT matrices: if every `(p - k) × (p - k)` minor
of `DFT(ζ⁻¹)` is nonsingular, then every `k × k` minor of `DFT(ζ)` is nonsingular. -/
private theorem det_submatrix_rootDFTMatrix_of_compl {p k : ℕ}
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hcompl : ∀ (f' g' : Fin (p - k) → Fin p), Function.Injective f' → Function.Injective g' →
      ((rootDFTMatrix K p ζ⁻¹).submatrix f' g').det ≠ 0)
    {f g : Fin k → Fin p} (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ζ).submatrix f g).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let I : Finset (Fin p) := Finset.univ.image f
  let J : Finset (Fin p) := Finset.univ.image g
  have hI_card : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hJ_card : J.card = k := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  -- Extend the kernel vector `y` by zero outside `J` and transform via `DFT(ζ)`.
  let v : Fin p → K := fun j => ∑ b : Fin k, if g b = j then y b else 0
  have hv_g : ∀ b : Fin k, v (g b) = y b := fun b => by
    dsimp only [v]
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [hg.ne hb']
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hv_out : ∀ j ∉ J, v j = 0 := fun j hj => by
    dsimp only [v]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hgb : g b ≠ j := fun h => hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, h⟩)
    simp [hgb]
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    refine hy0 (funext fun b => ?_)
    rw [← hv_g b, hv0]
    rfl
  let w : Fin p → K := rootDFTMatrix K p ζ *ᵥ v
  have hw_I : ∀ a : Fin k, w (f a) = 0 := fun a => by
    have hya := congrFun hy a
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hya
    dsimp only [w]
    rw [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by rw [hv_out j hj, mul_zero]]
    dsimp only [J]
    rw [Finset.sum_image fun b₁ _ b₂ _ h => hg h]
    simpa only [Matrix.submatrix_apply, hv_g] using hya
  -- Fourier inversion implies `w ≠ 0` and `DFT(ζ⁻¹) *ᵥ w = p • v` vanishes outside `J`.
  have hinv_w : rootDFTMatrix K p ζ⁻¹ *ᵥ w = (p : K) • v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, rootDFTMatrix_inv_mul hζ, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hp_ne0 : (p : K) ≠ 0 := fun hp0 =>
    ringChar_ne_of_isPrimitiveRoot_prime hp hζ (CharP.ringChar_of_prime_eq_zero hp hp0)
  have hw_ne0 : w ≠ 0 := by
    intro hw0
    rw [hw0, Matrix.mulVec_zero] at hinv_w
    exact smul_ne_zero hp_ne0 hv_ne0 hinv_w.symm
  -- Restrict `w` to the complement `Iᶜ` to produce a nonzero kernel vector of the dual minor.
  have hIc_card : Fintype.card {i : Fin p // i ∉ I} = p - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI_card]
  have hJc_card : Fintype.card {j : Fin p // j ∉ J} = p - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hJ_card]
  let eI : Fin (p - k) ≃ {i : Fin p // i ∉ I} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hIc_card])
  let eJ : Fin (p - k) ≃ {j : Fin p // j ∉ J} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hJc_card])
  let f' : Fin (p - k) → Fin p := fun r => (eJ r).val
  let g' : Fin (p - k) → Fin p := fun c => (eI c).val
  have hf' : Function.Injective f' := Subtype.val_injective.comp eJ.injective
  have hg' : Function.Injective g' := Subtype.val_injective.comp eI.injective
  let w' : Fin (p - k) → K := fun c => w (g' c)
  have hw'_ne0 : w' ≠ 0 := by
    intro hw'0
    refine hw_ne0 (funext fun i => ?_)
    by_cases hi : i ∈ I
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact hw_I a
    · have hc := congrFun hw'0 (eI.symm ⟨i, hi⟩)
      dsimp only [w', g'] at hc
      rwa [Equiv.apply_symm_apply] at hc
  have hsub_zero : ((rootDFTMatrix K p ζ⁻¹).submatrix f' g') *ᵥ w' = 0 := by
    ext r
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hrow := congrFun hinv_w (f' r)
    rw [Pi.smul_apply, hv_out (f' r) (eJ r).property, smul_zero, Matrix.mulVec, dotProduct] at hrow
    rw [← hrow]
    have hsupp : ∀ i : Fin p, i ∈ I → rootDFTMatrix K p ζ⁻¹ (f' r) i * w i = 0 := by
      intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      rw [hw_I a, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ Iᶜ) fun i _ hi =>
      hsupp i (by_contra fun hni => hi (Finset.mem_compl.mpr hni))]
    have himg : Iᶜ = Finset.univ.image g' := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hi => ⟨eI.symm ⟨i, hi⟩, ?_⟩, fun ⟨c, hc⟩ => hc ▸ (eI c).property⟩
      dsimp only [g']
      rw [Equiv.apply_symm_apply]
    rw [himg, Finset.sum_image fun c₁ _ c₂ _ h => hg' h]
    rfl
  exact hcompl f' g' hf' hg' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w', hw'_ne0, hsub_zero⟩)

private theorem det_submatrix_rootDFTMatrix_prime_le_two {p k : ℕ}
    (hp : p.Prime) {ω : K} (hω : IsPrimitiveRoot ω p) (hk : k ≤ 2) {f g : Fin k → Fin p}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ω).submatrix f g).det ≠ 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.ne_zero
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp
  · rw [Matrix.det_unique]
    exact pow_ne_zero _ hω0
  · rw [Matrix.det_fin_two]
    intro h0
    simp only [Matrix.submatrix_apply, rootDFTMatrix_apply] at h0
    have heq : ω ^ ((f 0).val * (g 0).val + (f 1).val * (g 1).val) =
        ω ^ ((f 0).val * (g 1).val + (f 1).val * (g 0).val) := by
      rw [pow_add, pow_add]
      exact sub_eq_zero.mp h0
    have hz : ω ^ ((((f 1).val : ℤ) - ((f 0).val : ℤ)) *
        (((g 1).val : ℤ) - ((g 0).val : ℤ))) = 1 := by
      have hexp : (((f 1).val : ℤ) - ((f 0).val : ℤ)) *
          (((g 1).val : ℤ) - ((g 0).val : ℤ)) =
          (((f 0).val * (g 0).val + (f 1).val * (g 1).val : ℕ) : ℤ) -
            (((f 0).val * (g 1).val + (f 1).val * (g 0).val : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hexp, zpow_sub₀ hω0, zpow_natCast, zpow_natCast, heq,
        div_self (pow_ne_zero _ hω0)]
    have hdvd_z : (p : ℤ) ∣ ((((f 1).val : ℤ) - ((f 0).val : ℤ)) *
        (((g 1).val : ℤ) - ((g 0).val : ℤ))) := (hω.zpow_eq_one_iff_dvd _).mp hz
    have hdvd_nat : p ∣ (((f 1).val : ℤ) - ((f 0).val : ℤ)).natAbs *
        (((g 1).val : ℤ) - ((g 0).val : ℤ)).natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hdvd_z
    have : NeZero p := ⟨hp.ne_zero⟩
    have hfin_eq : ∀ {a b : Fin p},
        p ∣ (((a.val : ℤ) - (b.val : ℤ)).natAbs) → a = b := fun {a b} h => by
      have hz0 : ((((a.val : ℤ) - (b.val : ℤ)) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr h)
      have hcast : (a.val : ZMod p) = (b.val : ZMod p) :=
        sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using hz0)
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hval
      exact Fin.ext hval
    rcases hp.dvd_or_dvd hdvd_nat with hfd | hgd
    · exact one_ne_zero (hf (hfin_eq hfd))
    · exact one_ne_zero (hg (hfin_eq hgd))

/-- Border minors (`k ≤ 2` or `p - 2 ≤ k`) of prime `rootDFTMatrix K p ζ` are nonsingular over
every field `K` of arbitrary characteristic. -/
theorem det_submatrix_rootDFTMatrix_prime_ne_zero_of_border
    {p k : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hkp : k ≤ p)
    (hk : k ≤ 2 ∨ p - 2 ≤ k) {f g : Fin k → Fin p}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K p ζ).submatrix f g).det ≠ 0 := by
  rcases hk with hk2 | hk_hi
  · exact det_submatrix_rootDFTMatrix_prime_le_two hp hζ hk2 hf hg
  · exact det_submatrix_rootDFTMatrix_of_compl hp hζ
      (fun f' g' hf' hg' =>
        det_submatrix_rootDFTMatrix_prime_le_two hp hζ.inv (by omega) hf' hg')
      hf hg

/-- Over every field `K` of arbitrary characteristic, `rootDFTMatrix K n ζ` is totally regular for
every `n ∈ {1, 2, 3, 5}` and every primitive `n`-th root of unity `ζ : K`. -/
theorem isTotallyRegular_rootDFTMatrix_small {n : ℕ}
    (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (rootDFTMatrix K n ζ).IsTotallyRegular := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact isTotallyRegular_rootDFTMatrix_one ζ
  · intro k f g hf hg
    have hk : k ≤ 2 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_two hζ hk (Or.inl hk) hf hg
  · intro k f g hf hg
    have hk : k ≤ 3 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_three hζ hk
      (by omega) hf hg
  · intro k f g hf hg
    have hk : k ≤ 5 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    have hp5 : Nat.Prime 5 := by decide
    exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border hp5 hζ hk (by omega) hf hg

end BorderAndSmall

section PrimeSeven

private def powModSeven {R : Type*} [CommRing R] (ω : R) (x : ZMod 7) : R :=
  ω ^ x.val

private theorem powModSeven_eq_pow {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1) (m : ℕ) :
    ω ^ m = powModSeven ω (m : ZMod 7) := by
  dsimp only [powModSeven]
  rw [ZMod.val_natCast]
  exact pow_eq_pow_mod m hω

private theorem powModSeven_add {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 7 = 1)
    (x y : ZMod 7) : powModSeven ω (x + y) = powModSeven ω x * powModSeven ω y := by
  have hx := powModSeven_eq_pow hω x.val
  have hy := powModSeven_eq_pow hω y.val
  rw [ZMod.natCast_zmod_val] at hx hy
  rw [← hx, ← hy, ← pow_add, powModSeven_eq_pow hω (x.val + y.val)]
  simp

private theorem geom_sum_seven_eq_zero {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 7) :
    1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5 + ω ^ 6 = 0 := by
  have hg := hω.geom_sum_eq_zero (by omega : 1 < 7)
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one] using hg

private theorem classify_inj_fin3_zmod7 (x : Fin 3 → ZMod 7) (hx : Function.Injective x) :
    (∃ (a d : ZMod 7) (σ : Equiv.Perm (Fin 3)),
      d ≠ 0 ∧ ∀ r : Fin 3, x (σ r) = a + (r.val : ZMod 7) * d) ∨
    (∃ (a s : ZMod 7) (σ : Equiv.Perm (Fin 3)),
      s ≠ 0 ∧ ∀ r : Fin 3, x (σ r) = a + (![1, 2, 4] r : ZMod 7) * s) := by
  have h4_ne0 : (4 : ZMod 7) ≠ 0 := by decide
  have h7z : (7 : ZMod 7) = 0 := by decide
  have h7 : ∀ z : ZMod 7, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide
  have hr : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  -- Normalize `x 1 = x 0 + u` and `x 2 = x 0 + t * u` with `u ≠ 0` and `t ∈ {2, 3, 4, 5, 6}`.
  set u : ZMod 7 := x 1 - x 0 with hu_def
  have hu0 : u ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide +revert))
  have hx1 : x 1 = x 0 + u := by rw [hu_def, add_comm, sub_add_cancel]
  set t : ZMod 7 := (x 2 - x 0) * u⁻¹ with ht_def
  have hx2 : x 2 = x 0 + t * u := by
    rw [ht_def, mul_assoc, inv_mul_cancel₀ hu0, mul_one, add_sub_cancel]
  have ht0 : t ≠ 0 := fun h0 => hx.ne (by decide : (2 : Fin 3) ≠ 0) (by simpa [h0] using hx2)
  have ht1 : t ≠ 1 := fun h1 =>
    hx.ne (by decide : (2 : Fin 3) ≠ 1) (by simpa [h1, ← hx1] using hx2)
  let σ12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨hσ12_0, hσ12_1, hσ12_2⟩ : σ12 0 = 0 ∧ σ12 1 = 2 ∧ σ12 2 = 1 := by decide
  let σ01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  obtain ⟨hσ01_0, hσ01_1, hσ01_2⟩ : σ01 0 = 1 ∧ σ01 1 = 0 ∧ σ01 2 = 2 := by decide
  let σ6 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  obtain ⟨hσ6_0, hσ6_1, hσ6_2⟩ : σ6 0 = 2 ∧ σ6 1 = 0 ∧ σ6 2 = 1 := by decide
  have h124_2 : (![1, 2, 4] (2 : Fin 3) : ZMod 7) = 4 := rfl
  clear_value u t
  -- Classify by `t ∈ ZMod 7 \ {0, 1}` into arithmetic progressions or `{1, 2, 4}` translates.
  rcases h7 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ht0
  · exact absurd rfl ht1
  · left
    refine ⟨x 0, u, Equiv.refl (Fin 3), hu0, fun r => ?_⟩
    rcases hr r with rfl | rfl | rfl <;> simp [hx1, hx2]
  · right
    refine ⟨x 0 - u, u, Equiv.refl (Fin 3), hu0, fun r => ?_⟩
    rcases hr r with rfl | rfl | rfl
    · simp only [Equiv.refl_apply, Matrix.cons_val_zero]
      ring
    · simp only [Equiv.refl_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hx1]
      ring
    · rw [Equiv.refl_apply, h124_2, hx2]
      ring
  · left
    refine ⟨x 0, 4 * u, σ12, mul_ne_zero h4_ne0 hu0, fun r => ?_⟩
    rcases hr r with rfl | rfl | rfl
    · simp [hσ12_0]
    · simp [hσ12_1, hx2]
    · simp only [hσ12_2, hx1, Fin.val_two, Nat.cast_ofNat]
      linear_combination -u * h7z
  · right
    refine ⟨x 0 + 2 * u, -u, σ01, neg_ne_zero.mpr hu0, fun r => ?_⟩
    rcases hr r with rfl | rfl | rfl
    · simp only [hσ01_0, Matrix.cons_val_zero, hx1]
      ring
    · simp only [hσ01_1, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · rw [hσ01_2, h124_2, hx2]
      linear_combination u * h7z
  · left
    refine ⟨x 0 - u, u, σ6, hu0, fun r => ?_⟩
    rcases hr r with rfl | rfl | rfl
    · simp only [hσ6_0, hx2, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      linear_combination u * h7z
    · simp only [hσ6_1, Fin.val_one, Nat.cast_one, one_mul]
      ring
    · simp only [hσ6_2, hx1, Fin.val_two, Nat.cast_ofNat]
      ring

variable {K : Type*} [Field K]

private theorem det_fano_ne_zero {ω : K} (hω : IsPrimitiveRoot ω 7)
    (hchar2 : ringChar K ≠ 2) :
    (Matrix.of fun r c : Fin 3 =>
      powModSeven ω ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))).det ≠ 0 := by
  have hchar7 : ringChar K ≠ 7 := ringChar_ne_of_isPrimitiveRoot_prime Nat.prime_seven hω
  have h2_ne0 : (2 : K) ≠ 0 := fun h0 =>
    hchar2 (CharP.ringChar_of_prime_eq_zero Nat.prime_two h0)
  have h7_ne0 : (7 : K) ≠ 0 := fun h0 =>
    hchar7 (CharP.ringChar_of_prime_eq_zero Nat.prime_seven h0)
  have hω7 : ω ^ 7 = 1 := hω.pow_eq_one
  have hgeom : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5 + ω ^ 6 = 0 := geom_sum_seven_eq_zero hω
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun r c : Fin 3 =>
      powModSeven ω ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))
  have hM_det : M.det = 3 - (ω ^ 3 + ω ^ 5 + ω ^ 6) := by
    rw [Matrix.det_fin_three]
    have h00 : M 0 0 = ω ^ 1 := rfl
    have h01 : M 0 1 = ω ^ 2 := rfl
    have h02 : M 0 2 = ω ^ 4 := rfl
    have h10 : M 1 0 = ω ^ 2 := rfl
    have h11 : M 1 1 = ω ^ 4 := rfl
    have h12 : M 1 2 = ω ^ 1 := rfl
    have h20 : M 2 0 = ω ^ 4 := rfl
    have h21 : M 2 1 = ω ^ 1 := rfl
    have h22 : M 2 2 = ω ^ 2 := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    linear_combination (3 - ω ^ 5) * hω7
  have hnorm : M.det * (3 - (ω + ω ^ 2 + ω ^ 4)) = (2 : K) * (7 : K) := by
    rw [hM_det]
    linear_combination (3 + ω + ω ^ 2 + ω ^ 3) * hω7 - 2 * hgeom
  intro hdet0
  rw [hdet0, zero_mul] at hnorm
  exact mul_ne_zero h2_ne0 h7_ne0 hnorm.symm

private theorem det_submatrix_seven_three_of_ap {ω : K}
    (hω : IsPrimitiveRoot ω 7) {x y : Fin 3 → ZMod 7} (hy : Function.Injective y)
    {a d : ZMod 7} (hd : d ≠ 0) (σ : Equiv.Perm (Fin 3))
    (hx : ∀ r : Fin 3, x (σ r) = a + (r.val : ZMod 7) * d) :
    (Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)).det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hω0 : ω ≠ 0 := hω.ne_zero Nat.prime_seven.ne_zero
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)
  have hperm : (A.submatrix σ id).det = Equiv.Perm.sign σ * A.det := Matrix.det_permute σ A
  -- Factor out column scalars `powModSeven ω (a * y c)` to expose a transposed Vandermonde matrix.
  have hsub : A.submatrix σ id = Matrix.of fun r c : Fin 3 =>
      powModSeven ω (a * y c) *
        (Matrix.of fun r' c' : Fin 3 => (powModSeven ω (d * y c')) ^ r'.val) r c := by
    ext r c
    simp only [A, Matrix.submatrix_apply, id_eq, Matrix.of_apply, hx r]
    have hd_pow : ω ^ (d * y c).val = powModSeven ω (d * y c) := rfl
    rw [add_mul, powModSeven_add hω.pow_eq_one, ← hd_pow, ← pow_mul,
      powModSeven_eq_pow hω.pow_eq_one ((d * y c).val * r.val)]
    congr 2
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hdet_sub : (A.submatrix σ id).det ≠ 0 := by
    rw [hsub, Matrix.det_mul_row (fun c : Fin 3 => powModSeven ω (a * y c))
      (Matrix.of fun r' c' : Fin 3 => (powModSeven ω (d * y c')) ^ r'.val)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => pow_ne_zero _ hω0) ?_
    have hvand : (Matrix.of fun r c : Fin 3 => (powModSeven ω (d * y c)) ^ r.val) =
        (Matrix.vandermonde fun c : Fin 3 => powModSeven ω (d * y c))ᵀ := rfl
    rw [hvand, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro c₁ c₂ heq
    have hval := hω.pow_inj (d * y c₁).val_lt (d * y c₂).val_lt heq
    exact hy (mul_left_cancel₀ hd (ZMod.val_injective 7 hval))
  intro hA0
  rw [hA0, mul_zero] at hperm
  exact hdet_sub hperm

private theorem det_submatrix_seven_three_ne_zero {ω : K}
    (hω : IsPrimitiveRoot ω 7) (hchar2 : ringChar K ≠ 2) {f g : Fin 3 → Fin 7}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ((rootDFTMatrix K 7 ω).submatrix f g).det ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hω0 : ω ≠ 0 := hω.ne_zero Nat.prime_seven.ne_zero
  let x : Fin 3 → ZMod 7 := fun r => (ZMod.finEquiv 7).toEquiv (f r)
  let y : Fin 3 → ZMod 7 := fun c => (ZMod.finEquiv 7).toEquiv (g c)
  have hx : Function.Injective x := (ZMod.finEquiv 7).toEquiv.injective.comp hf
  have hy : Function.Injective y := (ZMod.finEquiv 7).toEquiv.injective.comp hg
  have hmat : (rootDFTMatrix K 7 ω).submatrix f g =
      Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c) := by
    ext r c
    have hxy : (((f r).val * (g c).val : ℕ) : ZMod 7) = x r * y c := by
      rw [Nat.cast_mul]
      exact congrArg₂ (· * ·) (ZMod.natCast_zmod_val (x r)) (ZMod.natCast_zmod_val (y c))
    simp [powModSeven_eq_pow hω.pow_eq_one ((f r).val * (g c).val), hxy]
  rw [hmat]
  -- If either rows or columns form an arithmetic progression, Vandermonde finishes immediately.
  rcases classify_inj_fin3_zmod7 x hx with ⟨a, d, σ, hd, hxσ⟩ | ⟨a, s, σ₁, hs, hxσ⟩
  · exact det_submatrix_seven_three_of_ap hω hy hd σ hxσ
  · rcases classify_inj_fin3_zmod7 y hy with ⟨b, d, τ, hd, hyτ⟩ | ⟨b, t, σ₂, ht, hyσ⟩
    · rw [← Matrix.det_transpose]
      have htr : (Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c))ᵀ =
          Matrix.of fun c r : Fin 3 => powModSeven ω (y c * x r) := by
        ext c r
        simp [mul_comm]
      rw [htr]
      exact det_submatrix_seven_three_of_ap hω hx hd τ hyτ
    · -- Otherwise both triples are translates of `{1, 2, 4}`, reducing to the Fano-plane minor.
      let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 => powModSeven ω (x r * y c)
      have hperm : (A.submatrix σ₁ σ₂).det =
          Equiv.Perm.sign σ₁ * (Equiv.Perm.sign σ₂ * A.det) := by
        calc (A.submatrix σ₁ σ₂).det = ((A.submatrix id σ₂).submatrix σ₁ id).det := rfl
          _ = Equiv.Perm.sign σ₁ * (A.submatrix id σ₂).det := Matrix.det_permute σ₁ _
          _ = Equiv.Perm.sign σ₁ * (Equiv.Perm.sign σ₂ * A.det) := by
              rw [Matrix.det_permute' σ₂ A]
      let ω' : K := powModSeven ω (s * t)
      have hst0 : s * t ≠ 0 := mul_ne_zero hs ht
      have hst_cop : Nat.Coprime (s * t).val 7 := by
        rw [Nat.coprime_comm]
        refine Nat.prime_seven.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hlt := (s * t).val_lt
        have hpos : 0 < (s * t).val := Nat.pos_of_ne_zero fun h0 =>
          hst0 ((ZMod.val_eq_zero (s * t)).mp h0)
        obtain ⟨q, hq⟩ := hdvd
        omega
      have hω' : IsPrimitiveRoot ω' 7 := hω.pow_of_coprime (s * t).val hst_cop
      let Mfano : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 =>
        powModSeven ω' ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))
      let Mcol : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c : Fin 3 =>
        powModSeven ω (a * ((![1, 2, 4] c : ZMod 7) * t)) * Mfano r c
      have hsub : A.submatrix σ₁ σ₂ = Matrix.of fun r c : Fin 3 =>
          powModSeven ω ((a + (![1, 2, 4] r : ZMod 7) * s) * b) * Mcol r c := by
        ext r c
        simp only [A, Mcol, Mfano, Matrix.submatrix_apply, Matrix.of_apply, hxσ r, hyσ c]
        have hexp : (a + (![1, 2, 4] r : ZMod 7) * s) * (b + (![1, 2, 4] c : ZMod 7) * t) =
            (a + (![1, 2, 4] r : ZMod 7) * s) * b +
              (a * ((![1, 2, 4] c : ZMod 7) * t) +
                (s * t) * ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7))) := by ring
        rw [hexp, powModSeven_add hω.pow_eq_one, powModSeven_add hω.pow_eq_one]
        congr 2
        dsimp only [ω', powModSeven]
        rw [← pow_mul, powModSeven_eq_pow hω.pow_eq_one
          ((s * t).val * ((![1, 2, 4] r : ZMod 7) * (![1, 2, 4] c : ZMod 7)).val)]
        simp [powModSeven]
      have hdet_sub : (A.submatrix σ₁ σ₂).det ≠ 0 := by
        rw [hsub, Matrix.det_mul_column
          (fun r : Fin 3 => powModSeven ω ((a + (![1, 2, 4] r : ZMod 7) * s) * b)) Mcol]
        have hMcol : Mcol.det =
            (∏ c : Fin 3, powModSeven ω (a * ((![1, 2, 4] c : ZMod 7) * t))) * Mfano.det :=
          Matrix.det_mul_row
            (fun c : Fin 3 => powModSeven ω (a * ((![1, 2, 4] c : ZMod 7) * t))) Mfano
        rw [hMcol]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ hω0)
          (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => pow_ne_zero _ hω0)
            (det_fano_ne_zero hω' hchar2))
      intro hA0
      rw [hA0, mul_zero, mul_zero] at hperm
      exact hdet_sub hperm

private theorem not_isTotallyRegular_seven_of_cubic_sum_zero {ζ : K}
    (hζ7 : ζ ^ 7 = 1) (c : Fin 7)
    (hg : Function.Injective fun j : Fin 3 =>
      (⟨(c.val * (![1, 2, 4] j : Fin 7).val) % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7))
    (hsum : ζ ^ c.val + (ζ ^ c.val) ^ 2 + (ζ ^ c.val) ^ 4 = 0) :
    ¬ (rootDFTMatrix K 7 ζ).IsTotallyRegular := by
  intro hreg
  let f : Fin 3 → Fin 7 := ![1, 2, 4]
  let g : Fin 3 → Fin 7 := fun j => ⟨(c.val * (f j).val) % 7, Nat.mod_lt _ (by decide)⟩
  have hf : Function.Injective f := by decide
  refine hreg 3 f g hf hg (Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, ?_, ?_⟩)
  · intro h0
    exact one_ne_zero (congrFun h0 0)
  · ext r
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.submatrix_apply, rootDFTMatrix_apply, mul_one]
    have hterm : ∀ j : Fin 3, ζ ^ ((f r).val * (g j).val) =
        (ζ ^ c.val) ^ (((f r).val * (f j).val) % 7) := fun j => by
      conv_lhs => rw [pow_eq_pow_mod _ hζ7]
      conv_rhs => rw [← pow_mul, pow_eq_pow_mod _ hζ7]
      congr 1
      dsimp only [g]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_left_comm]
      simp [Nat.mul_mod]
    simp_rw [hterm]
    have h0 : (f 0).val = 1 := by decide
    have h1 : (f 1).val = 2 := by decide
    have h2 : (f 2).val = 4 := by decide
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
    rcases hr_cases with rfl | rfl | rfl <;> simp only [h0, h1, h2] <;>
      linear_combination hsum

/-- **All-field `p = 7` characteristic dichotomy:** for every field `K` and primitive `7`-th root
of unity `ζ : K`, `rootDFTMatrix K 7 ζ` is totally regular if and only if `ringChar K ≠ 2`. -/
theorem isTotallyRegular_rootDFTMatrix_seven_iff {ζ : K}
    (hζ : IsPrimitiveRoot ζ 7) :
    (rootDFTMatrix K 7 ζ).IsTotallyRegular ↔ ringChar K ≠ 2 := by
  refine ⟨fun hreg hc2 => ?_, fun hchar2 k f g hf hg => ?_⟩
  · -- In characteristic `2`, the Gauss period product `(ζ + ζ² + ζ⁴)(ζ³ + ζ⁵ + ζ⁶) = 2 = 0`.
    have h2 : (2 : K) = 0 := by
      have hchar : CharP K (ringChar K) := ringChar.charP K
      rw [hc2] at hchar
      exact @CharP.cast_eq_zero K _ 2 hchar
    have hζ7 : ζ ^ 7 = 1 := hζ.pow_eq_one
    have hgeom : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := geom_sum_seven_eq_zero hζ
    let η : K := ζ + ζ ^ 2 + ζ ^ 4
    let η' : K := ζ ^ 3 + ζ ^ 5 + ζ ^ 6
    have hprod : η * η' = 0 := by
      have hid : η * η' = (2 : K) := by
        dsimp only [η, η']
        linear_combination (ζ ^ 3 + ζ ^ 2 + ζ + 3) * hζ7 + hgeom
      rw [hid, h2]
    rcases mul_eq_zero.mp hprod with hη0 | hη'0
    · exact not_isTotallyRegular_seven_of_cubic_sum_zero hζ7 1 (by decide) (by
        change ζ ^ 1 + (ζ ^ 1) ^ 2 + (ζ ^ 1) ^ 4 = 0
        dsimp only [η] at hη0
        linear_combination hη0) hreg
    · exact not_isTotallyRegular_seven_of_cubic_sum_zero hζ7 3 (by decide) (by
        change ζ ^ 3 + (ζ ^ 3) ^ 2 + (ζ ^ 3) ^ 4 = 0
        dsimp only [η'] at hη'0
        linear_combination hη'0 + ζ ^ 5 * hζ7) hreg
  · -- Outside characteristic `2`, combine border minors with the `3 × 3` and dual `4 × 4` cases.
    have hkp : k ≤ 7 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    by_cases hk_border : k ≤ 2 ∨ 7 - 2 ≤ k
    · exact det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_seven hζ hkp
        hk_border hf hg
    · have hk34 : k = 3 ∨ k = 4 := by omega
      rcases hk34 with rfl | rfl
      · exact det_submatrix_seven_three_ne_zero hζ hchar2 hf hg
      · exact det_submatrix_rootDFTMatrix_of_compl (k := 4) Nat.prime_seven hζ
          (fun f' g' hf' hg' => det_submatrix_seven_three_ne_zero hζ.inv hchar2 hf' hg')
          hf hg

end PrimeSeven

end Matrix
