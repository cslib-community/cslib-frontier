/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Finset.Piecewise
import CslibFrontier.Foundations.Algebra.Group.AddChar
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Fourier spectrum on finite products `ι → ZMod r`

This module specializes the general finite abelian group Fourier transform
(`CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian`) to the product group `ι → ZMod r`
(`r ≠ 0`) via the explicit character-group isomorphism
`zmodPiChar : (ι → ZMod r) ≃+ AddChar (ι → ZMod r) ℂ`, sending `α` to
`x ↦ ZMod.stdAddChar (∑ i, α i * x i)`. It also defines the coordinate frequency support
`freqSupp`, level-`k` `L₁` Fourier norm `levelL1`, and `L₂` Fourier tail weight `fourierTail`,
together with the Fourier expansion of a `Finset.piecewise` restriction.

## Main definitions

* `Cslib.Fourier.zmodPiChar`: the group isomorphism `(ι → ZMod r) ≃+ AddChar (ι → ZMod r) ℂ`
  given by `χ_α(x) = ZMod.stdAddChar (∑ i, α i * x i)`.
* `Cslib.Fourier.freqSupp`: coordinate support `{i | α i ≠ 0}` of a frequency vector.
* `Cslib.Fourier.levelL1`: level-`k` `L₁` Fourier norm `∑_{|supp α| = k} ‖f̂(χ_α)‖`.
* `Cslib.Fourier.fourierTail`: `L₂` Fourier tail weight `∑_{|supp α| ≥ k} ‖f̂(χ_α)‖²`.

## Main results

* `Cslib.Fourier.sum_zmodPiChar`: character orthogonality on `ι → ZMod r`.
* `Cslib.Fourier.sum_fourierCoeff_mul_zmodPiChar`: Fourier inversion indexed by `ι → ZMod r`.
* `Cslib.Fourier.expect_translate_mul_conj_zmodPiChar`: Plancherel autocorrelation identity indexed
  by `ι → ZMod r`.
* `Cslib.Fourier.sum_norm_sq_fourierCoeff_zmodPiChar`: Parseval identity indexed by `ι → ZMod r`.
* `Cslib.Fourier.card_filter_freqSupp_eq`: exact count `(r - 1) ^ #S` of frequencies with support
  `S`.
* `Cslib.Fourier.sum_levelL1`: decomposition of `fourierL1` into level-`k` masses.
* `Cslib.Fourier.fourierTail_le_one`: `fourierTail f k ≤ 1` for `1`-bounded `f`.
* `Cslib.Fourier.fourierCoeff_piecewise`: Fourier coefficient of a `Finset.piecewise` restriction.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate

namespace Cslib.Fourier

section FreqSupp

variable {ι β : Type*} [Fintype ι] [Zero β] [DecidableEq β]

/-- Support `{i | α i ≠ 0}` of a frequency vector `α : ι → β`. -/
@[expose] def freqSupp (α : ι → β) : Finset ι :=
  univ.filter fun i => α i ≠ 0

@[simp]
theorem mem_freqSupp {α : ι → β} {i : ι} : i ∈ freqSupp α ↔ α i ≠ 0 := by
  simp [freqSupp]

@[simp]
theorem freqSupp_zero : freqSupp (0 : ι → β) = ∅ := by
  simp [freqSupp]

@[simp]
theorem freqSupp_eq_empty {α : ι → β} : freqSupp α = ∅ ↔ α = 0 := by
  simp [Finset.ext_iff, funext_iff]

theorem freqSupp_piecewise_zero [DecidableEq ι] (α : ι → β) (J : Finset ι) :
    freqSupp (J.piecewise α 0) = freqSupp α ∩ J := by
  ext i
  by_cases hi : i ∈ J <;> simp [hi]

end FreqSupp

section ZModPiChar

variable {ι : Type*} [Fintype ι] {r : ℕ} [NeZero r]

private noncomputable def zmodPiCharHom : (ι → ZMod r) →+ AddChar (ι → ZMod r) ℂ where
  toFun α :=
    { toFun x := ZMod.stdAddChar (∑ i, α i * x i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' x y := by
        simp only [Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul] }
  map_zero' := by
    ext x
    simp
  map_add' α β := by
    ext x
    simp only [AddChar.coe_mk, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul,
      AddChar.add_apply]

/-- Standard identification of `ι → ZMod r` with its complex character group
`AddChar (ι → ZMod r) ℂ`, sending `α` to `χ_α(x) = ZMod.stdAddChar (∑ i, α i * x i)`. -/
noncomputable def zmodPiChar : (ι → ZMod r) ≃+ AddChar (ι → ZMod r) ℂ :=
  AddEquiv.ofBijective zmodPiCharHom (by
    classical
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    refine ⟨fun α β h => funext fun i => ?_, rfl⟩
    have hi := DFunLike.congr_fun h (Pi.single i 1)
    simp only [zmodPiCharHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddChar.coe_mk,
      mul_ite, mul_one, mul_zero, Pi.single_apply, sum_ite_eq', mem_univ, ite_true] at hi
    exact ZMod.injective_stdAddChar hi)

theorem zmodPiChar_apply (α x : ι → ZMod r) :
    zmodPiChar α x = ZMod.stdAddChar (∑ i, α i * x i) := by
  rfl

theorem zmodPiChar_eq_prod (α x : ι → ZMod r) :
    zmodPiChar α x = ∏ i, ZMod.stdAddChar (α i * x i) := by
  rw [zmodPiChar_apply]
  exact Cslib.ForMathlib.AddChar.map_sum_eq_prod ZMod.stdAddChar univ _

theorem zmodPiChar_add_left (α β x : ι → ZMod r) :
    zmodPiChar (α + β) x = zmodPiChar α x * zmodPiChar β x := by
  rw [map_add, AddChar.add_apply]

theorem zmodPiChar_neg_left (α x : ι → ZMod r) :
    zmodPiChar (-α) x = conj (zmodPiChar α x) := by
  rw [map_neg, AddChar.neg_apply, AddChar.map_neg_eq_conj]

theorem zmodPiChar_sub_left (α β x : ι → ZMod r) :
    zmodPiChar (α - β) x = zmodPiChar α x * conj (zmodPiChar β x) := by
  rw [sub_eq_add_neg, zmodPiChar_add_left, zmodPiChar_neg_left]

variable [DecidableEq ι]

/-- **Plancherel autocorrelation identity** on `ι → ZMod r` indexed by frequency vectors. -/
theorem expect_translate_mul_conj_zmodPiChar (f : (ι → ZMod r) → ℂ) (z₁ z₂ : ι → ZMod r) :
    𝔼 u : ι → ZMod r, f (u + z₁) * conj (f (u + z₂)) =
      ∑ α : ι → ZMod r, ((‖fourierCoeff f (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) *
        (zmodPiChar α z₁ * conj (zmodPiChar α z₂)) :=
  (expect_translate_mul_conj f z₁ z₂).trans
    (Fintype.sum_equiv zmodPiChar.toEquiv _ _ fun _ => rfl).symm

theorem zmodPiChar_piecewise (α : ι → ZMod r) (J : Finset ι) (x z : ι → ZMod r) :
    zmodPiChar α (J.piecewise x z) =
      zmodPiChar (J.piecewise α 0) x * zmodPiChar (Jᶜ.piecewise α 0) z := by
  simp only [zmodPiChar_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [hi]

/-- Character orthogonality on `ι → ZMod r`. -/
theorem sum_zmodPiChar (α : ι → ZMod r) :
    ∑ x : ι → ZMod r, zmodPiChar α x =
      if α = 0 then (Fintype.card (ι → ZMod r) : ℂ) else 0 := by
  simpa only [AddEquiv.map_eq_zero_iff] using AddChar.sum_eq_ite (zmodPiChar α)

/-- **Fourier inversion** on `ι → ZMod r`, indexed by frequency vectors `α : ι → ZMod r`. -/
theorem sum_fourierCoeff_mul_zmodPiChar (f : (ι → ZMod r) → ℂ) (x : ι → ZMod r) :
    ∑ α : ι → ZMod r, fourierCoeff f (zmodPiChar α) * zmodPiChar α x = f x :=
  (Fintype.sum_equiv zmodPiChar.toEquiv _ _ fun _ => rfl).trans (sum_fourierCoeff_mul_char f x)

/-- **Parseval identity** on `ι → ZMod r`, indexed by frequency vectors `α : ι → ZMod r`. -/
theorem sum_norm_sq_fourierCoeff_zmodPiChar (f : (ι → ZMod r) → ℂ) :
    ∑ α : ι → ZMod r, ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 = 𝔼 x : ι → ZMod r, ‖f x‖ ^ 2 :=
  (Fintype.sum_equiv zmodPiChar.toEquiv _ _ fun _ => rfl).trans (sum_norm_sq_fourierCoeff f)

theorem fourierL1_eq_sum_zmodPiChar (f : (ι → ZMod r) → ℂ) :
    fourierL1 f = ∑ α : ι → ZMod r, ‖fourierCoeff f (zmodPiChar α)‖ :=
  (fourierL1_eq_sum f).trans
    (Fintype.sum_equiv zmodPiChar.toEquiv _ _ fun _ => rfl).symm

/-- Number of frequency vectors `α : ι → ZMod r` with exact support `S`. -/
theorem card_filter_freqSupp_eq (S : Finset ι) :
    #(univ.filter fun α : ι → ZMod r => freqSupp α = S) = (r - 1) ^ #S := by
  have hset : (univ.filter fun α : ι → ZMod r => freqSupp α = S) =
      Fintype.piFinset fun i : ι => if i ∈ S then univ.erase (0 : ZMod r) else {0} := by
    ext α
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, mem_freqSupp]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hset, Fintype.card_piFinset]
  calc ∏ i : ι, #(if i ∈ S then univ.erase (0 : ZMod r) else {0})
      = ∏ i : ι, if i ∈ S then r - 1 else 1 :=
        prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi, ZMod.card]
    _ = (r - 1) ^ #S := by
        rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- Level-`k` `L₁` Fourier norm `L_{1,k}(f) = ∑_{|supp α| = k} ‖f̂(χ_α)‖` on `ι → ZMod r`. -/
noncomputable def levelL1 (f : (ι → ZMod r) → ℂ) (k : ℕ) : ℝ :=
  ∑ α : ι → ZMod r with #(freqSupp α) = k, ‖fourierCoeff f (zmodPiChar α)‖

theorem levelL1_eq_sum (f : (ι → ZMod r) → ℂ) (k : ℕ) :
    levelL1 f k = ∑ α : ι → ZMod r with #(freqSupp α) = k, ‖fourierCoeff f (zmodPiChar α)‖ := by
  rfl

theorem levelL1_nonneg (f : (ι → ZMod r) → ℂ) (k : ℕ) : 0 ≤ levelL1 f k :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem levelL1_zero (f : (ι → ZMod r) → ℂ) : levelL1 f 0 = ‖fourierCoeff f 0‖ := by
  rw [levelL1_eq_sum, sum_eq_single 0]
  · simp [map_zero]
  · intro α hα hne
    exact absurd (freqSupp_eq_empty.mp (card_eq_zero.mp (mem_filter.mp hα).2)) hne
  · intro h0
    exact absurd (mem_filter.mpr ⟨mem_univ 0, by simp⟩) h0

theorem levelL1_const_mul (c : ℂ) (f : (ι → ZMod r) → ℂ) (k : ℕ) :
    levelL1 (fun x => c * f x) k = ‖c‖ * levelL1 f k := by
  simp only [levelL1_eq_sum, fourierCoeff_const_mul, norm_mul, mul_sum]

theorem levelL1_const (c : ℂ) (k : ℕ) :
    levelL1 (fun _ : ι → ZMod r => c) k = if k = 0 then ‖c‖ else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [levelL1_zero]
  · rw [ite_eq_right hk, levelL1_eq_sum]
    refine sum_eq_zero fun α hα => ?_
    have hne : α ≠ 0 := by
      rintro rfl
      simp [hk.symm] at hα
    simp [fourierCoeff_const, hne]

/-- The total `L₁` Fourier norm decomposes as the sum of the level-`k` `L₁` norms for
`0 ≤ k ≤ |ι|`. -/
theorem sum_levelL1 (f : (ι → ZMod r) → ℂ) :
    ∑ k ∈ range (Fintype.card ι + 1), levelL1 f k = fourierL1 f := by
  simp only [levelL1_eq_sum, fourierL1_eq_sum_zmodPiChar]
  exact sum_fiberwise_of_maps_to (g := fun α : ι → ZMod r => #(freqSupp α))
    (t := range (Fintype.card ι + 1))
    (fun α _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))) _

/-- `L₂` Fourier tail weight `W^{≥k}[f] = ∑_{|supp α| ≥ k} ‖f̂(χ_α)‖²` on `ι → ZMod r`. -/
noncomputable def fourierTail (f : (ι → ZMod r) → ℂ) (k : ℕ) : ℝ :=
  ∑ α : ι → ZMod r with k ≤ #(freqSupp α), ‖fourierCoeff f (zmodPiChar α)‖ ^ 2

theorem fourierTail_eq_sum (f : (ι → ZMod r) → ℂ) (k : ℕ) :
    fourierTail f k =
      ∑ α : ι → ZMod r with k ≤ #(freqSupp α), ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
  rfl

/-- For a `1`-bounded function (`∀ x, ‖f x‖ ≤ 1`), every `L₂` Fourier tail weight is at most `1`. -/
theorem fourierTail_le_one {f : (ι → ZMod r) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (k : ℕ) :
    fourierTail f k ≤ 1 := by
  rw [fourierTail_eq_sum]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
  rw [sum_norm_sq_fourierCoeff_zmodPiChar, Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (ι → ZMod r) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hcard]
  calc ∑ x : ι → ZMod r, ‖f x‖ ^ 2
      ≤ ∑ _x : ι → ZMod r, (1 : ℝ) :=
        sum_le_sum fun x _ => by
          simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = (Fintype.card (ι → ZMod r) : ℝ) := by simp

/-- **Fourier coefficients of a restriction**: fixing coordinates outside `J` to `z` collects all
frequencies `α` agreeing with `β` on `J`, twisted by `χ_{α|_{Jᶜ}}(z)`. -/
theorem fourierCoeff_piecewise (f : (ι → ZMod r) → ℂ) (J : Finset ι) (z β : ι → ZMod r) :
    fourierCoeff (fun x => f (J.piecewise x z)) (zmodPiChar β) =
      ∑ α : ι → ZMod r with J.piecewise α (0 : ι → ZMod r) = β,
        fourierCoeff f (zmodPiChar α) * zmodPiChar (Jᶜ.piecewise α 0) z := by
  have hexp : (fun x => f (J.piecewise x z)) = fun x =>
      ∑ α : ι → ZMod r,
        (fourierCoeff f (zmodPiChar α) * zmodPiChar (Jᶜ.piecewise α 0) z) *
          zmodPiChar (J.piecewise α 0) x := by
    funext x
    rw [← sum_fourierCoeff_mul_zmodPiChar f (J.piecewise x z)]
    exact sum_congr rfl fun α _ => by
      rw [zmodPiChar_piecewise]
      ring
  rw [hexp, fourierCoeff_finset_sum, sum_filter]
  refine sum_congr rfl fun α _ => ?_
  rw [fourierCoeff_const_mul, fourierCoeff_char]
  simp only [EmbeddingLike.apply_eq_iff_eq, eq_comm (a := β), mul_ite, mul_one, mul_zero]

end ZModPiChar

end Cslib.Fourier
