/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.FourierBitVal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier sparsity, spectral norm, and affine-coset folding collapse

This module defines Fourier support, `0/1`- and `±1`-Fourier sparsity, and the Fourier `L₁`
(spectral) norm for Boolean functions on `ι → Bool`, and proves the affine-coset Fourier
restriction and constant-coset folding collapse lemmas of [TsangWongXieZhang2013].

## Main definitions

* `Cslib.Communication.fourierSupport`, `.fourierSparsity`, `.fourierSparsitySign`,
  `.spectralNorm`: Fourier support, `0/1` and `±1` sparsity, and spectral norm `‖f̂‖₁`.
* `Cslib.Communication.linearAdj`: adjoint parity-mask pullback across a `Bool`-linear map
  `L : (κ → Bool) →ₗ[Bool] (ι → Bool)`.

## Main results

* `Cslib.Communication.one_le_fourierSparsitySign`,
  `.spectralNorm_le_sqrt_fourierSparsitySign`: Parseval lower bound `1 ≤ s` and Cauchy–Schwarz
  upper bound `spectralNorm f ≤ √s`.
* `Cslib.Communication.fourierSparsitySign_le_fourierSparsity_add_one`,
  `.fourierSparsity_eq_zero_iff`: relation between `0/1` and `±1` Fourier sparsity.
* `Cslib.Communication.spectralNorm_affine_comp_le`, `.fourierSparsitySign_affine_comp_le`:
  monotonicity of spectral norm and `±1`-Fourier sparsity on affine cosets `u ↦ a + L u`.
* `Cslib.Communication.folding_collapse_of_const_coset`: constant-coset folding collapse
  [TsangWongXieZhang2013].

## References

* [H. Y. Tsang, C. H. Wong, N. Xie, S. Zhang, *Fourier Sparsity, Spectral Norm, and the
  Log-Rank Conjecture*][TsangWongXieZhang2013]
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped BigOperators

/-! ### Fourier sparsity and spectral norm -/

section FourierSparsity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of parities `S : Finset ι` on which a real-valued function `g : (ι → Bool) → ℝ` has
nonzero Fourier coefficient. -/
@[expose] noncomputable def fourierSupport (g : (ι → Bool) → ℝ) : Finset (Finset ι) :=
  Finset.univ.filter fun S : Finset ι => BitString.fourierCoeff g S ≠ 0

/-- The `0/1`-Fourier sparsity of `f : (ι → Bool) → Bool`: the number of nonzero Fourier
coefficients of `fun x => BitString.bitVal ℝ (f x)`. -/
@[expose] noncomputable def fourierSparsity (f : (ι → Bool) → Bool) : ℕ :=
  #(fourierSupport fun x => BitString.bitVal ℝ (f x))

/-- The `±1`-Fourier sparsity of `f : (ι → Bool) → Bool`: the number of nonzero Fourier
coefficients of `fun x => BitString.signVal (f x)`. -/
@[expose] noncomputable def fourierSparsitySign (f : (ι → Bool) → Bool) : ℕ :=
  #(fourierSupport fun x => BitString.signVal (f x))

/-- The Fourier `L₁` (spectral) norm `∑ S, |f̂(S)|` of `fun x => BitString.signVal (f x)`. -/
@[expose] noncomputable def spectralNorm (f : (ι → Bool) → Bool) : ℝ :=
  ∑ S : Finset ι, |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S|

/-- Every Boolean function has `±1`-Fourier sparsity at least `1` by Parseval's identity. -/
theorem one_le_fourierSparsitySign (f : (ι → Bool) → Bool) : 1 ≤ fourierSparsitySign f := by
  by_contra hlt
  have h0 : fourierSparsitySign f = 0 := by omega
  unfold fourierSparsitySign fourierSupport at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hzero : ∀ S : Finset ι,
      BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := fun S =>
    not_not.mp (h0 (Finset.mem_univ S))
  have hsum := BitString.sum_fourierCoeff_sq_signVal f
  simp [hzero] at hsum

/-- Cauchy–Schwarz upper bound on the spectral norm:
`spectralNorm f ≤ √(fourierSparsitySign f)`. -/
theorem spectralNorm_le_sqrt_fourierSparsitySign (f : (ι → Bool) → Bool) :
    spectralNorm f ≤ √(fourierSparsitySign f : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  let supp := fourierSupport fun x => BitString.signVal (f x)
  have hsplit : spectralNorm f =
      ∑ S ∈ supp, |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| := by
    rw [spectralNorm]
    refine (Finset.sum_subset (Finset.subset_univ supp) ?_).symm
    intro S _ hS
    simp only [supp, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hS
    simp [hS]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ => (1 : ℝ))
    (fun S => |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S|)
  have hsq : ∑ S ∈ supp,
      |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| ^ 2 = 1 := by
    simp_rw [sq_abs]
    rw [← BitString.sum_fourierCoeff_sq_signVal f]
    refine Finset.sum_subset (Finset.subset_univ supp) ?_
    intro S _ hS
    simp only [supp, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hS
    simp [hS]
  rw [hsplit]
  have hone : ∑ S ∈ supp, (1 : ℝ) *
      |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| =
      ∑ S ∈ supp, |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S| := by
    simp
  have honesq : (∑ _S ∈ supp, (1 : ℝ) ^ 2) = (#supp : ℝ) := by simp
  rw [hone, honesq, hsq] at hcs
  simpa [supp, fourierSparsitySign] using hcs

/-- Switching from `0/1`-valued (`bitVal ℝ`) to `±1`-valued (`signVal`) Fourier coefficients
adds at most the constant mode `∅` to the support. -/
theorem fourierSparsitySign_le_fourierSparsity_add_one (f : (ι → Bool) → Bool) :
    fourierSparsitySign f ≤ fourierSparsity f + 1 := by
  let sBit := fourierSupport fun x => BitString.bitVal ℝ (f x)
  let sSign := fourierSupport fun x => BitString.signVal (f x)
  have hsub : sSign ⊆ insert (∅ : Finset ι) sBit := by
    intro S hS
    by_cases hSne : S = ∅
    · subst hSne
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [sSign, sBit, fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        at hS ⊢
      have hrel :=
        BitString.fourierCoeff_bitVal_of_nonempty f (Finset.ne_empty_iff_nonempty.mp hSne)
      rw [hrel]
      intro hzero
      apply hS
      linarith
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- A Boolean function has `0/1`-Fourier sparsity `0` if and only if it is identically `false`. -/
theorem fourierSparsity_eq_zero_iff (f : (ι → Bool) → Bool) :
    fourierSparsity f = 0 ↔ ∀ x : ι → Bool, f x = false := by
  constructor
  · intro h0 x
    unfold fourierSparsity fourierSupport at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hcoeff : ∀ S : Finset ι,
        BitString.fourierCoeff (fun z => BitString.bitVal ℝ (f z)) S = 0 := fun S =>
      not_not.mp (h0 (Finset.mem_univ S))
    have hsum := BitString.sum_fourierCoeff_mul_chi (fun z => BitString.bitVal ℝ (f z)) x
    simp only [hcoeff, zero_mul, Finset.sum_const_zero] at hsum
    cases hfx : f x
    · rfl
    · simp [hfx] at hsum
  · intro hf
    unfold fourierSparsity fourierSupport
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _
    rw [not_not, BitString.fourierCoeff_eq_sum]
    simp [hf]

end FourierSparsity

/-! ### Affine coset Fourier restriction and folding collapse -/

section AffineRestriction

/-- Adjoint mask pulling a parity `S : Finset ι` back across a `Bool`-linear map
`L : (κ → Bool) →ₗ[Bool] (ι → Bool)`. -/
@[expose] noncomputable def linearAdj {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) (S : Finset ι) : Finset κ :=
  Finset.univ.filter fun j : κ => parityOn S (L (Pi.single j true))

/-- Pulling a parity `S` back across a `Bool`-linear map `L` via `linearAdj L S`. -/
theorem parityOn_linearMap {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) (S : Finset ι) (u : κ → Bool) :
    parityOn S (L u) = parityOn (linearAdj L S) u := by
  have hu : u = ∑ j : κ, (if u j = true then Pi.single j (true : Bool) else 0) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · cases u j
      · simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]
        rfl
      · simp
    · intro k _ hkj
      cases u k <;> simp [hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hLu : L u = ∑ j : κ, L (if u j = true then Pi.single j (true : Bool) else 0) := by
    conv_lhs => rw [hu]
    exact map_sum L _ _
  have hpar : parityOn S (L u) =
      ∑ j : κ, parityOn S (L (if u j = true then Pi.single j (true : Bool) else 0)) := by
    rw [hLu]
    exact map_sum (parityOnAddMonoidHom S) _ Finset.univ
  have hterm : ∀ j : κ,
      parityOn S (L (if u j = true then Pi.single j (true : Bool) else 0)) =
        if j ∈ linearAdj L S then u j else 0 := by
    intro j
    simp only [linearAdj, Finset.mem_filter, Finset.mem_univ, true_and]
    cases huj : u j
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      cases parityOn S (L (Pi.single j true)) <;>
        exact (parityOnAddMonoidHom S).map_zero
    · simp only [↓reduceIte]
      cases parityOn S (L (Pi.single j true)) <;> rfl
  rw [hpar]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← parityOn_eq_sum]

section WithFintype

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exact Fourier restriction formula on an affine coset `u ↦ a + L u`. -/
private theorem fourierCoeff_affine_comp (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) (T : Finset κ) :
    BitString.fourierCoeff (fun u => BitString.signVal (f (a + L u))) T =
      ∑ S ∈ Finset.univ.filter (fun S => linearAdj L S = T),
        BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a := by
  have hexp : (fun u : κ → Bool => BitString.signVal (f (a + L u))) =
      fun u => ∑ S : Finset ι,
        BitString.fourierCoeff (fun x => BitString.signVal (f x)) S *
          BitString.chi ℝ S a * BitString.chi ℝ (linearAdj L S) u := by
    ext u
    have hsum := BitString.sum_fourierCoeff_mul_chi (fun x => BitString.signVal (f x)) (a + L u)
    rw [← hsum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [BitString.chi_add, BitString.chi_eq_signVal_parityOn S (L u), parityOn_linearMap,
      ← BitString.chi_eq_signVal_parityOn, mul_assoc]
  rw [hexp, BitString.fourierCoeff_eq_sum]
  have hcard : (Fintype.card (κ → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card κ := by simp
  rw [← hcard, ← Fintype.expect_eq_sum_div_card]
  have hswap :
      (𝔼 u : κ → Bool,
        (∑ S : Finset ι, BitString.fourierCoeff (fun x => BitString.signVal (f x)) S *
            BitString.chi ℝ S a * BitString.chi ℝ (linearAdj L S) u) *
          BitString.chi ℝ T u) =
      ∑ S : Finset ι,
        BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a *
          (𝔼 u : κ → Bool, BitString.chi ℝ (linearAdj L S) u * BitString.chi ℝ T u) := by
    simp_rw [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, ← Finset.mul_expect]
  rw [hswap]
  have heach : ∀ S : Finset ι,
      BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a *
          (𝔼 u : κ → Bool, BitString.chi ℝ (linearAdj L S) u * BitString.chi ℝ T u) =
        if linearAdj L S = T then
          BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a
        else 0 := by
    intro S
    rw [BitString.expect_chi_mul_chi]
    split_ifs <;> ring
  simp_rw [heach, ← Finset.sum_filter]

/-- Restricting `f` to an affine coset `u ↦ a + L u` does not increase its spectral norm. -/
theorem spectralNorm_affine_comp_le (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) :
    spectralNorm (fun u => f (a + L u)) ≤ spectralNorm f := by
  let g (S : Finset ι) : ℝ :=
    |BitString.fourierCoeff (fun x => BitString.signVal (f x)) S * BitString.chi ℝ S a|
  calc spectralNorm (fun u => f (a + L u))
      = ∑ T : Finset κ, |∑ S ∈ Finset.univ.filter (fun S => linearAdj L S = T),
          BitString.fourierCoeff (fun x => BitString.signVal (f x)) S *
            BitString.chi ℝ S a| := by
          refine Finset.sum_congr rfl fun T _ => by rw [fourierCoeff_affine_comp]
    _ ≤ ∑ T : Finset κ, ∑ S ∈ Finset.univ.filter (fun S => linearAdj L S = T), g S :=
        Finset.sum_le_sum fun T _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S : Finset ι, g S := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset ι)) (linearAdj L) g]
    _ = spectralNorm f :=
        Finset.sum_congr rfl fun S _ => by simp [g, abs_mul]

/-- Every parity in the Fourier support of the affine restriction `u ↦ signVal (f (a + L u))`
pulls back along `linearAdj L` from a parity in the Fourier support of `f`. -/
private theorem fourierSupport_affine_comp_subset (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) :
    fourierSupport (fun u => BitString.signVal (f (a + L u))) ⊆
      (fourierSupport fun x => BitString.signVal (f x)).image (linearAdj L) := by
  intro T hT
  simp only [fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  rw [fourierCoeff_affine_comp] at hT
  obtain ⟨S, hS_mem, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  rw [Finset.mem_filter] at hS_mem
  refine Finset.mem_image.mpr ⟨S, ?_, hS_mem.2⟩
  simp only [fourierSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h0
  exact hS_ne (by simp [h0])

/-- Restricting `f` to an affine coset `u ↦ a + L u` does not increase `±1`-Fourier sparsity. -/
theorem fourierSparsitySign_affine_comp_le (f : (ι → Bool) → Bool) (a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool)) :
    fourierSparsitySign (fun u => f (a + L u)) ≤ fourierSparsitySign f :=
  (Finset.card_le_card (fourierSupport_affine_comp_subset f a L)).trans Finset.card_image_le

/-- **Constant-coset folding collapse** ([TsangWongXieZhang2013]): if `f` is constant on one
affine coset `a₀ + im(L)`, then on *every* parallel coset `a + im(L)`, either `u ↦ f (a + L u)`
is constant or its `±1`-Fourier sparsity drops to at most `(fourierSparsitySign f + 1) / 2`. -/
theorem folding_collapse_of_const_coset (f : (ι → Bool) → Bool) (a₀ a : ι → Bool)
    (L : (κ → Bool) →ₗ[Bool] (ι → Bool))
    (hconst : ∀ u : κ → Bool, f (a₀ + L u) = f a₀) :
    (∀ u : κ → Bool, f (a + L u) = f a) ∨
      fourierSparsitySign (fun u => f (a + L u)) ≤ (fourierSparsitySign f + 1) / 2 := by
  let suppF := fourierSupport fun x => BitString.signVal (f x)
  let suppH := fourierSupport fun u => BitString.signVal (f (a + L u))
  let A := suppF.filter fun S => linearAdj L S ≠ ∅
  let A₀ := suppF.filter fun S => ¬ (linearAdj L S ≠ ∅)
  have hpart : #A + #A₀ = fourierSparsitySign f := Finset.card_filter_add_card_filter_not _
  have hpull : suppH ⊆ suppF.image (linearAdj L) := fourierSupport_affine_comp_subset f a L
  by_cases hA : A = ∅
  · left
    have hvanish : ∀ T : Finset κ, T ≠ ∅ →
        BitString.fourierCoeff (fun u => BitString.signVal (f (a + L u))) T = 0 := by
      intro T hT
      by_contra hne
      obtain ⟨S, hSF, hST⟩ :=
        Finset.mem_image.mp (hpull (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hne⟩))
      exact Finset.notMem_empty S (hA ▸ Finset.mem_filter.mpr ⟨hSF, hST.symm ▸ hT⟩)
    intro u
    have hdiff : BitString.signVal (f (a + L u)) = BitString.signVal (f a) := by
      have h0 := BitString.sum_fourierCoeff_mul_chi (fun w => BitString.signVal (f (a + L w))) 0
      rw [map_zero, add_zero] at h0
      rw [← BitString.sum_fourierCoeff_mul_chi (fun w => BitString.signVal (f (a + L w))) u, ← h0]
      refine Finset.sum_congr rfl fun T _ =>
        if hT : T = ∅ then by simp [hT] else by simp [hvanish T hT]
    cases hfa : f a <;> cases hfu : f (a + L u) <;>
      simp [hfa, hfu] at hdiff ⊢ <;> norm_num at hdiff
  · right
    have hfiber_two : ∀ T ∈ A.image (linearAdj L),
        2 ≤ #(A.filter fun S => linearAdj L S = T) := by
      intro T hT
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hT
      have hTne : linearAdj L S₁ ≠ ∅ := (Finset.mem_filter.mp hS₁).2
      have hcoeff0 : BitString.fourierCoeff (fun u => BitString.signVal (f (a₀ + L u)))
          (linearAdj L S₁) = 0 := by simp [hconst, BitString.fourierCoeff_const, hTne]
      rw [fourierCoeff_affine_comp] at hcoeff0
      by_contra hlt
      have huniq : ∀ S ∈ Finset.univ.filter (fun S => linearAdj L S = linearAdj L S₁),
          S ≠ S₁ → BitString.fourierCoeff (fun x => BitString.signVal (f x)) S = 0 := by
        intro S hS hne
        by_contra hneF
        have hgt : 1 < #(A.filter fun U => linearAdj L U = linearAdj L S₁) :=
          Finset.one_lt_card.mpr
            ⟨S, by simp [A, suppF, fourierSupport, hneF, (Finset.mem_filter.mp hS).2,
                Finset.ne_empty_iff_nonempty.mp hTne],
              S₁, Finset.mem_filter.mpr ⟨hS₁, rfl⟩, hne⟩
        omega
      have hS₁mem : S₁ ∈ Finset.univ.filter (fun S => linearAdj L S = linearAdj L S₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ S₁, rfl⟩
      rw [Finset.sum_eq_single_of_mem S₁ hS₁mem
        (fun S hS hne => by rw [huniq S hS hne, zero_mul])] at hcoeff0
      rcases mul_eq_zero.mp hcoeff0 with h0 | h0
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2 h0
      · rw [BitString.chi_eq_signVal_parityOn] at h0
        cases hp : parityOn S₁ a₀ <;> simp [hp] at h0
    have h2mul : 2 * #(A.image (linearAdj L)) ≤ #A := by
      have hsum_le := Finset.sum_le_sum hfiber_two
      rw [Finset.sum_const, smul_eq_mul, Finset.sum_card_fiberwise_eq_card_filter] at hsum_le
      simpa [mul_comm] using hsum_le.trans (Finset.card_filter_le A _)
    by_cases hA₀ : #A₀ = 0
    · have hcard_le : fourierSparsitySign (fun u => f (a + L u)) ≤ #(A.image (linearAdj L)) :=
        Finset.card_le_card fun T hT => by
          obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp (hpull hT)
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSF, fun h0 => ?_⟩)
          exact Finset.notMem_empty S
            (Finset.card_eq_zero.mp hA₀ ▸ Finset.mem_filter.mpr ⟨hSF, not_not.mpr h0⟩)
      omega
    · have hsupp_sub : suppH ⊆ insert ∅ (A.image (linearAdj L)) := fun T hT => by
        obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp (hpull hT)
        by_cases hT0 : linearAdj L S = ∅
        · exact hT0 ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSF, hT0⟩))
      have hcard_le : #suppH ≤ 1 + #(A.image (linearAdj L)) := by finset_card
      change #suppH ≤ (fourierSparsitySign f + 1) / 2
      omega

end WithFintype

end AffineRestriction

end Cslib.Communication
