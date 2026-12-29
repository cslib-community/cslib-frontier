/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SparseGranularity
public import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounding `𝔽₂`-degree by Fourier granularity and sparsity

For a Boolean function `f : (ι → Bool) → Bool` read as `0 / 1` (`bitVal ℝ ∘ f`), averaging over
the subcube `{x | ∀ i ∈ Sᶜ, x i = false}` yields `∑_{T ⊆ Sᶜ} f̂(T)`
(`BitString.expect_restrict_false_eq_sum_fourierCoeff`). When every Fourier coefficient of
`bitVal ℝ ∘ f` is an integer multiple of `2⁻ᵏ` (`2⁻ᵏ`-granular), multiplying by `2 ^ #S` shows
that every subcube with `#S > k` contains an even number of true points, so all `𝔽₂`-monomials of
degree above `k` vanish (`BitString.totalDegree_bitVal_le_of_granular`)
[O'Donnell, Exercise 6.12(b)][ODonnell2014]. Combining this with granularity from Fourier sparsity
(`BitString.exists_fourierCoeff_eq_intCast_of_card_lt` in `SparseGranularity`) yields
`deg_{𝔽₂}(f) ≤ ⌊log₂(sparsity(f̂))⌋` (`BitString.totalDegree_bitVal_le_log_sparsity`), and hence
`2 ^ deg_{𝔽₂}(f) ≤ sparsity(f̂)` whenever `f` is nonzero
(`BitString.two_pow_totalDegree_bitVal_le_sparsity`) [O'Donnell, Exercise 6.12(a)][ODonnell2014].

## Main results

* `Cslib.BitString.expect_restrict_false_eq_sum_fourierCoeff`: subcube average as a Fourier sum.
* `Cslib.BitString.totalDegree_bitVal_le_of_granular`: Exercise 6.12(b), `2⁻ᵏ`-granularity of
  `(bitVal ℝ ∘ f)^` implies `deg_{𝔽₂}(f) ≤ k`.
* `Cslib.BitString.totalDegree_bitVal_le_log_sparsity`,
  `Cslib.BitString.two_pow_totalDegree_bitVal_le_sparsity`: Exercise 6.12(a),
  `deg_{𝔽₂}(f) ≤ ⌊log₂(sparsity((bitVal ℝ ∘ f)^))⌋`.

## Usage

Open `Cslib.BitString`. All `𝔽₂`-degree bounds hold over every commutative ring `R` of
characteristic two (`[CommRing R] [CharP R 2]`), in particular `R = ZMod 2`, matching
`ZModTwoDegree`. `totalDegree_bitVal_le_log_sparsity` holds even for the constant `false` function
(`totalDegree = 0 = Nat.log 2 0`), while `two_pow_totalDegree_bitVal_le_sparsity` requires
`∃ x, f x = true` because `2 ^ 0 = 1 > 0`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §6.6, Exercise 6.12(a–b), p. 165.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averaging `f` over the subcube `{x | ∀ i ∈ Sᶜ, x i = false}` sums its Fourier coefficients
over subsets of `Sᶜ`. -/
theorem expect_restrict_false_eq_sum_fourierCoeff (f : (ι → Bool) → ℝ) (S : Finset ι) :
    (𝔼 y : S → Bool, f fun i => if hi : i ∈ S then y ⟨i, hi⟩ else false) =
      ∑ T ∈ Sᶜ.powerset, fourierCoeff f T := by
  let ext : (S → Bool) → (ι → Bool) := fun y i => if hi : i ∈ S then y ⟨i, hi⟩ else false
  have hexp (y : S → Bool) : f (ext y) = ∑ T : Finset ι, fourierCoeff f T * chi ℝ T (ext y) :=
    (sum_fourierCoeff_mul_chi f (ext y)).symm
  change (𝔼 y : S → Bool, f (ext y)) = _
  simp_rw [hexp]
  rw [expect_sum_comm]
  have hchi (T : Finset ι) :
      𝔼 y : S → Bool, fourierCoeff f T * chi ℝ T (ext y) =
        if T ⊆ Sᶜ then fourierCoeff f T else 0 := by
    rw [← mul_expect]
    let U : Finset S := univ.filter fun i : S => i.val ∈ T
    have hchiU (y : S → Bool) : chi ℝ T (ext y) = chi ℝ U y := by
      rw [chi, chi]
      have hT : T = (T ∩ S) ∪ (T ∩ Sᶜ) := by
        ext i
        simp only [mem_union, mem_inter, mem_compl]
        tauto
      have hdisj : Disjoint (T ∩ S) (T ∩ Sᶜ) := disjoint_left.2 fun i h1 h2 =>
        (mem_compl.1 (mem_inter.1 h2).right) (mem_inter.1 h1).right
      rw [hT, prod_union hdisj]
      have hout : ∏ i ∈ T ∩ Sᶜ, (-1 : ℝ) ^ (ext y i).toNat = 1 :=
        prod_eq_one fun i hi => by
          have hni : i ∉ S := mem_compl.1 (mem_inter.1 hi).right
          simp [ext, hni]
      rw [hout, mul_one]
      refine prod_bij (fun i hi => ⟨i, (mem_inter.1 hi).right⟩)
        (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_inter.1 hi).left⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j hj => ⟨j.val, mem_inter.2 ⟨(mem_filter.1 hj).right, j.property⟩, rfl⟩)
        (fun i hi => by simp [ext, (mem_inter.1 hi).right])
    simp_rw [hchiU, expect_chi]
    have hUiff : U = ∅ ↔ T ⊆ Sᶜ := by
      rw [eq_empty_iff_forall_notMem, subset_iff]
      constructor
      · intro h i hiT
        rw [mem_compl]
        intro hiS
        exact h ⟨i, hiS⟩ (mem_filter.2 ⟨mem_univ _, hiT⟩)
      · intro h j hj
        exact (mem_compl.1 (h (mem_filter.1 hj).right)) j.property
    simp only [hUiff]
    split_ifs <;> ring
  simp_rw [hchi, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T
  simp [mem_powerset]

/-- **Granularity bounds `𝔽₂`-degree** [O'Donnell, Exercise 6.12(b)][ODonnell2014]: if every
Fourier coefficient of `bitVal ℝ ∘ f` is an integer multiple of `2⁻ᵏ`, then `f` has `𝔽₂`-degree
at most `k` over every commutative ring `R` of characteristic two. -/
theorem totalDegree_bitVal_le_of_granular {R : Type*} [CommRing R] [CharP R 2]
    {f : (ι → Bool) → Bool} {k : ℕ}
    (hgran : ∀ T : Finset ι, ∃ m : ℤ, fourierCoeff (fun x => bitVal ℝ (f x)) T = m / (2 : ℝ) ^ k) :
    totalDegree (fun x => bitVal R (f x)) ≤ k := by
  rw [totalDegree_le_iff_mem_lowDegree, mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hSk
  rw [subsetMobius_bitVal_eq_zero_iff]
  choose m hm using hgran
  let ext : (S → Bool) → (ι → Bool) := fun y i => if hi : i ∈ S then y ⟨i, hi⟩ else false
  have havg := expect_restrict_false_eq_sum_fourierCoeff (fun x => bitVal ℝ (f x)) S
  let c : ℕ := #{x : ι → Bool | (∀ i ∈ Sᶜ, x i = false) ∧ f x = true}
  have hcount : (𝔼 y : S → Bool, bitVal ℝ (f (ext y))) = (c : ℝ) / (2 : ℝ) ^ #S := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    have hsum_filter : ∑ y : S → Bool, bitVal ℝ (f (ext y)) =
        (#{y : S → Bool | f (ext y) = true} : ℝ) := by
      have h1 (y : S → Bool) : bitVal ℝ (f (ext y)) = if f (ext y) = true then 1 else 0 := by
        cases f (ext y) <;> simp
      simp_rw [h1, sum_boole]
    rw [hsum_filter]
    congr 1
    refine card_bij (fun y _ => ext y) ?_ ?_ ?_
    · intro y hy
      refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_, (mem_filter.1 hy).right⟩
      simp [ext, mem_compl.1 hi]
    · intro y₁ _ y₂ _ h
      funext j
      have := congrFun h j.val
      simpa [ext, j.property] using this
    · intro x hx
      obtain ⟨hx0, hfx⟩ := (mem_filter.1 hx).right
      have hext : ext (fun j => x j.val) = x := by
        funext i
        by_cases hi : i ∈ S
        · simp [ext, hi]
        · simp [ext, hi, hx0 i (mem_compl.2 hi)]
      exact ⟨fun j => x j.val, mem_filter.2 ⟨mem_univ _, by rwa [hext]⟩, hext⟩
  rw [hcount] at havg
  simp_rw [hm, ← sum_div] at havg
  have hpow : (2 : ℝ) ^ #S = (2 : ℝ) ^ k * (2 : ℝ) ^ (#S - k) := by
    rw [← pow_add, show k + (#S - k) = #S by omega]
  have hcast : (c : ℝ) = ((∑ T ∈ Sᶜ.powerset, m T) * (2 : ℤ) ^ (#S - k) : ℤ) := by
    push_cast
    rw [hpow] at havg
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2sk : (2 : ℝ) ^ (#S - k) ≠ 0 := by positivity
    field_simp at havg
    linarith
  have hint : (c : ℤ) = (∑ T ∈ Sᶜ.powerset, m T) * (2 : ℤ) ^ (#S - k) := by
    exact_mod_cast hcast
  have h2dvd : (2 : ℤ) ∣ (c : ℤ) := by
    rw [hint, show (#S - k) = (#S - k - 1) + 1 by omega, pow_succ]
    exact ⟨(∑ T ∈ Sᶜ.powerset, m T) * (2 : ℤ) ^ (#S - k - 1), by ring⟩
  have h2nat : 2 ∣ c := Int.ofNat_dvd.1 h2dvd
  exact even_iff_two_dvd.2 h2nat

/-- **Fourier sparsity bounds `𝔽₂`-degree** [O'Donnell, Exercise 6.12(a)][ODonnell2014]: for every
Boolean function `f` and every commutative ring `R` of characteristic two,
`deg_{𝔽₂}(f) ≤ ⌊log₂(sparsity((bitVal ℝ ∘ f)^))⌋`. -/
theorem totalDegree_bitVal_le_log_sparsity {R : Type*} [CommRing R] [CharP R 2]
    (f : (ι → Bool) → Bool) :
    totalDegree (fun x => bitVal R (f x)) ≤
      Nat.log 2 #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0} := by
  let s := #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0}
  refine totalDegree_bitVal_le_of_granular (R := R) fun T => ?_
  have hs : s < 2 ^ (Nat.log 2 s + 1) := by
    by_cases h0 : s = 0
    · simp [h0]
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  obtain ⟨m, hm⟩ := exists_fourierCoeff_eq_intCast_of_card_lt (Nat.log 2 s)
    (fun x => bitVal ℝ (f x))
    (fun x => by cases f x <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]) hs T
  refine ⟨m, ?_⟩
  have h2 : (2 : ℝ) ^ Nat.log 2 s ≠ 0 := by positivity
  rw [eq_div_iff h2, mul_comm]
  exact hm

/-- **Exponential sparsity lower bound from `𝔽₂`-degree** [O'Donnell, Exercise 6.12(a)]
[ODonnell2014]: every nonzero Boolean function satisfies
`2 ^ deg_{𝔽₂}(f) ≤ sparsity((bitVal ℝ ∘ f)^)`. -/
theorem two_pow_totalDegree_bitVal_le_sparsity {R : Type*} [CommRing R] [CharP R 2]
    {f : (ι → Bool) → Bool} (hpos : ∃ x, f x = true) :
    2 ^ totalDegree (fun x => bitVal R (f x)) ≤
      #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0} := by
  have hs_ne : #{T | fourierCoeff (fun x => bitVal ℝ (f x)) T ≠ 0} ≠ 0 := by
    intro h0
    have hcoeff : ∀ T, fourierCoeff (fun x => bitVal ℝ (f x)) T = 0 := fun T => by
      by_contra hne
      have hmem : T ∈ univ.filter fun U => fourierCoeff (fun x => bitVal ℝ (f x)) U ≠ 0 :=
        mem_filter.2 ⟨mem_univ _, hne⟩
      rw [card_eq_zero.1 h0] at hmem
      exact notMem_empty T hmem
    obtain ⟨x, hx⟩ := hpos
    have hfx := (sum_fourierCoeff_mul_chi (fun y => bitVal ℝ (f y)) x).symm
    simp only [hcoeff, zero_mul, sum_const_zero, hx, bitVal_true] at hfx
    norm_num at hfx
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (totalDegree_bitVal_le_log_sparsity (R := R) f)).trans
      (Nat.pow_log_le_self 2 hs_ne)

/-! ### Boundary witness -/

/-- The nonzero hypothesis in `two_pow_totalDegree_bitVal_le_sparsity` is necessary: the constant
`false` function has `totalDegree = 0` and Fourier sparsity `0`, while `2 ^ 0 = 1 > 0`. -/
private example :
    #{T : Finset (Fin 1) | fourierCoeff (fun _ : Fin 1 → Bool => bitVal ℝ false) T ≠ 0} = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro T hT
  have := (mem_filter.1 hT).right
  simp [fourierCoeff_const] at this

end Cslib.BitString
