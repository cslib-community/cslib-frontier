/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Fourier `L₁` norm phase transitions for DNFs

This module formalizes exact total Fourier `L₁` norm conversions between the `{0, 1}` complement
representation `g = 1 - bitVal ℝ ∘ f` and the `{-1, 1}` sign representation `F = signVal ∘ f`,
sharp width-1 bounds, and the balanced `w = 2` vs `w = 3` total `L₁` phase transition (Theorem 4,
Parts 2–3):

* **Width-1 sharp bounds**: every width-1 DNF satisfies `‖(1 - φ)^‖₁ ≤ 1` and, on `n ≥ 1`
  variables, `‖(signVal ∘ φ)^‖₁ ≤ 3 - 4 · 2⁻ⁿ`.
* **Universal width-2 DNF bias bound (Theorem 4(3a))**: every width-2 DNF `φ` on arbitrarily many
  variables and terms with `δ = Pr[φ = 0] > 0` satisfies
  `‖(1 - φ)^‖₁ ≤ 3 ^ ⌊log_{4/3}(1 / δ)⌋₊ ≤ δ ^ (-log_{4/3} 3)`. In particular, whenever
  `Pr[φ = 0] ≥ 1 / 2`, we have `‖(1 - φ)^‖₁ ≤ 9` and `‖(signVal ∘ φ)^‖₁ ≤ 17`.
* **Star-edge 2-DNF tightness**: the `k`-copy product of the star-edge 2-DNF (`r ≥ 1`) achieves
  `‖(1 - φ)^‖₁ = (3 - 2 · 2⁻ʳ) ^ k → 3 ^ k`, showing the base `3 ^ k` is asymptotically tight in
  the **minimum maximal matching size** `k` (whereas the maximum matching number of the underlying
  2-CNF graph is `ν(H) = 2 k`).
* **Balanced width-3 DNF exponential blowup (Theorem 4(3b))**: the monotone width-3 DNF
  `x₀ ∧ Tribes_{2, s}(y)` on `2 s + 1` variables satisfies `Pr[f_s = 0] = (1 + (3 / 4) ^ s) / 2 >
  1 / 2` yet `‖(1 - f_s)^‖₁ = (3 / 2) ^ s + 1 - (3 / 4) ^ s` and
  `‖(signVal ∘ f_s)^‖₁ = 2 (3 / 2) ^ s + 1 - 2 (3 / 4) ^ s`.

## Main definitions

* `Cslib.BitString.starEdgeTwoDNF`, `Cslib.BitString.starEdgeTwoDNFProd`: star-edge 2-DNF
  tightness witnesses (single copy and `k`-copy disjoint product).
* `Cslib.BitString.balancedThreeDNF`: the monotone width-3 DNF `x₀ ∧ Tribes_{2, s}(y)`.

## Main results

* `Cslib.BitString.sum_abs_fourierCoeff_signVal_eq`,
  `Cslib.BitString.sum_abs_fourierCoeff_signVal_of_half_le`,
  `Cslib.BitString.sum_abs_fourierCoeff_signVal_of_le_half`: exact total `L₁` norm conversion
  between `1 - bitVal ℝ ∘ f` and `signVal ∘ f`.
* `Cslib.BitString.sum_abs_fourierCoeff_width_one_le_one`,
  `Cslib.BitString.sum_abs_fourierCoeff_signVal_width_one_le`: sharp width-1 total `L₁` bounds.
* `Cslib.BitString.sum_abs_fourierCoeff_prod_blocks`: spectral norm multiplicativity across
  disjoint coordinate blocks.
* `Cslib.BitString.sum_abs_fourierCoeff_twoDNF_le_of_bias`,
  `Cslib.BitString.sum_abs_fourierCoeff_twoDNF_le_rpow_of_bias`,
  `Cslib.BitString.sum_abs_fourierCoeff_twoDNF_le_nine_of_balanced`,
  `Cslib.BitString.sum_abs_fourierCoeff_signVal_twoDNF_le_seventeen_of_balanced`: universal
  width-2 DNF bias and balanced spectral-norm bounds.
* `Cslib.BitString.sum_abs_fourierCoeff_starEdgeTwoDNF`,
  `Cslib.BitString.sum_abs_fourierCoeff_starEdgeTwoDNFProd`: exact spectral norm of the star-edge
  2-DNF tightness family.
* `Cslib.BitString.expect_one_sub_bitVal_balancedThreeDNF`,
  `Cslib.BitString.half_lt_expect_one_sub_bitVal_balancedThreeDNF`,
  `Cslib.BitString.sum_abs_fourierCoeff_balancedThreeDNF`,
  `Cslib.BitString.sum_abs_fourierCoeff_signVal_balancedThreeDNF`: exponential total `L₁` blowup
  for asymptotically balanced monotone width-3 DNFs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.BitString

open Finset Function Logic.PL
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Exact total `L₁` conversion between `{0, 1}` complement and `±1` signs -/

/-- Exact relation between the total Fourier `L₁` norm of `signVal ∘ f` and that of the
complement indicator `1 - bitVal ℝ ∘ f`. -/
theorem sum_abs_fourierCoeff_signVal_eq (f : (ι → Bool) → Bool) :
    ∑ S, |fourierCoeff (fun x => signVal (f x)) S| =
      |2 * (𝔼 x, (1 - bitVal ℝ (f x))) - 1| +
        2 * ((∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (f x)) S|) -
          𝔼 x, (1 - bitVal ℝ (f x))) := by
  have hsign : (fun x => signVal (f x)) =
      fun x => 2 * (1 - bitVal ℝ (f x)) - 1 := funext fun x => by
    rw [signVal_eq_one_sub_two_mul_bitVal]
    ring
  have hnonneg : 0 ≤ 𝔼 x, (1 - bitVal ℝ (f x)) :=
    expect_nonneg fun x _ => by cases f x <;> norm_num [bitVal]
  have hcoeff (S : Finset ι) :
      fourierCoeff (fun x => signVal (f x)) S =
        2 * fourierCoeff (fun x => 1 - bitVal ℝ (f x)) S -
          if S = ∅ then 1 else 0 := by
    rw [hsign, fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const]
  rw [← add_sum_erase (univ : Finset (Finset ι))
      (fun S => |fourierCoeff (fun x => signVal (f x)) S|) (mem_univ ∅),
    ← add_sum_erase (univ : Finset (Finset ι))
      (fun S => |fourierCoeff (fun x => 1 - bitVal ℝ (f x)) S|) (mem_univ ∅)]
  have hempty_g : |fourierCoeff (fun x => 1 - bitVal ℝ (f x)) ∅| =
      𝔼 x, (1 - bitVal ℝ (f x)) := by
    rw [fourierCoeff_empty, abs_of_nonneg hnonneg]
  have hempty_F : |fourierCoeff (fun x => signVal (f x)) ∅| =
      |2 * (𝔼 x, (1 - bitVal ℝ (f x))) - 1| := by
    rw [hcoeff ∅, ite_eq_left rfl, fourierCoeff_empty]
  have hne : ∑ S ∈ univ.erase ∅, |fourierCoeff (fun x => signVal (f x)) S| =
      2 * ∑ S ∈ univ.erase ∅, |fourierCoeff (fun x => 1 - bitVal ℝ (f x)) S| := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hSne : S ≠ ∅ := (mem_erase.mp hS).left
    rw [hcoeff S, ite_eq_right hSne, sub_zero, abs_mul, abs_of_pos two_pos]
  rw [hempty_F, hempty_g, hne]
  ring

/-- When `Pr[f = 0] ≥ 1 / 2`, the total `L₁` norm of `signVal ∘ f` is `2 ‖(1 - f)^‖₁ - 1`. -/
theorem sum_abs_fourierCoeff_signVal_of_half_le {f : (ι → Bool) → Bool}
    (h : 1 / 2 ≤ 𝔼 x, (1 - bitVal ℝ (f x))) :
    ∑ S, |fourierCoeff (fun x => signVal (f x)) S| =
      2 * (∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (f x)) S|) - 1 := by
  rw [sum_abs_fourierCoeff_signVal_eq, abs_of_nonneg (by linarith)]
  ring

/-- When `Pr[f = 0] ≤ 1 / 2`, the total `L₁` norm of `signVal ∘ f` is
`2 ‖(1 - f)^‖₁ + 1 - 4 Pr[f = 0]`. -/
theorem sum_abs_fourierCoeff_signVal_of_le_half {f : (ι → Bool) → Bool}
    (h : 𝔼 x, (1 - bitVal ℝ (f x)) ≤ 1 / 2) :
    ∑ S, |fourierCoeff (fun x => signVal (f x)) S| =
      2 * (∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (f x)) S|) + 1 -
        4 * 𝔼 x, (1 - bitVal ℝ (f x)) := by
  rw [sum_abs_fourierCoeff_signVal_eq, abs_of_nonpos (by linarith)]
  ring

/-! ### Sharp width-1 total `L₁` bounds -/

/-- For every width-1 DNF `φ`, the iterated-derivative generating function satisfies
`Φ(1 - φ; 1) ≤ 1`. -/
private theorem derivGenFun_one_width_one_le_one {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ 1) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 1 ≤ 1 := by
  induction φ with
  | nil =>
    have h1 : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x ([] : DNF ι))) = fun _ => 1 := by
      funext x
      simp only [DNF.eval_nil, bitVal_false, sub_zero]
    rw [h1, derivGenFun_one]
  | cons t φ ih =>
    have hφ : ∀ s ∈ φ, s.width ≤ 1 := fun s hs => hwidth s (List.mem_cons_of_mem t hs)
    have ht : t.width ≤ 1 := hwidth t List.mem_cons_self
    by_cases hc : t.consistent = true
    · have hstep := derivGenFun_dnf_cons_le hc φ zero_le_one
      have hfactor : (1 + (1 : ℝ)) ^ t.width - 2 ≤ 0 := by
        have hpow : (1 + (1 : ℝ)) ^ t.width ≤ (1 + (1 : ℝ)) ^ 1 :=
          pow_le_pow_right₀ (by norm_num) ht
        linarith
      have hnonpos : (2⁻¹ : ℝ) ^ t.width * ((1 + (1 : ℝ)) ^ t.width - 2) *
          derivGenFun (fun x => 1 - bitVal ℝ
            (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) φ))) 1 ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (derivGenFun_nonneg zero_le_one _)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfactor
      linarith [ih hφ]
    · have heq : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x (t :: φ))) =
          fun x => 1 - bitVal ℝ (DNF.eval x φ) := by
        funext x
        have htf : Term.eval x t = false :=
          Bool.eq_false_iff.mpr fun ht_true => hc (Term.consistent_of_eval ht_true)
        simp only [DNF.eval_cons, htf, Bool.false_or]
      rw [heq]
      exact ih hφ

/-- **Sharp width-1 `{0, 1}` total `L₁` bound**: every width-1 DNF `φ` satisfies
`‖(1 - φ)^‖₁ ≤ 1`. -/
theorem sum_abs_fourierCoeff_width_one_le_one {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ 1) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤ 1 :=
  (sum_abs_fourierCoeff_le_derivGenFun_one _).trans (derivGenFun_one_width_one_le_one hwidth)

/-- **Sharp width-1 `±1` total `L₁` bound**: on `n ≥ 1` variables, every width-1 DNF `φ`
satisfies `‖(signVal ∘ φ)^‖₁ ≤ 3 - 4 · 2⁻ⁿ`. -/
theorem sum_abs_fourierCoeff_signVal_width_one_le (hn : 1 ≤ Fintype.card ι) {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ 1) :
    ∑ S, |fourierCoeff (fun x => signVal (DNF.eval x φ)) S| ≤
      3 - 4 * (2⁻¹ : ℝ) ^ Fintype.card ι := by
  have hg1 : ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤ 1 :=
    sum_abs_fourierCoeff_width_one_le_one hwidth
  have hpow_le : (2⁻¹ : ℝ) ^ Fintype.card ι ≤ 1 / 2 := by
    simpa only [pow_one, one_div] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hn
  have hnonneg : ∀ x : ι → Bool, 0 ≤ 1 - bitVal ℝ (DNF.eval x φ) := fun x => by
    cases DNF.eval x φ <;> norm_num [bitVal]
  rcases (expect_nonneg fun x _ => hnonneg x).eq_or_lt with hzero | hpos
  · have hzero' : 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) = 0 := hzero.symm
    have hall : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ)) = fun _ => 0 := by
      have hsum0 : ∑ x : ι → Bool, (1 - bitVal ℝ (DNF.eval x φ)) = 0 := by
        rw [expect_eq_sum_div_card] at hzero'
        have hcard : (0 : ℝ) < #(univ : Finset (ι → Bool)) := by
          rw [card_univ, Fintype.card_fun, Fintype.card_bool]; positivity
        exact (div_eq_zero_iff.mp hzero').resolve_right hcard.ne'
      exact funext fun x => (sum_eq_zero_iff_of_nonneg fun y _ => hnonneg y).mp hsum0 x (mem_univ x)
    have hcoeff0 : ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| = 0 := by
      refine sum_eq_zero fun S _ => ?_
      rw [hall, fourierCoeff_const, ite_self, abs_zero]
    rw [sum_abs_fourierCoeff_signVal_of_le_half (by linarith), hcoeff0, hzero']; linarith
  · have hex : ∃ x₀ : ι → Bool, DNF.eval x₀ φ = false := by
      by_contra hall; push Not at hall
      have hfun : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ)) = fun _ => 0 :=
        funext fun x => by rw [Bool.eq_true_of_not_eq_false (hall x), bitVal_true, sub_self]
      rw [hfun, expect_const univ_nonempty] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x₀, hx₀⟩ := hex
    have hmu_ge : (2⁻¹ : ℝ) ^ Fintype.card ι ≤ 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) := by
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, inv_pow, ← one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc (1 : ℝ) = 1 - bitVal ℝ (DNF.eval x₀ φ) := by rw [hx₀, bitVal_false, sub_zero]
        _ ≤ ∑ x : ι → Bool, (1 - bitVal ℝ (DNF.eval x φ)) :=
          single_le_sum (fun x _ => hnonneg x) (mem_univ x₀)
    by_cases hhalf : 1 / 2 ≤ 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))
    · rw [sum_abs_fourierCoeff_signVal_of_half_le hhalf]; linarith
    · rw [sum_abs_fourierCoeff_signVal_of_le_half (le_of_not_ge hhalf)]; linarith

/-! ### Spectral norm of disjoint block products -/

/-- The coordinate slice of `S ⊆ Fin k × α` inside block `j`. -/
private def blockPart {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (S : Finset (Fin k × α)) (j : Fin k) : Finset α :=
  univ.filter fun a => (j, a) ∈ S

/-- Bijection between subsets of `Fin k × α` and tuples of subsets of `α`. -/
private def blockPartEquiv {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    Finset (Fin k × α) ≃ (Fin k → Finset α) where
  toFun := blockPart
  invFun f := univ.filter fun p => p.snd ∈ f p.fst
  left_inv S := by
    ext ⟨j, a⟩
    simp only [blockPart, mem_filter, mem_univ, true_and]
  right_inv f := by
    funext j
    ext a
    simp only [blockPart, mem_filter, mem_univ, true_and]

/-- **Spectral norm multiplicativity across disjoint coordinate blocks**: the Fourier `L₁` norm
of a product of functions on `k` disjoint blocks is the product of their individual `L₁` norms. -/
theorem sum_abs_fourierCoeff_prod_blocks {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (h : Fin k → (α → Bool) → ℝ) :
    ∑ S : Finset (Fin k × α),
        |fourierCoeff (fun x : (Fin k × α) → Bool => ∏ j : Fin k, h j (fun a => x (j, a))) S| =
      ∏ j : Fin k, ∑ T : Finset α, |fourierCoeff (h j) T| := by
  have hchi (S : Finset (Fin k × α)) (x : (Fin k × α) → Bool) :
      chi ℝ S x = ∏ j : Fin k, chi ℝ (blockPart S j) (fun a => x (j, a)) := by
    rw [chi_eq_prod_univ, Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    rw [chi_eq_prod_univ]
    refine prod_congr rfl fun a _ => ?_
    simp only [blockPart, mem_filter, mem_univ, true_and]
  have hfc (S : Finset (Fin k × α)) :
      fourierCoeff (fun x : (Fin k × α) → Bool => ∏ j : Fin k, h j (fun a => x (j, a))) S =
        ∏ j : Fin k, fourierCoeff (h j) (blockPart S j) := by
    rw [fourierCoeff]
    simp_rw [hchi, ← prod_mul_distrib]
    exact (Fintype.expect_equiv (Equiv.curry (Fin k) α Bool)
      (fun x => ∏ j : Fin k, h j (fun a => x (j, a)) * chi ℝ (blockPart S j) (fun a => x (j, a)))
      (fun y => ∏ j : Fin k, h j (y j) * chi ℝ (blockPart S j) (y j))
      (fun _ => rfl)).trans
      (Fintype.prod_expect (fun j z => h j z * chi ℝ (blockPart S j) z)).symm
  simp_rw [hfc, abs_prod]
  exact (Fintype.sum_equiv (blockPartEquiv (α := α) k)
    (fun S => ∏ j : Fin k, |fourierCoeff (h j) (blockPart S j)|)
    (fun f => ∏ j : Fin k, |fourierCoeff (h j) (f j)|) (fun _ => rfl)).trans
    (Fintype.prod_sum (fun j T => |fourierCoeff (h j) T|)).symm

/-! ### Balanced width-3 DNF exponential blowup (Theorem 4(3b)) -/

/-- The monotone width-3 DNF `x₀ ∧ Tribes_{2, s}(y)` on `1 + 2 s` variables (`none` is `x₀`,
and `some (finProdFinEquiv (j, i))` is the `i`-th bit of the `j`-th tribe). -/
@[expose] def balancedThreeDNF (s : ℕ) : DNF (Option (Fin (s * 2))) :=
  (List.finRange s).map fun j =>
    [(none, true), (some (finProdFinEquiv (j, 0)), true),
     (some (finProdFinEquiv (j, 1)), true)]

/-- `balancedThreeDNF s` has exactly `s` terms. -/
theorem length_balancedThreeDNF (s : ℕ) : (balancedThreeDNF s).length = s := by
  simp only [balancedThreeDNF, List.length_map, List.length_finRange]

/-- Every term of `balancedThreeDNF s` has width exactly `3`. -/
theorem width_mem_balancedThreeDNF {s : ℕ} {t : Term (Option (Fin (s * 2)))}
    (ht : t ∈ balancedThreeDNF s) : t.width = 3 := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
  have h01 : (some (finProdFinEquiv (j, (0 : Fin 2))) : Option (Fin (s * 2))) ≠
      some (finProdFinEquiv (j, (1 : Fin 2))) := by
    intro h
    have hpair := finProdFinEquiv.injective (Option.some.inj h)
    have h01' : (0 : Fin 2) = 1 := congrArg Prod.snd hpair
    exact absurd h01' (by decide)
  simp only [Term.width, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_empty]
  · exact notMem_empty _
  · simp only [mem_insert, notMem_empty, or_false, h01, not_false_eq_true]
  · simp only [mem_insert, notMem_empty, reduceCtorEq, or_self, not_false_eq_true]

/-- `balancedThreeDNF s` is syntactically monotone. -/
theorem isMonotone_balancedThreeDNF (s : ℕ) : DNF.IsMonotone (balancedThreeDNF s) := by
  intro t ht l hl
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

/-- `balancedThreeDNF s` evaluates to `x none && tribes 2 s (x ∘ some)`. -/
private theorem eval_balancedThreeDNF (s : ℕ) (x : Option (Fin (s * 2)) → Bool) :
    DNF.eval x (balancedThreeDNF s) = (x none && tribes 2 s (fun k => x (some k))) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, Bool.and_eq_true, tribes_eq_true_iff]
  constructor
  · rintro ⟨t, ht, htx⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    have hlit := (Term.eval_eq_true_iff _ _).mp htx
    refine ⟨hlit (none, true) List.mem_cons_self, j, fun i => ?_⟩
    fin_cases i
    · exact hlit _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hlit _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · rintro ⟨hx0, j, hj⟩
    refine ⟨[(none, true), (some (finProdFinEquiv (j, 0)), true),
      (some (finProdFinEquiv (j, 1)), true)],
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
      (Term.eval_eq_true_iff _ _).mpr fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hx0
    · exact hj 0
    · exact hj 1

/-- Fourier coefficients on `Option α` of `h₁(x ∘ some) + signVal(x none) * h₂(x ∘ some)`. -/
private theorem fourierCoeff_option_add_signVal {α : Type*} [Fintype α] [DecidableEq α]
    (h₁ h₂ : (α → Bool) → ℝ) (S : Finset (Option α)) :
    fourierCoeff (fun x : Option α → Bool =>
        h₁ (fun a => x (some a)) + signVal (x none) * h₂ (fun a => x (some a))) S =
      if none ∈ S then fourierCoeff h₂ S.eraseNone else fourierCoeff h₁ S.eraseNone := by
  let e : (Option α → Bool) ≃ Bool × (α → Bool) :=
    { toFun := fun x => (x none, fun a => x (some a))
      invFun := fun p o => o.elim p.fst p.snd
      left_inv := fun x => funext fun o => by cases o <;> rfl
      right_inv := fun _ => rfl }
  have hchi (x : Option α → Bool) :
      chi ℝ S x = (if none ∈ S then signVal (x none) else 1) *
        chi ℝ S.eraseNone (fun a => x (some a)) := by
    rw [chi_eq_prod_univ, Fintype.prod_option, chi_eq_prod_univ, signVal_eq_neg_one_pow]
    congr 1
    exact prod_congr rfl fun a _ => by simp only [mem_eraseNone]
  rw [fourierCoeff]
  simp_rw [hchi]
  have hequiv := Fintype.expect_equiv e
    (fun x : Option α → Bool =>
      (h₁ (fun a => x (some a)) + signVal (x none) * h₂ (fun a => x (some a))) *
        ((if none ∈ S then signVal (x none) else 1) *
          chi ℝ S.eraseNone (fun a => x (some a))))
    (fun p : Bool × (α → Bool) =>
      (h₁ p.snd + signVal p.fst * h₂ p.snd) *
        ((if none ∈ S then signVal p.fst else 1) * chi ℝ S.eraseNone p.snd))
    (fun _ => rfl)
  rw [hequiv]
  have hprod_exp (F : Bool × (α → Bool) → ℝ) :
      𝔼 p : Bool × (α → Bool), F p = 𝔼 y : α → Bool, 𝔼 b : Bool, F (b, y) := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type]
    rw [sum_comm, ← sum_div, div_div, mul_comm]
  rw [hprod_exp]
  by_cases hnone : none ∈ S
  · rw [ite_eq_left hnone]
    have hsplit (y : α → Bool) :
        𝔼 b : Bool, (h₁ y + signVal b * h₂ y) * (signVal b * chi ℝ S.eraseNone y) =
          h₂ y * chi ℝ S.eraseNone y := by
      simp only [expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool,
        signVal_true, signVal_false, Nat.cast_ofNat]
      ring
    simp_rw [ite_eq_left hnone, hsplit]
    rfl
  · rw [ite_eq_right hnone]
    have hsplit (y : α → Bool) :
        𝔼 b : Bool, (h₁ y + signVal b * h₂ y) * (1 * chi ℝ S.eraseNone y) =
          h₁ y * chi ℝ S.eraseNone y := by
      simp only [expect_eq_sum_div_card, card_univ, Fintype.card_bool, Fintype.sum_bool,
        signVal_true, signVal_false, Nat.cast_ofNat]
      ring
    simp_rw [ite_eq_right hnone, hsplit]
    rfl

/-- Exact spectral norm of `1 - bitVal ℝ ∘ tribes 2 s`: `(3 / 2) ^ s`. -/
private theorem sum_abs_fourierCoeff_one_sub_tribes_two (s : ℕ) :
    ∑ T : Finset (Fin (s * 2)),
        |fourierCoeff (fun y => 1 - bitVal ℝ (tribes 2 s y)) T| = (3 / 2 : ℝ) ^ s := by
  let h₁ : (Fin 2 → Bool) → ℝ := fun z => 1 - if z = fun _ => true then (1 : ℝ) else 0
  have htribes (x : (Fin s × Fin 2) → Bool) :
      1 - bitVal ℝ (tribes 2 s fun k => x (finProdFinEquiv.symm k)) =
        ∏ j : Fin s, h₁ (fun i => x (j, i)) := by
    by_cases h : ∃ j : Fin s, ∀ i : Fin 2, x (j, i) = true
    · obtain ⟨j, hj⟩ := h
      rw [tribes_eq_true_iff.mpr ⟨j, fun i => by simpa only [Equiv.symm_apply_apply] using hj i⟩,
        bitVal_true, sub_self]
      exact (prod_eq_zero (mem_univ j) (by simp only [h₁, funext hj, ite_true, sub_self])).symm
    · have hf : tribes 2 s (fun k => x (finProdFinEquiv.symm k)) = false :=
        Bool.eq_false_iff.mpr fun ht => h <| by
          obtain ⟨j, hj⟩ := tribes_eq_true_iff.mp ht
          exact ⟨j, fun i => by simpa only [Equiv.symm_apply_apply] using hj i⟩
      rw [hf, bitVal_false, sub_zero]
      exact (prod_eq_one fun j _ => by
        have hjne : (fun i : Fin 2 => x (j, i)) ≠ fun _ => true := fun heq =>
          h ⟨j, fun i => congrFun heq i⟩
        simp only [h₁, hjne, ite_false, sub_zero]).symm
  have hrelab :
      ∑ T : Finset (Fin (s * 2)),
          |fourierCoeff (fun y => 1 - bitVal ℝ (tribes 2 s y)) T| =
        ∑ S : Finset (Fin s × Fin 2),
          |fourierCoeff (fun x => ∏ j : Fin s, h₁ (fun i => x (j, i))) S| := by
    symm
    refine Fintype.sum_equiv (Equiv.finsetCongr finProdFinEquiv) _ _ fun S => congrArg abs ?_
    have heq := fourierCoeff_comp_arrowCongr finProdFinEquiv
      (fun y => 1 - bitVal ℝ (tribes 2 s y)) S
    simp_rw [htribes] at heq
    simpa only [Equiv.finsetCongr_apply] using heq
  rw [hrelab, sum_abs_fourierCoeff_prod_blocks s (fun _ => h₁)]
  have hsingle : ∑ U : Finset (Fin 2), |fourierCoeff h₁ U| = 3 / 2 := by
    have hcoeff (U : Finset (Fin 2)) :
        |fourierCoeff h₁ U| = if U = ∅ then (3 / 4 : ℝ) else 1 / 4 := by
      have hsub := fourierCoeff_sub (fun _ : Fin 2 → Bool => (1 : ℝ))
        (fun z => if z = fun _ => true then (1 : ℝ) else 0) U
      rw [fourierCoeff_const, fourierCoeff_ite_eq, Fintype.card_fin] at hsub
      change |fourierCoeff (fun z => (1 : ℝ) - if z = fun _ => true then 1 else 0) U| = _
      rw [hsub]
      by_cases hU : U = ∅
      · rw [ite_eq_left hU, ite_eq_left hU, hU, chi_empty]; norm_num
      · rw [ite_eq_right hU, ite_eq_right hU, zero_sub, abs_neg, abs_div, abs_chi]; norm_num
    simp_rw [hcoeff]
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin 2))), ite_eq_left rfl,
      sum_congr rfl fun U hU => ite_eq_right (mem_erase.mp hU).left,
      sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_finset, Fintype.card_fin]
    norm_num
  simp only [hsingle, prod_const, card_univ, Fintype.card_fin]

private theorem one_sub_bitVal_balancedThreeDNF_eq (s : ℕ) :
    (fun x : Option (Fin (s * 2)) → Bool =>
        1 - bitVal ℝ (DNF.eval x (balancedThreeDNF s))) =
      fun x =>
        (1 + (1 - bitVal ℝ (tribes 2 s fun k => x (some k)))) / 2 +
          signVal (x none) * ((1 - (1 - bitVal ℝ (tribes 2 s fun k => x (some k)))) / 2) := by
  funext x
  rw [eval_balancedThreeDNF]
  cases x none <;>
    simp only [Bool.false_and, Bool.true_and, bitVal_false, signVal_false, signVal_true] <;> ring

/-- Exact bias of `balancedThreeDNF s`: `Pr[balancedThreeDNF s = 0] = (1 + (3 / 4) ^ s) / 2`. -/
theorem expect_one_sub_bitVal_balancedThreeDNF (s : ℕ) :
    𝔼 x, (1 - bitVal ℝ (DNF.eval x (balancedThreeDNF s))) = (1 + (3 / 4 : ℝ) ^ s) / 2 := by
  let gT : BitString (s * 2) → ℝ := fun y => 1 - bitVal ℝ (tribes 2 s y)
  rw [← fourierCoeff_empty, one_sub_bitVal_balancedThreeDNF_eq s,
    fourierCoeff_option_add_signVal (fun y => (1 + gT y) / 2) (fun y => (1 - gT y) / 2) ∅]
  simp only [notMem_empty, ite_false, eraseNone_empty, fourierCoeff_empty]
  rw [← expect_div, expect_add_distrib, expect_const univ_nonempty,
    show 𝔼 y, gT y = (3 / 4 : ℝ) ^ s by
      simp only [gT, expect_sub_distrib, expect_const univ_nonempty, expect_bitVal_tribes]
      norm_num]

/-- `balancedThreeDNF s` has `Pr[f = 0] > 1 / 2` for every `s : ℕ`. -/
theorem half_lt_expect_one_sub_bitVal_balancedThreeDNF (s : ℕ) :
    1 / 2 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x (balancedThreeDNF s))) := by
  rw [expect_one_sub_bitVal_balancedThreeDNF]
  have hpos : (0 : ℝ) < (3 / 4 : ℝ) ^ s := by positivity
  linarith

/-- **Exact `{0, 1}` total `L₁` norm of `balancedThreeDNF s`**:
`‖(1 - f_s)^‖₁ = (3 / 2) ^ s + 1 - (3 / 4) ^ s`. -/
theorem sum_abs_fourierCoeff_balancedThreeDNF (s : ℕ) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x (balancedThreeDNF s))) S| =
      (3 / 2 : ℝ) ^ s + 1 - (3 / 4 : ℝ) ^ s := by
  let gT : BitString (s * 2) → ℝ := fun y => 1 - bitVal ℝ (tribes 2 s y)
  rw [one_sub_bitVal_balancedThreeDNF_eq s]
  change ∑ S, |fourierCoeff (fun x => (1 + gT (fun k => x (some k))) / 2 +
      signVal (x none) * ((1 - gT (fun k => x (some k))) / 2)) S| = _
  let eOpt : Finset (Option (Fin (s * 2))) ≃ Bool × Finset (Fin (s * 2)) :=
    { toFun := fun S => (decide (none ∈ S), S.eraseNone)
      invFun := fun p =>
        let T' := p.snd.map ⟨some, Option.some_injective _⟩
        if p.fst then insert none T' else T'
      left_inv := fun S => by
        ext o
        by_cases hnone : none ∈ S <;> cases o <;> simp [hnone, mem_eraseNone]
      right_inv := fun ⟨b, T⟩ => by
        cases b <;> ext <;> simp [mem_eraseNone, Option.some_ne_none] }
  have hfc (S : Finset (Option (Fin (s * 2)))) :
      |fourierCoeff (fun x => (1 + gT (fun k => x (some k))) / 2 +
          signVal (x none) * ((1 - gT (fun k => x (some k))) / 2)) S| =
        if decide (none ∈ S) then
          |fourierCoeff (fun y => (1 - gT y) / 2) S.eraseNone|
        else |fourierCoeff (fun y => (1 + gT y) / 2) S.eraseNone| := by
    rw [fourierCoeff_option_add_signVal (fun y => (1 + gT y) / 2) (fun y => (1 - gT y) / 2) S]
    by_cases hnone : none ∈ S
    · simp only [hnone, ite_true, decide_true]
    · simp only [hnone, ite_false, decide_false, Bool.false_eq_true]
  simp_rw [hfc]
  have hsum_eq := Fintype.sum_equiv eOpt
    (fun S : Finset (Option (Fin (s * 2))) =>
      if decide (none ∈ S) then |fourierCoeff (fun y => (1 - gT y) / 2) S.eraseNone|
      else |fourierCoeff (fun y => (1 + gT y) / 2) S.eraseNone|)
    (fun p : Bool × Finset (Fin (s * 2)) =>
      if p.fst then |fourierCoeff (fun y => (1 - gT y) / 2) p.snd|
      else |fourierCoeff (fun y => (1 + gT y) / 2) p.snd|)
    (fun _ => rfl)
  rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, ← sum_add_distrib]
  have hmean : 𝔼 y, gT y = (3 / 4 : ℝ) ^ s := by
    simp only [gT, expect_sub_distrib, expect_const univ_nonempty, expect_bitVal_tribes]
    norm_num
  have hterm (T : Finset (Fin (s * 2))) :
      |fourierCoeff (fun y => (1 - gT y) / 2) T| + |fourierCoeff (fun y => (1 + gT y) / 2) T| =
        if T = ∅ then 1 else |fourierCoeff gT T| := by
    have h1 : fourierCoeff (fun y => (1 - gT y) / 2) T =
        ((if T = ∅ then 1 else 0) - fourierCoeff gT T) / 2 := by
      have heq : (fun y => (1 - gT y) / 2) = fun y => (1 / 2 : ℝ) * (1 - gT y) :=
        funext fun y => by ring
      rw [heq, fourierCoeff_const_mul, fourierCoeff_sub, fourierCoeff_const]
      ring
    have h2 : fourierCoeff (fun y => (1 + gT y) / 2) T =
        ((if T = ∅ then 1 else 0) + fourierCoeff gT T) / 2 := by
      have heq : (fun y => (1 + gT y) / 2) = fun y => (1 / 2 : ℝ) * (1 + gT y) :=
        funext fun y => by ring
      rw [heq, fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_const]
      ring
    rw [h1, h2]
    by_cases hT : T = ∅
    · simp only [hT, ite_true, fourierCoeff_empty, hmean]
      have h0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ s := by positivity
      have hle : (3 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · simp only [hT, ite_false, zero_sub, zero_add, abs_div, abs_neg,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      ring
  simp_rw [hterm]
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin (s * 2)))), ite_eq_left rfl]
  have hrest : ∑ T ∈ univ.erase (∅ : Finset (Fin (s * 2))),
      (if T = ∅ then (1 : ℝ) else |fourierCoeff gT T|) =
      (3 / 2 : ℝ) ^ s - (3 / 4 : ℝ) ^ s := by
    have hsum_all := sum_abs_fourierCoeff_one_sub_tribes_two s
    rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin (s * 2))))] at hsum_all
    have h0 : |fourierCoeff gT ∅| = (3 / 4 : ℝ) ^ s := by
      rw [fourierCoeff_empty, hmean, abs_of_nonneg (by positivity)]
    have heq : ∑ T ∈ univ.erase (∅ : Finset (Fin (s * 2))),
        (if T = ∅ then (1 : ℝ) else |fourierCoeff gT T|) =
        ∑ T ∈ univ.erase (∅ : Finset (Fin (s * 2))), |fourierCoeff gT T| :=
      sum_congr rfl fun T hT => ite_eq_right (mem_erase.mp hT).left
    rw [heq]
    linarith
  rw [hrest]
  ring

/-- **Exact `±1` total `L₁` norm of `balancedThreeDNF s`**:
`‖(signVal ∘ f_s)^‖₁ = 2 (3 / 2) ^ s + 1 - 2 (3 / 4) ^ s`. -/
theorem sum_abs_fourierCoeff_signVal_balancedThreeDNF (s : ℕ) :
    ∑ S, |fourierCoeff (fun x => signVal (DNF.eval x (balancedThreeDNF s))) S| =
      2 * (3 / 2 : ℝ) ^ s + 1 - 2 * (3 / 4 : ℝ) ^ s := by
  rw [sum_abs_fourierCoeff_signVal_of_half_le
      (half_lt_expect_one_sub_bitVal_balancedThreeDNF s).le,
    sum_abs_fourierCoeff_balancedThreeDNF]
  ring

/-! ### Universal width-2 DNF bias bound (Theorem 4(3a)) -/

/-- Under the uniform distribution, a product of functions depending on disjoint coordinate sets
`A` and `Aᶜ` has expectation equal to the product of their expectations. -/
private theorem expect_mul_of_indep (A : Finset ι) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x y : ι → Bool, (∀ i ∈ A, x i = y i) → f x = f y)
    (hg : ∀ x y : ι → Bool, (∀ i ∉ A, x i = y i) → g x = g y) :
    𝔼 x, f x * g x = (𝔼 x, f x) * 𝔼 x, g x := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ A) (fun _ => Bool)
  have hcard : (Fintype.card (ι → Bool) : ℝ) =
      (Fintype.card ({i // i ∈ A} → Bool) : ℝ) * Fintype.card ({i // i ∉ A} → Bool) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have h1 : ∀ a b, f (e.symm (a, b)) = f (e.symm (a, fun _ => false)) := fun a b =>
    hf _ _ fun i hi => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_true]
  have h2 : ∀ a b, g (e.symm (a, b)) = g (e.symm (fun _ => false, b)) := fun a b =>
    hg _ _ fun i hi => by simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_false]
  have hfg : ∑ x : ι → Bool, f x * g x =
      (∑ a : {i // i ∈ A} → Bool, f (e.symm (a, fun _ => false))) *
        ∑ b : {i // i ∉ A} → Bool, g (e.symm (fun _ => false, b)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h1 a b, h2 a b]
  have hfs : ∑ x : ι → Bool, f x =
      (∑ a : {i // i ∈ A} → Bool, f (e.symm (a, fun _ => false))) *
        Fintype.card ({i // i ∉ A} → Bool) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [h1]; simp only [sum_const, card_univ, nsmul_eq_mul]; rw [← mul_sum, mul_comm]
  have hgs : ∑ x : ι → Bool, g x =
      (Fintype.card ({i // i ∈ A} → Bool) : ℝ) *
        ∑ b : {i // i ∉ A} → Bool, g (e.symm (fun _ => false, b)) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    simp_rw [h2]; simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hca : (Fintype.card ({i // i ∈ A} → Bool) : ℝ) ≠ 0 := by positivity
  have hcb : (Fintype.card ({i // i ∉ A} → Bool) : ℝ) ≠ 0 := by positivity
  simp only [expect_eq_sum_div_card, card_univ, hfg, hfs, hgs, hcard]; field_simp

/-- Every subcube indicator `1_{x_Y = σ}` has total Fourier `L₁` norm at most `1`. -/
private theorem sum_abs_fourierCoeff_subcube_indicator_le_one (Y : Finset ι) (σ : ι → Bool) :
    ∑ S, |fourierCoeff (fun x : ι → Bool => if ∀ i ∈ Y, x i = σ i then (1 : ℝ) else 0) S| ≤ 1 := by
  have heq : (fun x : ι → Bool => if ∀ i ∈ Y, x i = σ i then (1 : ℝ) else 0) =
      fun x => bitVal ℝ (inAffineSubspace (fun i : {i // i ∈ Y} => ({i.val} : Finset ι))
        (fun i => σ i.val) x) := by
    funext x
    have hpar (i : {i // i ∈ Y}) : parityOn ({i.val} : Finset ι) x = x i.val := by
      rw [← insert_empty_eq, parityOn_insert (notMem_empty _), parityOn_empty, Bool.xor_false]
    have hiff : (∀ i ∈ Y, x i = σ i) ↔
        ∀ i : {i // i ∈ Y}, parityOn ({i.val} : Finset ι) x = σ i.val := by
      simp only [hpar, Subtype.forall]
    by_cases h : ∀ i ∈ Y, x i = σ i
    · rw [ite_eq_left h, inAffineSubspace_eq_true_iff.mpr (hiff.mp h), bitVal_true]
    · have hf : inAffineSubspace (fun i : {i // i ∈ Y} => ({i.val} : Finset ι))
          (fun i => σ i.val) x = false :=
        Bool.eq_false_iff.mpr fun ht => h (hiff.mpr (inAffineSubspace_eq_true_iff.mp ht))
      rw [ite_eq_right h, hf, bitVal_false]
  rw [heq]
  exact sum_abs_fourierCoeff_inAffineSubspace_le_one _ _

section GreedyMatching

omit [Fintype ι]

/-- Greedily extract a maximal list of terms with pairwise disjoint variable sets. -/
private def greedyMatching : DNF ι → List (Term ι)
  | [] => []
  | t :: rest =>
    let M := greedyMatching rest
    if ∀ m ∈ M, Disjoint (termVars t) (termVars m) then t :: M else M

/-- Union of variable sets appearing across a list of terms. -/
private def termsVars (M : List (Term ι)) : Finset ι :=
  M.foldr (fun m acc => termVars m ∪ acc) ∅

private theorem mem_termsVars {M : List (Term ι)} {i : ι} :
    i ∈ termsVars M ↔ ∃ m ∈ M, i ∈ termVars m := by
  induction M with
  | nil => simp only [termsVars, List.foldr_nil, notMem_empty, List.not_mem_nil, false_and,
      exists_false]
  | cons m M ih =>
    change i ∈ termVars m ∪ termsVars M ↔ _
    simp only [mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem mem_of_mem_greedyMatching {φ : DNF ι} {m : Term ι} (hm : m ∈ greedyMatching φ) :
    m ∈ φ := by
  induction φ with
  | nil => simp only [greedyMatching, List.not_mem_nil] at hm
  | cons t rest ih =>
    simp only [greedyMatching] at hm
    split_ifs at hm
    · rcases List.mem_cons.mp hm with rfl | hm'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem t (ih hm')
    · exact List.mem_cons_of_mem t (ih hm)

private theorem pairwise_disjoint_greedyMatching (φ : DNF ι) :
    (greedyMatching φ).Pairwise fun m₁ m₂ => Disjoint (termVars m₁) (termVars m₂) := by
  induction φ with
  | nil => simp only [greedyMatching, List.Pairwise.nil]
  | cons t rest ih =>
    simp only [greedyMatching]
    split_ifs with h
    · exact List.pairwise_cons.mpr ⟨h, ih⟩
    · exact ih

private theorem not_disjoint_greedyMatching {φ : DNF ι} (hpos : ∀ t ∈ φ, 1 ≤ t.width)
    {t : Term ι} (ht : t ∈ φ) :
    ∃ m ∈ greedyMatching φ, ¬ Disjoint (termVars t) (termVars m) := by
  induction φ with
  | nil => exact absurd ht List.not_mem_nil
  | cons a rest ih =>
    have hrest : ∀ s ∈ rest, 1 ≤ s.width := fun s hs => hpos s (List.mem_cons_of_mem a hs)
    simp only [greedyMatching]
    split_ifs with h
    · rcases List.mem_cons.mp ht with rfl | ht'
      · refine ⟨t, List.mem_cons_self, fun hd => ?_⟩
        have hpos_card : 0 < #(termVars t) := by
          rw [card_termVars]
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos t List.mem_cons_self)
        obtain ⟨v, hv⟩ := card_pos.mp hpos_card
        exact Finset.disjoint_left.mp hd hv hv
      · obtain ⟨m, hm, hnd⟩ := ih hrest ht'
        exact ⟨m, List.mem_cons_of_mem a hm, hnd⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · push Not at h
        exact h
      · exact ih hrest ht'

private theorem card_termsVars_of_pairwise {M : List (Term ι)}
    (hpw : M.Pairwise fun m₁ m₂ => Disjoint (termVars m₁) (termVars m₂))
    (hw : ∀ m ∈ M, m.width = 2) :
    #(termsVars M) = 2 * M.length := by
  induction M with
  | nil => simp only [termsVars, List.foldr_nil, card_empty, List.length_nil, mul_zero]
  | cons m M ih =>
    obtain ⟨hm_disj, hpw'⟩ := List.pairwise_cons.mp hpw
    have hw' : ∀ s ∈ M, s.width = 2 := fun s hs => hw s (List.mem_cons_of_mem m hs)
    have hdisj : Disjoint (termVars m) (termsVars M) := by
      refine Finset.disjoint_left.mpr fun v hvm hvM => ?_
      obtain ⟨s, hs, hvs⟩ := mem_termsVars.mp hvM
      exact Finset.disjoint_left.mp (hm_disj s hs) hvm hvs
    change #(termVars m ∪ termsVars M) = 2 * (M.length + 1)
    rw [card_union_of_disjoint hdisj, card_termVars, hw m List.mem_cons_self, ih hpw' hw']
    omega

end GreedyMatching

/-- A list of pairwise variable-disjoint consistent width-2 terms is avoided with exact
probability `(3 / 4) ^ M.length`. -/
private theorem expect_one_sub_bitVal_matching {M : List (Term ι)}
    (hpw : M.Pairwise fun m₁ m₂ => Disjoint (termVars m₁) (termVars m₂))
    (hc : ∀ m ∈ M, m.consistent = true) (hw : ∀ m ∈ M, m.width = 2) :
    𝔼 x : ι → Bool, (1 - bitVal ℝ (DNF.eval x M)) = (3 / 4 : ℝ) ^ M.length := by
  induction M with
  | nil =>
    have h1 : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x ([] : DNF ι))) = fun _ => 1 :=
      funext fun _ => by simp only [DNF.eval_nil, bitVal_false, sub_zero]
    rw [h1, expect_const univ_nonempty, List.length_nil, pow_zero]
  | cons m M ih =>
    obtain ⟨hm_disj, hpw'⟩ := List.pairwise_cons.mp hpw
    have hcm : m.consistent = true := hc m List.mem_cons_self
    have hc' : ∀ s ∈ M, s.consistent = true := fun s hs => hc s (List.mem_cons_of_mem m hs)
    have hwm : m.width = 2 := hw m List.mem_cons_self
    have hw' : ∀ s ∈ M, s.width = 2 := fun s hs => hw s (List.mem_cons_of_mem m hs)
    have hprod : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x (m :: M))) =
        fun x => (1 - bitVal ℝ (Term.eval x m)) * (1 - bitVal ℝ (DNF.eval x M)) := funext fun x =>
      by rw [DNF.eval_cons]; cases Term.eval x m <;> cases DNF.eval x M <;> norm_num [bitVal]
    have hdep_m : ∀ x y : ι → Bool, (∀ i ∈ termVars m, x i = y i) →
        1 - bitVal ℝ (Term.eval x m) = 1 - bitVal ℝ (Term.eval y m) := fun x y hxy => by
      congr 2
      rw [Bool.eq_iff_iff, term_eval_eq_true_iff_agree hcm, term_eval_eq_true_iff_agree hcm]
      exact forall₂_congr fun i hi => by rw [hxy i hi]
    have hdep_M : ∀ x y : ι → Bool, (∀ i ∉ termVars m, x i = y i) →
        1 - bitVal ℝ (DNF.eval x M) = 1 - bitVal ℝ (DNF.eval y M) := fun x y hxy => by
      congr 2
      rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
      refine exists_congr fun s => and_congr_right fun hs => ?_
      rw [term_eval_eq_true_iff_agree (hc' s hs), term_eval_eq_true_iff_agree (hc' s hs)]
      exact forall₂_congr fun i hi => by rw [hxy i (Finset.disjoint_right.mp (hm_disj s hs) hi)]
    rw [hprod, expect_mul_of_indep (termVars m) hdep_m hdep_M, ih hpw' hc' hw']
    have hexp_m : 𝔼 x : ι → Bool, (1 - bitVal ℝ (Term.eval x m)) = 3 / 4 := by
      have hind : (fun x : ι → Bool => 1 - bitVal ℝ (Term.eval x m)) =
          fun x => 1 - if ∀ i ∈ termVars m, x i = m.force (fun _ => false) i then (1 : ℝ)
            else 0 := funext fun x => by
        by_cases ht : Term.eval x m = true
        · rw [ht, bitVal_true, ite_eq_left ((term_eval_eq_true_iff_agree hcm x).mp ht)]
        · rw [Bool.eq_false_iff.mpr ht, bitVal_false,
            ite_eq_right fun h => ht ((term_eval_eq_true_iff_agree hcm x).mpr h)]
      rw [hind, expect_sub_distrib, expect_const univ_nonempty,
        expect_ite_forall_mem_eq (termVars m) (m.force (fun _ => false)), card_termVars, hwm]
      norm_num
    rw [hexp_m, List.length_cons, pow_succ']

omit [Fintype ι] in
private theorem eval_matching_extendV {M : DNF ι} (hc : ∀ m ∈ M, m.consistent = true)
    (x : ι → Bool) :
    DNF.eval x M =
      DNF.eval (fun i => if _ : i ∈ termsVars M then x i else false) M := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  rw [term_eval_eq_true_iff_agree (hc m hm), term_eval_eq_true_iff_agree (hc m hm)]
  exact forall₂_congr fun i hi => by simp only [mem_termsVars.mpr ⟨m, hm, hi⟩, dite_true]

private theorem card_valid_matching_assignments {M : DNF ι}
    (hpw : M.Pairwise fun m₁ m₂ => Disjoint (termVars m₁) (termVars m₂))
    (hc : ∀ m ∈ M, m.consistent = true) (hw : ∀ m ∈ M, m.width = 2)
    (hexp_M : 𝔼 x : ι → Bool, (1 - bitVal ℝ (DNF.eval x M)) = (3 / 4 : ℝ) ^ M.length) :
    (#(univ.filter fun σ : {i // i ∈ termsVars M} → Bool =>
        DNF.eval (fun i => if h : i ∈ termsVars M then σ ⟨i, h⟩ else false) M = false) : ℝ) =
      (3 : ℝ) ^ M.length := by
  let V := termsVars M
  let extendV : ({i // i ∈ V} → Bool) → (ι → Bool) :=
    fun σ i => if h : i ∈ V then σ ⟨i, h⟩ else false
  let Valid := univ.filter fun σ : {i // i ∈ V} → Bool => DNF.eval (extendV σ) M = false
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ V) (fun _ => Bool)
  have hval (a : {i // i ∈ V} → Bool) (b : {i // i ∉ V} → Bool) :
      1 - bitVal ℝ (DNF.eval (e.symm (a, b)) M) = if a ∈ Valid then (1 : ℝ) else 0 := by
    have ha_eq : (fun i => if _ : i ∈ V then e.symm (a, b) i else false) = extendV a :=
      funext fun i => by
        by_cases hi : i ∈ V <;>
          simp only [extendV, e, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_true, dite_false]
    rw [eval_matching_extendV hc, ha_eq]
    by_cases h : DNF.eval (extendV a) M = false
    · rw [h, bitVal_false, sub_zero, ite_eq_left (mem_filter.mpr ⟨mem_univ a, h⟩)]
    · have hnot : a ∉ Valid := fun hm => h (mem_filter.mp hm).2
      rw [Bool.eq_true_of_not_eq_false h, bitVal_true, sub_self, ite_eq_right hnot]
  have hsum : ∑ x : ι → Bool, (1 - bitVal ℝ (DNF.eval x M)) =
      (#Valid : ℝ) * Fintype.card ({i // i ∉ V} → Bool) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hval]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, mul_comm, sum_boole, filter_mem_eq_inter, univ_inter]
  have hcard_tot : (Fintype.card (ι → Bool) : ℝ) =
      (2 : ℝ) ^ #V * Fintype.card ({i // i ∉ V} → Bool) := by
    have hc1 := (Fintype.card_congr e).trans (Fintype.card_prod _ _)
    have hc2 : Fintype.card ({i // i ∈ V} → Bool) = 2 ^ #V := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [hc1, hc2]; push_cast; rfl
  have hexp : (#Valid : ℝ) / (2 : ℝ) ^ (2 * M.length) = (3 / 4 : ℝ) ^ M.length := by
    rw [← card_termsVars_of_pairwise hpw hw, ← hexp_M,
      expect_eq_sum_div_card, card_univ, hsum, hcard_tot,
      mul_div_mul_right _ _ (by positivity : (Fintype.card ({i // i ∉ V} → Bool) : ℝ) ≠ 0)]
  rw [show (2 : ℝ) ^ (2 * M.length) = (4 : ℝ) ^ M.length by rw [pow_mul]; norm_num, div_pow] at hexp
  exact (div_left_inj₀ (by positivity : (4 : ℝ) ^ M.length ≠ 0)).mp hexp

omit [Fintype ι] in
private theorem width_le_one_dnfRestrict_greedyMatching {φ : DNF ι}
    (hw : ∀ t ∈ φ, t.width = 2) (σ : ι → Bool) :
    ∀ t' ∈ dnfRestrict (termsVars (greedyMatching φ)) σ φ, t'.width ≤ 1 := by
  intro t' ht'
  obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp ht'
  have htφ : t ∈ φ := (List.mem_filter.mp ht_filt).left
  obtain ⟨m, hmM, hnd⟩ := not_disjoint_greedyMatching (fun s hs => by rw [hw s hs]; omega) htφ
  obtain ⟨v, hvt, hvm⟩ := Finset.not_disjoint_iff.mp hnd
  have hvV : v ∈ termsVars (greedyMatching φ) := mem_termsVars.mpr ⟨m, hmM, hvm⟩
  have hsub : termVars (t.filter fun l => !(decide (l.fst ∈ termsVars (greedyMatching φ)))) ⊆
      (termVars t).erase v := by
    intro u hu
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨hlt, hnotV⟩ := List.mem_filter.mp hl
    have huV : l.fst ∉ termsVars (greedyMatching φ) := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hnotV
    exact mem_erase.mpr ⟨fun heq => huV (heq ▸ hvV),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hlt, rfl⟩)⟩
  have hle := card_le_card hsub
  rwa [card_termVars, card_erase_of_mem hvt, card_termVars, hw t htφ] at hle

/-- Pure width-2 case of Theorem 4(3a): if every term of `φ` is consistent and has width `2`,
then `‖(1 - φ)^‖₁ ≤ 3 ^ ⌊log_{4/3}(1 / Pr[φ = 0])⌋₊`. -/
private theorem sum_abs_fourierCoeff_pureTwoDNF_le {φ : DNF ι}
    (hc : ∀ t ∈ φ, t.consistent = true) (hw : ∀ t ∈ φ, t.width = 2)
    (hpos : 0 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤
      (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ := by
  let M : DNF ι := greedyMatching φ
  let V : Finset ι := termsVars M
  have hM_sub : ∀ m ∈ M, m ∈ φ := fun _ hm => mem_of_mem_greedyMatching hm
  have hM_pw := pairwise_disjoint_greedyMatching φ
  have hM_c : ∀ m ∈ M, m.consistent = true := fun m hm => hc m (hM_sub m hm)
  have hM_w : ∀ m ∈ M, m.width = 2 := fun m hm => hw m (hM_sub m hm)
  let extendV : ({i // i ∈ V} → Bool) → (ι → Bool) :=
    fun σ i => if h : i ∈ V then σ ⟨i, h⟩ else false
  let Valid : Finset ({i // i ∈ V} → Bool) :=
    univ.filter fun σ => DNF.eval (extendV σ) M = false
  have hbias_le : 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) ≤ (3 / 4 : ℝ) ^ M.length := by
    rw [← expect_one_sub_bitVal_matching hM_pw hM_c hM_w]
    refine expect_le_expect fun x _ => ?_
    by_cases hM : DNF.eval x M = true
    · obtain ⟨m, hmM, hmx⟩ := (DNF.eval_eq_true_iff x M).mp hM
      rw [hM, (DNF.eval_eq_true_iff x φ).mpr ⟨m, hM_sub m hmM, hmx⟩]
    · rw [Bool.eq_false_iff.mpr hM, bitVal_false, sub_zero]
      cases DNF.eval x φ <;> norm_num [bitVal]
  have hM_le_floor : M.length ≤
      ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ := by
    refine Nat.le_floor ?_
    have hinv : (4 / 3 : ℝ) ^ M.length ≤ 1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) := by
      rw [one_div]
      calc (4 / 3 : ℝ) ^ M.length = ((3 / 4 : ℝ) ^ M.length)⁻¹ := by rw [← inv_pow]; norm_num
        _ ≤ (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)))⁻¹ := inv_anti₀ hpos hbias_le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 4 / 3) (by positivity) hinv
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 4 / 3), mul_one] at hlog
  have hdecomp : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ)) =
      fun x => ∑ σ : {i // i ∈ V} → Bool,
        (if σ ∈ Valid then (1 : ℝ) else 0) *
          ((if ∀ i ∈ V, x i = extendV σ i then (1 : ℝ) else 0) *
            (1 - bitVal ℝ (DNF.eval x (dnfRestrict V (extendV σ) φ)))) := by
    funext x
    let σ₀ : {i // i ∈ V} → Bool := fun i => x i.val
    rw [sum_eq_single σ₀]
    · have hpw : V.piecewise (extendV σ₀) x = x := funext fun i => by
        by_cases hi : i ∈ V <;> simp only [Finset.piecewise, hi, ite_true, ite_false, extendV,
          dite_true, σ₀]
      rw [ite_eq_left (fun i hi => by simp only [extendV, hi, dite_true, σ₀]), one_mul,
        eval_dnfRestrict, hpw]
      by_cases hσ : σ₀ ∈ Valid
      · rw [ite_eq_left hσ, one_mul]
      · rw [ite_eq_right hσ, zero_mul]
        have hM_x : DNF.eval x M = true := by
          rw [eval_matching_extendV hM_c x]
          exact Bool.eq_true_of_not_eq_false fun hf => hσ (mem_filter.mpr ⟨mem_univ _, hf⟩)
        obtain ⟨m, hmM, hmx⟩ := (DNF.eval_eq_true_iff x M).mp hM_x
        rw [(DNF.eval_eq_true_iff x φ).mpr ⟨m, hM_sub m hmM, hmx⟩, bitVal_true, sub_self]
    · intro σ _ hne
      have hna : ¬ ∀ i ∈ V, x i = extendV σ i := fun h => hne <| funext fun i => by
        have := h i.val i.property
        simp only [extendV, i.property, dite_true] at this
        exact this.symm
      rw [ite_eq_right hna, zero_mul, mul_zero]
    · intro h; exact absurd (mem_univ σ₀) h
  conv_lhs => rw [hdecomp]
  calc ∑ S, |fourierCoeff (fun x => ∑ σ : {i // i ∈ V} → Bool,
          (if σ ∈ Valid then (1 : ℝ) else 0) *
            ((if ∀ i ∈ V, x i = extendV σ i then (1 : ℝ) else 0) *
              (1 - bitVal ℝ (DNF.eval x (dnfRestrict V (extendV σ) φ))))) S|
      ≤ ∑ σ : {i // i ∈ V} → Bool,
          |if σ ∈ Valid then (1 : ℝ) else 0| *
            ∑ S, |fourierCoeff (fun x =>
              (if ∀ i ∈ V, x i = extendV σ i then (1 : ℝ) else 0) *
                (1 - bitVal ℝ (DNF.eval x (dnfRestrict V (extendV σ) φ)))) S| :=
        sum_abs_fourierCoeff_sum_mul_le _ _
    _ ≤ ∑ σ : {i // i ∈ V} → Bool, (if σ ∈ Valid then (1 : ℝ) else 0) * 1 := by
        refine sum_le_sum fun σ _ => ?_
        rw [show |if σ ∈ Valid then (1 : ℝ) else 0| = if σ ∈ Valid then 1 else 0 by
          split_ifs <;> norm_num]
        refine mul_le_mul_of_nonneg_left ((sum_abs_fourierCoeff_mul_le _ _).trans ?_)
          (by split_ifs <;> norm_num)
        have h1 := sum_abs_fourierCoeff_subcube_indicator_le_one V (extendV σ)
        have h2 := sum_abs_fourierCoeff_width_one_le_one
          (width_le_one_dnfRestrict_greedyMatching hw (extendV σ))
        have h1_nn : 0 ≤ ∑ S, |fourierCoeff
            (fun x : ι → Bool => if ∀ i ∈ V, x i = extendV σ i then (1 : ℝ) else 0) S| :=
          sum_nonneg fun _ _ => abs_nonneg _
        have h2_nn : 0 ≤ ∑ S, |fourierCoeff
            (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x (dnfRestrict V (extendV σ) φ))) S| :=
          sum_nonneg fun _ _ => abs_nonneg _
        nlinarith
    _ = (#Valid : ℝ) := by simp only [mul_one, sum_boole, filter_mem_eq_inter, univ_inter]
    _ = (3 : ℝ) ^ M.length :=
        card_valid_matching_assignments hM_pw hM_c hM_w
          (expect_one_sub_bitVal_matching hM_pw hM_c hM_w)
    _ ≤ (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ :=
        pow_le_pow_right₀ (by norm_num) hM_le_floor

omit [Fintype ι] in
private theorem dnfClean_props {U : Finset ι} {φ : DNF ι}
    (hvars : ∀ t ∈ φ, termVars t ⊆ U) (hwidth : ∀ t ∈ φ, t.width ≤ 2) :
    (∀ t ∈ DNF.clean φ, termVars t ⊆ U) ∧
    (∀ t ∈ DNF.clean φ, t.width ≤ 2) ∧
    (∀ t ∈ DNF.clean φ, t.consistent = true) := by
  refine ⟨fun t ht v hv => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs_filt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact hvars s (List.mem_filter.mp hs_filt).left
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_dedup.mp hl, rfl⟩))
  · obtain ⟨s, hs_filt, rfl⟩ := List.mem_map.mp ht
    have heq_vars : termVars s.dedup = termVars s := by
      ext v; simp only [termVars, List.mem_toFinset, List.mem_map, List.mem_dedup]
    rw [← card_termVars, heq_vars, card_termVars]
    exact hwidth s (List.mem_filter.mp hs_filt).left
  · obtain ⟨s, hs_filt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨σ, hσ⟩ := Term.consistent_iff_exists_eval.mp (List.mem_filter.mp hs_filt).right
    exact Term.consistent_iff_exists_eval.mpr ⟨σ, by rwa [Term.eval_dedup]⟩

private theorem unit_restrict_factor_and_bias {φ' : DNF ι} {t : Term ι} (htφ' : t ∈ φ')
    (hct : t.consistent = true) {u : ι} (hu_eq : termVars t = {u}) :
    let b : Bool := t.force (fun _ => false) u
    let ψ : DNF ι := dnfRestrict {u} (fun _ => !b) φ'
    (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ')) =
      (fun x => (if ∀ i ∈ ({u} : Finset ι), x i = !b then (1 : ℝ) else 0) *
        (1 - bitVal ℝ (DNF.eval x ψ))) ∧
    𝔼 x, (1 - bitVal ℝ (DNF.eval x φ')) = (1 / 2 : ℝ) * 𝔼 x, (1 - bitVal ℝ (DNF.eval x ψ)) := by
  intro b ψ
  have hterm_iff (x : ι → Bool) : Term.eval x t = true ↔ x u = b := by
    rw [term_eval_eq_true_iff_agree hct, hu_eq]; simp only [mem_singleton, forall_eq, b]
  have hfactor : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ')) =
      fun x => (if ∀ i ∈ ({u} : Finset ι), x i = !b then (1 : ℝ) else 0) *
        (1 - bitVal ℝ (DNF.eval x ψ)) := funext fun x => by
    by_cases hxu : x u = !b
    · have hpw : ({u} : Finset ι).piecewise (fun _ => !b) x = x := funext fun i => by
        by_cases hi : i = u
        · subst hi; simp only [Finset.piecewise, mem_singleton_self, ite_true, hxu]
        · simp only [Finset.piecewise, mem_singleton, hi, ite_false]
      rw [ite_eq_left (by simp only [mem_singleton, forall_eq, hxu]), one_mul,
        eval_dnfRestrict, hpw]
    · have hxub : x u = b := by cases hx : x u <;> cases hb : b <;> simp_all
      rw [ite_eq_right (fun h => hxu (h u (mem_singleton_self u))), zero_mul,
        (DNF.eval_eq_true_iff x φ').mpr ⟨t, htφ', (hterm_iff x).mpr hxub⟩, bitVal_true, sub_self]
  refine ⟨hfactor, ?_⟩
  rw [hfactor]
  have hdep1 : ∀ x y : ι → Bool, (∀ i ∈ ({u} : Finset ι), x i = y i) →
      (if ∀ i ∈ ({u} : Finset ι), x i = !b then (1 : ℝ) else 0) =
        if ∀ i ∈ ({u} : Finset ι), y i = !b then (1 : ℝ) else 0 := fun x y hxy =>
    if_congr (forall₂_congr fun i hi => by rw [hxy i hi]) rfl rfl
  have hdep2 : ∀ x y : ι → Bool, (∀ i ∉ ({u} : Finset ι), x i = y i) →
      1 - bitVal ℝ (DNF.eval x ψ) = 1 - bitVal ℝ (DNF.eval y ψ) := fun x y hxy => by
    simp only [ψ, eval_dnfRestrict]
    congr 3; funext i
    by_cases hi : i ∈ ({u} : Finset ι)
    · simp only [Finset.piecewise, hi, ite_true]
    · simp only [Finset.piecewise, hi, ite_false, hxy i hi]
  rw [expect_mul_of_indep {u} hdep1 hdep2, expect_ite_forall_mem_eq {u} (fun _ => !b),
    card_singleton, pow_one, one_div]

/-- Unit-propagation induction on the number of active variables `#U` for width-2 DNFs. -/
private theorem sum_abs_fourierCoeff_twoDNF_le_aux :
    ∀ (m : ℕ) (U : Finset ι) (_hU : #U = m) (φ : DNF ι),
      (∀ t ∈ φ, termVars t ⊆ U) →
      (∀ t ∈ φ, t.width ≤ 2) →
      0 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) →
      ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤
        (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hU φ hvars hwidth hpos
    let φ' : DNF ι := DNF.clean φ
    have heval : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ)) =
        fun x => 1 - bitVal ℝ (DNF.eval x φ') :=
      funext fun x => by simp only [φ', DNF.eval_clean]
    rw [heval] at hpos ⊢
    obtain ⟨hvars', hwidth', hcons'⟩ := dnfClean_props hvars hwidth
    by_cases hpure : ∀ t ∈ φ', t.width = 2
    · exact sum_abs_fourierCoeff_pureTwoDNF_le hcons' hpure hpos
    · push Not at hpure
      obtain ⟨t, htφ', ht_ne2⟩ := hpure
      have htw : t.width ≤ 1 := by have := hwidth' t htφ'; omega
      rcases Nat.eq_zero_or_pos t.width with ht0 | ht1
      · have hterm_true (x : ι → Bool) : Term.eval x t = true := by
          rw [term_eval_eq_true_iff_agree (hcons' t htφ')]
          intro i hi
          have hemp : termVars t = ∅ :=
            card_eq_zero.mp (by rw [card_termVars]; exact ht0 : #(termVars t) = 0)
          exact absurd (hemp ▸ hi) (notMem_empty i)
        have hzero : 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ')) = 0 := by
          rw [show (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x φ')) = fun _ => 0 from
            funext fun x => by
              rw [(DNF.eval_eq_true_iff x φ').mpr ⟨t, htφ', hterm_true x⟩, bitVal_true, sub_self],
            expect_const univ_nonempty]
        linarith
      · obtain ⟨u, hu_eq⟩ := card_eq_one.mp (by rw [card_termVars]; omega : #(termVars t) = 1)
        have huU : u ∈ U := hvars' t htφ' (hu_eq ▸ mem_singleton_self u)
        let b : Bool := t.force (fun _ => false) u
        let ψ : DNF ι := dnfRestrict {u} (fun _ => !b) φ'
        obtain ⟨hfactor, hbias_eq⟩ := unit_restrict_factor_and_bias htφ' (hcons' t htφ') hu_eq
        have hvars_ψ : ∀ s ∈ ψ, termVars s ⊆ U.erase u := by
          intro s hs v hv
          obtain ⟨r, hr_filt, rfl⟩ := List.mem_map.mp hs
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨hlr, hnotu⟩ := List.mem_filter.mp hl
          have hne : l.fst ≠ u := by
            simpa only [Bool.not_eq_true', decide_eq_false_iff_not, mem_singleton] using hnotu
          exact mem_erase.mpr ⟨hne, hvars' r (List.mem_filter.mp hr_filt).left
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hlr, rfl⟩))⟩
        have hwidth_ψ : ∀ s ∈ ψ, s.width ≤ 2 := fun s hs => by
          obtain ⟨r, hr, hle⟩ := width_le_of_mem_dnfRestrict hs; exact hle.trans (hwidth' r hr)
        have hpos_ψ : 0 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x ψ)) := by linarith
        have hfloor_le :
            ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x ψ))))⌋₊ ≤
              ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ'))))⌋₊ :=
          Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (one_div_le_one_div_of_le hpos (by linarith)))
        have hih := ih #(U.erase u) (hU ▸ card_erase_lt_of_mem huU) (U.erase u) rfl ψ hvars_ψ
          hwidth_ψ hpos_ψ
        calc ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ')) S|
            ≤ (∑ S, |fourierCoeff (fun x =>
                if ∀ i ∈ ({u} : Finset ι), x i = !b then (1 : ℝ) else 0) S|) *
              ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x ψ)) S| := by
              rw [hfactor]; exact sum_abs_fourierCoeff_mul_le _ _
          _ ≤ 1 * ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x ψ)) S| :=
              mul_le_mul_of_nonneg_right
                (sum_abs_fourierCoeff_subcube_indicator_le_one {u} (fun _ => !b))
                (sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x ψ))))⌋₊ := by
              rwa [one_mul]
          _ ≤ (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ'))))⌋₊ :=
              pow_le_pow_right₀ (by norm_num) hfloor_le

/-- **Universal width-2 DNF bias bound** (Theorem 4(3a)): every width-2 DNF `φ` on arbitrarily
many variables and terms with `δ = Pr[φ = 0] > 0` satisfies
`‖(1 - φ)^‖₁ ≤ 3 ^ ⌊log_{4/3}(1 / δ)⌋₊`. -/
theorem sum_abs_fourierCoeff_twoDNF_le_of_bias {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ 2)
    (hpos : 0 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤
      (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ :=
  sum_abs_fourierCoeff_twoDNF_le_aux (Fintype.card ι) univ card_univ φ
    (fun _ _ => subset_univ _) hwidth hpos

/-- **Universal width-2 DNF bias bound in power form** (Theorem 4(3a)): every width-2 DNF `φ`
with `δ = Pr[φ = 0] > 0` satisfies `‖(1 - φ)^‖₁ ≤ δ ^ (-log_{4/3} 3)`. -/
theorem sum_abs_fourierCoeff_twoDNF_le_rpow_of_bias {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ 2)
    (hpos : 0 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤
      (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) ^ (-Real.logb (4 / 3) 3) := by
  set δ : ℝ := 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))
  have hle1 : δ ≤ 1 := expect_le univ_nonempty fun x _ => by
    cases DNF.eval x φ <;> norm_num [bitVal]
  have hlog_nn : 0 ≤ Real.logb (4 / 3) (1 / δ) :=
    Real.logb_nonneg (by norm_num) (one_le_one_div hpos hle1)
  calc ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S|
      ≤ (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / δ)⌋₊ :=
        sum_abs_fourierCoeff_twoDNF_le_of_bias hwidth hpos
    _ = (3 : ℝ) ^ (⌊Real.logb (4 / 3) (1 / δ)⌋₊ : ℝ) := (Real.rpow_natCast 3 _).symm
    _ ≤ (3 : ℝ) ^ Real.logb (4 / 3) (1 / δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlog_nn)
    _ = δ ^ (-Real.logb (4 / 3) 3) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_def_of_pos hpos,
          Real.logb, Real.logb, one_div, Real.log_inv]
        congr 1; ring

/-- **Balanced width-2 DNF `{0, 1}` total `L₁` bound**: every width-2 DNF `φ` with
`Pr[φ = 0] ≥ 1 / 2` satisfies `‖(1 - φ)^‖₁ ≤ 9`, independent of the number of variables and
terms. -/
theorem sum_abs_fourierCoeff_twoDNF_le_nine_of_balanced {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ 2) (hbal : 1 / 2 ≤ 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤ 9 := by
  have hpos : 0 < 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) := by linarith
  have hle1 : 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) ≤ 1 := expect_le univ_nonempty fun x _ => by
    cases DNF.eval x φ <;> norm_num [bitVal]
  have hlog_nn : 0 ≤ Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)))) :=
    Real.logb_nonneg (by norm_num) (one_le_one_div hpos hle1)
  have hinv_lt : 1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) < (4 / 3 : ℝ) ^ (3 : ℕ) := by
    have hle2 : 1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    linarith [show (2 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℕ) by norm_num]
  have hlog_lt : Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)))) < 3 := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 4 / 3) (by positivity) hinv_lt
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 4 / 3), mul_one,
      Nat.cast_ofNat] at h
  have hfloor_le2 : ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ ≤ 2 := by
    have hlt3 : ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ < 3 :=
      (Nat.floor_lt hlog_nn).mpr (by exact_mod_cast hlog_lt)
    omega
  calc ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S|
      ≤ (3 : ℝ) ^ ⌊Real.logb (4 / 3) (1 / (𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))))⌋₊ :=
        sum_abs_fourierCoeff_twoDNF_le_of_bias hwidth hpos
    _ ≤ (3 : ℝ) ^ (2 : ℕ) := pow_le_pow_right₀ (by norm_num) hfloor_le2
    _ = 9 := by norm_num

/-- **Balanced width-2 DNF `±1` total `L₁` bound**: every width-2 DNF `φ` with
`Pr[φ = 0] ≥ 1 / 2` satisfies `‖(signVal ∘ φ)^‖₁ ≤ 17`, independent of the number of variables
and terms. -/
theorem sum_abs_fourierCoeff_signVal_twoDNF_le_seventeen_of_balanced {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ 2) (hbal : 1 / 2 ≤ 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ))) :
    ∑ S, |fourierCoeff (fun x => signVal (DNF.eval x φ)) S| ≤ 17 := by
  rw [sum_abs_fourierCoeff_signVal_of_half_le hbal]
  linarith [sum_abs_fourierCoeff_twoDNF_le_nine_of_balanced hwidth hbal]

/-! ### Star-edge 2-DNF tightness witness (Theorem 4(3a) sharpness) -/

/-- The **star-edge 2-DNF** on `2 + 2 r` variables (`Sum.inl false` is `u`, `Sum.inl true` is `v`,
`Sum.inr (false, i)` is `x_i`, `Sum.inr (true, j)` is `y_j`):
`(u ∧ v) ∨ ⋁_{i=1}^r (v ∧ x_i) ∨ ⋁_{j=1}^r (u ∧ y_j)`.
Its complement is the 2-CNF `(¬u ∨ ¬v) ∧ ⋀_i (¬v ∨ ¬x_i) ∧ ⋀_j (¬u ∨ ¬y_j)`.
For `r ≥ 1`, its underlying 2-CNF graph has **minimum maximal matching size** `1` (attained by
the central edge `{u, v}`), whereas its maximum matching number is `ν(H) = 2` (attained by
`{{v, x₀}, {u, y₀}}`). -/
@[expose] def starEdgeTwoDNF (r : ℕ) : DNF (Bool ⊕ (Bool × Fin r)) :=
  [(Sum.inl false, true), (Sum.inl true, true)] ::
    ((List.finRange r).map fun i => [(Sum.inl true, true), (Sum.inr (false, i), true)]) ++
    ((List.finRange r).map fun j => [(Sum.inl false, true), (Sum.inr (true, j), true)])

/-- Every term of `starEdgeTwoDNF r` has width exactly `2`. -/
theorem width_mem_starEdgeTwoDNF {r : ℕ} {t : Term (Bool ⊕ (Bool × Fin r))}
    (ht : t ∈ starEdgeTwoDNF r) : t.width = 2 := by
  simp only [starEdgeTwoDNF, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and] at ht
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Term.width, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil] <;>
    rw [card_insert_of_notMem, card_insert_of_notMem, card_empty]
  · exact notMem_empty _
  · simp only [mem_insert, notMem_empty, or_false, Sum.inl.injEq, Bool.false_eq_true,
      not_false_eq_true]
  · exact notMem_empty _
  · simp only [mem_insert, notMem_empty, or_false, reduceCtorEq, not_false_eq_true]
  · exact notMem_empty _
  · simp only [mem_insert, notMem_empty, or_false, reduceCtorEq, not_false_eq_true]

/-- `starEdgeTwoDNF r` is syntactically monotone. -/
theorem isMonotone_starEdgeTwoDNF (r : ℕ) : DNF.IsMonotone (starEdgeTwoDNF r) := by
  intro t ht l hl
  simp only [starEdgeTwoDNF, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and] at ht
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl <;> rfl

/-- Three-way coordinate splitting for `Bool ⊕ (Bool × Fin r)`. -/
private def starCoordEquiv (r : ℕ) :
    ((Bool ⊕ (Bool × Fin r)) → Bool) ≃
      (Bool → Bool) × ((Fin r → Bool) × (Fin r → Bool)) where
  toFun z := (fun b => z (Sum.inl b), (fun i => z (Sum.inr (false, i)),
    fun j => z (Sum.inr (true, j))))
  invFun p
    | Sum.inl b => p.fst b
    | Sum.inr (false, i) => p.snd.fst i
    | Sum.inr (true, j) => p.snd.snd j
  left_inv z := funext fun v => by
    rcases v with b | ⟨b, i⟩
    · rfl
    · cases b <;> rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

/-- Three-way subset splitting for `Finset (Bool ⊕ (Bool × Fin r))`. -/
private def starSetEquiv (r : ℕ) :
    Finset (Bool ⊕ (Bool × Fin r)) ≃
      Finset Bool × (Finset (Fin r) × Finset (Fin r)) where
  toFun S :=
    (univ.filter fun b => Sum.inl b ∈ S,
      (univ.filter fun i => Sum.inr (false, i) ∈ S,
        univ.filter fun j => Sum.inr (true, j) ∈ S))
  invFun p :=
    p.fst.image Sum.inl ∪
      (p.snd.fst.image (fun i => Sum.inr (false, i)) ∪
        p.snd.snd.image (fun j => Sum.inr (true, j)))
  left_inv S := by
    ext v
    rcases v with b | ⟨b, i⟩
    · simp
    · cases b <;> simp
  right_inv p := by
    rcases p with ⟨Tuv, Tx, Ty⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext a <;> simp

/-- Fourier coefficients factor across the three disjoint blocks of `Bool ⊕ (Bool × Fin r)`. -/
private theorem fourierCoeff_star_prod (r : ℕ)
    (f₀ : (Bool → Bool) → ℝ) (f₁ f₂ : (Fin r → Bool) → ℝ)
    (S : Finset (Bool ⊕ (Bool × Fin r))) :
    fourierCoeff (fun z : (Bool ⊕ (Bool × Fin r)) → Bool =>
        f₀ (fun b => z (Sum.inl b)) *
          f₁ (fun i => z (Sum.inr (false, i))) *
          f₂ (fun j => z (Sum.inr (true, j)))) S =
      fourierCoeff f₀ (starSetEquiv r S).fst *
        fourierCoeff f₁ (starSetEquiv r S).snd.fst *
        fourierCoeff f₂ (starSetEquiv r S).snd.snd := by
  have hchi (z : (Bool ⊕ (Bool × Fin r)) → Bool) :
      chi ℝ S z =
        chi ℝ (starSetEquiv r S).fst (fun b => z (Sum.inl b)) *
          chi ℝ (starSetEquiv r S).snd.fst (fun i => z (Sum.inr (false, i))) *
          chi ℝ (starSetEquiv r S).snd.snd (fun j => z (Sum.inr (true, j))) := by
    rw [chi_eq_prod_univ, Fintype.prod_sum_type, Fintype.prod_prod_type]
    conv_lhs => arg 2; rw [Fintype.prod_bool]
    rw [chi_eq_prod_univ, chi_eq_prod_univ, chi_eq_prod_univ]
    simp only [starSetEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and]
    ring
  rw [fourierCoeff]
  simp_rw [hchi]
  have hequiv := Fintype.expect_equiv (starCoordEquiv r)
    (fun z : (Bool ⊕ (Bool × Fin r)) → Bool =>
      (f₀ (fun b => z (Sum.inl b)) * f₁ (fun i => z (Sum.inr (false, i))) *
        f₂ (fun j => z (Sum.inr (true, j)))) *
      (chi ℝ (starSetEquiv r S).fst (fun b => z (Sum.inl b)) *
        chi ℝ (starSetEquiv r S).snd.fst (fun i => z (Sum.inr (false, i))) *
        chi ℝ (starSetEquiv r S).snd.snd (fun j => z (Sum.inr (true, j)))))
    (fun p : (Bool → Bool) × ((Fin r → Bool) × (Fin r → Bool)) =>
      (f₀ p.fst * chi ℝ (starSetEquiv r S).fst p.fst) *
        ((f₁ p.snd.fst * chi ℝ (starSetEquiv r S).snd.fst p.snd.fst) *
          (f₂ p.snd.snd * chi ℝ (starSetEquiv r S).snd.snd p.snd.snd)))
    (fun z => by simp only [starCoordEquiv, Equiv.coe_fn_mk]; ring)
  rw [hequiv]
  have hprod_mul {α β : Type} [Fintype α] [Fintype β] (F : α → ℝ) (G : β → ℝ) :
      𝔼 p : α × β, F p.fst * G p.snd = (𝔼 a : α, F a) * 𝔼 b : β, G b := by
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, ← sum_mul_sum, div_mul_div_comm]
  have h1 := hprod_mul (α := Bool → Bool) (β := (Fin r → Bool) × (Fin r → Bool))
    (fun w => f₀ w * chi ℝ (starSetEquiv r S).fst w)
    (fun q => (f₁ q.fst * chi ℝ (starSetEquiv r S).snd.fst q.fst) *
      (f₂ q.snd * chi ℝ (starSetEquiv r S).snd.snd q.snd))
  have h2 := hprod_mul (α := Fin r → Bool) (β := Fin r → Bool)
    (fun x => f₁ x * chi ℝ (starSetEquiv r S).snd.fst x)
    (fun y => f₂ y * chi ℝ (starSetEquiv r S).snd.snd y)
  rw [h1, h2]
  simp only [fourierCoeff, mul_assoc]

private theorem one_sub_bitVal_starEdgeTwoDNF_decomp (r : ℕ) :
    (fun z : (Bool ⊕ (Bool × Fin r)) → Bool =>
        1 - bitVal ℝ (DNF.eval z (starEdgeTwoDNF r))) =
      fun z =>
        (if (fun b => z (Sum.inl b)) = (fun _ => false) then (1 : ℝ) else 0) * (1 : ℝ) * (1 : ℝ) +
          (if (fun b => z (Sum.inl b)) = (fun b => b) then (1 : ℝ) else 0) *
            (if (fun i : Fin r => z (Sum.inr (false, i))) = (fun _ => false) then (1 : ℝ) else 0) *
            (1 : ℝ) +
          (if (fun b => z (Sum.inl b)) = (fun b => !b) then (1 : ℝ) else 0) * (1 : ℝ) *
            (if (fun j : Fin r => z (Sum.inr (true, j))) = (fun _ => false)
              then (1 : ℝ) else 0) := by
  funext z
  have hpair (a b : Bool ⊕ (Bool × Fin r)) :
      Term.eval z [(a, true), (b, true)] = true ↔ z a = true ∧ z b = true := by
    rw [Term.eval_eq_true_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have heval_iff : DNF.eval z (starEdgeTwoDNF r) = true ↔
      (z (Sum.inl false) = true ∧ z (Sum.inl true) = true) ∨
      (z (Sum.inl true) = true ∧ ∃ i : Fin r, z (Sum.inr (false, i)) = true) ∨
      (z (Sum.inl false) = true ∧ ∃ j : Fin r, z (Sum.inr (true, j)) = true) := by
    rw [DNF.eval_eq_true_iff]
    simp only [starEdgeTwoDNF, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨t, rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩, htx⟩
      · exact Or.inl ((hpair _ _).mp htx)
      · exact Or.inr (Or.inl ⟨((hpair _ _).mp htx).1, i, ((hpair _ _).mp htx).2⟩)
      · exact Or.inr (Or.inr ⟨((hpair _ _).mp htx).1, j, ((hpair _ _).mp htx).2⟩)
    · rintro (⟨hu, hv⟩ | ⟨hv, i, hxi⟩ | ⟨hu, j, hyj⟩)
      · exact ⟨_, Or.inl rfl, (hpair _ _).mpr ⟨hu, hv⟩⟩
      · exact ⟨_, Or.inr (Or.inl ⟨i, rfl⟩), (hpair _ _).mpr ⟨hv, hxi⟩⟩
      · exact ⟨_, Or.inr (Or.inr ⟨j, rfl⟩), (hpair _ _).mpr ⟨hu, hyj⟩⟩
  have hfun_eq (w₁ w₂ : Bool → Bool) : w₁ = w₂ ↔ w₁ false = w₂ false ∧ w₁ true = w₂ true :=
    ⟨fun h => ⟨congrFun h false, congrFun h true⟩,
      fun ⟨hf, ht⟩ => funext fun b => by cases b <;> assumption⟩
  have hnot_zero (v : Fin r → Bool) : (∃ a, v a = true) ↔ v ≠ fun _ => false :=
    ⟨fun ⟨a, ha⟩ heq => Bool.false_ne_true (congrFun heq a ▸ ha), fun hne => by
      by_contra hall; push Not at hall
      exact hne (funext fun a => Bool.eq_false_iff.mpr (hall a))⟩
  cases hu : z (Sum.inl false) <;> cases hv : z (Sum.inl true)
  · have hf : DNF.eval z (starEdgeTwoDNF r) = false := Bool.eq_false_iff.mpr fun h => by
      have := heval_iff.mp h; simp only [hu, hv, Bool.false_eq_true, false_and, or_self] at this
    rw [hf, bitVal_false, sub_zero]; simp [hfun_eq, hu, hv]
  · by_cases hx : (fun i : Fin r => z (Sum.inr (false, i))) = fun _ => false
    · have hf : DNF.eval z (starEdgeTwoDNF r) = false := Bool.eq_false_iff.mpr fun h =>
        ((hnot_zero _).mp <| by simpa only [hu, hv, Bool.false_eq_true, false_and, false_or,
          or_false, true_and] using heval_iff.mp h) hx
      rw [hf, bitVal_false, sub_zero]; simp [hx, hfun_eq, hu, hv]
    · rw [heval_iff.mpr (Or.inr (Or.inl ⟨hv, (hnot_zero _).mpr hx⟩)), bitVal_true, sub_self]
      simp [hx, hfun_eq, hu, hv]
  · by_cases hy : (fun j : Fin r => z (Sum.inr (true, j))) = fun _ => false
    · have hf : DNF.eval z (starEdgeTwoDNF r) = false := Bool.eq_false_iff.mpr fun h =>
        ((hnot_zero _).mp <| by simpa only [hu, hv, Bool.false_eq_true, and_false, false_and,
          false_or, true_and] using heval_iff.mp h) hy
      rw [hf, bitVal_false, sub_zero]; simp [hy, hfun_eq, hu, hv]
    · rw [heval_iff.mpr (Or.inr (Or.inr ⟨hu, (hnot_zero _).mpr hy⟩)), bitVal_true, sub_self]
      simp [hy, hfun_eq, hu, hv]
  · rw [heval_iff.mpr (Or.inl ⟨hu, hv⟩), bitVal_true, sub_self]; simp [hfun_eq, hu, hv]

private theorem sum_starEdge_uv_abs {p : ℝ} (hp_nn : 0 ≤ p) (hp_le : p ≤ 1 / 2) :
    ∑ Tuv : Finset Bool,
      |chi ℝ Tuv (fun _ => false) / 4 + chi ℝ Tuv (fun b => b) / 4 * p +
        chi ℝ Tuv (fun b => !b) / 4 * p| = 1 := by
  have huniv : (univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false, true}} := by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have hchi_ft (a : Bool → Bool) :
      chi ℝ ({false, true} : Finset Bool) a = signVal (a false) * signVal (a true) := by
    rw [chi_eq_prod_signVal, prod_pair Bool.false_ne_true]
  simp only [chi_empty, chi_singleton, hchi_ft, Bool.not_false, Bool.not_true,
    signVal_false, signVal_true]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- **Exact spectral norm of the star-edge 2-DNF** (Theorem 4(3a) sharpness witness):
for every `r ≥ 1`, `‖(1 - starEdgeTwoDNF r)^‖₁ = 3 - 2 · 2⁻ʳ`. -/
theorem sum_abs_fourierCoeff_starEdgeTwoDNF {r : ℕ} (hr : 1 ≤ r) :
    ∑ S, |fourierCoeff (fun z => 1 - bitVal ℝ (DNF.eval z (starEdgeTwoDNF r))) S| =
      3 - 2 * (2⁻¹ : ℝ) ^ r := by
  let a₀₀ : Bool → Bool := fun _ => false
  let a₀₁ : Bool → Bool := fun b => b
  let a₁₀ : Bool → Bool := fun b => !b
  let I₀₀ : (Bool → Bool) → ℝ := fun w => if w = a₀₀ then 1 else 0
  let I₀₁ : (Bool → Bool) → ℝ := fun w => if w = a₀₁ then 1 else 0
  let I₁₀ : (Bool → Bool) → ℝ := fun w => if w = a₁₀ then 1 else 0
  let A : (Fin r → Bool) → ℝ := fun x => if x = fun _ => false then 1 else 0
  have hfcA (T : Finset (Fin r)) : fourierCoeff A T = (2⁻¹ : ℝ) ^ r := by
    rw [show A = fun x : Fin r → Bool => if x = 0 then (1 : ℝ) else 0 from rfl,
      fourierCoeff_ite_eq, chi_zero, Fintype.card_fin, one_div, inv_pow]
  have hfcI (a : Bool → Bool) (T : Finset Bool) :
      fourierCoeff (fun w : Bool → Bool => if w = a then (1 : ℝ) else 0) T = chi ℝ T a / 4 := by
    rw [fourierCoeff_ite_eq, Fintype.card_bool]; norm_num
  set p : ℝ := (2⁻¹ : ℝ) ^ r with hp
  let F : Finset Bool → Finset (Fin r) → Finset (Fin r) → ℝ := fun Tuv Tx Ty =>
    |(chi ℝ Tuv a₀₀ / 4) * (if Tx = ∅ then (1 : ℝ) else 0) * (if Ty = ∅ then (1 : ℝ) else 0) +
      (chi ℝ Tuv a₀₁ / 4) * p * (if Ty = ∅ then (1 : ℝ) else 0) +
      (chi ℝ Tuv a₁₀ / 4) * (if Tx = ∅ then (1 : ℝ) else 0) * p|
  have hfc (S : Finset (Bool ⊕ (Bool × Fin r))) :
      |fourierCoeff (fun z => 1 - bitVal ℝ (DNF.eval z (starEdgeTwoDNF r))) S| =
        F (starSetEquiv r S).fst (starSetEquiv r S).snd.fst (starSetEquiv r S).snd.snd := by
    rw [one_sub_bitVal_starEdgeTwoDNF_decomp r, fourierCoeff_add, fourierCoeff_add,
      fourierCoeff_star_prod r I₀₀ (fun _ => 1) (fun _ => 1) S,
      fourierCoeff_star_prod r I₀₁ A (fun _ => 1) S,
      fourierCoeff_star_prod r I₁₀ (fun _ => 1) A S]
    simp only [I₀₀, I₀₁, I₁₀, hfcI, hfcA, fourierCoeff_const, F, p]
  simp_rw [hfc]
  rw [Fintype.sum_equiv (starSetEquiv r) _
      (fun q : Finset Bool × (Finset (Fin r) × Finset (Fin r)) => F q.1 q.2.1 q.2.2) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hp_le : p ≤ 1 / 2 := by
    simpa only [hp, pow_one, one_div] using
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hr
  have hp_nn : 0 ≤ p := by positivity
  have hcard_erase : (#(univ.erase (∅ : Finset (Fin r))) : ℝ) = (2 : ℝ) ^ r - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow_mul : ((2 : ℝ) ^ r - 1) * p = 1 - p := by
    rw [sub_mul, one_mul, show (2 : ℝ) ^ r * p = 1 by
      rw [hp, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]]
  have hinner (Tuv : Finset Bool) :
      ∑ Tx : Finset (Fin r), ∑ Ty : Finset (Fin r), F Tuv Tx Ty =
        |chi ℝ Tuv a₀₀ / 4 + chi ℝ Tuv a₀₁ / 4 * p + chi ℝ Tuv a₁₀ / 4 * p| + (1 - p) / 2 := by
    have habs_p (a : Bool → Bool) : |chi ℝ Tuv a / 4 * p| = p / 4 := by
      simp only [abs_mul, abs_div, abs_chi, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg hp_nn]; ring
    rw [← add_sum_erase (univ : Finset (Finset (Fin r))) _ (mem_univ ∅)]
    have hTx0 : ∑ Ty : Finset (Fin r), F Tuv ∅ Ty =
        |chi ℝ Tuv a₀₀ / 4 + chi ℝ Tuv a₀₁ / 4 * p + chi ℝ Tuv a₁₀ / 4 * p| + (1 - p) / 4 := by
      rw [← add_sum_erase (univ : Finset (Finset (Fin r))) _ (mem_univ ∅)]
      simp only [F, ite_true, mul_one]; congr 1
      have hTy_eq : ∑ Ty ∈ univ.erase (∅ : Finset (Fin r)),
          |(chi ℝ Tuv a₀₀ / 4) * (if Ty = ∅ then (1 : ℝ) else 0) +
            (chi ℝ Tuv a₀₁ / 4) * p * (if Ty = ∅ then (1 : ℝ) else 0) +
            (chi ℝ Tuv a₁₀ / 4) * p| =
          ∑ _Ty ∈ univ.erase (∅ : Finset (Fin r)), (p / 4) :=
        sum_congr rfl fun Ty hTy => by
          rw [ite_eq_right (mem_erase.mp hTy).left, mul_zero, mul_zero, zero_add, zero_add, habs_p]
      rw [hTy_eq, sum_const, nsmul_eq_mul, hcard_erase]; linarith [hpow_mul]
    have hTxne : ∑ Tx ∈ univ.erase (∅ : Finset (Fin r)), ∑ Ty : Finset (Fin r), F Tuv Tx Ty =
        (1 - p) / 4 := by
      have hTx_eq : ∑ Tx ∈ univ.erase (∅ : Finset (Fin r)), ∑ Ty : Finset (Fin r), F Tuv Tx Ty =
          ∑ _Tx ∈ univ.erase (∅ : Finset (Fin r)), (p / 4) :=
        sum_congr rfl fun Tx hTx => by
          rw [sum_eq_single (∅ : Finset (Fin r))]
          · simp only [F, ite_eq_right (mem_erase.mp hTx).left, mul_zero, zero_mul, zero_add,
              add_zero, ite_true, mul_one, habs_p]
          · intro Ty _ hTy
            simp only [F, ite_eq_right (mem_erase.mp hTx).left, ite_eq_right hTy, mul_zero,
              zero_mul, add_zero, abs_zero]
          · intro h; exact absurd (mem_univ _) h
      rw [hTx_eq, sum_const, nsmul_eq_mul, hcard_erase]; linarith [hpow_mul]
    rw [hTx0, hTxne]; ring
  simp_rw [hinner, sum_add_distrib]
  have hsum_const : ∑ _Tuv : Finset Bool, (1 - p) / 2 = 2 - 2 * p := by
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_bool, nsmul_eq_mul]; norm_num; ring
  rw [sum_starEdge_uv_abs hp_nn hp_le, hsum_const]; ring

/-- `k` disjoint copies of `starEdgeTwoDNF r` on `Fin k × (Bool ⊕ (Bool × Fin r))`.
For `r ≥ 1`, its underlying 2-CNF graph has **minimum maximal matching size** `k` (attained by
the `k` central edges) and maximum matching number `ν(H) = 2 k`, while achieving total spectral
norm `(3 - 2 · 2⁻ʳ) ^ k → 3 ^ k`. -/
@[expose] def starEdgeTwoDNFProd (k r : ℕ) : DNF (Fin k × (Bool ⊕ (Bool × Fin r))) :=
  (List.finRange k).flatMap fun j =>
    (starEdgeTwoDNF r).map fun t => t.map fun l => ((j, l.fst), l.snd)

/-- Every term of `starEdgeTwoDNFProd k r` has width exactly `2`. -/
theorem width_mem_starEdgeTwoDNFProd {k r : ℕ}
    {t : Term (Fin k × (Bool ⊕ (Bool × Fin r)))} (ht : t ∈ starEdgeTwoDNFProd k r) :
    t.width = 2 := by
  obtain ⟨j, -, ht_map⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht_map
  have hvars : termVars (s.map fun l => ((j, l.fst), l.snd)) =
      (termVars s).map ⟨fun v => (j, v), fun _ _ h => (Prod.mk.inj h).right⟩ := by
    ext ⟨j', v⟩
    simp only [termVars, List.mem_toFinset, List.mem_map, mem_map]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨l.fst, ⟨l, hl, rfl⟩, rfl⟩
    · rintro ⟨v', ⟨l, hl, rfl⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨((j, l.fst), l.snd), ⟨l, hl, rfl⟩, rfl⟩
  rw [← card_termVars, hvars, card_map, card_termVars]
  exact width_mem_starEdgeTwoDNF hs

/-- `starEdgeTwoDNFProd k r` is syntactically monotone. -/
theorem isMonotone_starEdgeTwoDNFProd (k r : ℕ) : DNF.IsMonotone (starEdgeTwoDNFProd k r) := by
  intro t ht l hl
  obtain ⟨j, -, ht_map⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht_map
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact isMonotone_starEdgeTwoDNF r s hs l' hl'

/-- **Exact spectral norm of `k` disjoint copies of the star-edge 2-DNF** (Theorem 4(3a)
sharpness in the minimum maximal matching size `k`): for every `r ≥ 1` and `k : ℕ`,
`‖(1 - starEdgeTwoDNFProd k r)^‖₁ = (3 - 2 · 2⁻ʳ) ^ k`. -/
theorem sum_abs_fourierCoeff_starEdgeTwoDNFProd {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x (starEdgeTwoDNFProd k r))) S| =
      (3 - 2 * (2⁻¹ : ℝ) ^ r) ^ k := by
  have hprod : (fun x : (Fin k × (Bool ⊕ (Bool × Fin r))) → Bool =>
        1 - bitVal ℝ (DNF.eval x (starEdgeTwoDNFProd k r))) =
      fun x => ∏ j : Fin k,
        (1 - bitVal ℝ (DNF.eval (fun a => x (j, a)) (starEdgeTwoDNF r))) := by
    funext x
    have heval : DNF.eval x (starEdgeTwoDNFProd k r) = true ↔
        ∃ j : Fin k, DNF.eval (fun a => x (j, a)) (starEdgeTwoDNF r) = true := by
      rw [DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨t, ht, htx⟩
        obtain ⟨j, -, ht_map⟩ := List.mem_flatMap.mp ht
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht_map
        refine ⟨j, (DNF.eval_eq_true_iff _ _).mpr ⟨s, hs, (Term.eval_eq_true_iff _ _).mpr
          fun l hl => (Term.eval_eq_true_iff _ _).mp htx ((j, l.fst), l.snd)
            (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩⟩
      · rintro ⟨j, hj⟩
        obtain ⟨s, hs, hsx⟩ := (DNF.eval_eq_true_iff _ _).mp hj
        refine ⟨s.map fun l => ((j, l.fst), l.snd),
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨s, hs, rfl⟩⟩,
          (Term.eval_eq_true_iff _ _).mpr fun l hl => ?_⟩
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
        exact (Term.eval_eq_true_iff _ _).mp hsx l' hl'
    by_cases h : ∃ j : Fin k, DNF.eval (fun a => x (j, a)) (starEdgeTwoDNF r) = true
    · obtain ⟨j, hj⟩ := h
      rw [heval.mpr ⟨j, hj⟩, bitVal_true, sub_self]
      symm
      exact prod_eq_zero (mem_univ j) (by rw [hj, bitVal_true, sub_self])
    · rw [Bool.eq_false_iff.mpr fun ht => h (heval.mp ht), bitVal_false, sub_zero]
      symm
      refine prod_eq_one fun j _ => ?_
      rw [Bool.eq_false_iff.mpr fun hj => h ⟨j, hj⟩, bitVal_false, sub_zero]
  rw [hprod, sum_abs_fourierCoeff_prod_blocks k
    (fun _ => fun z => 1 - bitVal ℝ (DNF.eval z (starEdgeTwoDNF r)))]
  simp only [sum_abs_fourierCoeff_starEdgeTwoDNF hr, prod_const, card_univ, Fintype.card_fin]

end Cslib.BitString
