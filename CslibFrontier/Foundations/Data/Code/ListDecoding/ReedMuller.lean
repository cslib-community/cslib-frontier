/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial List-Decodability of Binary Reed-Muller Codes

This module establishes the minimum Hamming weight and combinatorial list-decoding radius of binary
Reed-Muller codes `RM(n, r)` over `𝔽₂`. Using pairwise-independent subspace-majority derivative
reconstruction, majority amplification, and a Cauchy-Schwarz reduction from Hamming balls to
biased low-degree polynomials, we prove that for all `n, r ≥ 1` and `ε ∈ (0, 1]`, `RM(n, r)` is
`((1 - ε) / 2, L)`-list-decodable with `log₂ L ≤ C * r * (r + log₂(1 / ε)) * ∑_{i ≤ r-1} C(n, i)`
for a universal constant `C > 0`.

## Main definitions

* `Cslib.Code.chooseSum`: partial binomial sum `∑_{i=0}^r C(n, i)`.
* `Cslib.Code.reedMullerCode`: the binary Reed-Muller code `RM(n, r)`.

## Main results

* `Cslib.Code.card_lowDegree_zmod2`: `|RM(n, r)| = 2 ^ chooseSum n r`.
* `Cslib.Code.reedMuller_minWeight_ge`: every nonzero codeword in `RM(n, r)` has Hamming
  weight at least `2 ^ (n - r)`.
* `Cslib.Code.card_reedMuller_biased_amplified`: amplified biased-codeword counting bound
  via subspace-majority derivative reconstruction.
* `Cslib.Code.reedMuller_listDecodable`: binary Reed-Muller codes are list-decodable up to
  radius `(1 - ε) / 2` with list size `2 ^ (O(r * (r + log₂(1 / ε)) * chooseSum n (r - 1)))`.
-/

public section

namespace Cslib.Code

open Cslib Cslib.BitString Cslib.Code
open Finset Module
open scoped BigOperators

/-- The partial binomial sum `∑_{i=0}^r C(n, i)`. -/
@[expose] def chooseSum (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), n.choose i

/-- `chooseSum n r` equals the number of subsets of `Fin n` of cardinality at most `r`. -/
theorem card_powerset_le_eq_chooseSum (n r : ℕ) :
    #{S : Finset (Fin n) | #S ≤ r} = chooseSum n r := by
  classical
  have hdecomp :
      (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ r) =
      (Finset.range (r + 1)).biUnion
        (fun i ↦ Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨#S, h, rfl⟩, fun ⟨_, hi, heq⟩ ↦ heq ▸ hi⟩
  rw [hdecomp, Finset.card_biUnion]
  · simp [chooseSum, Finset.card_powersetCard]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- For `r ≥ n`, `chooseSum n r = 2 ^ n`. -/
theorem chooseSum_eq_two_pow {n r : ℕ} (hr : n ≤ r) : chooseSum n r = 2 ^ n := by
  rw [← card_powerset_le_eq_chooseSum]
  have : (Finset.univ.filter fun S : Finset (Fin n) ↦ #S ≤ r) = Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (S.card_le_univ.trans_eq (Fintype.card_fin n)).trans hr
  rw [this, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- `chooseSum n r ≤ 2 ^ n` for all `n, r`. -/
theorem chooseSum_le_two_pow (n r : ℕ) : chooseSum n r ≤ 2 ^ n := by
  rw [← card_powerset_le_eq_chooseSum]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- `chooseSum n r` is monotone in `r`. -/
theorem chooseSum_mono_right {n r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    chooseSum n r₁ ≤ chooseSum n r₂ := by
  unfold chooseSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- `chooseSum n r` is monotone in `n`. -/
theorem chooseSum_mono_left {n₁ n₂ r : ℕ} (h : n₁ ≤ n₂) :
    chooseSum n₁ r ≤ chooseSum n₂ r := by
  unfold chooseSum
  exact Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i h

/-- `chooseSum n r ≥ 1` for all `n, r`. -/
theorem one_le_chooseSum (n r : ℕ) : 1 ≤ chooseSum n r := by
  have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
  calc 1 = n.choose 0 := (Nat.choose_zero_right n).symm
    _ ≤ ∑ i ∈ Finset.range (r + 1), n.choose i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0


/-- The unique multilinear `𝔽₂`-coefficient of `x^S` in `f : BitString n → ZMod 2`, computed via
subset Möbius inversion (`Cslib.BitString.subsetMobius`). -/
private def polyCoeff {n : ℕ} (f : BitString n → ZMod 2) (S : Finset (Fin n)) : ZMod 2 :=
  subsetMobius (fun T ↦ f fun i ↦ decide (i ∈ T)) S

/-- Every `f : BitString n → ZMod 2` equals the sum of its multilinear monomials. -/
private theorem eq_sum_polyCoeff_mul_monomial {n : ℕ} (f : BitString n → ZMod 2) :
    f = ∑ S : Finset (Fin n), polyCoeff f S • monomial (ZMod 2) S :=
  eq_sum_subsetMobius_smul_monomial f

/-- `f` has degree at most `r` iff every coefficient of size `> r` vanishes. -/
private theorem mem_lowDegree_iff_polyCoeff_eq_zero {n r : ℕ} {f : BitString n → ZMod 2} :
    f ∈ lowDegree (ZMod 2) (Fin n) r ↔ ∀ S : Finset (Fin n), r < #S → polyCoeff f S = 0 :=
  mem_lowDegree_iff_subsetMobius_eq_zero


/-- The binary Reed-Muller code `RM(n, r)` as a subset of `BitString n → ZMod 2`. -/
@[expose] def reedMullerCode (n r : ℕ) : Set (BitString n → ZMod 2) :=
  (lowDegree (ZMod 2) (Fin n) r : Set (BitString n → ZMod 2))


/-- Exact cardinality of `lowDegree (ZMod 2) (Fin n) r`: `2 ^ chooseSum n r`. -/
theorem card_lowDegree_zmod2 (n r : ℕ) [Fintype (lowDegree (ZMod 2) (Fin n) r)] :
    Fintype.card (lowDegree (ZMod 2) (Fin n) r) = 2 ^ chooseSum n r := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := lowDegree (ZMod 2) (Fin n) r)
  rw [ZMod.card, finrank_lowDegree, card_powerset_le_eq_chooseSum] at hcard
  simpa only [Nat.card_eq_fintype_card] using hcard



/-- Minimum weight of Reed-Muller code `RM(n, r)`: every nonzero function of degree `≤ r` on
`BitString n` takes nonzero value on at least `2 ^ (n - r)` inputs. -/
theorem reedMuller_minWeight_ge {n r : ℕ} {f : BitString n → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin n) r) (hf0 : f ≠ 0) :
    2 ^ (n - r) ≤ hammingNorm f := by
  classical
  -- Choose a monomial S of maximum cardinality appearing in f.
  have hne : (Finset.univ.filter fun S : Finset (Fin n) ↦ polyCoeff f S ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf0
    rw [eq_sum_polyCoeff_mul_monomial f]
    apply Finset.sum_eq_zero
    intro S _
    have hS : polyCoeff f S = 0 := by
      by_contra hne0
      have : S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ polyCoeff f S ≠ 0) := by
        simp [hne0]
      rw [h] at this
      exact Finset.notMem_empty S this
    rw [hS, zero_smul]
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image _ Finset.card hne
  have hS₀_coeff : polyCoeff f S₀ ≠ 0 := (Finset.mem_filter.mp hS₀_mem).2
  have hS₀_le : #S₀ ≤ r := by
    by_contra hgt
    exact hS₀_coeff ((mem_lowDegree_iff_polyCoeff_eq_zero.mp hf) S₀ (Nat.lt_of_not_ge hgt))
  -- For every assignment y to coordinates outside S₀, the restricted function on S₀ has
  -- nonzero Möbius coefficient at S₀, hence is nonzero at some extension x.
  let outFinset : Finset (Fin n) := S₀ᶜ
  have hout_card : #outFinset = n - #S₀ := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hex : ∀ y : {i : Fin n // i ∈ outFinset} → Bool,
      ∃ z : {i : Fin n // i ∈ S₀} → Bool,
        f (fun i ↦ if h : i ∈ S₀ then z ⟨i, h⟩ else y ⟨i, Finset.mem_compl.mpr h⟩) ≠ 0 := by
    intro y
    by_contra hall
    push Not at hall
    -- Evaluate the S₀-Möbius alternating sum over T ⊆ S₀ of f(extend(T, y)):
    -- every term is 0, yet expanding f = ∑ c_U x^U leaves only U = S₀ with coefficient c_{S₀}!
    let ext : Finset (Fin n) → BitString n := fun T i ↦
      if h : i ∈ S₀ then decide (i ∈ T) else y ⟨i, Finset.mem_compl.mpr h⟩
    have hzero : ∑ T ∈ S₀.powerset, f (ext T) = 0 := by
      apply Finset.sum_eq_zero
      intro T _
      exact hall (fun ⟨i, _⟩ ↦ decide (i ∈ T))
    have hexpand : ∑ T ∈ S₀.powerset, f (ext T) = polyCoeff f S₀ := by
      have hf_eq := eq_sum_polyCoeff_mul_monomial f
      have hterm : ∀ T ∈ S₀.powerset,
          f (ext T) = ∑ U : Finset (Fin n), polyCoeff f U * monomial (ZMod 2) U (ext T) := by
        intro T _
        conv_lhs => rw [hf_eq]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      rw [Finset.sum_eq_single S₀]
      · rw [← Finset.mul_sum]
        have hone : ∑ T ∈ S₀.powerset, monomial (ZMod 2) S₀ (ext T) = 1 := by
          rw [Finset.sum_eq_single S₀]
          · simp only [monomial_apply, ext]
            rw [ite_eq_left]
            intro i hi
            simp [hi]
          · intro T hT hTne
            rw [monomial_apply]
            have hnot : ¬ ∀ i ∈ S₀, ext T i = true := by
              intro hall'
              apply hTne
              apply Finset.Subset.antisymm (Finset.mem_powerset.mp hT)
              intro i hi
              have := hall' i hi
              simpa [ext, hi] using this
            simp [hnot]
          · intro h; exact absurd (Finset.mem_powerset_self S₀) h
        rw [hone, mul_one]
      · intro U _ hUne
        by_cases hU0 : polyCoeff f U = 0
        · simp [hU0]
        · have hUcard : #U ≤ #S₀ :=
            hS₀_max U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU0⟩)
          have hnot_sub : ¬ S₀ ⊆ U := by
            intro hsub
            exact hUne (Finset.eq_of_subset_of_card_le hsub hUcard).symm
          obtain ⟨i₀, hi₀S, hi₀U⟩ := Finset.not_subset.mp hnot_sub
          -- Pair T with symmDiff T {i₀} inside S₀.powerset; monomial U (ext T) is invariant!
          rw [← Finset.mul_sum]
          have hsum0 : ∑ T ∈ S₀.powerset, monomial (ZMod 2) U (ext T) = 0 := by
            have hinv : ∀ T ∈ S₀.powerset,
                monomial (ZMod 2) U (ext (symmDiff T {i₀})) = monomial (ZMod 2) U (ext T) := by
              intro T _
              simp only [monomial_apply]
              congr 1
              apply propext
              constructor <;> intro h i hi
              · have hne : i ≠ i₀ := fun heq ↦ hi₀U (heq ▸ hi)
                have := h i hi
                by_cases hiS : i ∈ S₀
                · simpa [ext, hiS, Finset.mem_symmDiff, hne] using this
                · simpa [ext, hiS] using this
              · have hne : i ≠ i₀ := fun heq ↦ hi₀U (heq ▸ hi)
                have := h i hi
                by_cases hiS : i ∈ S₀
                · simpa [ext, hiS, Finset.mem_symmDiff, hne] using this
                · simpa [ext, hiS] using this
            have hpart :
                (∑ T ∈ S₀.powerset, monomial (ZMod 2) U (ext T)) =
                (∑ T ∈ S₀.powerset.filter (fun T ↦ i₀ ∈ T), monomial (ZMod 2) U (ext T)) +
                (∑ T ∈ S₀.powerset.filter (fun T ↦ i₀ ∉ T), monomial (ZMod 2) U (ext T)) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            have hbij :
                (∑ T ∈ S₀.powerset.filter (fun T ↦ i₀ ∈ T), monomial (ZMod 2) U (ext T)) =
                (∑ T ∈ S₀.powerset.filter (fun T ↦ i₀ ∉ T), monomial (ZMod 2) U (ext T)) := by
              apply Finset.sum_nbij (fun T ↦ symmDiff T {i₀})
              · intro T hT
                simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
                refine ⟨?_, by simp [Finset.mem_symmDiff, hT.2]⟩
                intro x hx
                rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
                rcases hx with ⟨hxT, _⟩ | ⟨rfl, _⟩
                · exact hT.1 hxT
                · exact hi₀S
              · intro T₁ _ T₂ _ h
                have := congrArg (fun A ↦ symmDiff A {i₀}) h
                simpa [symmDiff_assoc] using this
              · intro T hT
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
                refine ⟨symmDiff T {i₀}, ?_, by simp⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
                refine ⟨?_, by simp [Finset.mem_symmDiff, hT.2]⟩
                intro x hx
                rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
                rcases hx with ⟨hxT, _⟩ | ⟨rfl, _⟩
                · exact hT.1 hxT
                · exact hi₀S
              · intro T hT
                exact (hinv T (Finset.mem_filter.mp hT).1).symm
            rw [hpart, hbij]
            exact CharTwo.add_self_eq_zero _
          rw [hsum0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ S₀) h
    exact hS₀_coeff (hexpand.symm.trans hzero)
  choose z hz using hex
  let emb : ({i : Fin n // i ∈ outFinset} → Bool) → BitString n := fun y i ↦
    if h : i ∈ S₀ then z y ⟨i, h⟩ else y ⟨i, Finset.mem_compl.mpr h⟩
  have hemb_inj : Function.Injective emb := by
    intro y₁ y₂ h
    funext ⟨i, hi⟩
    have hiS : i ∉ S₀ := Finset.mem_compl.mp hi
    have := congrFun h i
    simpa [emb, hiS] using this
  have hsub : (Finset.univ.image emb) ⊆ Finset.univ.filter (fun x : BitString n ↦ f x ≠ 0) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz y⟩
  calc 2 ^ (n - r)
      ≤ 2 ^ (n - #S₀) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hS₀_le n)
    _ = Fintype.card ({i : Fin n // i ∈ outFinset} → Bool) := by
        simp [Fintype.card_pi, hout_card]
    _ = (Finset.univ.image emb).card := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
    _ ≤ #{x : BitString n | f x ≠ 0} := Finset.card_le_card hsub


/-- Directional derivative `(Δ_y f)(x) = f(x) + f(x + y)` over `𝔽₂`. -/
private def dirDeriv {n : ℕ} (y : BitString n) (f : BitString n → ZMod 2) :
    BitString n → ZMod 2 :=
  fun x ↦ f x + f (x + y)

private theorem monomial_add_eval {n : ℕ} (S : Finset (Fin n)) (x y : BitString n) :
    monomial (ZMod 2) S (x + y) =
      ∑ A ∈ S.powerset, monomial (ZMod 2) A x * monomial (ZMod 2) (S \ A) y := by
  classical
  simp only [monomial]
  have hcoord : ∀ i : Fin n,
      bitVal (ZMod 2) ((x + y) i) = bitVal (ZMod 2) (x i) + bitVal (ZMod 2) (y i) := by
    intro i; simp only [Pi.add_apply]; cases x i <;> cases y i <;> decide
  simp_rw [hcoord]
  exact Finset.prod_add (fun i ↦ bitVal (ZMod 2) (x i)) (fun i ↦ bitVal (ZMod 2) (y i)) S


/-- Taking a directional derivative lowers the degree by at least `1` (for `1 ≤ r`). -/
private theorem dirDeriv_mem_lowDegree {n r : ℕ} (hr : 1 ≤ r) (y : BitString n)
    {f : BitString n → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin n) r) :
    dirDeriv y f ∈ lowDegree (ZMod 2) (Fin n) (r - 1) := by
  classical
  have hf_eq : dirDeriv y f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ #S ≤ r),
        ∑ A ∈ S.powerset.erase S, (polyCoeff f S * monomial (ZMod 2) (S \ A) y) •
          monomial (ZMod 2) A := by
    funext x
    simp only [dirDeriv]
    conv_lhs => rw [eq_sum_polyCoeff_mul_monomial f]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun S : Finset (Fin n) ↦ #S ≤ r))
      (Finset.subset_univ _)]
    · apply Finset.sum_congr rfl
      intro S _
      rw [← mul_add, monomial_add_eval, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S),
        show S \ S = ∅ by simp, monomial_empty, Pi.one_apply, mul_one]
      have hcancel : monomial (ZMod 2) S x + monomial (ZMod 2) S x = 0 := by
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (monomial (ZMod 2) S x) with h | h <;>
          rw [h] <;> decide
      rw [← add_assoc, hcancel, zero_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _; ring
    · intro S _ hS
      have hgt : r < #S :=
        Nat.lt_of_not_ge fun h ↦ hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [(mem_lowDegree_iff_polyCoeff_eq_zero.mp hf) S hgt, zero_mul, zero_mul, add_zero]
  rw [hf_eq]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.sum_mem _ fun A hA ↦
    Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
  have hsub : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA), Finset.ne_of_mem_erase hA⟩
  have hlt := Finset.card_lt_card hsub
  have hSr := (Finset.mem_filter.mp hS).2
  omega

/-- Linear combination of `k` vectors `y : Fin k → BitString n` with binary weights `a`. -/
private def linComb {n k : ℕ} (y : Fin k → BitString n) (a : BitString k) : BitString n :=
  ∑ i : Fin k, if a i then y i else 0

/-- Partial prefix sum `∑_{i < j} a_i y_i`. -/
private def prefixLinComb {n k : ℕ} (y : Fin k → BitString n) (a : BitString k) (j : Fin k) :
    BitString n :=
  ∑ i ∈ Finset.univ.filter (· < j), if a i then y i else 0

/-- Telescoping reconstruction of `Δ_{∑ a_i y_i} f` purely from `(Δ_{y_i} f)_{i : Fin k}`. -/
private def reconDeriv {n k : ℕ} (y : Fin k → BitString n) (d : Fin k → BitString n → ZMod 2)
    (a : BitString k) (x : BitString n) : ZMod 2 :=
  ∑ j : Fin k, if a j then d j (x + prefixLinComb y a j) else 0

private theorem reconDeriv_eq_dirDeriv {n k : ℕ} (y : Fin k → BitString n)
    (f : BitString n → ZMod 2) (a : BitString k) (x : BitString n) :
    reconDeriv y (fun i ↦ dirDeriv (y i) f) a x = dirDeriv (linComb y a) f x := by
  classical
  -- Induct on m ≤ k for partial sum P m = ∑_{i < m} (if a i then y i else 0).
  let P : ℕ → BitString n := fun m ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
    if a i then y i else 0
  have hP0 : P 0 = 0 := by simp [P]
  have hPk : P k = linComb y a := by
    simp only [P, linComb]
    congr 1; ext i; simp
  have hPpref : ∀ j : Fin k, P j.val = prefixLinComb y a j := fun _ ↦ rfl
  have hstep : ∀ m (hm : m < k),
      P (m + 1) = P m + (if a ⟨m, hm⟩ then y ⟨m, hm⟩ else 0) := by
    intro m hm
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin k ↦ i.val < m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnot : (⟨m, hm⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.val < m) := by simp
    simp only [P, hfilt, Finset.sum_insert hnot]
    exact add_comm _ _
  have hind : ∀ m (hm : m ≤ k),
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m),
        (if a j then dirDeriv (y j) f (x + P j.val) else 0) =
      f x + f (x + P m) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, hP0, add_zero]
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f x) with h | h <;> rw [h] <;> decide
    | succ m ih =>
        intro hm
        have hlt : m < k := Nat.lt_of_succ_le hm
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨m, hlt⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by simp
        rw [hfilt, Finset.sum_insert hnot, ih (Nat.le_of_lt hlt), hstep m hlt]
        by_cases ham : a ⟨m, hlt⟩ = true
        · rw [ite_eq_left ham, ite_eq_left ham, dirDeriv]
          have hcancel : f (x + P m) + f (x + P m) = 0 := by
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f (x + P m)) with h | h <;>
              rw [h] <;> decide
          calc (f (x + P m) + f (x + P m + y ⟨m, hlt⟩)) + (f x + f (x + P m))
              = f x + f (x + P m + y ⟨m, hlt⟩) + (f (x + P m) + f (x + P m)) := by ring
            _ = f x + f (x + P m + y ⟨m, hlt⟩) := by rw [hcancel, add_zero]
            _ = f x + f (x + (P m + y ⟨m, hlt⟩)) := by rw [add_assoc]
        · rw [ite_eq_right ham, ite_eq_right ham, zero_add, add_zero]
  have hfull := hind k le_rfl
  have hall : (Finset.univ.filter fun j : Fin k ↦ j.val < k) = Finset.univ := by
    ext j; simp
  rw [hall, hPk] at hfull
  unfold reconDeriv dirDeriv
  simp_rw [← hPpref]
  exact hfull


/-! ### Pairwise-independent subspace majority and Chebyshev bound -/

/-- For any nonzero `a : BitString k`, `linComb y a` is uniform over `BitString n`. -/
private theorem sum_linComb_single {n k : ℕ} {a : BitString k} (ha : a ≠ 0)
    (φ : BitString n → ℝ) :
    ∑ y : Fin k → BitString n, φ (linComb y a) =
      ((2 ^ n) ^ (k - 1) : ℝ) * ∑ u : BitString n, φ u := by
  classical
  have hex : ∃ i : Fin k, a i = true := by
    by_contra h; push Not at h; apply ha; funext i
    exact Bool.eq_false_iff.mpr (h i)
  obtain ⟨i₀, hi₀⟩ := hex
  let restEquiv : (Fin k → BitString n) ≃
      ({i : Fin k // i ≠ i₀} → BitString n) × BitString n :=
    { toFun := fun y ↦ (fun j ↦ y j.val, y i₀)
      invFun := fun p i ↦ if h : i = i₀ then p.2 else p.1 ⟨i, h⟩
      left_inv := fun y ↦ by funext i; dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun ⟨r, v⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.property]) (by simp) }
  rw [Fintype.sum_equiv restEquiv _ (fun p ↦ φ (linComb (restEquiv.symm p) a)) (fun _ ↦ by simp)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : {i : Fin k // i ≠ i₀} → BitString n,
      ∑ v : BitString n, φ (linComb (restEquiv.symm (r, v)) a) = ∑ u : BitString n, φ u := by
    intro r
    -- Write linComb (restEquiv.symm (r, v)) a = v + c'
    let c' : BitString n := ∑ i ∈ Finset.univ.erase i₀,
      if a i then restEquiv.symm (r, 0) i else 0
    have hsplit : ∀ v : BitString n, linComb (restEquiv.symm (r, v)) a = v + c' := by
      intro v
      unfold linComb
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [restEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, hi₀, ↓reduceIte]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [restEquiv, hne]
    simp_rw [hsplit]
    exact Fintype.sum_equiv (Equiv.addRight c') _ _ fun _ ↦ rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hcard : Fintype.card ({i : Fin k // i ≠ i₀} → BitString n) = (2 ^ n) ^ (k - 1) := by
    rw [Fintype.card_fun, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hsub : Fintype.card {i : Fin k // i ≠ i₀} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hsub]
  exact_mod_cast hcard

/-- For any distinct nonzero `a, b : BitString k`, `(linComb y a, linComb y b)` is uniform over
`BitString n × BitString n`. -/
private theorem sum_linComb_pair {n k : ℕ} {a b : BitString k}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (φ ψ : BitString n → ℝ) :
    ∑ y : Fin k → BitString n, φ (linComb y a) * ψ (linComb y b) =
      ((2 ^ n) ^ (k - 2) : ℝ) * (∑ u : BitString n, φ u) * (∑ v : BitString n, ψ v) := by
  classical
  -- Find two distinct coordinates i₀ ≠ j₀ where one of a, b is (true, _) and the other is (false,
  -- true).
  have hpair : ∀ (p q : BitString k) (φ' ψ' : BitString n → ℝ),
      (∃ i₀ j₀ : Fin k, i₀ ≠ j₀ ∧ p i₀ = true ∧ q i₀ = false ∧ q j₀ = true) →
      ∑ y : Fin k → BitString n, φ' (linComb y p) * ψ' (linComb y q) =
        ((2 ^ n) ^ (k - 2) : ℝ) * (∑ u : BitString n, φ' u) * (∑ v : BitString n, ψ' v) := by
    intro p q φ' ψ' ⟨i₀, j₀, hij, hpi, hqi, hqj⟩
    let S : Finset (Fin k) := {i₀, j₀}
    let splitEquiv : (Fin k → BitString n) ≃
        ({i : Fin k // i ∉ S} → BitString n) × (BitString n × BitString n) :=
      { toFun := fun y ↦ (fun t ↦ y t.val, (y i₀, y j₀))
        invFun := fun z i ↦
          if hi : i = i₀ then z.2.1
          else if hj : i = j₀ then z.2.2
          else z.1 ⟨i, by simp [S, hi, hj]⟩
        left_inv := fun y ↦ by
          funext i; dsimp only; split_ifs with h1 h2
          · simp [h1]
          · simp [h2]
          · rfl
        right_inv := fun ⟨r, u, v⟩ ↦ by
          apply Prod.ext
          · funext t
            have ht := t.property
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
            simp [ht.1, ht.2]
          · apply Prod.ext
            · simp
            · simp [hij.symm] }
    rw [Fintype.sum_equiv splitEquiv _
      (fun z ↦ φ' (linComb (splitEquiv.symm z) p) * ψ' (linComb (splitEquiv.symm z) q))
      (fun _ ↦ by simp)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ r : {i : Fin k // i ∉ S} → BitString n,
        ∑ uv : BitString n × BitString n,
          φ' (linComb (splitEquiv.symm (r, uv)) p) * ψ' (linComb (splitEquiv.symm (r, uv)) q) =
        (∑ u : BitString n, φ' u) * (∑ v : BitString n, ψ' v) := by
      intro r
      let cp : BitString n := ∑ i ∈ Finset.univ \ S, if p i then splitEquiv.symm (r, 0, 0) i else 0
      let cq : BitString n := ∑ i ∈ Finset.univ \ S, if q i then splitEquiv.symm (r, 0, 0) i else 0
      have hlin_p : ∀ u v : BitString n,
          linComb (splitEquiv.symm (r, u, v)) p = u + (if p j₀ then v else 0) + cp := by
        intro u v
        unfold linComb
        have hpart : (Finset.univ : Finset (Fin k)) = S ∪ (Finset.univ \ S) := by
          ext i; simp
        rw [hpart, Finset.sum_union disjoint_sdiff_self_right, Finset.sum_pair hij]
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, hij.symm, ↓reduceDIte, hpi, ↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
        simp [splitEquiv, hiS.1, hiS.2]
      have hlin_q : ∀ u v : BitString n,
          linComb (splitEquiv.symm (r, u, v)) q = v + cq := by
        intro u v
        unfold linComb
        have hpart : (Finset.univ : Finset (Fin k)) = S ∪ (Finset.univ \ S) := by
          ext i; simp
        rw [hpart, Finset.sum_union disjoint_sdiff_self_right, Finset.sum_pair hij]
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, hij.symm, ↓reduceDIte, hqi, hqj,
          Bool.false_eq_true, ↓reduceIte, zero_add]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
        simp [splitEquiv, hiS.1, hiS.2]
      rw [Fintype.sum_prod_type_right]
      simp_rw [hlin_p, hlin_q, ← Finset.sum_mul]
      have hinner_u : ∀ v : BitString n,
          ∑ u : BitString n, φ' (u + (if p j₀ then v else 0) + cp) = ∑ u : BitString n, φ' u := by
        intro v
        have hshift : ∀ u : BitString n,
            u + (if p j₀ then v else 0) + cp = u + ((if p j₀ then v else 0) + cp) :=
              fun _ ↦ add_assoc _ _ _
        simp_rw [hshift]
        exact Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ ↦ rfl
      simp_rw [hinner_u, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight cq) _ _ fun _ ↦ rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    congr 2
    have hcard : Fintype.card ({i : Fin k // i ∉ S} → BitString n) = (2 ^ n) ^ (k - 2) := by
      rw [Fintype.card_fun, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hS2 : #S = 2 := Finset.card_pair hij
      have hsub : Fintype.card {i : Fin k // i ∉ S} = k - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hS2, Fintype.card_fin]
      rw [hsub]
    exact_mod_cast hcard
  -- Either ∃ i, a i = true ∧ b i = false, or ∃ i, b i = true ∧ a i = false.
  by_cases h1 : ∃ i : Fin k, a i = true ∧ b i = false
  · obtain ⟨i₀, hai, hbi⟩ := h1
    have h2 : ∃ j₀ : Fin k, b j₀ = true := by
      by_contra h; push Not at h; apply hb; funext j; exact Bool.eq_false_iff.mpr (h j)
    obtain ⟨j₀, hbj⟩ := h2
    have hij : i₀ ≠ j₀ := fun h ↦ by rw [h, hbj] at hbi; exact Bool.noConfusion hbi
    exact hpair a b φ ψ ⟨i₀, j₀, hij, hai, hbi, hbj⟩
  · push Not at h1
    have h2 : ∃ i₀ : Fin k, b i₀ = true ∧ a i₀ = false := by
      by_contra h; push Not at h; apply hab; funext i
      cases hai : a i <;> cases hbi : b i
      · rfl
      · exact absurd (h i hbi) (by simp [hai])
      · exact absurd (h1 i hai) (by simp [hbi])
      · rfl
    obtain ⟨i₀, hbi, hai⟩ := h2
    have h3 : ∃ j₀ : Fin k, a j₀ = true := by
      by_contra h; push Not at h; apply ha; funext j; exact Bool.eq_false_iff.mpr (h j)
    obtain ⟨j₀, haj⟩ := h3
    have hij : i₀ ≠ j₀ := fun h ↦ by rw [h, haj] at hai; exact Bool.noConfusion hai
    have hres := hpair b a ψ φ ⟨i₀, j₀, hij, hbi, hai, haj⟩
    calc ∑ y : Fin k → BitString n, φ (linComb y a) * ψ (linComb y b)
        = ∑ y : Fin k → BitString n, ψ (linComb y b) * φ (linComb y a) := by
            apply Finset.sum_congr rfl; intro y _; ring
      _ = ((2 ^ n) ^ (k - 2) : ℝ) * (∑ v : BitString n, ψ v) * (∑ u : BitString n, φ u) := hres
      _ = ((2 ^ n) ^ (k - 2) : ℝ) * (∑ u : BitString n, φ u) * (∑ v : BitString n, ψ v) := by ring

/-- Subspace majority estimator: given directions `y : Fin k → BitString n` and derivative functions
`d : Fin k → BitString n → ZMod 2`, output the majority of `reconDeriv y d a x` over all nonzero
`a : BitString k`. -/
private noncomputable def subspaceMaj {n k : ℕ} (y : Fin k → BitString n)
    (d : Fin k → BitString n → ZMod 2) (x : BitString n) : ZMod 2 :=
  if 2 * #{a ∈ (Finset.univ : Finset (BitString k)).erase 0 | reconDeriv y d a x = 1} ≥ 2 ^ k - 1
  then 1 else 0

/-- Chebyshev error bound for `subspaceMaj`: if `f : BitString n → ZMod 2` has bias
`δ = 1 - 2 * hammingNorm f / 2^n > 0` and `k ≥ 2`, then for every `x : BitString n`, the
fraction of `y : Fin k → BitString n` for which `subspaceMaj y (Δ_y f) x ≠ f x` is at most
`1 / ((2^k - 1) * δ^2)`. -/
private theorem subspaceMaj_err_le {n k : ℕ} (hk : 2 ≤ k) (f : BitString n → ZMod 2) {δ : ℝ}
    (hδ : 0 < δ) (hwt : 2 * (hammingNorm f : ℝ) ≤ (1 - δ) * (2 ^ n : ℝ)) (x : BitString n) :
    (#{y : Fin k → BitString n | subspaceMaj y (fun i ↦ dirDeriv (y i) f) x ≠ f x} : ℝ) /
        ((2 ^ n : ℝ) ^ k) ≤
      1 / (((2 ^ k - 1 : ℕ) : ℝ) * δ ^ 2) := by
  classical
  set A : Finset (BitString k) := (Finset.univ : Finset (BitString k)).erase 0
  have hA_card : #A = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    have : 1 ≤ #A := by
      rw [hA_card]; have : 4 ≤ 2 ^ k :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk); omega
    exact_mod_cast this
  set M : ℝ := (#A : ℝ)
  set p : ℝ := (hammingNorm f : ℝ) / (2 ^ n : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ (1 - δ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hp_le1 : p ≤ 1 := by linarith
  -- Define indicator ψ(u) = 1 if f(x + u) ≠ 0 else 0, and S(y) = ∑_{a ∈ A} ψ(linComb y a).
  let ψ : BitString n → ℝ := fun u ↦ if f (x + u) ≠ 0 then 1 else 0
  have hψ_sum : ∑ u : BitString n, ψ u = p * (2 ^ n : ℝ) := by
    have h1 : ∑ u : BitString n, ψ u = (hammingNorm f : ℝ) := by
      simp only [ψ]
      rw [Fintype.sum_equiv (Equiv.addLeft x)
        (fun u ↦ if f (x + u) ≠ 0 then (1 : ℝ) else 0)
        (fun z ↦ if f z ≠ 0 then (1 : ℝ) else 0)
        (fun _ ↦ rfl)]
      rw [Finset.sum_boole, hammingNorm]
    rw [h1, div_mul_cancel₀ _ (by positivity)]
  have hψ_sq_sum : ∑ u : BitString n, (ψ u - p) ^ 2 = p * (1 - p) * (2 ^ n : ℝ) := by
    have hterm : ∀ u : BitString n, (ψ u - p) ^ 2 = (1 - 2 * p) * ψ u + p ^ 2 := by
      intro u; simp only [ψ]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hψ_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hψ_cent : ∑ u : BitString n, (ψ u - p) = 0 := by
    rw [Finset.sum_sub_distrib, hψ_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  -- Compute ∑_y (S(y) - M * p)^2 = (2^n)^k * M * p * (1 - p) using pairwise independence!
  let Z : (Fin k → BitString n) → ℝ := fun y ↦ ∑ a ∈ A, (ψ (linComb y a) - p)
  have hvar : ∑ y : Fin k → BitString n, (Z y) ^ 2 =
      (2 ^ n : ℝ) ^ k * M * p * (1 - p) := by
    have hsq : ∀ y, (Z y) ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, (ψ (linComb y a) - p) * (ψ (linComb y b) - p) := by
      intro y; simp only [Z, sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∑ a ∈ A, ∑ y : Fin k → BitString n,
        ∑ b ∈ A, (ψ (linComb y a) - p) * (ψ (linComb y b) - p) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ y : Fin k → BitString n,
          (ψ (linComb y a) - p) * (ψ (linComb y b) - p) := by
      apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    rw [hswap]
    have hdiag : ∀ a ∈ A,
        ∑ b ∈ A, ∑ y : Fin k → BitString n, (ψ (linComb y a) - p) * (ψ (linComb y b) - p) =
        (2 ^ n : ℝ) ^ k * p * (1 - p) := by
      intro a ha
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      rw [Finset.sum_eq_single a]
      · simp_rw [← sq]
        rw [sum_linComb_single ha0 (fun u ↦ (ψ u - p) ^ 2), hψ_sq_sum]
        have hpow : ((2 ^ n : ℝ) ^ (k - 1)) * (2 ^ n : ℝ) = (2 ^ n : ℝ) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        calc ((2 ^ n : ℝ) ^ (k - 1)) * (p * (1 - p) * (2 ^ n : ℝ))
            = (((2 ^ n : ℝ) ^ (k - 1)) * (2 ^ n : ℝ)) * p * (1 - p) := by ring
          _ = (2 ^ n : ℝ) ^ k * p * (1 - p) := by rw [hpow]
      · intro b hb hba
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
        rw [sum_linComb_pair ha0 hb0 (Ne.symm hba) (fun u ↦ ψ u - p) (fun u ↦ ψ u - p),
          hψ_cent, mul_zero]
      · intro h; exact absurd ha h
    rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
    simp only [M]; ring
  -- Whenever subspaceMaj y (Δ_y f) x ≠ f x, we have Z y ≥ M * δ / 2 (hence (Z y)^2 ≥ M^2 * δ^2 /
  -- 4).
  have herr_imp : ∀ y : Fin k → BitString n,
      subspaceMaj y (fun i ↦ dirDeriv (y i) f) x ≠ f x →
      M * δ / 2 ≤ Z y := by
    intro y hne
    -- Count how many a ∈ A have f(x + linComb y a) ≠ 0:
    have hcount_eq : ∑ a ∈ A, ψ (linComb y a) =
        (#{a ∈ A | f (x + linComb y a) ≠ 0} : ℝ) := by
      simp only [ψ, Finset.sum_boole]
    have hrecon : ∀ a ∈ A, reconDeriv y (fun i ↦ dirDeriv (y i) f) a x =
      f x + f (x + linComb y a) :=
      fun a _ ↦ reconDeriv_eq_dirDeriv y f a x
    have hbad_ge : M / 2 ≤ ∑ a ∈ A, ψ (linComb y a) := by
      rw [hcount_eq]
      -- Case split on f x = 0 vs f x = 1!
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f x) with hfx | hfx
      · -- f x = 0, so subspaceMaj = 1, meaning 2 * #{a ∈ A | f(x + linComb y a) = 1} ≥ #A!
        have hmaj : 2 * #{a ∈ A | reconDeriv y (fun i ↦ dirDeriv (y i) f) a x = 1} ≥ 2 ^ k - 1 := by
          unfold subspaceMaj at hne
          rw [hfx] at hne
          by_contra hlt
          rw [ite_eq_right hlt] at hne
          exact hne rfl
        have hfilt_eq : A.filter (fun a ↦ reconDeriv y (fun i ↦ dirDeriv (y i) f) a x = 1) =
            A.filter (fun a ↦ f (x + linComb y a) ≠ 0) := by
          ext a
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨ha, h⟩ <;> refine ⟨ha, ?_⟩
          · rw [hrecon a ha, hfx, zero_add] at h; rw [h]; exact one_ne_zero
          · rw [hrecon a ha, hfx, zero_add]
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f (x + linComb y a)) with hv | hv <;>
              simp_all
        rw [hfilt_eq, ← hA_card] at hmaj
        have hr : (M : ℝ) ≤ 2 * (#{a ∈ A | f (x + linComb y a) ≠ 0} : ℝ) := by
          simp only [M]; exact_mod_cast hmaj
        linarith
      · -- f x = 1, so subspaceMaj = 0, meaning 2 * #{a ∈ A | f(x + linComb y a) = 0} < #A!
        have hmaj : ¬ 2 * #{a ∈ A | reconDeriv y (fun i ↦ dirDeriv (y i) f) a x =
          1} ≥ 2 ^ k - 1 := by
          unfold subspaceMaj at hne
          rw [hfx] at hne
          intro hge
          rw [ite_eq_left hge] at hne
          exact hne rfl
        have hfilt_eq : A.filter (fun a ↦ reconDeriv y (fun i ↦ dirDeriv (y i) f) a x = 1) =
            A.filter (fun a ↦ f (x + linComb y a) = 0) := by
          ext a
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨ha, h⟩ <;> refine ⟨ha, ?_⟩
          · rw [hrecon a ha, hfx] at h
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f (x + linComb y a)) with hv | hv <;>
              simp_all
          · rw [hrecon a ha, hfx, h, add_zero]
        rw [hfilt_eq, ← hA_card] at hmaj
        have hcomp := Finset.card_filter_add_card_filter_not (s := A)
          (p := fun a ↦ f (x + linComb y a) = 0)
        change #{a ∈ A | f (x + linComb y a) = 0} + #{a ∈ A | f (x + linComb y a) ≠ 0} = #A at hcomp
        have hge_nat : #A ≤ 2 * #{a ∈ A | f (x + linComb y a) ≠ 0} := by omega
        have hr : M ≤ 2 * (#{a ∈ A | f (x + linComb y a) ≠ 0} : ℝ) := by
          simp only [M]; exact_mod_cast hge_nat
        linarith
    have hZ_eq : Z y = (∑ a ∈ A, ψ (linComb y a)) - M * p := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, M]
    rw [hZ_eq]
    nlinarith
  -- Chebyshev: #Err * (M * δ / 2)^2 ≤ ∑ (Z y)^2 = (2^n)^k * M * p * (1 - p) ≤ (2^n)^k * M / 4.
  set Err := Finset.univ.filter fun y : Fin k → BitString n ↦
    subspaceMaj y (fun i ↦ dirDeriv (y i) f) x ≠ f x
  have hcheb : (#Err : ℝ) * (M * δ / 2) ^ 2 ≤ (2 ^ n : ℝ) ^ k * M / 4 := by
    calc (#Err : ℝ) * (M * δ / 2) ^ 2
        = ∑ _y ∈ Err, (M * δ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Err, (Z y) ^ 2 := by
          apply Finset.sum_le_sum
          intro y hy
          exact pow_le_pow_left₀ (by positivity) (herr_imp y (Finset.mem_filter.mp hy).2) 2
      _ ≤ ∑ y : Fin k → BitString n, (Z y) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (2 ^ n : ℝ) ^ k * M * p * (1 - p) := hvar
      _ ≤ (2 ^ n : ℝ) ^ k * M / 4 := by
          have hp_prod : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
          have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ) ^ k * M := by positivity
          nlinarith
  have hM_eq : (((2 ^ k - 1 : ℕ) : ℝ)) = M := by simp only [M, hA_card]
  rw [hM_eq, div_le_div_iff₀ (by positivity) (mul_pos hA_pos (sq_pos_of_pos hδ))]
  nlinarith

/-! ### Consequence 1: Single-subspace (`t = 1`) biased-polynomial counting bound -/


private noncomputable def ampMaj {n t k : ℕ} (y : Fin t → Fin k → BitString n)
    (d : Fin t → Fin k → BitString n → ZMod 2) (x : BitString n) : ZMod 2 :=
  if 2 * #{j : Fin t | subspaceMaj (y j) (d j) x = 1} ≥ t then 1 else 0

/-- If `t` independent trials on a finite space `Ω` each fail on at most `1/16` of `Ω`, then the
fraction of `t`-tuples where at least `⌈t / 2⌉` trials fail is at most `2^(-t)`. -/
private theorem amp_failure_prob_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {t : ℕ}
    (E : Finset Ω) (hE : 16 * #E ≤ Fintype.card Ω) :
    (#{y : Fin t → Ω | t ≤ 2 * #{j : Fin t | y j ∈ E}} : ℝ) / ((Fintype.card Ω : ℝ) ^ t) ≤
      (2 : ℝ) ^ (-(t : ℝ)) := by
  set m := (t + 1) / 2
  have h2m : t ≤ 2 * m := by omega
  -- Every bad y has some subset J ⊆ Fin t of size m where ∀ j ∈ J, y j ∈ E.
  have hsub : (Finset.univ.filter fun y : Fin t → Ω ↦ t ≤ 2 * #{j : Fin t | y j ∈ E}) ⊆
      (Finset.powersetCard m (Finset.univ : Finset (Fin t))).biUnion fun J ↦
        Finset.univ.filter fun y : Fin t → Ω ↦ ∀ j ∈ J, y j ∈ E := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hm_le : m ≤ #{j : Fin t | y j ∈ E} := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hm_le
    rw [Finset.mem_biUnion]
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ (Finset.mem_filter.mp (hJsub hj)).2⟩
  -- For each J of size m, #{y | ∀ j ∈ J, y j ∈ E} = (#E)^m * |Ω|^(t - m).
  have hJ_card : ∀ J : Finset (Fin t), #J = m →
      #{y : Fin t → Ω | ∀ j ∈ J, y j ∈ E} = (#E) ^ m * (Fintype.card Ω) ^ (t - m) := by
    intro J hJm
    have hbij : #{y : Fin t → Ω | ∀ j ∈ J, y j ∈ E} =
        Fintype.card ((J → E) × ({j : Fin t // j ∉ J} → Ω)) := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨y, hy⟩ ↦
            (fun j ↦ ⟨y j.val, (Finset.mem_filter.mp hy).2 j.val j.property⟩,
             fun j ↦ y j.val)
          invFun := fun ⟨a, b⟩ ↦
            ⟨fun j ↦ if h : j ∈ J then (a ⟨j, h⟩).val else b ⟨j, h⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by
               simp only [hj, ↓reduceDIte]
               exact (a ⟨j, hj⟩).property⟩⟩
          left_inv := fun ⟨y, _⟩ ↦ by
            apply Subtype.ext; funext j; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨a, b⟩ ↦ by
            apply Prod.ext <;> funext j <;> simp [j.property] }
    rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, hJm, Fintype.card_subtype_compl, Fintype.card_coe, hJm, Fintype.card_fin]
  have hcard_le : #{y : Fin t → Ω | t ≤ 2 * #{j : Fin t | y j ∈ E}} ≤
      t.choose m * ((#E) ^ m * (Fintype.card Ω) ^ (t - m)) := by
    calc #{y : Fin t → Ω | t ≤ 2 * #{j : Fin t | y j ∈ E}}
        ≤ #((Finset.powersetCard m (Finset.univ : Finset (Fin t))).biUnion fun J ↦
            Finset.univ.filter fun y : Fin t → Ω ↦ ∀ j ∈ J, y j ∈ E) := Finset.card_le_card hsub
      _ ≤ ∑ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin t)),
            #{y : Fin t → Ω | ∀ j ∈ J, y j ∈ E} := Finset.card_biUnion_le
      _ = ∑ _J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin t)),
            (#E) ^ m * (Fintype.card Ω) ^ (t - m) := by
          apply Finset.sum_congr rfl
          intro J hJ; exact hJ_card J (Finset.mem_powersetCard.mp hJ).2
      _ = t.choose m * ((#E) ^ m * (Fintype.card Ω) ^ (t - m)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have h16m : 16 ^ m * (#E) ^ m ≤ (Fintype.card Ω) ^ m := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hE m
  have hchoose : t.choose m ≤ 2 ^ t := by
    calc t.choose m ≤ ∑ i ∈ Finset.range (t + 1), t.choose i := by
          by_cases hmt : m ≤ t
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hmt))
          · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmt)]; exact Nat.zero_le _
      _ = 2 ^ t := Nat.sum_range_choose t
  have hpow_split : (Fintype.card Ω) ^ m * (Fintype.card Ω) ^ (t - m) = (Fintype.card Ω) ^ t := by
    by_cases hmt : m ≤ t
    · rw [← pow_add, Nat.add_sub_of_le hmt]
    · have ht0 : t = 0 := by omega
      subst ht0; simp [m]
  have hnat_bound : 2 ^ t * #{y : Fin t → Ω | t ≤ 2 * #{j : Fin t | y j ∈ E}} ≤
      (Fintype.card Ω) ^ t := by
    have h4m : 2 ^ t * 2 ^ t ≤ 16 ^ m := by
      calc 2 ^ t * 2 ^ t = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
        _ ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 16 ^ m := by rw [pow_mul]; norm_num
    calc 2 ^ t * #{y : Fin t → Ω | t ≤ 2 * #{j : Fin t | y j ∈ E}}
        ≤ 2 ^ t * (t.choose m * ((#E) ^ m * (Fintype.card Ω) ^ (t - m))) :=
          Nat.mul_le_mul_left _ hcard_le
      _ ≤ 2 ^ t * (2 ^ t * ((#E) ^ m * (Fintype.card Ω) ^ (t - m))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hchoose)
      _ = (2 ^ t * 2 ^ t) * (#E) ^ m * (Fintype.card Ω) ^ (t - m) := by ring
      _ ≤ 16 ^ m * (#E) ^ m * (Fintype.card Ω) ^ (t - m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4m)
      _ ≤ (Fintype.card Ω) ^ m * (Fintype.card Ω) ^ (t - m) := Nat.mul_le_mul_right _ h16m
      _ = (Fintype.card Ω) ^ t := hpow_split
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hr_bound : (2 : ℝ) ^ t * (#{y : Fin t → Ω | t ≤ 2 * #{j : Fin t | y j ∈ E}} : ℝ) ≤
      (Fintype.card Ω : ℝ) ^ t := by exact_mod_cast hnat_bound
  rw [div_le_iff₀ (pow_pos hΩ_pos t), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- Amplified biased-polynomial counting bound: for `1 ≤ r < n` and `δ ∈ (0, 1]`,
`#{f ∈ RM(n, r) | 2 * hammingNorm f ≤ (1 - δ) * 2^n} ≤ 2 * 2 ^ ((r + 3) * k * chooseSum n (r - 1))`
where `k = ⌈2 * log₂(1 / δ)⌉₊ + 5`. -/
theorem card_reedMuller_biased_amplified {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let k := Nat.ceil (2 * Real.logb 2 (1 / δ)) + 5
    (Nat.card {f : lowDegree (ZMod 2) (Fin n) r //
        2 * (hammingNorm f.val : ℝ) ≤ (1 - δ) * (2 ^ n : ℝ)} : ℝ) ≤
      2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ) := by
  classical
  intro k
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set t := r + 3
  set A := Finset.univ.filter fun f : lowDegree (ZMod 2) (Fin n) r ↦
    2 * (hammingNorm f.val : ℝ) ≤ (1 - δ) * (2 ^ n : ℝ)
  have hk_ge2 : 2 ≤ k := by omega
  have hM_ge16 : (16 : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) * δ ^ 2 := by
    have hceil : 2 * Real.logb 2 (1 / δ) ≤ (Nat.ceil (2 * Real.logb 2 (1 / δ)) : ℝ) :=
      Nat.le_ceil _
    have h2k : (32 : ℝ) / δ ^ 2 ≤ (2 : ℝ) ^ k := by
      calc (32 : ℝ) / δ ^ 2
          = (2 : ℝ) ^ (5 : ℝ) * ((1 / δ) ^ 2) := by
              rw [show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]; ring
        _ = (2 : ℝ) ^ (5 : ℝ) * ((2 : ℝ) ^ Real.logb 2 (1 / δ)) ^ 2 := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
        _ = (2 : ℝ) ^ (5 + 2 * Real.logb 2 (1 / δ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 (1 / δ)) 2,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (k : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            simp only [k]; push_cast; linarith
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hsub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub hpow_ge]; push_cast; rfl
    rw [hsub]
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    have hmul : (32 : ℝ) ≤ (2 : ℝ) ^ k * δ ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hδ0)] at h2k
    nlinarith
  -- For each f ∈ A and x : BitString n, the failure prob of ampMaj is ≤ 2^(-t) = 2^(-r-3).
  set Ω := Fin k → BitString n
  have hΩ_card : Fintype.card Ω = (2 ^ n) ^ k := by
    simp [Ω, Fintype.card_pi]
  have hgood_y : ∀ f ∈ A,
      (Fintype.card Ω) ^ t ≤ 2 * #{Y : Fin t → Ω |
        2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)} := by
    intro f hf
    have hf_wt := (Finset.mem_filter.mp hf).2
    have hexp : ∑ Y : Fin t → Ω,
        (hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val : ℝ) ≤
        ((Fintype.card Ω : ℝ) ^ t) * (2 ^ (n - r) : ℝ) / 8 := by
      simp_rw [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      rw [Finset.sum_comm]
      have hx_err : ∀ x : BitString n,
          (#{Y : Fin t → Ω | ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val) x ≠ f.val x} : ℝ) ≤
          ((Fintype.card Ω : ℝ) ^ t) * (2 : ℝ) ^ (-(t : ℝ)) := by
        intro x
        let E : Finset Ω :=
          Finset.univ.filter fun ω ↦ subspaceMaj ω (fun i ↦ dirDeriv (ω i) f.val) x ≠ f.val x
        have hE16 : 16 * #E ≤ Fintype.card Ω := by
          have hch := subspaceMaj_err_le hk_ge2 f.val hδ0 hf_wt x
          have h1 : 1 / (((2 ^ k - 1 : ℕ) : ℝ) * δ ^ 2) ≤ 1 / 16 := by
            rw [one_div_le_one_div (by positivity) (by norm_num)]; exact hM_ge16
          have h2 := hch.trans h1
          rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h2
          have h2' : 16 * (#E : ℝ) ≤ (Fintype.card Ω : ℝ) := by
            rw [hΩ_card]; push_cast; linarith
          exact_mod_cast h2'
        have hamp := amp_failure_prob_le (t := t) E hE16
        have hsub_Y : (Finset.univ.filter fun Y : Fin t → Ω ↦
              ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val) x ≠ f.val x) ⊆
            Finset.univ.filter (fun Y : Fin t → Ω ↦ t ≤ 2 * #{j : Fin t | Y j ∈ E}) := by
          intro Y hY
          rw [Finset.mem_filter] at hY ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hne := hY.2
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f.val x) with hfx | hfx
          · have hge : t ≤ 2 * #{j : Fin t | subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x =
            1} := by
              unfold ampMaj at hne; rw [hfx] at hne
              by_contra hlt; rw [ite_eq_right hlt] at hne; exact hne rfl
            have hfeq : (Finset.univ.filter fun j : Fin t ↦
                subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x = 1) =
                Finset.univ.filter fun j : Fin t ↦ Y j ∈ E := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, hfx]
              rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1)
                (subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x) with h | h <;>
                rw [h] <;> decide
            rwa [← hfeq]
          · have hlt : ¬ t ≤ 2 * #{j : Fin t | subspaceMaj (Y j) (fun i ↦
            dirDeriv (Y j i) f.val) x =
            1} := by
              unfold ampMaj at hne; rw [hfx] at hne
              intro hge; rw [ite_eq_left hge] at hne; exact hne rfl
            have hfeq : (Finset.univ.filter fun j : Fin t ↦
                subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x ≠ 1) =
                Finset.univ.filter fun j : Fin t ↦ Y j ∈ E := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, hfx]
            have hpart := Finset.card_filter_add_card_filter_not (s :=
              (Finset.univ : Finset (Fin t)))
              (p := fun j ↦ subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x = 1)
            rw [Finset.card_univ, Fintype.card_fin] at hpart
            change #{j : Fin t | subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x = 1} +
              #{j : Fin t | subspaceMaj (Y j) (fun i ↦ dirDeriv (Y j i) f.val) x ≠ 1} = t at hpart
            rw [← hfeq]; omega
        have hle_c : (#{Y : Fin t → Ω | ampMaj Y (fun j i ↦
          dirDeriv (Y j i) f.val) x ≠ f.val x} : ℝ) ≤
            (#{Y : Fin t → Ω | t ≤ 2 * #{j : Fin t | Y j ∈ E}} : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_Y
        rw [div_le_iff₀ (by positivity)] at hamp
        exact hle_c.trans (hamp.trans_eq (mul_comm _ _))
      calc ∑ x : BitString n, ∑ Y : Fin t → Ω,
              (if ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val) x ≠ f.val x then (1 : ℝ) else 0)
          = ∑ x : BitString n,
              (#{Y : Fin t → Ω | ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val) x ≠ f.val x} : ℝ) := by
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_boole]
        _ ≤ ∑ _x : BitString n, ((Fintype.card Ω : ℝ) ^ t) * (2 : ℝ) ^ (-(t : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hx_err x
        _ = (2 ^ n : ℝ) * (((Fintype.card Ω : ℝ) ^ t) * (2 : ℝ) ^ (-(t : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
              Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat]
        _ = ((Fintype.card Ω : ℝ) ^ t) * (2 ^ (n - r) : ℝ) / 8 := by
            have hpow : (2 ^ n : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) = (2 ^ (n - r) : ℝ) / 8 := by
              rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 (n - r),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
                ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
              congr 1
              have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (le_of_lt hrn)
              simp only [t]; push_cast; linarith
            calc (2 ^ n : ℝ) * (((Fintype.card Ω : ℝ) ^ t) * (2 : ℝ) ^ (-(t : ℝ)))
                = ((Fintype.card Ω : ℝ) ^ t) * ((2 ^ n : ℝ) * (2 : ℝ) ^ (-(t : ℝ))) := by ring
              _ = ((Fintype.card Ω : ℝ) ^ t) * ((2 ^ (n - r) : ℝ) / 8) := by rw [hpow]
              _ = ((Fintype.card Ω : ℝ) ^ t) * (2 ^ (n - r) : ℝ) / 8 := by ring
    set bad := Finset.univ.filter fun Y : Fin t → Ω ↦
      ¬ 2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)
    have hbad_le : 2 * (#bad : ℝ) ≤ (Fintype.card Ω : ℝ) ^ t := by
      have h1 : (#bad : ℝ) * ((2 ^ (n - r) : ℝ) / 2) ≤
          ((Fintype.card Ω : ℝ) ^ t) * (2 ^ (n - r) : ℝ) / 8 := by
        calc (#bad : ℝ) * ((2 ^ (n - r) : ℝ) / 2)
            = ∑ _Y ∈ bad, ((2 ^ (n - r) : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ Y ∈ bad, (hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val : ℝ) := by
              apply Finset.sum_le_sum
              intro Y hY
              have hge : 2 ^ (n - r) ≤
                2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val :=
                Nat.le_of_not_lt (Finset.mem_filter.mp hY).2
              have hr : (2 ^ (n - r) : ℝ) ≤
                2 * (hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val : ℝ) := by
                exact_mod_cast hge
              linarith
          _ ≤ ∑ Y : Fin t → Ω, (hammingDist (ampMaj Y (fun j i ↦
            dirDeriv (Y j i) f.val)) f.val : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ ≤ ((Fintype.card Ω : ℝ) ^ t) * (2 ^ (n - r) : ℝ) / 8 := hexp
      have hpos : (0 : ℝ) < (2 ^ (n - r) : ℝ) := by positivity
      nlinarith
    have hbad_nat : 2 * #bad ≤ (Fintype.card Ω) ^ t := by exact_mod_cast hbad_le
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t → Ω)))
      (p := fun Y ↦ 2 * hammingDist (ampMaj Y (fun j i ↦
        dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r))
    have htot : #(Finset.univ : Finset (Fin t → Ω)) = (Fintype.card Ω) ^ t := by
      simp
    rw [htot] at hpart
    change #{Y : Fin t → Ω |
        2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)} +
      #bad = (Fintype.card Ω) ^ t at hpart
    omega
  -- Average over Y to find Y₀ working for at least #A / 2 polynomials in A.
  have hex_Y : ∃ Y₀ : Fin t → Ω,
      #A ≤ 2 * #{f ∈ A |
        2 * hammingDist (ampMaj Y₀ (fun j i ↦ dirDeriv (Y₀ j i) f.val)) f.val < 2 ^ (n - r)} := by
    have havg : (Fintype.card Ω) ^ t * #A ≤
        ∑ Y : Fin t → Ω, 2 * #{f ∈ A |
          2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)} := by
      calc (Fintype.card Ω) ^ t * #A
          = ∑ _f ∈ A, (Fintype.card Ω) ^ t := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ f ∈ A, 2 * #{Y : Fin t → Ω |
              2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)} :=
            Finset.sum_le_sum hgood_y
        _ = 2 * ∑ f ∈ A, ∑ Y : Fin t → Ω,
              if 2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)
              then 1 else 0 := by
            rw [← Finset.mul_sum]; congr 1
            apply Finset.sum_congr rfl; intro f _; rw [Finset.card_filter]
        _ = 2 * ∑ Y : Fin t → Ω, ∑ f ∈ A,
              if 2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)
              then 1 else 0 := by rw [Finset.sum_comm]
        _ = ∑ Y : Fin t → Ω, 2 * #{f ∈ A |
              2 * hammingDist (ampMaj Y (fun j i ↦
                dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)} := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Y _; rw [Finset.card_filter]
    by_contra hall
    push Not at hall
    have hlt : ∑ Y : Fin t → Ω, 2 * #{f ∈ A |
            2 * hammingDist (ampMaj Y (fun j i ↦ dirDeriv (Y j i) f.val)) f.val < 2 ^ (n - r)} <
        ∑ _Y : Fin t → Ω, #A := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin t → Ω))
      intro Y _; exact hall Y
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin] at hlt
    omega
  obtain ⟨Y₀, hY₀⟩ := hex_Y
  set A' := A.filter fun f ↦
    2 * hammingDist (ampMaj Y₀ (fun j i ↦ dirDeriv (Y₀ j i) f.val)) f.val < 2 ^ (n - r)
  -- The map f ↦ (Δ_{Y₀ j i} f) is INJECTIVE on A' by RM(n, r) minimum distance 2^(n-r)!
  have hinj : Set.InjOn
      (fun f : lowDegree (ZMod 2) (Fin n) r ↦
        (fun j : Fin t ↦ fun i : Fin k ↦
          (⟨dirDeriv (Y₀ j i) f.val, dirDeriv_mem_lowDegree hr1 (Y₀ j i) f.property⟩ :
            lowDegree (ZMod 2) (Fin n) (r - 1))))
      (A' : Set (lowDegree (ZMod 2) (Fin n) r)) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have h1 := (Finset.mem_filter.mp hf₁).2
    have h2 := (Finset.mem_filter.mp hf₂).2
    have hder : (fun j i ↦ dirDeriv (Y₀ j i) f₂.val) = (fun j i ↦ dirDeriv (Y₀ j i) f₁.val) := by
      funext j i
      exact (congrArg (fun g ↦ (g j i).val) heq).symm
    rw [hder] at h2
    have hdist_lt : hammingDist f₁.val f₂.val < 2 ^ (n - r) := by
      have htri :=
        hammingDist_triangle f₁.val (ampMaj Y₀ (fun j i ↦ dirDeriv (Y₀ j i) f₁.val)) f₂.val
      rw [hammingDist_comm f₁.val (ampMaj Y₀ (fun j i ↦ dirDeriv (Y₀ j i) f₁.val))] at htri
      omega
    have hdiff_mem : f₁.val + f₂.val ∈ lowDegree (ZMod 2) (Fin n) r :=
      Submodule.add_mem _ f₁.property f₂.property
    have hnorm : hammingNorm (f₁.val + f₂.val) = hammingDist f₁.val f₂.val := by
      simp only [hammingNorm, hammingDist]
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f₁.val x) with ha | ha <;>
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f₂.val x) with hb | hb <;>
        simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]
    have hzero : f₁.val + f₂.val = 0 := by
      by_contra hne
      have hmin := reedMuller_minWeight_ge hdiff_mem hne
      omega
    apply Subtype.ext
    funext x
    have hx := congrFun hzero x
    simp only [Pi.add_apply, Pi.zero_apply] at hx
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f₁.val x) with ha | ha <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f₂.val x) with hb | hb <;>
      simp_all
  have hA'_le : #A' ≤ 2 ^ (t * k * chooseSum n (r - 1)) := by
    calc #A' ≤ Fintype.card (Fin t → Fin k → lowDegree (ZMod 2) (Fin n) (r - 1)) := by
          have := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
          simpa using this
      _ = 2 ^ (t * k * chooseSum n (r - 1)) := by
          simp only [Fintype.card_fun, Fintype.card_fin, card_lowDegree_zmod2]
          rw [← pow_mul, ← pow_mul]
          congr 1; ring
  have hnat : #A ≤ 2 * 2 ^ (t * k * chooseSum n (r - 1)) := hY₀.trans (Nat.mul_le_mul_left 2 hA'_le)
  have hr_bound : (#A : ℝ) ≤ 2 * (2 : ℝ) ^ (t * k * chooseSum n (r - 1)) := by exact_mod_cast hnat
  rwa [← Real.rpow_natCast] at hr_bound


/-! ### Cauchy-Schwarz reduction from list size to weight distribution -/

/-- Cauchy-Schwarz reduction for linear codes over `𝔽₂`: for any `v : BitString n → ZMod 2` and
`ε ∈ (0, 1]`, the number of `f ∈ RM(n, r)` within Hamming distance `((1 - ε) / 2) * 2^n` of `v`
is at most `(2 / ε^2) * #{h ∈ RM(n, r) | 2 * hammingNorm h ≤ (1 - ε^2 / 2) * 2^n}`. -/
private theorem card_reedMuller_ball_le_mul_biased {n r : ℕ} (v : BitString n → ZMod 2)
    {ε : ℝ} (hε0 : 0 < ε) :
    (Nat.card {f : lowDegree (ZMod 2) (Fin n) r //
        (hammingDist f.val v : ℝ) ≤ ((1 - ε) / 2) * (2 ^ n : ℝ)} : ℝ) ≤
      (2 / ε ^ 2) * (Nat.card {h : lowDegree (ZMod 2) (Fin n) r //
        2 * (hammingNorm h.val : ℝ) ≤ (1 - ε ^ 2 / 2) * (2 ^ n : ℝ)} : ℝ) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S := Finset.univ.filter fun f : lowDegree (ZMod 2) (Fin n) r ↦
    (hammingDist f.val v : ℝ) ≤ ((1 - ε) / 2) * (2 ^ n : ℝ)
  set B := Finset.univ.filter fun h : lowDegree (ZMod 2) (Fin n) r ↦
    2 * (hammingNorm h.val : ℝ) ≤ (1 - ε ^ 2 / 2) * (2 ^ n : ℝ)
  by_cases hS0 : #S = 0
  · rw [hS0, Nat.cast_zero]; positivity
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
  -- Sign function sgn(a) = (-1)^a = if a = 0 then 1 else -1.
  let sgn : ZMod 2 → ℝ := fun a ↦ if a = 0 then 1 else -1
  have hsgn_add : ∀ a b : ZMod 2, sgn (a + b) = sgn a * sgn b := by
    intro a b
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;>
      simp [sgn, show (1 : ZMod 2) + 1 = 0 by decide]
  have hsgn_sq : ∀ a : ZMod 2, sgn a * sgn a = 1 := by
    intro a
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl <;> simp [sgn]
  -- For every f ∈ S, ∑_x sgn(f x + v x) ≥ ε * 2^n.
  have hcorr_f : ∀ f ∈ S, ε * (2 ^ n : ℝ) ≤ ∑ x : BitString n, sgn (f.val x + v x) := by
    intro f hf
    have hd : (hammingDist f.val v : ℝ) ≤ ((1 - ε) / 2) * (2 ^ n : ℝ) := (Finset.mem_filter.mp hf).2
    have hsum : ∑ x : BitString n, sgn (f.val x + v x) =
        (2 ^ n : ℝ) - 2 * (hammingDist f.val v : ℝ) := by
      have hterm : ∀ x : BitString n,
          sgn (f.val x + v x) = 1 - 2 * (if f.val x ≠ v x then (1 : ℝ) else 0) := by
        intro x
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (f.val x) with ha | ha <;>
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (v x) with hb | hb <;>
          rw [ha, hb] <;> simp [sgn, show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Finset.sum_boole, hammingDist]
    rw [hsum]; linarith
  -- Cauchy-Schwarz: ε^2 * |S|^2 * 2^n ≤ ∑_{f ∈ S} ∑_{g ∈ S} ∑_x sgn(f x + g x).
  have hcs : ε ^ 2 * (#S : ℝ) ^ 2 * (2 ^ n : ℝ) ≤
      ∑ f ∈ S, ∑ g ∈ S, ∑ x : BitString n, sgn ((f + g).val x) := by
    have h1 : ε * (#S : ℝ) * (2 ^ n : ℝ) ≤
        ∑ x : BitString n, sgn (v x) * (∑ f ∈ S, sgn (f.val x)) := by
      calc ε * (#S : ℝ) * (2 ^ n : ℝ)
          = ∑ _f ∈ S, (ε * (2 ^ n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ f ∈ S, ∑ x : BitString n, sgn (f.val x + v x) := Finset.sum_le_sum hcorr_f
        _ = ∑ x : BitString n, ∑ f ∈ S, sgn (v x) * sgn (f.val x) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro f _
            rw [hsgn_add, mul_comm]
        _ = ∑ x : BitString n, sgn (v x) * (∑ f ∈ S, sgn (f.val x)) := by
            apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
    have h2 : (∑ x : BitString n, sgn (v x) * (∑ f ∈ S, sgn (f.val x))) ^ 2 ≤
        (∑ x : BitString n, (sgn (v x)) ^ 2) *
          (∑ x : BitString n, (∑ f ∈ S, sgn (f.val x)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h2n : ∑ x : BitString n, (sgn (v x)) ^ 2 = (2 ^ n : ℝ) := by
      have hsq1 : ∀ x : BitString n, (sgn (v x)) ^ 2 = 1 := fun x ↦ by rw [sq, hsgn_sq]
      simp [hsq1]
    have hsq_exp : ∑ x : BitString n, (∑ f ∈ S, sgn (f.val x)) ^ 2 =
        ∑ f ∈ S, ∑ g ∈ S, ∑ x : BitString n, sgn ((f + g).val x) := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      apply Finset.sum_congr rfl; intro x _
      simp only [Submodule.coe_add, Pi.add_apply, hsgn_add]
    rw [h2n, hsq_exp] at h2
    have hsq1 : (ε * (#S : ℝ) * (2 ^ n : ℝ)) ^ 2 ≤
        (2 ^ n : ℝ) * ∑ f ∈ S, ∑ g ∈ S, ∑ x : BitString n, sgn ((f + g).val x) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    nlinarith
  -- Count good pairs G = {(f, g) ∈ S × S | f + g ∈ B}.
  set G := (S ×ˢ S).filter fun p ↦ p.1 + p.2 ∈ B
  have hG_lb : ε ^ 2 / 2 * (#S : ℝ) ^ 2 ≤ (#G : ℝ) := by
    have hsplit : ∑ f ∈ S, ∑ g ∈ S, ∑ x : BitString n, sgn ((f + g).val x) ≤
        (#G : ℝ) * (2 ^ n : ℝ) + (#S : ℝ) ^ 2 * ((ε ^ 2 / 2) * (2 ^ n : ℝ)) := by
      rw [← Finset.sum_product']
      have hterm : ∀ p ∈ S ×ˢ S,
          ∑ x : BitString n, sgn ((p.1 + p.2).val x) ≤
          (if p ∈ G then (2 ^ n : ℝ) else 0) + (ε ^ 2 / 2) * (2 ^ n : ℝ) := by
        intro p hp
        have hsum_wt : ∑ x : BitString n, sgn ((p.1 + p.2).val x) =
            (2 ^ n : ℝ) - 2 * (hammingNorm (p.1 + p.2).val : ℝ) := by
          have ht : ∀ x : BitString n,
              sgn ((p.1 + p.2).val x) = 1 - 2 * (if (p.1 + p.2).val x ≠ 0 then (1 : ℝ) else 0) := by
            intro x
            rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) ((p.1 + p.2).val x) with ha | ha
            · rw [ha]; simp [sgn]
            · rw [ha]; simp [sgn]; norm_num
          simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
            Finset.sum_boole, hammingNorm]
        rw [hsum_wt]
        by_cases hpG : p ∈ G
        · rw [ite_eq_left hpG]
          have : (0 : ℝ) ≤ (hammingNorm (p.1 + p.2).val : ℝ) := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ (ε ^ 2 / 2) * (2 ^ n : ℝ) := by positivity
          linarith
        · rw [ite_eq_right hpG, zero_add]
          have hnotB : p.1 + p.2 ∉ B := fun hB ↦ hpG (Finset.mem_filter.mpr ⟨hp, hB⟩)
          have hgt : (1 - ε ^ 2 / 2) * (2 ^ n : ℝ) < 2 * (hammingNorm (p.1 + p.2).val : ℝ) := by
            by_contra hle; push Not at hle
            exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          linarith
      calc ∑ p ∈ S ×ˢ S, ∑ x : BitString n, sgn ((p.1 + p.2).val x)
          ≤ ∑ p ∈ S ×ˢ S, ((if p ∈ G then (2 ^ n : ℝ) else 0) + (ε ^ 2 / 2) * (2 ^ n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (∑ p ∈ S ×ˢ S, if p ∈ G then (2 ^ n : ℝ) else 0) +
            ∑ _p ∈ S ×ˢ S, (ε ^ 2 / 2) * (2 ^ n : ℝ) := Finset.sum_add_distrib
        _ = (#G : ℝ) * (2 ^ n : ℝ) + (#S : ℝ) ^ 2 * ((ε ^ 2 / 2) * (2 ^ n : ℝ)) := by
            congr 1
            · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul]
            · rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    nlinarith
  -- Every f ∈ S has #{g ∈ S | f + g ∈ B} ≤ #B (since g ↦ f + g is injective into B).
  have hG_ub : #G ≤ #S * #B := by
    have hcardG : #G = ∑ f ∈ S, #{g ∈ S | f + g ∈ B} := by
      have h1 : ∀ f ∈ S, #{g ∈ S | f + g ∈ B} = #{p ∈ G | p.1 = f} := by
        intro f hf
        apply Finset.card_bij (fun g _ ↦ (f, g))
        · intro g hg
          simp only [Finset.mem_filter] at hg ⊢
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg.1⟩, hg.2⟩, trivial⟩
        · intro g₁ _ g₂ _ h; exact (Prod.mk.inj h).2
        · rintro ⟨f', g⟩ hp
          simp only [Finset.mem_filter, G, Finset.mem_product] at hp
          obtain ⟨⟨⟨_, hg⟩, hfg⟩, rfl⟩ := hp
          exact ⟨g, Finset.mem_filter.mpr ⟨hg, hfg⟩, rfl⟩
      rw [Finset.sum_congr rfl h1, ← Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := G) (t :=
          S) (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    rw [hcardG]
    calc ∑ f ∈ S, #{g ∈ S | f + g ∈ B}
        ≤ ∑ _f ∈ S, #B := by
          apply Finset.sum_le_sum
          intro f _
          apply Finset.card_le_card_of_injOn (fun g ↦ f + g)
          · intro g hg; exact (Finset.mem_filter.mp hg).2
          · intro g₁ _ g₂ _ h; exact add_left_cancel h
      _ = #S * #B := by rw [Finset.sum_const, smul_eq_mul]
  have hG_ub_r : (#G : ℝ) ≤ (#S : ℝ) * (#B : ℝ) := by exact_mod_cast hG_ub
  have hcomb : ε ^ 2 / 2 * (#S : ℝ) ^ 2 ≤ (#S : ℝ) * (#B : ℝ) := hG_lb.trans hG_ub_r
  have hcomb2 : ε ^ 2 / 2 * (#S : ℝ) ≤ (#B : ℝ) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε0)]
  linarith

/-! ### List-decodability of binary Reed-Muller codes -/

/-- Combinatorial list-decodability of binary Reed-Muller codes: there is a universal constant
`C > 0` such that for all `n, r ≥ 1` and `ε ∈ (0, 1]`, the Reed-Muller code `RM(n, r)` is
`((1 - ε) / 2, L)`-list-decodable for some `L ≥ 1` with
`log₂ L ≤ C * r * (r + log₂(1 / ε)) * chooseSum n (r - 1)`. -/
theorem reedMuller_listDecodable :
    ∃ C : ℝ, 0 < C ∧ ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ L : ℕ, 1 ≤ L ∧ IsListDecodable (reedMullerCode n r) ((1 - ε) / 2) L ∧
        Real.logb 2 (L : ℝ) ≤
          C * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) * (chooseSum n (r - 1) : ℝ) := by
  classical
  refine ⟨60, by norm_num, fun n r hn hr ε hε0 hε1 ↦ ?_⟩
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hε0).mpr hε1)
  have hch_ge1 : (1 : ℝ) ≤ (chooseSum n (r - 1) : ℝ) := by exact_mod_cast one_le_chooseSum n (r - 1)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  -- Case 1: r ≥ n (trivial bound L = 2^(2^n), since chooseSum n (r-1) ≥ 2^n - 1 ≥ 2^(n-1)).
  by_cases hrn : n ≤ r
  · refine ⟨2 ^ 2 ^ n, Nat.one_le_pow _ _ (by norm_num), ?_, ?_⟩
    · have hfin : reedMullerCode n r =
          ((Finset.univ.filter (· ∈ lowDegree (ZMod 2) (Fin n) r) : Finset _) : Set _) := by
        ext f; simp [reedMullerCode]
      rw [hfin, isListDecodable_finset_iff]
      intro w
      calc #{c ∈ Finset.univ.filter (· ∈ lowDegree (ZMod 2) (Fin n) r) |
              (hammingDist c w : ℝ) ≤ (1 - ε) / 2 * (Fintype.card (BitString n) : ℝ)}
          ≤ Fintype.card (BitString n → ZMod 2) := Finset.card_le_univ _
        _ = 2 ^ 2 ^ n := by
            simp [Fintype.card_pi, ZMod.card]
    · have hlogL : Real.logb 2 ((2 ^ 2 ^ n : ℕ) : ℝ) = (2 ^ n : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hlogL]
      have h2n_le : 2 ^ n ≤ 2 * chooseSum n (r - 1) := by
        have hch_ge : 2 ^ n - 1 ≤ chooseSum n (r - 1) := by
          have hsub : n - 1 ≤ r - 1 := Nat.sub_le_sub_right hrn 1
          have h1 := chooseSum_mono_right (n := n) hsub
          have hfull : chooseSum n n = 2 ^ n := chooseSum_eq_two_pow le_rfl
          have hsplit : chooseSum n n = chooseSum n (n - 1) + n.choose n := by
            unfold chooseSum
            have hn_eq : n - 1 + 1 = n := by omega
            rw [Finset.sum_range_succ, hn_eq]
          rw [Nat.choose_self] at hsplit
          omega
        have h2ge2 : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      have h2nr : (2 ^ n : ℝ) ≤ 2 * (chooseSum n (r - 1) : ℝ) := by exact_mod_cast h2n_le
      have hfac : (2 : ℝ) ≤ 60 * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) := by nlinarith
      nlinarith
  · -- Case 2: 1 ≤ r < n! Apply Cauchy-Schwarz + amplified bound with δ = ε^2 / 2!
    push Not at hrn
    set δ : ℝ := ε ^ 2 / 2
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by simp only [δ]; nlinarith
    set k := Nat.ceil (2 * Real.logb 2 (1 / δ)) + 5
    set L : ℕ := Nat.ceil ((2 / ε ^ 2) * (2 * (2 : ℝ) ^ (((r +
      3) * k * chooseSum n (r - 1) : ℕ) : ℝ)))
    have hL_ge1 : 1 ≤ L := by
      have h : (2 / ε ^ 2) * (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ)) ≤
          (L : ℝ) := Nat.le_ceil _
      have hge1 : (1 : ℝ) ≤
        (2 / ε ^ 2) * (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ)) := by
        have h1 : (2 : ℝ) ≤ 2 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ) :=
          Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
        nlinarith
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0; rw [h0, Nat.cast_zero] at h; linarith)
    refine ⟨L, hL_ge1, ?_, ?_⟩
    · -- List-decodability
      have hfin : (reedMullerCode n r) =
          ((Finset.univ.filter (· ∈ lowDegree (ZMod 2) (Fin n) r) : Finset _) : Set _) := by
        ext f; simp [reedMullerCode]
      rw [hfin, isListDecodable_finset_iff]
      intro w
      have hcard_eq : #{c ∈ Finset.univ.filter (· ∈ lowDegree (ZMod 2) (Fin n) r) |
            (hammingDist c w : ℝ) ≤ (1 - ε) / 2 * (Fintype.card (BitString n) : ℝ)} =
          #{f : lowDegree (ZMod 2) (Fin n) r |
            (hammingDist f.val w : ℝ) ≤ ((1 - ε) / 2) * (2 ^ n : ℝ)} := by
        apply Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2⟩)
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          simpa [Fintype.card_pi] using hc.2
        · intro c₁ _ c₂ _ h; exact Subtype.mk.inj h
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          refine ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            f.property⟩, ?_⟩,
            rfl⟩
          simpa [Fintype.card_pi] using hf
      rw [hcard_eq]
      have hcs := card_reedMuller_ball_le_mul_biased (n := n) (r := r) w hε0
      have hamp := card_reedMuller_biased_amplified hr hrn hδ0 hδ1
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcs hamp
      have hle : (#{f : lowDegree (ZMod 2) (Fin n) r |
            (hammingDist f.val w : ℝ) ≤ ((1 - ε) / 2) * (2 ^ n : ℝ)} : ℝ) ≤ (L : ℝ) :=
        (hcs.trans (mul_le_mul_of_nonneg_left hamp (by positivity))).trans (Nat.le_ceil _)
      exact_mod_cast hle
    · -- Upper bound on log₂ L
      have hL_le : (L : ℝ) ≤
          2 * ((2 / ε ^ 2) * (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ))) := by
        have h1 : (1 : ℝ) ≤
          (2 / ε ^ 2) * (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ)) := by
          have ha : (2 : ℝ) ≤ 2 / ε ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
          have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ) :=
            Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
          nlinarith
        have hlt := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ (2 / ε ^ 2) *
            (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ))
            by linarith)
        linarith
      have hlogL : Real.logb 2 (L : ℝ) ≤
          Real.logb 2 (2 * ((2 / ε ^ 2) *
            (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ)))) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hL_ge1) hL_le
      have hlog_exp : Real.logb 2 (2 * ((2 / ε ^ 2) *
            (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ)))) =
          3 + 2 * Real.logb 2 (1 / ε) + (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ) := by
        have hrew : 2 * ((2 / ε ^ 2) *
            (2 * (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ))) =
            (2 : ℝ) ^ (3 : ℝ) * ((1 / ε) ^ (2 : ℕ)) *
              (2 : ℝ) ^ (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ) := by
          ring_nf
        rw [hrew, Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)]
        push_cast; ring
      have hlogδ : Real.logb 2 (1 / δ) = 1 + 2 * Real.logb 2 (1 / ε) := by
        have hrew : 1 / δ = 2 * (1 / ε) ^ (2 : ℕ) := by simp only [δ]; field_simp
        rw [hrew, Real.logb_mul (by norm_num) (by positivity),
          Real.logb_self_eq_one (by norm_num), Real.logb_pow]
        push_cast; ring
      have hk_le : (k : ℝ) ≤ 8 + 4 * Real.logb 2 (1 / ε) := by
        have hlt : (Nat.ceil (2 * Real.logb 2 (1 / δ)) : ℝ) < 2 * Real.logb 2 (1 / δ) + 1 :=
          Nat.ceil_lt_add_one (by rw [hlogδ]; linarith)
        simp only [k]; push_cast; linarith [hlt, hlogδ]
      rw [hlog_exp] at hlogL
      have hprod : (((r + 3) * k * chooseSum n (r - 1) : ℕ) : ℝ) ≤
          52 * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) * (chooseSum n (r - 1) : ℝ) := by
        push_cast
        have h1 : ((r : ℝ) + 3) ≤ 4 * (r : ℝ) := by linarith
        have h2 : (k : ℝ) ≤ 8 * ((r : ℝ) + Real.logb 2 (1 / ε)) := by linarith
        have h12 : ((r : ℝ) + 3) * (k : ℝ) ≤ 52 * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) := by
          nlinarith
        exact mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)
      have hlin : 3 + 2 * Real.logb 2 (1 / ε) ≤
          8 * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) * (chooseSum n (r - 1) : ℝ) := by
        have hlin1 : 3 + 2 * Real.logb 2 (1 / ε) ≤ 8 * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) :=
          by nlinarith
        have hpos1 : 0 ≤ 8 * (r : ℝ) * ((r : ℝ) + Real.logb 2 (1 / ε)) := by positivity
        nlinarith
      linarith


end Cslib.Code
