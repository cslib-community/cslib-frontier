/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePhase
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smolensky Direct-Product Bound for Multiplicative Phase Characters

This module proves an unconditional direct-product agreement upper bound for a `t`-tuple of
low-degree Boolean polynomials `P : Fin t → ((Fin t × Fin n) → Bool) → F` simultaneously agreeing
with the `t` individual block multiplicative phase characters
`x ↦ ω ^ weight (fun j => x (i, j))` (`i : Fin t`) over an arbitrary field `F` and any `ω : F`
with `ω ≠ 0` and `ω ≠ 1`.

**Provenance.** This is an original direct-product extension of Smolensky's polynomial-degree
method [Smolensky1987] (compare the single-block agreement bound
`Cslib.BitString.card_agree_phaseChar_le` in
`CslibFrontier.Foundations.BooleanAnalysis.LowDegreePhase`), extending it from one polynomial
agreeing with one phase character to simultaneous agreement of `t` degree-`D` polynomials with `t`
block characters via a blockwise subspace-dimension bound (`card_agree_phaseChar_direct_product_le`)
and Hoeffding concentration across the `t` independent blocks (`card_blockExcess_le_exp`).

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.blockExcess`: total coordinate excess
  `∑ i, (#(U ∩ block_i) - n / 2)` across `t` blocks of width `n`.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.card_agree_phaseChar_direct_product_le`:
  subspace dimension bound on the number of inputs where a `t`-tuple of degree-`D` polynomials
  simultaneously agrees with the `t` individual block phase characters.
* `Cslib.Circuits.Boolean.Smolensky.card_blockExcess_le_exp`: Hoeffding
  concentration upper bound on the number of coordinate subsets of small block excess.
* `Cslib.Circuits.Boolean.Smolensky.smolensky_phaseChar_direct_product`:
  combined exponential direct-product agreement bound `#G / 2 ^ (t * n) ≤ exp (-(9 / 50) * t)`.

## References

* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped Real

/-! ### Direct-product bound for block multiplicative phase characters -/

/-- Excess count of a coordinate subset `U ⊆ Fin t × Fin n` above half-size `n / 2` in each block,
summed across all `t` blocks: `∑ i : Fin t, (#(U ∩ block_i) - n / 2)`. -/
def blockExcess {t n : ℕ} (U : Finset (Fin t × Fin n)) : ℕ :=
  ∑ i : Fin t, ((U.filter fun p => p.1 = i).card - n / 2)

/-- Unfolding equation for `blockExcess`. -/
theorem blockExcess_eq {t n : ℕ} (U : Finset (Fin t × Fin n)) :
    blockExcess U = ∑ i : Fin t, ((U.filter fun p => p.1 = i).card - n / 2) := by
  rfl

/-- The points of `U` in block `i` correspond to the coordinates `j` with `(i, j) ∈ U`. -/
private theorem card_filter_fst_eq {t n : ℕ} (U : Finset (Fin t × Fin n)) (i : Fin t) :
    #(U.filter fun p => p.1 = i) = #{j | (i, j) ∈ U} :=
  card_nbij' Prod.snd (Prod.mk i) (fun _ hp => by obtain ⟨hp, rfl⟩ := mem_filter.1 hp; simpa)
    (by intro j; simp +contextual) (by rintro ⟨a, j⟩; simp +contextual) fun _ _ => rfl

/-- Block-excess subadditivity: `blockExcess (A ∪ B) ≤ #A` whenever `#(B ∩ block_i) ≤ n / 2` for
every block `i : Fin t`. -/
private theorem blockExcess_union_le {t n : ℕ} (A B : Finset (Fin t × Fin n))
    (hB : ∀ i : Fin t, (B.filter fun p => p.1 = i).card ≤ n / 2) :
    blockExcess (A ∪ B) ≤ A.card := by
  rw [blockExcess_eq, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _]
  refine sum_le_sum fun i _ => ?_
  have := card_union_le (A.filter fun p => p.1 = i) (B.filter fun p => p.1 = i)
  have := hB i
  rw [filter_union]
  omega

/-- **Direct-product subspace cardinality bound** (original extension of Smolensky's method
[Smolensky1987]): let `F` be a field and `ω ∈ F` with `ω ≠ 0` and `ω ≠ 1`. Suppose
`P : Fin t → ((Fin t × Fin n) → Bool) → F` are `t` polynomials of degree at most `D` that agree
simultaneously on `G : Finset ((Fin t × Fin n) → Bool)` with the `t` block multiplicative phase
characters `x ↦ ω ^ weight (fun j => x (i, j))`. Then
`#G ≤ #{U : Finset (Fin t × Fin n) | blockExcess U ≤ t * D}`. -/
theorem card_agree_phaseChar_direct_product_le {F : Type*} [Field F] {t n D : ℕ}
    {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    {P : Fin t → ((Fin t × Fin n) → Bool) → F}
    (hP : ∀ i : Fin t, P i ∈ lowDegree F (Fin t × Fin n) D)
    (G : Finset ((Fin t × Fin n) → Bool))
    (hG : ∀ x ∈ G, ∀ i : Fin t, P i x = ω ^ BitString.weight (fun j : Fin n => x (i, j))) :
    #G ≤ #(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) := by
  classical
  -- every function agrees on `G` with a combination of monomials of block excess at most `t * D`
  let goodSets : Finset (Finset (Fin t × Fin n)) := univ.filter fun U => blockExcess U ≤ t * D
  let V := Submodule.span F (monomial F '' (goodSets : Set (Finset (Fin t × Fin n))))
  refine (card_le_finrank_of_forall_exists_agree V G
    (exists_agree_of_forall_phaseChar hω1 fun S => ?_)).trans (finrank_span_monomial_le goodSets)
  -- `B`: the blocks in which `S` takes more than half of the coordinates; on `G` the product of the
  -- `P i` over these blocks is `phaseChar ω B`, and `phaseChar ω⁻¹ (B \ S)` divides out `B \ S`
  let big : Finset (Fin t) := univ.filter fun i => n / 2 < #{j | (i, j) ∈ S}
  let B : Finset (Fin t × Fin n) := big ×ˢ univ
  refine ⟨(∏ i ∈ big, P i) * (phaseChar ω (S \ B) * phaseChar ω⁻¹ (B \ S)), ?_, fun x hx => ?_⟩
  · have hQ : ∏ i ∈ big, P i ∈ lowDegree F (Fin t × Fin n) (t * D) :=
      lowDegree_mono (Nat.mul_le_mul_right D ((card_le_univ big).trans_eq (Fintype.card_fin t)))
        (prod_mem_lowDegree big fun i _ => hP i)
    -- `S \ B ∪ B \ S` takes at most half of each block
    have hhalf (i : Fin t) : #((S \ B ∪ B \ S).filter fun p => p.1 = i) ≤ n / 2 := by
      have hS := card_filter_add_card_filter_not (s := univ) fun j : Fin n => (i, j) ∈ S
      by_cases hi : i ∈ big
      · have := (mem_filter.1 hi).2
        simp [card_filter_fst_eq, B, hi] at hS ⊢
        omega
      · have hi' : ¬n / 2 < #{j | (i, j) ∈ S} := fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
        simpa [card_filter_fst_eq, B, hi] using hi'
    have hR : phaseChar ω (S \ B) * phaseChar ω⁻¹ (B \ S) ∈
        Submodule.span F (monomial F '' {T | T ⊆ S \ B ∪ B \ S}) :=
      span_monomial_mul_le (fun _ h₁ _ h₂ => union_subset_union h₁ h₂) (Submodule.mul_mem_mul
        (phaseChar_mem_span_monomial ω _) (phaseChar_mem_span_monomial ω⁻¹ _))
    refine span_monomial_mul_le (fun A hA T hT => ?_) (Submodule.mul_mem_mul hQ hR)
    exact mem_filter.2 ⟨mem_univ _, (blockExcess_union_le A T fun i =>
      (card_le_card (filter_subset_filter _ hT)).trans (hhalf i)).trans hA⟩
  · have hB : ∏ i ∈ big, P i x = phaseChar ω B x := by
      rw [phaseChar, prod_product]
      exact prod_congr rfl fun i _ => by rw [hG x hx i, ← phaseChar_univ_eq_pow_weight]; rfl
    have hS : phaseChar ω (S ∩ B) x * phaseChar ω (S \ B) x = phaseChar ω S x :=
      prod_inter_mul_prod_sdiff S B _
    have hB' : phaseChar ω (S ∩ B) x * phaseChar ω (B \ S) x = phaseChar ω B x := by
      rw [inter_comm]
      exact prod_inter_mul_prod_sdiff B S _
    simp only [Pi.mul_apply, Finset.prod_apply, hB]
    linear_combination hS - phaseChar ω (S \ B) x * phaseChar ω⁻¹ (B \ S) x * hB' +
      phaseChar ω (S \ B) x * phaseChar ω (S ∩ B) x * phaseChar_mul_phaseChar_inv hω0 (B \ S) x

/-- **Exponential Hoeffding bound on `blockExcess`** (combinatorial half of the direct-product
bound): whenever `100 * (10 * D + 1)^2 ≤ n + 1`, the fraction of subsets
`U : Finset (Fin t × Fin n)` with `blockExcess U ≤ t * D` is at most `exp (-(9 / 50) * t)`. -/
theorem card_blockExcess_le_exp {t n D : ℕ} (hn : 100 * (10 * D + 1) ^ 2 ≤ n + 1) :
    (#(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) : ℝ) /
      (2 : ℝ) ^ (t * n) ≤ Real.exp (-(9 / 50 : ℝ) * (t : ℝ)) := by
  classical
  let s : ℕ := 10 * D + 1
  -- Identify `Finset (Fin t × Fin n)` with `Fin t → Finset (Fin n)`.
  let eBlock : (Fin t → Finset (Fin n)) ≃ Finset (Fin t × Fin n) :=
    { toFun := fun f => Finset.univ.biUnion fun i => (f i).image fun j => (i, j)
      invFun := fun U i => Finset.univ.filter fun j => (i, j) ∈ U
      left_inv := fun f => by
        funext i; ext j; simp
      right_inv := fun U => by
        ext ⟨i, j⟩; simp }
  have hexcess_eq (f : Fin t → Finset (Fin n)) :
      blockExcess (eBlock f) = ∑ i : Fin t, ((f i).card - n / 2) := by
    simp only [blockExcess_eq, card_filter_fst_eq]
    exact sum_congr rfl fun i _ =>
      congrArg (fun A : Finset (Fin n) => #A - n / 2) (congrFun (eBlock.left_inv f) i)
  -- Hoeffding concentration across the `t` independent uniform blocks
  let U_n : PMF (Finset (Fin n)) := PMF.uniformOfFintype (Finset (Fin n))
  let score : Fin t → Finset (Fin n) → ℝ := fun _ A => if n / 2 + s ≤ A.card then 1 else 0
  have hscore : ∀ i A, A ∈ U_n.support → score i A ∈ Set.Icc 0 1 := by
    intro _ A _; dsimp only [score]; split_ifs <;> norm_num
  -- at least `4 / 10` of the subsets of a block exceed half the block by `s`
  have hlarge_ge :
      (4 / 10 : ℝ) * (2 : ℝ) ^ n ≤
      (#(Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card) : ℝ) := by
    have hsmall := ten_mul_card_filter_card_le_le n (10 * D) hn
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
      fun A => A.card ≤ n / 2 + 10 * D
    have hcompl : (Finset.univ.filter fun A : Finset (Fin n) => ¬A.card ≤ n / 2 + 10 * D) =
        Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]; omega
    rw [hcompl, card_univ, Fintype.card_finset, Fintype.card_fin] at htot
    have hnat : 4 * 2 ^ n ≤ 10 * #(Finset.univ.filter fun A : Finset (Fin n) =>
      n / 2 + s ≤ A.card) := by omega
    have hreal : (4 : ℝ) * 2 ^ n ≤ 10 * #(Finset.univ.filter fun A : Finset (Fin n) =>
      n / 2 + s ≤ A.card) := by exact_mod_cast hnat
    linarith
  have hmean_ge : ∀ i : Fin t, (4 / 10 : ℝ) ≤ ∑ A : Finset (Fin n), (U_n A).toReal * score i A := by
    intro i
    have hsum : ∑ A : Finset (Fin n), (U_n A).toReal * score i A =
        (#(Finset.univ.filter fun A : Finset (Fin n) => n / 2 + s ≤ A.card) : ℝ) / (2 : ℝ) ^ n := by
      simp only [U_n, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_finset,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        score, mul_ite, mul_one, mul_zero, sum_ite, sum_const_zero, add_zero, sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum, le_div_iff₀ (by positivity)]
    exact hlarge_ge
  have hsub : {f : Fin t → Finset (Fin n) | blockExcess (eBlock f) ≤ t * D} ⊆
      {f : Fin t → Finset (Fin n) |
        ∑ i : Fin t, score i (f i) ≤
          (∑ i : Fin t, ∑ A : Finset (Fin n), (U_n A).toReal * score i A) -
            (Fintype.card (Fin t) : ℝ) * (3 / 10 : ℝ)} := by
    intro f hf
    simp only [Set.mem_ofPred_eq, hexcess_eq] at hf ⊢
    -- each block exceeding half its size by `s` contributes at least `s` to the excess
    have hcnt_le : (Finset.univ.filter fun i : Fin t => n / 2 + s ≤ (f i).card).card * s ≤
        t * D :=
      (card_nsmul_le_sum _ _ _ fun i hi => by have := (mem_filter.1 hi).2; omega).trans <|
        (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hf
    have hscore_le : ∑ i : Fin t, score i (f i) ≤ (1 / 10 : ℝ) * (t : ℝ) := by
      simp only [score, Finset.sum_boole]
      have hcntR : (#(Finset.univ.filter fun i : Fin t => n / 2 + s ≤ (f i).card) : ℝ) * s ≤
          (t : ℝ) * (D : ℝ) := by exact_mod_cast hcnt_le
      have h10D : 10 * (D : ℝ) + 1 = (s : ℝ) := by dsimp only [s]; push_cast; ring
      nlinarith
    have hmean_sum_ge := sum_le_sum fun i (_ : i ∈ univ) => hmean_ge i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hmean_sum_ge ⊢
    linarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin t => U_n) score hscore (γ := (3 / 10 : ℝ)) (by norm_num)
  have hprob_eq :
      ((Cslib.Probability.PMF.pi (fun _ : Fin t => U_n)).toOuterMeasure
        {f : Fin t → Finset (Fin n) | blockExcess (eBlock f) ≤ t * D}).toReal =
      (#(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) : ℝ) /
        (2 : ℝ) ^ (t * n) := by
    rw [Cslib.Probability.PMF.pi_uniformOfFintype (α := fun _ : Fin t => Finset (Fin n)),
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      card_equiv (t := univ.filter fun U => blockExcess U ≤ t * D) eBlock (by simp)]
    simp [Fintype.card_finset, pow_mul']
  rw [← hprob_eq]
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hsub)).trans ?_
  convert hhoeff using 2
  simp only [Fintype.card_fin]
  ring

/-- **Direct-product agreement bound for block phase characters** (original extension of
Smolensky's method [Smolensky1987]): let `F` be a field and `ω ∈ F` with `ω ≠ 0` and `ω ≠ 1`. If
`P : Fin t → ((Fin t × Fin n) → Bool) → F` are `t` polynomials of degree at most `D` that agree
simultaneously on `G` with the `t` block multiplicative phase characters
`x ↦ ω ^ weight (fun j => x (i, j))`, and `100 * (10 * D + 1)^2 ≤ n + 1`, then
`#G / 2 ^ (t * n) ≤ exp (-(9 / 50) * t)`. -/
theorem smolensky_phaseChar_direct_product {F : Type*} [Field F] {t n D : ℕ}
    {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    {P : Fin t → ((Fin t × Fin n) → Bool) → F}
    (hP : ∀ i : Fin t, P i ∈ lowDegree F (Fin t × Fin n) D)
    (G : Finset ((Fin t × Fin n) → Bool))
    (hG : ∀ x ∈ G, ∀ i : Fin t, P i x = ω ^ BitString.weight (fun j : Fin n => x (i, j)))
    (hn : 100 * (10 * D + 1) ^ 2 ≤ n + 1) :
    (#G : ℝ) / (2 : ℝ) ^ (t * n) ≤ Real.exp (-(9 / 50 : ℝ) * (t : ℝ)) := by
  have h1 : (#G : ℝ) ≤
      (#(Finset.univ.filter fun U : Finset (Fin t × Fin n) => blockExcess U ≤ t * D) : ℝ) := by
    exact_mod_cast card_agree_phaseChar_direct_product_le hω0 hω1 hP G hG
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (card_blockExcess_le_exp hn)

end Cslib.Circuits.Boolean.Smolensky
