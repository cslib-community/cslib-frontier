/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Tribes
import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minsky–Papert threshold degree lower bounds

This file formalizes multi-block Minsky–Papert symmetrization and the Minsky–Papert (1969) exact
`Ω(n ^ (1 / 3))` polynomial threshold function (PTF) degree lower bound for depth-2 monotone DNFs
(`BitString.tribes`) [MinskyPapert1969], [ODonnell2014]. (The exact PTF degree of parity is proved
separately in `CslibFrontier.Foundations.BooleanAnalysis.ParityPTF`.)

## Overview

1. **Multi-block Minsky–Papert symmetrization:** averaging `f ∈ lowDegree ℝ (Fin (s * w)) D` over
   the product of Hamming-weight layers `blockLayer w s k` (`multiLayerAverage w s f k`) is
   interpolated on all `k : Fin s → ℕ` with `∀ j, k j ≤ w` by an `s`-variate polynomial
   `Q : MvPolynomial (Fin s) ℝ` of total degree at most `D`
   (`exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage`).
2. **Exact threshold degree of `tribes (4 * m ^ 2) m` (`4 * m ^ 3` variables):**
   * **Upper bound:** `tribes w s` is always a degree-`s` PTF (`isPTF_tribes`), witnessed by
     `(∏ j, (w - weight_j x)) - 1 / 2`.
   * **Lower bound:** substituting the quadratic curve `u_j(t) = w - (t - (2 j + 1)) ^ 2` into the
     multi-block symmetrized polynomial `Q` produces a univariate polynomial `R` of degree at most
     `2 d` that strictly alternates sign at the `2 m + 1` integers `t = 0, 1, …, 2 m` whenever
     `m ≤ s` and `(2 m - 1) ^ 2 ≤ w`. By the Intermediate Value Theorem and
     `Polynomial.card_roots'`, `2 m ≤ R.natDegree ≤ 2 d`, yielding `m ≤ d` (`le_of_isPTF_tribes`,
     `min_sqrt_le_of_isPTF_tribes`).
   * In particular, for every `m : ℕ`, `tribes (4 * m ^ 2) m` has exact threshold degree `m`
     (`isPTF_tribes (4 * m ^ 2) m` and `not_isPTF_minskyPapert_of_lt`).
3. **Depth-2 AC⁰ separations:** packaging `tribes (4 * m ^ 2) m` into `minskyPapertLang` yields a
   language in `AC0GateDepth 2` (`minskyPapertLang_mem_AC0GateDepth_two`, using `tribesCircuit`)
   that is not computed by any `o(n ^ (1 / 3))`-degree PTF family
   (`not_forall_isPTF_minskyPapertLang`, `not_forall_isPTF_minskyPapertLang_of_littleO`), as well
   as a strict constant-degree PTF hierarchy inside `AC0GateDepth 2`
   (`exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF`).

## Main definitions

* `Cslib.BitString.blockLayer`: the strings of `s * w` bits whose `j`-th block has Hamming weight
  `k j`.
* `Cslib.BitString.multiLayerAverage`: the average of a function over `blockLayer w s k`.
* `Cslib.BitString.minskyPapertLang`: the depth-2 monotone DNF language encoding
  `tribes (4 * m ^ 2) m` at input lengths `4 * m ^ 3`.

## Main results

* `Cslib.BitString.exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage`: multi-block
  Minsky–Papert symmetrization.
* `Cslib.BitString.isPTF_tribes`, `Cslib.BitString.le_of_isPTF_tribes`,
  `Cslib.BitString.min_sqrt_le_of_isPTF_tribes`, `Cslib.BitString.not_isPTF_minskyPapert_of_lt`:
  general and exact Minsky–Papert PTF degree bounds for `tribes w s` and `tribes (4 * m ^ 2) m`.
* `Cslib.BitString.minskyPapertLang_slice_cube`,
  `Cslib.BitString.minskyPapertLang_mem_AC0GateDepth_two`,
  `Cslib.BitString.not_forall_isPTF_minskyPapertLang`,
  `Cslib.BitString.not_forall_isPTF_minskyPapertLang_of_littleO`,
  `Cslib.BitString.exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF`: depth-2 AC⁰ separations
  against `o(n ^ (1 / 3))`-degree PTFs and strict constant-degree PTF hierarchy inside
  `AC0GateDepth 2`.

## References

* [M. Minsky, S. Papert, *Perceptrons*][MinskyPapert1969]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Cslib.Circuits Cslib.Circuits.Boolean Finset Polynomial
open scoped BigOperators

/-! ### Sign-change root counting for univariate real polynomials -/

/-- A real polynomial with strictly opposite signs at `a < b` has a root in `(a, b)`. -/
private theorem exists_root_Ioo_of_mul_neg {q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hprod : q.eval a * q.eval b < 0) : ∃ z ∈ Set.Ioo a b, q.eval z = 0 := by
  have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc a b) := q.continuous.continuousOn
  have hne_a : q.eval a ≠ 0 := left_ne_zero_of_mul hprod.ne
  have hne_b : q.eval b ≠ 0 := right_ne_zero_of_mul hprod.ne
  have hmem : ∃ z ∈ Set.Icc a b, q.eval z = 0 := by
    rcases lt_or_gt_of_ne hne_a with hneg | hpos
    · exact intermediate_value_Icc hab.le hcont ⟨hneg.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨by nlinarith, hpos.le⟩
  obtain ⟨z, hzIcc, hzeq⟩ := hmem
  exact ⟨z, ⟨lt_of_le_of_ne hzIcc.1 fun h => hne_a (h ▸ hzeq),
    lt_of_le_of_ne hzIcc.2 fun h => hne_b (h.symm ▸ hzeq)⟩, hzeq⟩

/-- A real polynomial with `r` strict sign alternations along a strictly increasing sequence of
`r + 1` points has degree at least `r`. -/
private theorem le_natDegree_of_alt_sign {r : ℕ} {q : ℝ[X]} {pts : Fin (r + 1) → ℝ}
    (hmono : StrictMono pts)
    (halt : ∀ i : Fin r, q.eval (pts i.castSucc) * q.eval (pts i.succ) < 0) :
    r ≤ q.natDegree := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  have hq0 : q ≠ 0 := fun hzero => by
    have h0 := halt ⟨0, hr⟩
    rw [hzero, eval_zero, zero_mul] at h0
    exact lt_irrefl 0 h0
  have hex : ∀ i : Fin r, ∃ z ∈ Set.Ioo (pts i.castSucc) (pts i.succ), q.eval z = 0 :=
    fun i => exists_root_Ioo_of_mul_neg (hmono Fin.castSucc_lt_succ) (halt i)
  choose z hzIoo hzroot using hex
  have hzmono : StrictMono z := fun i j hij => by
    have hle_fin : i.succ ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    exact ((hzIoo i).2.trans_le (hmono.monotone hle_fin)).trans (hzIoo j).1
  have hsub : univ.image z ⊆ q.roots.toFinset := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hq0]
    exact hzroot i
  calc r = #(univ : Finset (Fin r)) := (Fintype.card_fin r).symm
    _ = #(univ.image z) := (card_image_of_injective _ hzmono.injective).symm
    _ ≤ #q.roots.toFinset := card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := Polynomial.card_roots' q

/-! ### Multi-block Minsky–Papert symmetrization -/

/-- The strings of `s * w` bits whose `j`-th block of `w` bits has Hamming weight `k j`. -/
@[expose] def blockLayer (w s : ℕ) (k : Fin s → ℕ) : Finset (BitString (s * w)) :=
  {x | ∀ j : Fin s, weight (fun i : Fin w => x (finProdFinEquiv (j, i))) = k j}

/-- The average of `f : BitString (s * w) → ℝ` over the block-weight layer `blockLayer w s k`. -/
@[expose] noncomputable def multiLayerAverage (w s : ℕ) (f : BitString (s * w) → ℝ)
    (k : Fin s → ℕ) : ℝ :=
  𝔼 x ∈ blockLayer w s k, f x

/-- Equivalence between `BitString (s * w)` and `Fin s → Fin w → Bool`. -/
private def blockEquiv (w s : ℕ) : (Fin s → Fin w → Bool) ≃ BitString (s * w) :=
  (Equiv.curry (Fin s) (Fin w) Bool).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))

private theorem blockEquiv_apply {w s : ℕ} (y : Fin s → Fin w → Bool) (j : Fin s) (i : Fin w) :
    blockEquiv w s y (finProdFinEquiv (j, i)) = y j i := by
  simp only [blockEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply, Equiv.curry_symm_apply, Function.uncurry_apply_pair,
    Equiv.symm_apply_apply]

/-- The block-weight layer corresponds to the product of single-block weight layers. -/
private theorem blockLayer_eq_map (w s : ℕ) (k : Fin s → ℕ) :
    blockLayer w s k =
      (Fintype.piFinset fun j : Fin s => {z : Fin w → Bool | weight z = k j}).map
        (blockEquiv w s).toEmbedding := by
  ext x
  simp only [blockLayer, mem_filter, mem_univ, true_and, mem_map, Fintype.mem_piFinset,
    Equiv.toEmbedding_apply]
  constructor
  · intro hx
    refine ⟨(blockEquiv w s).symm x, fun j => ?_, Equiv.apply_symm_apply _ _⟩
    have hfun : (blockEquiv w s).symm x j = fun i : Fin w => x (finProdFinEquiv (j, i)) := by
      funext i
      rw [← blockEquiv_apply ((blockEquiv w s).symm x) j i, Equiv.apply_symm_apply]
    rw [hfun]
    exact hx j
  · rintro ⟨y, hy, rfl⟩ j
    have hfun : (fun i : Fin w => blockEquiv w s y (finProdFinEquiv (j, i))) = y j := by
      funext i
      exact blockEquiv_apply y j i
    rw [hfun]
    exact hy j

/-- Whenever every block weight `k j` is at most `w`, the layer `blockLayer w s k` is nonempty. -/
private theorem blockLayer_nonempty {w s : ℕ} {k : Fin s → ℕ} (hk : ∀ j, k j ≤ w) :
    (blockLayer w s k).Nonempty := by
  refine ⟨blockEquiv w s (fun j i => decide (i.val < k j)), ?_⟩
  simp only [blockLayer, mem_filter, mem_univ, true_and]
  intro j
  have hfun : (fun i : Fin w => blockEquiv w s (fun j' i' => decide (i'.val < k j'))
      (finProdFinEquiv (j, i))) = fun i : Fin w => decide (i.val < k j) := by
    funext i
    exact blockEquiv_apply _ j i
  rw [hfun, weight]
  have hbij : #{i : Fin w | decide (i.val < k j) = true} = #(range (k j)) := by
    refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun i₁ _ i₂ _ h => Fin.ext h)
      (fun a ha => ?_)
    · simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi
      exact mem_range.2 hi
    · have ha' : a < k j := mem_range.1 ha
      exact ⟨⟨a, lt_of_lt_of_le ha' (hk j)⟩,
        mem_filter.2 ⟨mem_univ _, decide_eq_true ha'⟩, rfl⟩
  rw [hbij, card_range]

/-- Product-expectation identity for `multiLayerAverage` of a product of block functions. -/
private theorem multiLayerAverage_prod {w s : ℕ} (k : Fin s → ℕ)
    (g : Fin s → (Fin w → Bool) → ℝ) :
    multiLayerAverage w s (fun x => ∏ j, g j (fun i => x (finProdFinEquiv (j, i)))) k =
      ∏ j : Fin s, layerAverage (g j) (k j) := by
  set L : Fin s → Finset (Fin w → Bool) := fun j => {z : Fin w → Bool | weight z = k j}
  rw [multiLayerAverage, blockLayer_eq_map, expect_eq_sum_div_card, sum_map, card_map]
  have hcongr : ∀ y ∈ Fintype.piFinset L,
      (∏ j : Fin s, g j (fun i => (blockEquiv w s).toEmbedding y (finProdFinEquiv (j, i)))) =
        ∏ j : Fin s, g j (y j) := fun y _ =>
    prod_congr rfl fun j _ => by
      congr 1
      funext i
      exact blockEquiv_apply y j i
  rw [sum_congr rfl hcongr]
  simp only [layerAverage, expect_eq_sum_div_card]
  have hsum : ∑ y ∈ Fintype.piFinset L, ∏ j : Fin s, g j (y j) =
      ∏ j : Fin s, ∑ z ∈ L j, g j z := by
    have hcoe : ∏ j : Fin s, ∑ z ∈ L j, g j z = ∏ j : Fin s, ∑ z : L j, g j z.val :=
      prod_congr rfl fun j _ => (sum_coe_sort (L j) (g j)).symm
    rw [hcoe, Fintype.prod_sum]
    refine sum_bij (fun y hy => fun j => ⟨y j, Fintype.mem_piFinset.1 hy j⟩)
      (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro y₁ _ y₂ _ heq
      funext j
      exact congrArg Subtype.val (congrFun heq j)
    · intro f _
      refine ⟨fun j => (f j).val, Fintype.mem_piFinset.2 fun j => (f j).property, ?_⟩
      funext j
      rfl
  rw [hsum, Fintype.card_piFinset, Nat.cast_prod, ← prod_div_distrib]

/-- A monomial on `Fin (s * w)` factors across the `s` tribes. -/
private theorem monomial_eq_prod_tribePart {w s : ℕ} (T : Finset (Fin (s * w)))
    (x : BitString (s * w)) :
    monomial ℝ T x =
      ∏ j : Fin s, monomial ℝ (tribePart T j) (fun i => x (finProdFinEquiv (j, i))) := by
  simp only [monomial]
  have hpart : T = univ.biUnion (fun j : Fin s =>
      (tribePart T j).map ⟨fun i => finProdFinEquiv (j, i), fun _ _ h =>
        congrArg Prod.snd (finProdFinEquiv.injective h)⟩) := by
    ext u
    simp only [mem_biUnion, mem_univ, true_and, mem_map, mem_tribePart]
    constructor
    · intro hu
      have heta : finProdFinEquiv ((finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2) = u := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      exact ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, heta.symm ▸ hu, heta⟩
    · rintro ⟨j, i, hi, rfl⟩
      exact hi
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin s)))
      (fun j : Fin s => (tribePart T j).map ⟨fun i => finProdFinEquiv (j, i), fun _ _ h =>
        congrArg Prod.snd (finProdFinEquiv.injective h)⟩) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨i₁, -, rfl⟩ := mem_map.1 hu₁
    obtain ⟨i₂, -, heq⟩ := mem_map.1 hu₂
    exact hne (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
  conv_lhs => rw [hpart]
  rw [prod_biUnion hdisj]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_map]
  rfl

/-- Total degree of a univariate polynomial lifted to variable `j` of `MvPolynomial (Fin s) ℝ`. -/
private theorem totalDegree_aeval_X_le {s : ℕ} (j : Fin s) (p : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin s) ℝ) p).totalDegree ≤
      p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact (MvPolynomial.totalDegree_C_mul_le _ _).trans
    ((MvPolynomial.totalDegree_X_pow_le j i).trans (Nat.lt_succ_iff.1 (mem_range.1 hi)))

/-- Evaluating a univariate polynomial lifted to `MvPolynomial.X j` at a point `v`. -/
private theorem eval_aeval_X {s : ℕ} (j : Fin s) (v : Fin s → ℝ) (p : ℝ[X]) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X j) p) = p.eval (v j) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_X]

/-- **Multi-block Minsky–Papert symmetrization**: the block-layer averages of any function
`f ∈ lowDegree ℝ (Fin (s * w)) D` are interpolated at all block-weight vectors `k : Fin s → ℕ`
with `∀ j, k j ≤ w` by an `s`-variate real polynomial of total degree at most `D`
[MinskyPapert1969]. -/
theorem exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage {w s D : ℕ}
    {f : BitString (s * w) → ℝ} (hf : f ∈ lowDegree ℝ (Fin (s * w)) D) :
    ∃ Q : MvPolynomial (Fin s) ℝ, Q.totalDegree ≤ D ∧
      ∀ k : Fin s → ℕ, (∀ j, k j ≤ w) →
        MvPolynomial.eval (fun j => (k j : ℝ)) Q = multiLayerAverage w s f k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨T, hT, rfl⟩ := hf
    let q : Fin s → ℝ[X] := fun j =>
      Polynomial.C ((w.choose #(tribePart T j) : ℕ) : ℝ)⁻¹ *
        Polynomial.binomPoly ℝ #(tribePart T j)
    refine ⟨∏ j : Fin s, Polynomial.aeval (MvPolynomial.X j) (q j), ?_, fun k hk => ?_⟩
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ j : Fin s, (Polynomial.aeval (MvPolynomial.X j) (q j)).totalDegree
          ≤ ∑ j : Fin s, (q j).natDegree := sum_le_sum fun j _ => totalDegree_aeval_X_le j (q j)
        _ ≤ ∑ j : Fin s, #(tribePart T j) := sum_le_sum fun j _ =>
            (natDegree_C_mul_le _ _).trans (Polynomial.natDegree_binomPoly_le ℝ _)
        _ = #T := (card_eq_sum_card_tribePart T).symm
        _ ≤ D := hT
    · have hmon : monomial ℝ T = fun x =>
          ∏ j : Fin s, monomial ℝ (tribePart T j) (fun i => x (finProdFinEquiv (j, i))) :=
        funext (monomial_eq_prod_tribePart T)
      rw [hmon, multiLayerAverage_prod, map_prod]
      refine prod_congr rfl fun j _ => ?_
      have hkj : k j ≤ Fintype.card (Fin w) := (hk j).trans_eq (Fintype.card_fin w).symm
      rw [eval_aeval_X, layerAverage_monomial (tribePart T j) hkj, Fintype.card_fin]
      dsimp only [q]
      rw [eval_mul, eval_C, Polynomial.eval_binomPoly_natCast_of_charZero, div_eq_inv_mul]
  | zero =>
    exact ⟨0, by simp, fun _ _ => by simp [multiLayerAverage]⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, hP, hPf⟩ := hf
    obtain ⟨Q, hQ, hQg⟩ := hg
    exact ⟨P + Q, (MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ), fun k hk => by
      simp [hPf k hk, hQg k hk, multiLayerAverage, expect_add_distrib]⟩
  | smul a f _ hf =>
    obtain ⟨P, hP, hPf⟩ := hf
    exact ⟨a • P, (MvPolynomial.totalDegree_smul_le a P).trans hP, fun k hk => by
      simp [hPf k hk, multiLayerAverage, mul_expect]⟩

/-! ### Exact Minsky–Papert threshold degree bounds for `tribes` -/

/-- **PTF degree upper bound for Tribes**: `tribes w s` is a polynomial threshold function of
degree at most `s`, witnessed by `(∏ j, (w - weight_j x)) - 1 / 2` [MinskyPapert1969]. -/
theorem isPTF_tribes (w s : ℕ) : IsPTF s (tribes w s) := by
  let blockGap : Fin s → BitString (s * w) → ℝ := fun j x =>
    ∑ i : Fin w, (1 - bitVal ℝ (x (finProdFinEquiv (j, i))))
  let p : BitString (s * w) → ℝ := fun x => (∏ j : Fin s, blockGap j x) - 1 / 2
  have hgap_deg (j : Fin s) : blockGap j ∈ lowDegree ℝ (Fin (s * w)) 1 := by
    have hfun : blockGap j =
        ∑ i : Fin w, ((fun _ : BitString (s * w) => (1 : ℝ)) -
          fun x => bitVal ℝ (x (finProdFinEquiv (j, i)))) := by
      funext x
      simp only [blockGap, Finset.sum_apply, Pi.sub_apply]
    rw [hfun]
    exact sum_mem_lowDegree _ fun i _ =>
      sub_mem (const_mem_lowDegree 1 1) (bitVal_mem_lowDegree (finProdFinEquiv (j, i)))
  have hp_deg : p ∈ lowDegree ℝ (Fin (s * w)) s := by
    have hfun : p = (∏ j : Fin s, blockGap j) - fun _ => (1 / 2 : ℝ) := by
      funext x
      simp only [p, Pi.sub_apply, Finset.prod_apply]
    rw [hfun]
    refine sub_mem ?_ (const_mem_lowDegree s (1 / 2))
    simpa only [card_univ, Fintype.card_fin, mul_one] using
      prod_mem_lowDegree (univ : Finset (Fin s)) fun j _ => hgap_deg j
  refine isPTF_iff.2 ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp_deg, fun x => ?_⟩
  by_cases h : tribes w s x = true
  · obtain ⟨j₀, hj₀⟩ := tribes_eq_true_iff.1 h
    have hzero : blockGap j₀ x = 0 :=
      sum_eq_zero fun i _ => by rw [hj₀ i, bitVal_true, sub_self]
    have hprod : ∏ j : Fin s, blockGap j x = 0 := prod_eq_zero (mem_univ j₀) hzero
    rw [h, signVal_true]
    dsimp only [p]
    rw [hprod]
    norm_num
  · have hfalse : tribes w s x = false := Bool.eq_false_iff.2 h
    have hge1 : ∀ j : Fin s, (1 : ℝ) ≤ blockGap j x := fun j => by
      have hex : ∃ i : Fin w, x (finProdFinEquiv (j, i)) = false := by
        by_contra hall
        push Not at hall
        exact h (tribes_eq_true_iff.2 ⟨j, fun i => Bool.eq_true_of_not_eq_false (hall i)⟩)
      obtain ⟨i₀, hi₀⟩ := hex
      have hnonneg : ∀ i ∈ (univ : Finset (Fin w)),
          (0 : ℝ) ≤ 1 - bitVal ℝ (x (finProdFinEquiv (j, i))) := fun i _ => by
        cases x (finProdFinEquiv (j, i)) <;> simp only [bitVal_false, bitVal_true] <;> norm_num
      calc (1 : ℝ) = 1 - bitVal ℝ (x (finProdFinEquiv (j, i₀))) := by
            rw [hi₀, bitVal_false, sub_zero]
        _ ≤ ∑ i : Fin w, (1 - bitVal ℝ (x (finProdFinEquiv (j, i)))) :=
            single_le_sum hnonneg (mem_univ i₀)
    have hprod : (1 : ℝ) ≤ ∏ j : Fin s, blockGap j x :=
      Finset.one_le_prod₀ fun j _ => hge1 j
    rw [hfalse, signVal_false]
    dsimp only [p]
    linarith

/-- On any block-weight vector `k` with `∀ j, k j ≤ w` and some full block `k j = w`, every string
in `blockLayer w s k` satisfies `tribes w s x = true`, so any PTF polynomial `p` for `tribes w s`
has strictly negative average over `blockLayer w s k`. -/
private theorem multiLayerAverage_neg_of_eq_width {w s : ℕ} {p : BitString (s * w) → ℝ}
    (hpsign : ∀ x, 0 < signVal (tribes w s x) * p x) {k : Fin s → ℕ} (hk : ∀ j, k j ≤ w)
    (hex : ∃ j, k j = w) : multiLayerAverage w s p k < 0 := by
  rw [multiLayerAverage, ← neg_pos, ← expect_neg_distrib]
  have hpt : ∀ x ∈ blockLayer w s k, 0 < -p x := fun x hx => by
    have htribes : tribes w s x = true := by
      obtain ⟨j, hj⟩ := hex
      have hwx : weight (fun i : Fin w => x (finProdFinEquiv (j, i))) = w :=
        hj ▸ (mem_filter.1 hx).2 j
      refine tribes_eq_true_iff.2 ⟨j, fun i => ?_⟩
      by_contra hfalse
      have hlt : weight (fun i' : Fin w => x (finProdFinEquiv (j, i'))) < w := by
        calc weight (fun i' : Fin w => x (finProdFinEquiv (j, i')))
            < #(univ : Finset (Fin w)) :=
              card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun heq => by
                have hmem : i ∈ ({i' : Fin w | x (finProdFinEquiv (j, i')) = true} :
                    Finset (Fin w)) := heq.symm ▸ mem_univ i
                exact hfalse (mem_filter.1 hmem).2⟩)
          _ = w := by rw [card_univ, Fintype.card_fin]
      omega
    have hpos := hpsign x
    rw [htribes, signVal_true, neg_one_mul] at hpos
    exact hpos
  obtain ⟨x₀, hx₀⟩ := blockLayer_nonempty hk
  exact expect_pos' (fun x hx => (hpt x hx).le) ⟨x₀, hx₀, hpt x₀ hx₀⟩

/-- On any block-weight vector `k` with `∀ j, k j < w`, every string in `blockLayer w s k`
satisfies `tribes w s x = false`, so any PTF polynomial `p` for `tribes w s` has strictly positive
average over `blockLayer w s k`. -/
private theorem multiLayerAverage_pos_of_lt_width {w s : ℕ} {p : BitString (s * w) → ℝ}
    (hpsign : ∀ x, 0 < signVal (tribes w s x) * p x) {k : Fin s → ℕ} (hk : ∀ j, k j < w) :
    0 < multiLayerAverage w s p k := by
  have hkle : ∀ j, k j ≤ w := fun j => (hk j).le
  rw [multiLayerAverage]
  have hpt : ∀ x ∈ blockLayer w s k, 0 < p x := fun x hx => by
    have htribes : tribes w s x = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨j, hj⟩ := tribes_eq_true_iff.1 htrue
      have hwx : weight (fun i : Fin w => x (finProdFinEquiv (j, i))) = w := by
        rw [weight, filter_true_of_mem fun i _ => hj i, card_univ, Fintype.card_fin]
      have hkj := (mem_filter.1 hx).2 j
      have := hk j
      omega
    have hpos := hpsign x
    rw [htribes, signVal_false, one_mul] at hpos
    exact hpos
  obtain ⟨x₀, hx₀⟩ := blockLayer_nonempty hkle
  exact expect_pos' (fun x hx => (hpt x hx).le) ⟨x₀, hx₀, hpt x₀ hx₀⟩

/-- Parabolic curve `u_j(t) = w - (t - (2 j + 1)) ^ 2` for `j < m`, `0` for `m ≤ j`. -/
private noncomputable def mpParabola (w s m : ℕ) (j : Fin s) : ℝ[X] :=
  if j.val < m then
    Polynomial.C (w : ℝ) - (Polynomial.X - Polynomial.C ((2 * j.val + 1 : ℕ) : ℝ)) ^ 2
  else 0

private theorem natDegree_mpParabola_le (w s m : ℕ) (j : Fin s) :
    (mpParabola w s m j).natDegree ≤ 2 := by
  dsimp only [mpParabola]
  split_ifs
  · refine (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_C, Nat.zero_le]) ?_)
    calc ((Polynomial.X - Polynomial.C ((2 * j.val + 1 : ℕ) : ℝ)) ^ 2).natDegree
        ≤ 2 * (Polynomial.X - Polynomial.C ((2 * j.val + 1 : ℕ) : ℝ)).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2
          ((natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp only [natDegree_C,
            Nat.zero_le])))
      _ = 2 := mul_one 2
  · simp only [natDegree_zero, Nat.zero_le]

private theorem eval_mpParabola_natCast {w s m t : ℕ} (hmw : (2 * m - 1) ^ 2 ≤ w)
    (ht : t ≤ 2 * m) (j : Fin s) :
    (mpParabola w s m j).eval (t : ℝ) =
      ((if j.val < m then w - ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 else 0 : ℕ) : ℝ) := by
  dsimp only [mpParabola]
  split_ifs with hjm
  · have habs_le : ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ≤ 2 * m - 1 := by omega
    have hsq_le : ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 ≤ w :=
      (Nat.pow_le_pow_left habs_le 2).trans hmw
    simp only [eval_sub, eval_C, eval_pow, eval_X]
    rw [Nat.cast_sub hsq_le, Nat.cast_pow]
    congr 1
    have hz : ((((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs : ℤ)) ^ 2 =
        ((t : ℤ) - (2 * j.val + 1 : ℕ)) ^ 2 := Int.natAbs_sq _
    have hz' := congrArg (Int.cast (R := ℝ)) hz
    simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_sub] using hz'.symm
  · simp only [eval_zero, Nat.cast_zero]

/-- **Minsky–Papert (1969) parabolic-substitution lower bound**: if `m ≤ s` and
`(2 * m - 1) ^ 2 ≤ w`, then any polynomial threshold function computing `tribes w s` has degree
at least `m` [MinskyPapert1969], [ODonnell2014]. -/
theorem le_of_isPTF_tribes {w s m d : ℕ} (hms : m ≤ s) (hmw : (2 * m - 1) ^ 2 ≤ w)
    (hptf : IsPTF d (tribes w s)) : m ≤ d := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact Nat.zero_le _
  have hwpos : 1 ≤ w := (one_le_pow₀ (by omega : 1 ≤ 2 * m - 1)).trans hmw
  obtain ⟨p, hpdeg, hpsign⟩ := isPTF_iff.1 hptf
  obtain ⟨Q, hQdeg, hQeval⟩ :=
    exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage (w := w) (s := s)
      (mem_lowDegree_iff_fourierCoeff_eq_zero.2 hpdeg)
  let R : ℝ[X] := MvPolynomial.aeval (mpParabola w s m) Q
  have hRdeg : R.natDegree ≤ 2 * d :=
    (MvPolynomial.natDegree_aeval_le_mul (natDegree_mpParabola_le w s m) Q).trans
      ((Nat.mul_le_mul_right 2 hQdeg).trans_eq (mul_comm d 2))
  let kVec (t : ℕ) (j : Fin s) : ℕ :=
    if j.val < m then w - ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 else 0
  have hReval (t : ℕ) (ht : t ≤ 2 * m) :
      R.eval (t : ℝ) = MvPolynomial.eval (fun j : Fin s => (kVec t j : ℝ)) Q := by
    rw [MvPolynomial.eval_polynomial_aeval]
    exact congrArg (fun v => MvPolynomial.eval v Q)
      (funext fun j => eval_mpParabola_natCast hmw ht j)
  have hRodd (t : ℕ) (ht : t ≤ 2 * m) (hodd : t % 2 = 1) : R.eval (t : ℝ) < 0 := by
    have hkle : ∀ j, kVec t j ≤ w := fun j => by
      dsimp only [kVec]
      split_ifs <;> omega
    rw [hReval t ht, hQeval (kVec t) hkle]
    refine multiLayerAverage_neg_of_eq_width hpsign hkle ⟨⟨t / 2, by omega⟩, ?_⟩
    have hlt : t / 2 < m := by omega
    have hdiff : ((t : ℤ) - (2 * (t / 2) + 1 : ℕ)) = 0 := by omega
    simp only [kVec, hlt, ↓reduceIte]
    rw [hdiff]
    simp
  have hReven (t : ℕ) (ht : t ≤ 2 * m) (heven : t % 2 = 0) : 0 < R.eval (t : ℝ) := by
    have hklt : ∀ j, kVec t j < w := fun j => by
      dsimp only [kVec]
      split_ifs with hjm
      · have hsq_pos : 1 ≤ ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs ^ 2 :=
          one_le_pow₀ (by omega : 1 ≤ ((t : ℤ) - (2 * j.val + 1 : ℕ)).natAbs)
        omega
      · omega
    rw [hReval t ht, hQeval (kVec t) fun j => (hklt j).le]
    exact multiLayerAverage_pos_of_lt_width hpsign hklt
  have hpts_mono : StrictMono (fun i : Fin (2 * m + 1) => (i.val : ℝ)) := fun _ _ hij =>
    Nat.cast_lt.2 hij
  have halt : ∀ i : Fin (2 * m),
      R.eval ((i.castSucc : Fin (2 * m + 1)).val : ℝ) *
        R.eval ((i.succ : Fin (2 * m + 1)).val : ℝ) < 0 := fun i => by
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases Nat.mod_two_eq_zero_or_one i.val with hev | hod
    · nlinarith [hReven i.val (by omega) hev, hRodd (i.val + 1) (by omega) (by omega)]
    · nlinarith [hRodd i.val (by omega) hod, hReven (i.val + 1) (by omega) (by omega)]
  have h2m : 2 * m ≤ R.natDegree := le_natDegree_of_alt_sign hpts_mono halt
  omega

/-- General `min s ((Nat.sqrt w + 1) / 2)` PTF degree lower bound for `tribes w s`
[MinskyPapert1969]. -/
theorem min_sqrt_le_of_isPTF_tribes {w s d : ℕ} (hptf : IsPTF d (tribes w s)) :
    min s ((Nat.sqrt w + 1) / 2) ≤ d := by
  set m := min s ((Nat.sqrt w + 1) / 2)
  refine le_of_isPTF_tribes (min_le_left _ _) ?_ hptf
  have hm : m ≤ (Nat.sqrt w + 1) / 2 := min_le_right _ _
  have h2m : 2 * m - 1 ≤ Nat.sqrt w := by omega
  calc (2 * m - 1) ^ 2 ≤ (Nat.sqrt w) ^ 2 := Nat.pow_le_pow_left h2m 2
    _ = Nat.sqrt w * Nat.sqrt w := sq _
    _ ≤ w := Nat.sqrt_le w

/-- **Minsky–Papert (1969) exact `Ω(n ^ (1 / 3))` lower bound**: for every `m : ℕ` and `d < m`,
no polynomial threshold function of degree `d` computes `tribes (4 * m ^ 2) m` (which has
`4 * m ^ 3` variables and depth-2 monotone DNF size `m + 1`) [MinskyPapert1969],
[ODonnell2014]. -/
theorem not_isPTF_minskyPapert_of_lt {m d : ℕ} (hd : d < m) :
    ¬ IsPTF d (tribes (4 * m ^ 2) m) := by
  intro hptf
  have hmw : (2 * m - 1) ^ 2 ≤ 4 * m ^ 2 := by
    calc (2 * m - 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      _ = 4 * m ^ 2 := by ring
  have hle := le_of_isPTF_tribes le_rfl hmw hptf
  omega

/-! ### Depth-2 AC⁰ separations against sub-`n ^ (1 / 3)` PTFs -/

/-- The `n`-th slice of the Minsky–Papert language: `tribes (4 * m ^ 2) m` when
`n = m * (4 * m ^ 2)` and constant `false` otherwise. -/
private noncomputable def minskyPapertSlice (n : ℕ) : BitString n → Bool :=
  open scoped Classical in
  if h : ∃ m : ℕ, m * (4 * m ^ 2) = n then
    fun x => tribes (4 * (Nat.find h) ^ 2) (Nat.find h)
      (fun i => x (Fin.cast (Nat.find_spec h) i))
  else fun _ => false

/-- The Minsky–Papert language: a monotone depth-2 DNF language in `AC0GateDepth 2` whose slices
at length `n = 4 * m ^ 3` require PTF degree `m = (n / 4) ^ (1 / 3)`. -/
noncomputable def minskyPapertLang : Language Bool :=
  Language.ofSlices minskyPapertSlice

private theorem minskyPapert_inj {m₁ m₂ : ℕ} (h : m₁ * (4 * m₁ ^ 2) = m₂ * (4 * m₂ ^ 2)) :
    m₁ = m₂ := by
  have hcube : m₁ ^ 3 = m₂ ^ 3 := by
    have h1 : m₁ * (4 * m₁ ^ 2) = 4 * m₁ ^ 3 := by ring
    have h2 : m₂ * (4 * m₂ ^ 2) = 4 * m₂ ^ 3 := by ring
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Nat.pow_lt_pow_left hlt (by norm_num)).ne hcube
  · exact (Nat.pow_lt_pow_left hgt (by norm_num)).ne' hcube

private theorem tribes_cast_eq {m m' : ℕ} (hm : m' = m)
    (hspec : m' * (4 * m' ^ 2) = m * (4 * m ^ 2)) :
    (fun x : BitString (m * (4 * m ^ 2)) =>
      tribes (4 * m' ^ 2) m' (fun i => x (Fin.cast hspec i))) = tribes (4 * m ^ 2) m := by
  subst hm
  rfl

/-- At input length `m * (4 * m ^ 2) = 4 * m ^ 3`, `minskyPapertLang` evaluates to
`tribes (4 * m ^ 2) m`. -/
theorem minskyPapertLang_slice_cube (m : ℕ) :
    minskyPapertLang.slice (m * (4 * m ^ 2)) = tribes (4 * m ^ 2) m := by
  classical
  rw [minskyPapertLang, Language.slice_ofSlices, minskyPapertSlice]
  have hex : ∃ m' : ℕ, m' * (4 * m' ^ 2) = m * (4 * m ^ 2) := ⟨m, rfl⟩
  rw [dite_eq_left hex]
  exact tribes_cast_eq (minskyPapert_inj (Nat.find_spec hex)) (Nat.find_spec hex)

/-- Identity homomorphism on `Unbounded.signature`, used for constant-`false` circuits. -/
private def unboundedIdHom : Unbounded.signature.Hom Unbounded.signature :=
  ⟨id, fun _ => rfl⟩

private instance : unboundedIdHom.Preserves Unbounded.interpretation Unbounded.interpretation :=
  ⟨fun _ _ => rfl⟩

private theorem exists_tribesCircuit_cast {m n : ℕ} (hspec : m * (4 * m ^ 2) = n) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation
        (single fun x : BitString n => tribes (4 * m ^ 2) m (fun i => x (Fin.cast hspec i))) ∧
      C.depth ≤ 2 ∧ C.size ≤ n + 1 := by
  subst hspec
  refine ⟨tribesCircuit (4 * m ^ 2) m, fun x => funext fun j => ?_, depth_tribesCircuit_le, ?_⟩
  · rw [Fin.eq_zero j, eval_tribesCircuit, single]
    rfl
  · rw [size_tribesCircuit]
    have hm_le : m ≤ m * (4 * m ^ 2) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact le_rfl
      · have h1 : 1 ≤ 4 * m ^ 2 := by
          have : 1 ≤ m ^ 2 := one_le_pow₀ hmpos
          omega
        exact Nat.le_mul_of_pos_right m h1
    omega

private theorem exists_constFalseCircuit (n : ℕ) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single fun _ : BitString n => false) ∧
      C.depth ≤ 2 ∧ C.size ≤ n + 1 := by
  refine ⟨Unbounded.constCircuit unboundedIdHom false, fun x => funext fun j => ?_,
    (Unbounded.depth_constCircuit_le (φ := unboundedIdHom) false).trans (by omega),
    (Unbounded.size_constCircuit (φ := unboundedIdHom) false).le.trans (Nat.le_add_left 1 n)⟩
  rw [Unbounded.eval_constCircuit, single]

/-- `minskyPapertLang` is decided by linear-size depth-2 unbounded fan-in circuits
(`AC0GateDepth 2`). -/
theorem minskyPapertLang_mem_AC0GateDepth_two : minskyPapertLang ∈ AC0GateDepth 2 := by
  classical
  refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
  rw [minskyPapertLang, Language.slice_ofSlices, minskyPapertSlice]
  by_cases h : ∃ m : ℕ, m * (4 * m ^ 2) = n
  · rw [dite_eq_left h]
    exact exists_tribesCircuit_cast (Nat.find_spec h)
  · rw [dite_eq_right h]
    exact exists_constFalseCircuit n

/-- If `D (m * (4 * m ^ 2)) < m` for some `m`, then `minskyPapertLang` is not computed by
degree-`D n` polynomial threshold functions. -/
theorem not_forall_isPTF_minskyPapertLang {D : ℕ → ℕ}
    (hD : ∃ m : ℕ, D (m * (4 * m ^ 2)) < m) :
    ¬ ∀ n, IsPTF (D n) (minskyPapertLang.slice n) := by
  intro hall
  obtain ⟨m, hm⟩ := hD
  have hslice := hall (m * (4 * m ^ 2))
  rw [minskyPapertLang_slice_cube m] at hslice
  exact not_isPTF_minskyPapert_of_lt hm hslice

/-- **AC⁰ depth-2 separation from `o(n ^ (1 / 3))`-degree PTFs**: no degree envelope `D` satisfying
`D n = o(n ^ (1 / 3))` suffices to represent `minskyPapertLang ∈ AC0GateDepth 2` as polynomial
threshold functions [MinskyPapert1969]. -/
theorem not_forall_isPTF_minskyPapertLang_of_littleO {D : ℕ → ℕ}
    (hD : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n ≥ N, (D n : ℝ) < c * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ ∀ n, IsPTF (D n) (minskyPapertLang.slice n) := by
  obtain ⟨N, hN⟩ := hD (1 / 2) (by norm_num)
  set m := max N 1
  have hcube_ge : N ≤ m * (4 * m ^ 2) := by
    have hm1 : 1 ≤ m := le_max_right N 1
    have h4 : 1 ≤ 4 * m ^ 2 := by
      have : 1 ≤ m ^ 2 := one_le_pow₀ hm1
      omega
    exact (le_max_left N 1).trans (Nat.le_mul_of_pos_right m h4)
  have hlt_real := hN (m * (4 * m ^ 2)) hcube_ge
  have hrpow : ((m * (4 * m ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (m : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (m * (4 * m ^ 2) : ℕ) := Nat.cast_nonneg _
    have h8 : ((m * (4 * m ^ 2) : ℕ) : ℝ) ≤ ((2 * (m : ℝ)) ^ (3 : ℕ)) := by
      push_cast
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [sq_nonneg (m : ℝ)]
    calc ((m * (4 * m ^ 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((2 * (m : ℝ)) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hnonneg h8 (by norm_num)
      _ = 2 * (m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hDm_real : (D (m * (4 * m ^ 2)) : ℝ) < (m : ℝ) := by linarith
  have hDm : D (m * (4 * m ^ 2)) < m := by exact_mod_cast hDm_real
  exact not_forall_isPTF_minskyPapertLang ⟨m, hDm⟩

/-- **Strict constant-degree PTF hierarchy inside `AC0GateDepth 2`**: for every `d : ℕ`, there is
a depth-2 monotone DNF language in `AC0GateDepth 2` whose every slice is a degree-`(d + 1)` PTF
but not every slice is a degree-`d` PTF [MinskyPapert1969]. -/
theorem exists_mem_AC0GateDepth_two_isPTF_succ_not_isPTF (d : ℕ) :
    ∃ L ∈ AC0GateDepth 2,
      (∀ n, IsPTF (d + 1) (L.slice n)) ∧ ¬ (∀ n, IsPTF d (L.slice n)) := by
  let m := d + 1
  let sliceFn : ∀ n, BitString n → Bool := fun n =>
    if h : m * (4 * m ^ 2) = n then
      fun x => tribes (4 * m ^ 2) m (fun i => x (Fin.cast h i))
    else fun _ => false
  refine ⟨Language.ofSlices sliceFn, ?_, ?_, ?_⟩
  · refine ⟨fun n => n + 1, by fun_prop, fun n => ?_⟩
    rw [Language.slice_ofSlices]
    dsimp only [sliceFn]
    by_cases h : m * (4 * m ^ 2) = n
    · rw [dite_eq_left h]
      exact exists_tribesCircuit_cast h
    · rw [dite_eq_right h]
      exact exists_constFalseCircuit n
  · intro n
    rw [Language.slice_ofSlices]
    dsimp only [sliceFn]
    by_cases h : m * (4 * m ^ 2) = n
    · rw [dite_eq_left h]
      subst h
      exact isPTF_tribes (4 * m ^ 2) m
    · rw [dite_eq_right h]
      refine isPTF_iff.2 ⟨fun _ => (1 : ℝ), fun S hS => ?_, fun _ => by
        rw [signVal_false]
        norm_num⟩
      exact fourierCoeff_eq_zero_of_mem_lowDegree (const_mem_lowDegree (d + 1) (1 : ℝ)) hS
  · intro hall
    have hslice := hall (m * (4 * m ^ 2))
    rw [Language.slice_ofSlices] at hslice
    dsimp only [sliceFn] at hslice
    rw [dite_eq_left rfl] at hslice
    exact not_isPTF_minskyPapert_of_lt (Nat.lt_succ_self d) hslice

end Cslib.BitString
