/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.SignRankMarginSeparation.Isotropic
public import CslibFrontier.Computability.Communication.SignRankMarginSeparation.SparseForster
public import CslibFrontier.Computability.Communication.SignRankMarginSeparation.OrCompose
public import CslibFrontier.Computability.Communication.SignRankMarginSeparation.OrEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Sparse Forster Bound and Exponential Separation of Sign-Rank and Margin Complexity

Umbrella module re-exporting the four-stage development under
`CslibFrontier.Computability.Communication.SignRankMarginSeparation`:

* `CslibFrontier.Computability.Communication.SignRankMarginSeparation.Isotropic`:
  Euclidean sphere grid covering (`gridColor`, `norm_sub_le_of_gridColor_eq`) and approximate
  isotropic unit vectors (`exists_isotropic_unit_vectors`).
* `CslibFrontier.Computability.Communication.SignRankMarginSeparation.SparseForster`:
  one-sided sparse Forster lower bounds (`oneSided_sparse_forster_bound`,
  `oneSided_sparse_forster_l2_opNorm`).
* `CslibFrontier.Computability.Communication.SignRankMarginSeparation.OrCompose`:
  submultiplicative spectral and `ℓ¹` bounds for `tensorPow`, `OR`-composition (`orCompose`), and
  the general direct-sum lower bound (`oneSided_directSum_orCompose`).
* `CslibFrontier.Computability.Communication.SignRankMarginSeparation.OrEq`:
  explicit `OR` of Equality tests (`orEq`, `orEqAlphabet`), exponential sign-rank and `UPP`
  lower bounds, linear margin-complexity upper bound, and the unconditional exponential separation
  (`exponential_signRank_marginComplexity_separation`, `log_card_le_mul_signRank_orEq`).

This file additionally proves the block-one-hot reductions from `orEq` to **sparse disjointness**
(`sparseDisjointness`) and **Hamming-distance thresholds** (`hammingThreshold`), separating
sign-rank from margin complexity on both families.

The formalization is motivated by the results announced in the public ECCC abstract of
Gabriel Hart and Kaave Hosseini (ECCC TR26-306) [HartHosseini2026], addressing a question
attributed in that abstract to Linial, Mendelson, Schechtman, and Shraibman (2007). Only the
public ECCC abstract was consulted; all theorem statements and proofs are self-contained
constructions on the canonical `Cslib.Communication` definitions.

## Main definitions

* `Cslib.Communication.sparseDisjointness`: canonical `disjointness` restricted to weight-`k`
  bitstrings.
* `Cslib.Communication.hammingThreshold`: Hamming-distance threshold `d_H(x, y) ≤ t` on bitstrings.

## Main results

* `Cslib.Communication.two_pow_le_four_mul_signRank_sparseDisjointness`,
  `Cslib.Communication.marginComplexity_sparseDisjointness_le`,
  `Cslib.Communication.two_pow_le_four_mul_signRank_hammingThreshold`: sparse disjointness and
  Hamming-distance threshold lower and upper bounds.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [N. Alon, S. Moran and A. Yehudayoff, *Sign rank versus VC dimension*][AlonMoranYehudayoff2016]
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [R. Paturi and J. Simon, *Probabilistic communication complexity*][PaturiSimon1986]
* [G. Hart and K. Hosseini, *Exponential Separation of Sign-Rank and Margin
  Complexity*][HartHosseini2026]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

public section

namespace Cslib.Communication

/-! ### Section 7: Sparse Disjointness and Hamming-Distance Thresholds -/

/-- Canonical `k`-sparse disjointness on `n`-bit strings: `disjointness` restricted to bitstrings
of exact Hamming weight `k`. -/
@[expose] def sparseDisjointness (n k : ℕ)
    (x y : {s : BitString n // #{i : Fin n | s i = true} = k}) : Bool :=
  disjointness x.val y.val

/-- Block-one-hot encoding of `x : Fin k → Fin m` as a weight-`k` bitstring of length `k * m`. -/
private def blockOneHot {k m : ℕ} (x : Fin k → Fin m) : BitString (k * m) :=
  fun p => decide (x (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2)

/-- Every `blockOneHot x` has exact Hamming weight `k`. -/
private theorem blockOneHot_weight {k m : ℕ} (x : Fin k → Fin m) :
    #{p : Fin (k * m) | blockOneHot x p = true} = k := by
  have hbij : #{p : Fin (k * m) | blockOneHot x p = true} = #(univ : Finset (Fin k)) := by
    refine Finset.card_bij (fun p _ => (finProdFinEquiv.symm p).1) ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [blockOneHot, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hp₁ hp₂
      apply finProdFinEquiv.symm.injective
      exact Prod.ext heq (hp₁.symm.trans (by rw [heq, hp₂]))
    · intro i _
      refine ⟨finProdFinEquiv (i, x i), ?_, by simp only [Equiv.symm_apply_apply]⟩
      simp only [blockOneHot, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply,
        decide_eq_true_eq]
  rw [hbij, card_univ, Fintype.card_fin]

/-- Disjointness on `blockOneHot` encodings reduces to negated `orEq`. -/
private theorem disjointness_blockOneHot {k m : ℕ} (x y : Fin k → Fin m) :
    disjointness (blockOneHot x) (blockOneHot y) = !(orEq k m x y) := by
  apply Bool.eq_iff_iff.2
  simp only [disjointness, orEq, orCompose, equality, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_exists]
  constructor
  · intro h i hxy
    have hp := h (finProdFinEquiv (i, x i))
    simp only [blockOneHot, Equiv.symm_apply_apply, decide_true, hxy, Bool.and_self,
      Bool.true_eq_false] at hp
  · intro h p
    simp only [blockOneHot, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hx : x (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2
    · right
      intro hy
      exact h (finProdFinEquiv.symm p).1 (hx.trans hy.symm)
    · exact Or.inl hx

/-- **Exponential sign-rank lower bound for sparse disjointness:**
for `k ≥ 1` and `m ≥ orEqAlphabet k`, `2 ^ k ≤ 4 * signRank (sparseDisjointness (k * m) k)`. -/
theorem two_pow_le_four_mul_signRank_sparseDisjointness {k m : ℕ}
    (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ k ≤ 4 * signRank (sparseDisjointness (k * m) k) := by
  let emb : (Fin k → Fin m) → {s : BitString (k * m) // #{i : Fin (k * m) | s i = true} = k} :=
    fun x => ⟨blockOneHot x, blockOneHot_weight x⟩
  have hcomp : (fun x y => sparseDisjointness (k * m) k (emb x) (emb y)) =
      (fun x y => !(orEq k m x y)) := by
    ext x y
    exact disjointness_blockOneHot x y
  have hle : signRank (orEq k m) ≤ signRank (sparseDisjointness (k * m) k) := by
    rw [← signRank_not (orEq k m), ← hcomp]
    exact signRank_comap_le (sparseDisjointness (k * m) k) emb emb
  exact (two_pow_le_four_mul_signRank_orEq hk hm).trans (Nat.mul_le_mul_left 4 hle)

/-- Norm bound `‖u x‖ ≤ 1` for the Alice embedding in `marginComplexity_sparseDisjointness_le`. -/
private theorem sparseDisjointness_u_norm (n k : ℕ)
    (x : {s : BitString n // #{i : Fin n | s i = true} = k}) :
    ‖WithLp.toLp 2 (Sum.elim (fun _ : Unit => -1 / √(2 * (k : ℝ) + 1))
      (fun i : Fin n => if x.val i = true then √2 / √(2 * (k : ℝ) + 1) else 0))‖ ≤ 1 := by
  let s : ℝ := √(2 * (k : ℝ) + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsq : ‖WithLp.toLp 2 (Sum.elim (fun _ : Unit => -1 / s)
      (fun i : Fin n => if x.val i = true then √2 / s else 0))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
    change ‖-1 / s‖ ^ 2 + ∑ i : Fin n, ‖if x.val i = true then √2 / s else 0‖ ^ 2 = 1
    have hterm : ∀ i : Fin n, ‖if x.val i = true then √2 / s else 0‖ ^ 2 =
        if x.val i = true then 2 / s ^ 2 else 0 := by
      intro i
      split_ifs
      · rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
      · rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    simp_rw [hterm]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, x.property, nsmul_eq_mul,
      Real.norm_eq_abs, sq_abs, div_pow, neg_one_sq, mul_div_assoc', ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hs_pos.ne')]
    linarith
  exact ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [one_pow] using hsq)).le

/-- Norm bound `‖v y‖ ≤ 2 * k + 1` for the Bob embedding in
`marginComplexity_sparseDisjointness_le`. -/
private theorem sparseDisjointness_v_norm (n k : ℕ)
    (y : {s : BitString n // #{i : Fin n | s i = true} = k}) :
    ‖WithLp.toLp 2 (Sum.elim (fun _ : Unit => √(2 * (k : ℝ) + 1))
      (fun i : Fin n => if y.val i = true then √2 * √(2 * (k : ℝ) + 1) else 0))‖ ≤
      2 * (k : ℝ) + 1 := by
  let s : ℝ := √(2 * (k : ℝ) + 1)
  have hss : s ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hsq : ‖WithLp.toLp 2 (Sum.elim (fun _ : Unit => s)
      (fun i : Fin n => if y.val i = true then √2 * s else 0))‖ ^ 2 = (2 * (k : ℝ) + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_unique]
    change ‖s‖ ^ 2 + ∑ i : Fin n, ‖if y.val i = true then √2 * s else 0‖ ^ 2 =
      (2 * (k : ℝ) + 1) ^ 2
    have hterm : ∀ i : Fin n, ‖if y.val i = true then √2 * s else 0‖ ^ 2 =
        if y.val i = true then 2 * s ^ 2 else 0 := by
      intro i
      split_ifs
      · rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
      · rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    simp_rw [hterm]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, y.property, nsmul_eq_mul,
      Real.norm_eq_abs, sq_abs, hss]
    ring
  exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq).le

/-- Inner-product evaluation for the sparse-disjointness factorization matrix. -/
private theorem sparseDisjointness_inner_eval (n k : ℕ)
    (x y : {s : BitString n // #{i : Fin n | s i = true} = k}) :
    let s : ℝ := √(2 * (k : ℝ) + 1)
    let u : EuclideanSpace ℝ (Unit ⊕ Fin n) :=
      WithLp.toLp 2 (Sum.elim (fun _ => -1 / s)
        (fun i => if x.val i = true then √2 / s else 0))
    let v : EuclideanSpace ℝ (Unit ⊕ Fin n) :=
      WithLp.toLp 2 (Sum.elim (fun _ => s)
        (fun i => if y.val i = true then √2 * s else 0))
    ⟪u, v⟫ = 2 * (∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0) - 1 := by
  intro s u v
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  change inner ℝ (-1 / s) s +
      ∑ i : Fin n, inner ℝ (if x.val i = true then √2 / s else 0)
        (if y.val i = true then √2 * s else 0) = _
  have h1 : inner ℝ (-1 / s) s = -1 := by
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_div_cancel₀ (-1) hs_pos.ne'
  have h2 : ∀ i : Fin n,
      inner ℝ (if x.val i = true then √2 / s else 0) (if y.val i = true then √2 * s else 0) =
        if (x.val i && y.val i) = true then 2 else 0 := by
    intro i
    cases hx : x.val i <;> cases hy : y.val i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self, inner_zero_left]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, inner_zero_left]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, inner_zero_right]
    · simp only [↓reduceIte, Bool.and_self, RCLike.inner_apply, conj_trivial]
      calc √2 * s * (√2 / s) = (√2 * √2) * (s / s) := by ring
        _ = 2 := by rw [Real.mul_self_sqrt zero_le_two, div_self hs_pos.ne', mul_one]
  simp_rw [h2]
  rw [h1, mul_sum]
  have hmul : (∑ i : Fin n, if (x.val i && y.val i) = true then (2 : ℝ) else 0) =
      ∑ i : Fin n, 2 * if (x.val i && y.val i) = true then (1 : ℝ) else 0 :=
    sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hmul]
  ring

/-- **Linear margin complexity upper bound for `k`-sparse disjointness** (independent of `n`!):
`marginComplexity (sparseDisjointness n k) ≤ 2 * k + 1` for all `n, k`. -/
theorem marginComplexity_sparseDisjointness_le (n k : ℕ) :
    marginComplexity (sparseDisjointness n k) ≤ 2 * (k : ℝ) + 1 := by
  let X := {s : BitString n // #{i : Fin n | s i = true} = k}
  let s : ℝ := √(2 * (k : ℝ) + 1)
  let u : X → EuclideanSpace ℝ (Unit ⊕ Fin n) := fun x =>
    WithLp.toLp 2 (Sum.elim (fun _ => -1 / s)
      (fun i => if x.val i = true then √2 / s else 0))
  let v : X → EuclideanSpace ℝ (Unit ⊕ Fin n) := fun y =>
    WithLp.toLp 2 (Sum.elim (fun _ => s)
      (fun i => if y.val i = true then √2 * s else 0))
  let F : Matrix X X ℝ := Matrix.of fun x y => ⟪u x, v y⟫
  have hF : HasFactorNorm (2 * (k : ℝ) + 1) F :=
    HasFactorNorm.of_innerProductSpace (by positivity) u v
      (sparseDisjointness_u_norm n k) (sparseDisjointness_v_norm n k) fun _ _ => rfl
  refine marginComplexity_le hF fun x y => ?_
  have hF_eval : F x y =
      2 * (∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0) - 1 :=
    sparseDisjointness_inner_eval n k x y
  rw [hF_eval]
  cases hf : sparseDisjointness n k x y
  · simp only [signMatrix_apply, hf, Bool.false_eq_true, ↓reduceIte, mul_one]
    simp only [sparseDisjointness, disjointness, decide_eq_false_iff_not, not_forall,
      Bool.not_eq_false] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    have hge1 : (1 : ℝ) ≤ ∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0 := by
      have hsingle := single_le_sum
        (f := fun i : Fin n => if (x.val i && y.val i) = true then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
      simpa only [hi₀, ↓reduceIte] using hsingle
    linarith
  · simp only [signMatrix_apply, hf, ↓reduceIte, mul_neg, mul_one]
    simp only [sparseDisjointness, disjointness, decide_eq_true_eq] at hf
    have hzero : (∑ i : Fin n, if (x.val i && y.val i) = true then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun i _ => by simp only [hf i, Bool.false_eq_true, ↓reduceIte]
    rw [hzero]
    norm_num

/-- Hamming-distance threshold function on `n`-bit strings: `true` iff the Hamming distance
between `x` and `y` is at most `t`. -/
@[expose] def hammingThreshold (n t : ℕ) (x y : BitString n) : Bool :=
  decide (#{i : Fin n | x i ≠ y i} ≤ t)

/-- Hamming distance between `blockOneHot x` and `blockOneHot y` satisfies
`d_H + 2 * #{i | x i = y i} = 2 * k`. -/
private theorem hammingDist_blockOneHot {k m : ℕ} (x y : Fin k → Fin m) :
    #{p : Fin (k * m) | blockOneHot x p ≠ blockOneHot y p} +
      2 * #{i : Fin k | x i = y i} = 2 * k := by
  have hsum : #{p : Fin (k * m) | blockOneHot x p ≠ blockOneHot y p} =
      ∑ i : Fin k, #{a : Fin m | decide (x i = a) ≠ decide (y i = a)} := by
    rw [Finset.card_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [blockOneHot, Equiv.symm_apply_apply]
  have hfiber : ∀ i : Fin k,
      #{a : Fin m | decide (x i = a) ≠ decide (y i = a)} = if x i = y i then 0 else 2 := by
    intro i
    by_cases hxy : x i = y i
    · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte]
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ => id)
    · simp only [hxy, ↓reduceIte]
      have hset : (univ.filter fun a : Fin m => decide (x i = a) ≠ decide (y i = a)) =
          {x i, y i} := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases hxa : x i = a
        · subst hxa
          have hyx : y i ≠ x i := Ne.symm hxy
          simp only [decide_true, hyx, decide_false, ne_eq, Bool.true_eq_false,
            not_false_eq_true, true_or]
        · by_cases hya : y i = a
          · subst hya
            simp only [hxa, decide_false, decide_true, ne_eq, Bool.false_eq_true,
              not_false_eq_true, or_true]
          · simp only [hxa, hya, decide_false, ne_eq, not_true_eq_false, false_iff, not_or]
            exact ⟨Ne.symm hxa, Ne.symm hya⟩
      rw [hset, card_pair hxy]
  rw [hsum]
  simp_rw [hfiber]
  have hadd : (∑ i : Fin k, if x i = y i then 0 else 2) +
      (∑ i : Fin k, if x i = y i then 2 else 0) = 2 * k := by
    rw [← sum_add_distrib]
    have h2 : ∀ i : Fin k, (if x i = y i then 0 else 2) + (if x i = y i then 2 else 0) = 2 := by
      intro i
      split_ifs <;> norm_num
    simp_rw [h2]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmatch : (∑ i : Fin k, if x i = y i then 2 else 0) = 2 * #{i : Fin k | x i = y i} := by
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Exponential sign-rank lower bound for Hamming-distance thresholds:**
for `k ≥ 1` and `m ≥ orEqAlphabet k`,
`2 ^ k ≤ 4 * signRank (hammingThreshold (k * m) (2 * k - 2))`. -/
theorem two_pow_le_four_mul_signRank_hammingThreshold {k m : ℕ}
    (hk : 1 ≤ k) (hm : orEqAlphabet k ≤ m) :
    2 ^ k ≤ 4 * signRank (hammingThreshold (k * m) (2 * k - 2)) := by
  have hcomp : (fun x y : Fin k → Fin m =>
      hammingThreshold (k * m) (2 * k - 2) (blockOneHot x) (blockOneHot y)) = orEq k m := by
    ext x y
    apply Bool.eq_iff_iff.2
    simp only [hammingThreshold, orEq, orCompose, equality, decide_eq_true_eq]
    have hdist := hammingDist_blockOneHot x y
    constructor
    · intro hle
      have hpos : 0 < #{i : Fin k | x i = y i} := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
      exact ⟨i, (mem_filter.1 hi).2⟩
    · rintro ⟨i, hi⟩
      have hpos : 1 ≤ #{i : Fin k | x i = y i} :=
        Finset.card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
      omega
  have hle : signRank (orEq k m) ≤ signRank (hammingThreshold (k * m) (2 * k - 2)) := by
    rw [← hcomp]
    exact signRank_comap_le (hammingThreshold (k * m) (2 * k - 2)) blockOneHot blockOneHot
  exact (two_pow_le_four_mul_signRank_orEq hk hm).trans (Nat.mul_le_mul_left 4 hle)

end Cslib.Communication
