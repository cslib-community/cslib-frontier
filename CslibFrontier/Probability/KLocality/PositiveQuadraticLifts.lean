/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality.PositiveLifts
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.LinearAlgebra.SquarefreeMoments
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Positive quadratic lifts of switched products

A strictly positive pairwise Boolean model has a quadratic multilinear log score. This file
uses an explicit coefficient record for that score, separates its data-dependent terms, and
then applies the hidden-state obstruction from `PositiveLifts`.

## Main definitions

* `ControlledQuadraticScore` records every constant, unary, and pair coefficient among two
  controls, data bits, and hidden bits.
* `ControlledQuadraticScore.eval` evaluates that quadratic score.

## Main results

* `ControlledQuadraticScore.eval_eq_split` separates every quadratic score into a visible base,
  a hidden/control weight, direct second-control multipliers, and hidden/data multipliers.
* `ControlledQuadraticScore.expSum_eq_controlledMixture` factors the positive marginal obtained
  by exponentiating the score and summing the hidden bits.
* `card_add_three_le_of_positiveQuadratic_odds` proves that a positive quadratic lift of a product
  switched by two controls needs `N + 3 ≤ 3 * 2 ^ m` hidden assignments for `N` changed data
  multipliers and `m` hidden bits.

## References

The interior model and the Boundary Lifts Help conjecture are from
[Schlesinger and Grochow][SchlesingerGrochow2026], lines 1216--1254 of `main.tex` at revision
`692eb639f66fabe12b3fac5b697db8b930d4a225`. The theorem here is original: it gives the positive
quadratic obstruction for the switched-product family whose one-bit boundary realization is
`controlledMixture_andPenalty`.
-/

public section

namespace Cslib.BitString

open scoped BigOperators

variable {K I J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype I] [Nonempty I]

omit [Fintype I] in
private theorem exists_missing_positive_value [Finite I] (z : I → K) (hz : ∀ i, 0 < z i)
    {a b : K} (hab : a ≠ b) :
    ∃ i, ∀ k, b * z k ≠ a * z i := by
  let := Fintype.ofFinite I
  rcases hab.lt_or_gt with h | h
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun k => b * z k)
      Finset.univ_nonempty
    exact ⟨i, fun k => ((mul_lt_mul_of_pos_right h (hz i)).trans_le
      (hi k (Finset.mem_univ k))).ne'⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => b * z k)
      Finset.univ_nonempty
    exact ⟨i, fun k => ((hi k (Finset.mem_univ k)).trans_lt
      (mul_lt_mul_of_pos_right h (hz i))).ne⟩

/-- A shared-state improvement to the hidden-state bound. Two product-moment identities use the
same middle family `b j * z i j`, while their outer multipliers `a` and `c` differ at every
selected coordinate. The two independent annihilating witnesses share that middle block, so
`N + 3 ≤ 3R`, improving the separate-comparison bound `N + 4 ≤ 4R`. Only the two outer weight
families must be positive. -/
theorem card_add_three_le_of_shared_product_moments
    (p q r w : I → K) (z : I → J → K) (a b c : J → K) (s : Finset J)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (hz : ∀ i j, j ∈ s → 0 < z i j) (hac : ∀ j ∈ s, a j ≠ c j)
    (h₀ : ∀ t ⊆ s, (∑ i, p i * ∏ j ∈ t, (a j * z i j)) =
      ∑ i, q i * ∏ j ∈ t, (b j * z i j))
    (h₁ : ∀ t ⊆ s, (∑ i, r i * ∏ j ∈ t, (c j * z i j)) =
      ∑ i, w i * ∏ j ∈ t, (b j * z i j)) :
    s.card + 3 ≤ 3 * Fintype.card I := by
  classical
  let weights₀ : I ⊕ (I ⊕ I) → K :=
    Sum.elim p (Sum.elim (fun i => -q i) (fun _ => 0))
  let weights₁ : I ⊕ (I ⊕ I) → K :=
    Sum.elim (fun _ => 0) (Sum.elim (fun i => -w i) r)
  let points : I ⊕ (I ⊕ I) → J → K := Sum.elim
    (fun i j => a j * z i j) (Sum.elim (fun i j => b j * z i j)
      (fun i j => c j * z i j))
  have hind : LinearIndependent K ![weights₀, weights₁] := by
    rw [LinearIndependent.pair_iff]
    intro α β hab
    obtain ⟨i⟩ := ‹Nonempty I›
    have hα := congrFun hab (.inl i)
    have hβ := congrFun hab (.inr (.inr i))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weights₀, weights₁,
      Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, zero_add] at hα hβ
    exact ⟨(mul_eq_zero.mp hα).resolve_right (hp i).ne',
      (mul_eq_zero.mp hβ).resolve_right (hr i).ne'⟩
  rw [show 3 * Fintype.card I = Fintype.card (I ⊕ (I ⊕ I)) by
    simp only [Fintype.card_sum]; omega]
  refine Cslib.card_add_three_le_of_two_squarefree_moments points weights₀ weights₁ s hind
    ?_ ?_ ?_
  · intro t ht
    simp only [Fintype.sum_sum_type, weights₀, points, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib, add_zero,
      h₀ t ht, add_neg_cancel]
  · intro t ht
    simp only [Fintype.sum_sum_type, weights₁, points, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib, zero_add,
      h₁ t ht, neg_add_cancel]
  · intro j hj
    by_cases hab : a j = b j
    · right
      obtain ⟨i, hi⟩ := exists_missing_positive_value (fun k => z k j)
        (fun k => hz k j hj) (show c j ≠ b j from fun h => hac j hj (hab.trans h.symm))
      refine ⟨c j * z i j, ne_of_gt (Finset.sum_pos' ?_
        ⟨.inr (.inr i), Finset.mem_univ _, by simpa [weights₁, points] using hr i⟩)⟩
      intro k _
      rcases k with k | k
      · change 0 ≤ if a j * z k j = c j * z i j then (0 : K) else 0
        split <;> rfl
      · rcases k with k | k
        · simp [weights₁, points, hi k]
        · change 0 ≤ if c j * z k j = c j * z i j then r k else 0
          split
          · exact (hr k).le
          · exact le_rfl
    · left
      obtain ⟨i, hi⟩ := exists_missing_positive_value (fun k => z k j)
        (fun k => hz k j hj) hab
      refine ⟨a j * z i j, ne_of_gt (Finset.sum_pos' ?_
        ⟨.inl i, Finset.mem_univ _, by simpa [weights₀, points] using hp i⟩)⟩
      intro k _
      rcases k with k | k
      · change 0 ≤ if a j * z k j = a j * z i j then p k else 0
        split
        · exact (hp k).le
        · exact le_rfl
      · rcases k with k | k
        · simp [weights₀, points, hi k]
        · change 0 ≤ if c j * z k j = a j * z i j then (0 : K) else 0
          split <;> rfl

/-- If two product-odds comparisons share their state factors, the two moment witnesses share
one block. Consequently `N + 3 ≤ 3R`, rather than the `N + 4 ≤ 4R` bound obtained by treating
the comparisons separately. -/
theorem card_add_three_le_of_shared_product_odds
    (base : Bool → Finset J → K) (w : Bool → Bool → I → K)
    (b : J → K) (z : I → J → K) (t : Bool → J → K) (s : Finset J)
    (hbase : ∀ u S, S ⊆ s → base u S ≠ 0) (hw : ∀ u i, 0 < w u false i)
    (hz : ∀ i j, j ∈ s → 0 < z i j) (ht : ∀ j ∈ s, t false j ≠ t true j)
    (hodds : ∀ u S, S ⊆ s →
      (∏ j ∈ S, t u j) * controlledMixture base w b (fun _ => z) u false S =
        controlledMixture base w b (fun _ => z) u true S) :
    s.card + 3 ≤ 3 * Fintype.card I := by
  refine card_add_three_le_of_shared_product_moments (w false false) (w false true)
    (w true false) (w true true) z (t false) b (t true) s (hw false) (hw true) hz ht
    ?_ ?_
  · intro S hS
    have h := hodds false S hS
    simp only [controlledMixture, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rw [mul_left_comm, mul_right_inj' (hbase false S hS), Finset.mul_sum] at h
    simpa only [Finset.prod_mul_distrib, mul_assoc, mul_left_comm, mul_comm] using h
  · intro S hS
    have h := hodds true S hS
    simp only [controlledMixture, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rw [mul_left_comm, mul_right_inj' (hbase true S hS), Finset.mul_sum] at h
    simpa only [Finset.prod_mul_distrib, mul_assoc, mul_left_comm, mul_comm] using h

/-- Coefficients of a multilinear quadratic score on two control bits, data bits indexed by `J`,
and hidden bits indexed by `H`. Cross terms are recorded once; the same-family pair tables may be
nonsymmetric and include diagonal entries, which is harmless and makes the representation total. -/
structure ControlledQuadraticScore (J H : Type*) where
  /-- Constant term. -/
  constant : ℝ
  /-- Unary coefficients of the two controls (`false` is the first control). -/
  controlLinear : Bool → ℝ
  /-- Unary coefficients of the data bits. -/
  dataLinear : J → ℝ
  /-- Unary coefficients of the hidden bits. -/
  hiddenLinear : H → ℝ
  /-- Pair coefficients between controls. -/
  controlControl : Bool → Bool → ℝ
  /-- Pair coefficients between a control and a data bit. -/
  controlData : Bool → J → ℝ
  /-- Pair coefficients between a control and a hidden bit. -/
  controlHidden : Bool → H → ℝ
  /-- Pair coefficients between data bits. -/
  dataData : J → J → ℝ
  /-- Pair coefficients between a data bit and a hidden bit. -/
  dataHidden : J → H → ℝ
  /-- Pair coefficients between hidden bits. -/
  hiddenHidden : H → H → ℝ

namespace ControlledQuadraticScore

variable {J H : Type*}

/-- Evaluate an explicit quadratic score at controls `u,v`, data support `S`, and hidden word
`h`. -/
@[expose] def eval (q : ControlledQuadraticScore J H) (u v : Bool) (S : Finset J)
    (h : H → Bool) [Fintype H] : ℝ :=
  q.constant +
    q.controlLinear false * bitVal ℝ u + q.controlLinear true * bitVal ℝ v +
    ∑ j ∈ S, q.dataLinear j +
    ∑ i, q.hiddenLinear i * bitVal ℝ (h i) +
    q.controlControl false false * bitVal ℝ u * bitVal ℝ u +
    q.controlControl false true * bitVal ℝ u * bitVal ℝ v +
    q.controlControl true false * bitVal ℝ v * bitVal ℝ u +
    q.controlControl true true * bitVal ℝ v * bitVal ℝ v +
    bitVal ℝ u * ∑ j ∈ S, q.controlData false j +
    bitVal ℝ v * ∑ j ∈ S, q.controlData true j +
    bitVal ℝ u * ∑ i, q.controlHidden false i * bitVal ℝ (h i) +
    bitVal ℝ v * ∑ i, q.controlHidden true i * bitVal ℝ (h i) +
    ∑ j ∈ S, ∑ k ∈ S, q.dataData j k +
    ∑ j ∈ S, ∑ i, q.dataHidden j i * bitVal ℝ (h i) +
    ∑ i, ∑ l, q.hiddenHidden i l * bitVal ℝ (h i) * bitVal ℝ (h l)

/-- Terms depending on the data and first control, but not on the hidden word or second
control. -/
def baseScore (q : ControlledQuadraticScore J H) (u : Bool) (S : Finset J) : ℝ :=
  (∑ j ∈ S, q.dataLinear j) +
    bitVal ℝ u * ∑ j ∈ S, q.controlData false j +
    ∑ j ∈ S, ∑ k ∈ S, q.dataData j k

/-- Terms independent of the data bits. -/
def weightScore (q : ControlledQuadraticScore J H) (u v : Bool) (h : H → Bool)
    [Fintype H] : ℝ :=
  q.constant +
    q.controlLinear false * bitVal ℝ u + q.controlLinear true * bitVal ℝ v +
    ∑ i, q.hiddenLinear i * bitVal ℝ (h i) +
    q.controlControl false false * bitVal ℝ u * bitVal ℝ u +
    q.controlControl false true * bitVal ℝ u * bitVal ℝ v +
    q.controlControl true false * bitVal ℝ v * bitVal ℝ u +
    q.controlControl true true * bitVal ℝ v * bitVal ℝ v +
    bitVal ℝ u * ∑ i, q.controlHidden false i * bitVal ℝ (h i) +
    bitVal ℝ v * ∑ i, q.controlHidden true i * bitVal ℝ (h i) +
    ∑ i, ∑ l, q.hiddenHidden i l * bitVal ℝ (h i) * bitVal ℝ (h l)

/-- Coefficient of the interaction between the second control and one data bit. -/
def directScore (q : ControlledQuadraticScore J H) (j : J) : ℝ :=
  q.controlData true j

/-- Sum of the interactions between one data bit and the fixed hidden word. -/
def stateScore (q : ControlledQuadraticScore J H) (h : H → Bool) (j : J) [Fintype H] : ℝ :=
  ∑ i, q.dataHidden j i * bitVal ℝ (h i)

/-- Every quadratic score splits into the four kinds of terms visible after fixing the hidden
word: a base independent of the second control, a control/hidden weight, a direct multiplier for
the second control, and a hidden-state multiplier for each selected data bit. -/
theorem eval_eq_split (q : ControlledQuadraticScore J H) (u v : Bool) (S : Finset J)
    (h : H → Bool) [Fintype H] :
    q.eval u v S h = baseScore q u S + weightScore q u v h +
      ∑ j ∈ S, (bitVal ℝ v * directScore q j + stateScore q h j) := by
  simp only [eval, baseScore, weightScore, directScore, stateScore,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Exponentiating a quadratic score and summing all hidden words is a `controlledMixture` with
strictly positive factors. -/
theorem expSum_eq_controlledMixture (q : ControlledQuadraticScore J H) (u v : Bool)
    (S : Finset J) [Fintype H] [DecidableEq H] :
    (∑ h : H → Bool, Real.exp (q.eval u v S h)) =
      controlledMixture (fun a T => Real.exp (baseScore q a T))
        (fun a b h => Real.exp (weightScore q a b h))
        (fun j => Real.exp (directScore q j))
        (fun _ h j => Real.exp (stateScore q h j)) u v S := by
  classical
  rw [controlledMixture, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [eval_eq_split, Real.exp_add, Real.exp_add, Real.exp_sum]
  rw [mul_assoc]
  apply congrArg (fun x : ℝ =>
    Real.exp (baseScore q u S) * (Real.exp (weightScore q u v h) * x))
  apply Finset.prod_congr rfl
  intro j _
  rw [Real.exp_add]
  cases v <;> simp [bitVal]

end ControlledQuadraticScore

variable {J H : Type*} [Fintype J] [Fintype H] [DecidableEq H]

/-- An original lower bound in the exact interior quadratic model. If flipping the second control
multiplies the visible mass by a product whose per-coordinate multipliers differ between the two
values of the first control, then `m` positive hidden bits provide too few states unless
`N + 3 ≤ 3 * 2 ^ m`. The score record is an explicit coefficient presentation of every
multilinear polynomial of degree at most two on these bits. -/
theorem card_add_three_le_of_positiveQuadratic_odds
    (q : ControlledQuadraticScore J H) (t : J → ℝ) (ht : ∀ j, t j ≠ 1)
    (hodds : ∀ u S,
      (∏ j ∈ S, if u then t j else 1) *
          ∑ h : H → Bool, Real.exp (q.eval u false S h) =
        ∑ h : H → Bool, Real.exp (q.eval u true S h)) :
    Fintype.card J + 3 ≤ 3 * 2 ^ Fintype.card H := by
  classical
  let base (u : Bool) (S : Finset J) := Real.exp
    (ControlledQuadraticScore.baseScore q u S)
  let w (u v : Bool) (h : H → Bool) := Real.exp
    (ControlledQuadraticScore.weightScore q u v h)
  let b (j : J) := Real.exp (ControlledQuadraticScore.directScore q j)
  let z (h : H → Bool) (j : J) := Real.exp
    (ControlledQuadraticScore.stateScore q h j)
  have hbound := card_add_three_le_of_shared_product_odds base w b z
    (fun u j => if u then t j else 1) Finset.univ
    (fun _ _ _ => Real.exp_ne_zero _) (fun _ _ => Real.exp_pos _)
    (fun _ _ _ => Real.exp_pos _) (fun j _ => by simpa using (ht j).symm) (by
      intro u S _
      rw [← ControlledQuadraticScore.expSum_eq_controlledMixture,
        ← ControlledQuadraticScore.expSum_eq_controlledMixture]
      exact hodds u S)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using hbound

-- The shared-state improvement excludes one positive hidden bit for four changed data bits.
private example (t : Fin 4 → ℝ) (ht : ∀ j, t j ≠ 1) :
    ¬ ∃ q : ControlledQuadraticScore (Fin 4) (Fin 1), ∀ u S,
      (∏ j ∈ S, if u then t j else 1) *
          ∑ h : Fin 1 → Bool, Real.exp (q.eval u false S h) =
        ∑ h : Fin 1 → Bool, Real.exp (q.eval u true S h) := by
  rintro ⟨q, hq⟩
  have h := card_add_three_le_of_positiveQuadratic_odds q t ht hq
  norm_num at h

end Cslib.BitString
