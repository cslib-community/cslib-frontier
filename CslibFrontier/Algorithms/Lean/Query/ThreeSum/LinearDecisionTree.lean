/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.ThreeSum.Defs
public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Linear Decision Trees for Real 3SUM, Convolution-3SUM, and `k`-SUM

This module formalizes deterministic linear decision tree upper bounds over arbitrary ordered
abelian groups and ordered fields (in particular `ℝ`, and unrestricted `ℤ` via `ℤ ↪ ℝ`) in CSLib's
query-complexity monad `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`).

## Architecture

1. **Arity-certified ternary linear queries (`LinearQuery`, `LinearSignQuery`):** each query
   carries a weight vector `weights : Fin n → ℤ` with certified L1 norm
   `∑ i, (weights i).natAbs ≤ s` (implying support cardinality at most `s`), evaluated against an
   honest ternary sign oracle `honestLinearOracle x (.ask q) = compare (q.eval x) 0`.
2. **Pure-`ℕ` dyadic-midpoint Fredman sorting (`fredmanSort`):** given a finite set `Γ` of
   consistent rank permutations (handling arbitrary input ties via lexicographic index
   tie-breaking at zero extra query cost), dyadic bisection of `[0, 2 * W]` yields the exact
   bound `countQueries ≤ Nat.log 2 Γ.card + 2 * (m - 1)` (Fredman, *Theoret. Comput. Sci.*
   1(4):355–361, 1976, "How good is the information theory bound in sorting?" — distinct from
   `references.bib`'s `[Fredman1976]` *SIAM J. Comput.* 5(1):83–89 on all-pairs shortest paths).
3. **Zaslavsky ternary hyperplane-arrangement bound (`card_ternarySignPatterns_le`):** deletion-
   contraction over any ordered field bounds the number of realized ternary sign patterns of `m`
   homogeneous linear forms in `d` variables by `∑ j ≤ d, 2 ^ j * Nat.choose m j ≤ (2 * m + 1) ^ d`
   without any general-position assumption (after Zaslavsky, *Mem. Amer. Math. Soc.* 1(154), 1975,
   deletion–contraction / total face counting for hyperplane arrangements; cf. R. C. Buck,
   *Partition of space*, Amer. Math. Monthly 50(9):541–544, 1943).
4. **Subquadratic 4-linear 3SUM and Convolution-3SUM, plus `k`-SUM:** combining Fredman sorting,
   Zaslavsky's arrangement bound, and block-difference staircase search (after Grønlund and Pettie,
   *J. ACM* 65(4), Art. 22, 2018) gives deterministic 4-linear decision trees for 3-set 3SUM,
   distinct-position 3SUM, and Convolution-3SUM in `O(n^{3/2} √(log₂ (n + 2)))` queries,
   deterministic `(2k - 2)`-linear decision trees for odd `k`-SUM (`k = 2r + 1 ≥ 3`, `r ≥ 1`) in
   `O_k(n^{k/2} √(log₂ (n + 2)))` queries, and deterministic `k`-linear decision trees for even
   `k`-SUM (`k = 2r`) achieving `O_k(n^{k/2})` queries for `k = 2r ≥ 4` (`r ≥ 2`; correctness
   `eval_realEvenKSum` holds for all `r`, while `countQueries_realEvenKSum_le` requires `2 ≤ r`,
   since at `k = 2`, `r = 1`, `realEvenKSum 1 n` makes `Θ(n log n)` queries).

## Main definitions

* `Cslib.Query.ThreeSum.LinearQuery`, `Cslib.Query.ThreeSum.LinearSignQuery`,
  `Cslib.Query.ThreeSum.honestLinearOracle`: arity-certified ternary linear sign query model.
* `Cslib.Query.ThreeSum.fredmanSort`: dyadic-midpoint Fredman sorting program in `FreeM`.
* `Cslib.Query.ThreeSum.zaslavskyCount`, `Cslib.Query.ThreeSum.ternarySignPatterns`:
  ternary hyperplane-arrangement sign-pattern counting.
* `Cslib.Query.ThreeSum.realThreeSetSum4Linear`, `Cslib.Query.ThreeSum.realThreeSum4Linear`:
  deterministic 4-linear decision trees for 3-set and distinct-position Real/Integer 3SUM.
* `Cslib.Query.ThreeSum.realThreeArrayConv3Sum4Linear`, `Cslib.Query.ThreeSum.realConv3Sum4Linear`:
  deterministic 4-linear decision trees for 3-array and one-array Real/Integer Convolution-3SUM.
* `Cslib.Query.ThreeSum.realEvenKSum`, `Cslib.Query.ThreeSum.realOddKSum`:
  deterministic `k`-linear (even `k = 2r`, with `O_k(n^{k/2})` queries for `k = 2r ≥ 4`, `r ≥ 2`,
  and `Θ(n log n)` queries at `k = 2`, `r = 1`) and `(2k - 2)`-linear (odd `k = 2r + 1 ≥ 3`,
  `r ≥ 1`) decision trees for `k`-SUM.

## Main results

* `Cslib.Query.ThreeSum.eval_fredmanSort`, `Cslib.Query.ThreeSum.countQueries_fredmanSort_le`:
  correctness and `⌊log₂ |Γ|⌋ + 2 (m - 1)` query bound for Fredman sorting.
* `Cslib.Query.ThreeSum.card_ternarySignPatterns_le`,
  `Cslib.Query.ThreeSum.countQueries_fredmanSort_realizable_le`:
  Zaslavsky ternary arrangement bound and its Fredman-sorting corollary.
* `Cslib.Query.ThreeSum.eval_realThreeSetSum4Linear`,
  `Cslib.Query.ThreeSum.countQueries_realThreeSetSum4Linear_le`,
  `Cslib.Query.ThreeSum.eval_realThreeSum4Linear`,
  `Cslib.Query.ThreeSum.eval_realThreeSum4Linear_int`,
  `Cslib.Query.ThreeSum.countQueries_realThreeSum4Linear_le`:
  4-linear Real and unrestricted-integer 3SUM in `≤ 24 n^{3/2} √(log₂ (n + 2))` queries.
* `Cslib.Query.ThreeSum.eval_realThreeArrayConv3Sum4Linear`,
  `Cslib.Query.ThreeSum.countQueries_realThreeArrayConv3Sum4Linear_le`,
  `Cslib.Query.ThreeSum.eval_realConv3Sum4Linear`,
  `Cslib.Query.ThreeSum.eval_realConv3Sum4Linear_int`,
  `Cslib.Query.ThreeSum.countQueries_realConv3Sum4Linear_le`:
  4-linear Real and integer Convolution-3SUM in `≤ 20 n^{3/2} √(log₂ (n + 2))` queries.
* `Cslib.Query.ThreeSum.eval_realEvenKSum`, `Cslib.Query.ThreeSum.countQueries_realEvenKSum_le`,
  `Cslib.Query.ThreeSum.eval_realOddKSum`, `Cslib.Query.ThreeSum.countQueries_realOddKSum_le`:
  even `k`-linear correctness for all `r` (`k = 2r`) and `O_k(n^{k/2})` query bound for
  `k = 2r ≥ 4` (`r ≥ 2`; at `k = 2`, `r = 1`, `realEvenKSum 1 n` makes `Θ(n log n)` queries),
  and odd `(2k - 2)`-linear correctness and `O_k(n^{k/2} √(log₂ (n + 2)))` query bound for
  `k = 2r + 1 ≥ 3` (`r ≥ 1`).

## References

* [Michael L. Fredman, *How good is the information theory bound in sorting?*][Fredman1976Sort]
  (distinct from `[Fredman1976]` on all-pairs shortest paths).
* [Thomas Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*][Zaslavsky1975] (cf. [R. C. Buck, *Partition of space*][Buck1943]).
* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018]
  (linear decision tree bounds for 3SUM, Convolution-3SUM, and `k`-SUM).
-/

public section

namespace Cslib.Query.ThreeSum

/-! ### Section 1: Strict Arity-Certified Ternary Linear Query Model -/

/-- An `s`-linear integer query on `n` coordinates: a weight vector `weights : Fin n → ℤ` with
certified L1 norm at most `s`, ensuring both support cardinality at most `s` and that the form
is a signed sum of at most `s` (possibly repeated) coordinates. -/
structure LinearQuery (n s : ℕ) where
  /-- Integer coefficient vector on the `n` input coordinates. -/
  weights : Fin n → ℤ
  /-- L1 norm bound certifying at most `s` signed coordinate occurrences. -/
  l1_norm_le : ∑ i : Fin n, (weights i).natAbs ≤ s

namespace LinearQuery

/-- Every `LinearQuery n s` has support of cardinality at most `s`. -/
theorem support_card_le {n s : ℕ} (q : LinearQuery n s) :
    (Finset.univ.filter fun i : Fin n => q.weights i ≠ 0).card ≤ s := by
  calc (Finset.univ.filter fun i : Fin n => q.weights i ≠ 0).card
      = ∑ _i ∈ Finset.univ.filter fun i : Fin n => q.weights i ≠ 0, 1 := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin n => q.weights i ≠ 0, (q.weights i).natAbs := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hne : q.weights i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact Int.natAbs_pos.mpr hne
    _ ≤ ∑ i : Fin n, (q.weights i).natAbs :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ s := q.l1_norm_le

/-- Evaluate a linear query on an input vector `x : Fin n → G`. -/
@[expose] def eval {n s : ℕ} {G : Type*} [AddCommGroup G] (q : LinearQuery n s) (x : Fin n → G) :
    G :=
  ∑ i : Fin n, q.weights i • x i

/-- The identically zero linear query. -/
@[expose] def zero (n s : ℕ) : LinearQuery n s where
  weights := fun _ => 0
  l1_norm_le := by simp only [Int.natAbs_zero, Finset.sum_const_zero, Nat.zero_le]

/-- Single-coordinate linear query `x i` of arity `1`. -/
@[expose] def coord {n : ℕ} (i : Fin n) : LinearQuery n 1 where
  weights := fun j => if j = i then 1 else 0
  l1_norm_le := by
    have h : (∑ j : Fin n, (if j = i then (1 : ℤ) else 0).natAbs) = 1 := by
      have h' : ∀ j : Fin n, (if j = i then (1 : ℤ) else 0).natAbs = if j = i then 1 else 0 := by
        intro j; split_ifs <;> rfl
      simp only [h', Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

/-- Negation of a linear query, preserving arity `s`. -/
@[expose] def neg {n s : ℕ} (q : LinearQuery n s) : LinearQuery n s where
  weights := fun i => -q.weights i
  l1_norm_le := by
    simp only [Int.natAbs_neg]
    exact q.l1_norm_le

/-- Monotonicity of query arity (`s₁ ≤ s₂`). -/
@[expose] def weaken {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (q : LinearQuery n s₁) : LinearQuery n s₂ where
  weights := q.weights
  l1_norm_le := q.l1_norm_le.trans h

/-- Sum of two linear queries, adding their arity bounds. -/
@[expose] def add {n s₁ s₂ : ℕ} (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) :
    LinearQuery n (s₁ + s₂) where
  weights := fun i => q₁.weights i + q₂.weights i
  l1_norm_le := by
    calc ∑ i : Fin n, (q₁.weights i + q₂.weights i).natAbs
        ≤ ∑ i : Fin n, ((q₁.weights i).natAbs + (q₂.weights i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
      _ = (∑ i : Fin n, (q₁.weights i).natAbs) + (∑ i : Fin n, (q₂.weights i).natAbs) :=
          Finset.sum_add_distrib
      _ ≤ s₁ + s₂ := Nat.add_le_add q₁.l1_norm_le q₂.l1_norm_le

/-- Difference of two linear queries, adding their arity bounds. -/
@[expose] def sub {n s₁ s₂ : ℕ} (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) :
    LinearQuery n (s₁ + s₂) where
  weights := fun i => q₁.weights i - q₂.weights i
  l1_norm_le := by
    calc ∑ i : Fin n, (q₁.weights i - q₂.weights i).natAbs
        ≤ ∑ i : Fin n, ((q₁.weights i).natAbs + (q₂.weights i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_sub_le _ _
      _ = (∑ i : Fin n, (q₁.weights i).natAbs) + (∑ i : Fin n, (q₂.weights i).natAbs) :=
          Finset.sum_add_distrib
      _ ≤ s₁ + s₂ := Nat.add_le_add q₁.l1_norm_le q₂.l1_norm_le

/-- Sum of `r` coordinates `∑ t : Fin r, x (idx t)` as an `r`-linear query. -/
@[expose] def sumCoords {n r : ℕ} (idx : Fin r → Fin n) : LinearQuery n r where
  weights := fun i => ∑ t : Fin r, if i = idx t then (1 : ℤ) else 0
  l1_norm_le := by
    have hnonneg : ∀ i : Fin n,
        (∑ t : Fin r, if i = idx t then (1 : ℤ) else 0).natAbs =
        ∑ t : Fin r, if i = idx t then 1 else 0 := by
      intro i
      have hsum : (∑ t : Fin r, if i = idx t then (1 : ℤ) else 0) =
          ((∑ t : Fin r, if i = idx t then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> rfl
      rw [hsum, Int.natAbs_natCast]
    simp only [hnonneg]
    rw [Finset.sum_comm]
    have hinner : ∀ t : Fin r, (∑ i : Fin n, if i = idx t then (1 : ℕ) else 0) = 1 := by
      intro t
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      le_refl]

@[simp] theorem eval_zero {n s : ℕ} {G : Type*} [AddCommGroup G] (x : Fin n → G) :
    (zero n s).eval x = 0 := by
  simp only [eval, zero, zero_zsmul, Finset.sum_const_zero]

@[simp] theorem eval_coord {n : ℕ} {G : Type*} [AddCommGroup G] (i : Fin n) (x : Fin n → G) :
    (coord i).eval x = x i := by
  unfold eval coord
  have h : ∀ j : Fin n, (if j = i then (1 : ℤ) else 0) • x j = if j = i then x j else 0 := by
    intro j; split_ifs <;> simp only [one_zsmul, zero_zsmul]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp] theorem eval_neg {n s : ℕ} {G : Type*} [AddCommGroup G]
    (q : LinearQuery n s) (x : Fin n → G) :
    q.neg.eval x = -q.eval x := by
  simp only [eval, neg, neg_zsmul, Finset.sum_neg_distrib]

@[simp] theorem eval_weaken {n s₁ s₂ : ℕ} {G : Type*} [AddCommGroup G]
    (h : s₁ ≤ s₂) (q : LinearQuery n s₁) (x : Fin n → G) :
    (q.weaken h).eval x = q.eval x := rfl

@[simp] theorem eval_add {n s₁ s₂ : ℕ} {G : Type*} [AddCommGroup G]
    (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) (x : Fin n → G) :
    (q₁.add q₂).eval x = q₁.eval x + q₂.eval x := by
  simp only [eval, add, add_zsmul, Finset.sum_add_distrib]

@[simp] theorem eval_sub {n s₁ s₂ : ℕ} {G : Type*} [AddCommGroup G]
    (q₁ : LinearQuery n s₁) (q₂ : LinearQuery n s₂) (x : Fin n → G) :
    (q₁.sub q₂).eval x = q₁.eval x - q₂.eval x := by
  simp only [eval, sub, sub_eq_add_neg, add_zsmul, neg_zsmul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]

@[simp] theorem eval_sumCoords {n r : ℕ} {G : Type*} [AddCommGroup G]
    (idx : Fin r → Fin n) (x : Fin n → G) :
    (sumCoords idx).eval x = ∑ t : Fin r, x (idx t) := by
  unfold eval sumCoords
  have h1 : ∀ i : Fin n,
      (∑ t : Fin r, if i = idx t then (1 : ℤ) else 0) • x i =
      ∑ t : Fin r, if i = idx t then x i else 0 := by
    intro i
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp only [one_zsmul, zero_zsmul]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end LinearQuery

/-- Ternary sign-query signature for `s`-linear queries on `n` coordinates. -/
inductive LinearSignQuery (n s : ℕ) : Type → Type where
  /-- Ask for `compare (q.eval x) 0` where `q : LinearQuery n s`. -/
  | ask (q : LinearQuery n s) : LinearSignQuery n s Ordering

/-- Lift a single `s`-linear sign query into `FreeM`. -/
@[expose] def LinearSignQuery.askM {n s : ℕ} (q : LinearQuery n s) :
    FreeM (LinearSignQuery n s) Ordering :=
  FreeM.lift (.ask q)

/-- Honest ternary sign oracle for an input vector `x : Fin n → G`. -/
@[expose] def honestLinearOracle {n s : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (x : Fin n → G) : {ι : Type} → LinearSignQuery n s ι → ι
  | _, .ask q => compare (q.eval x) 0

@[simp] theorem eval_askM {n s : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (x : Fin n → G) (q : LinearQuery n s) :
    (LinearSignQuery.askM q).eval (honestLinearOracle x) = compare (q.eval x) 0 := rfl

@[simp] theorem countQueries_askM {n s : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (x : Fin n → G) (q : LinearQuery n s) :
    (LinearSignQuery.askM q).countQueries (honestLinearOracle x) = 1 := rfl

/-- Embed a program of arity `s₁` into a program of larger arity `s₂` (`s₁ ≤ s₂`). -/
def weakenLinear {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) {α : Type}
    (p : FreeM (LinearSignQuery n s₁) α) : FreeM (LinearSignQuery n s₂) α :=
  p.liftM fun | .ask q => LinearSignQuery.askM (q.weaken h)

@[simp] theorem eval_weakenLinear {n s₁ s₂ : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (h : s₁ ≤ s₂) {α : Type} (x : Fin n → G) (p : FreeM (LinearSignQuery n s₁) α) :
    (weakenLinear h p).eval (honestLinearOracle x) = p.eval (honestLinearOracle x) := by
  unfold weakenLinear
  rw [FreeM.eval_liftM]
  congr 1
  funext ι q
  cases q with
  | ask q => rfl

@[simp] theorem countQueries_weakenLinear {n s₁ s₂ : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] (h : s₁ ≤ s₂) {α : Type} (x : Fin n → G)
    (p : FreeM (LinearSignQuery n s₁) α) :
    (weakenLinear h p).countQueries (honestLinearOracle x) =
      p.countQueries (honestLinearOracle x) := by
  unfold weakenLinear
  rw [FreeM.countQueries, FreeM.cost_liftM]
  congr 1
  · funext ι q; cases q; rfl
  · funext ι q; cases q; rfl

/-! ### Section 2: Pure-`ℕ` Dyadic-Midpoint Fredman Sorting (`fredmanSort`) -/

/-- Strict lexicographic order on `Fin m` induced by linear forms `f` on input `x`,
breaking value ties by index order `i < j`. -/
@[expose] def lexLt {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) : Prop :=
  (f i).eval x < (f j).eval x ∨ ((f i).eval x = (f j).eval x ∧ i < j)

private lemma lexLt_irrefl {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i : Fin m) : ¬ lexLt f x i i := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma lexLt_trans {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) {i j k : Fin m}
    (hij : lexLt f x i j) (hjk : lexLt f x j k) : lexLt f x i k := by
  rcases hij with h1 | ⟨e1, h1⟩ <;> rcases hjk with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

private lemma lexLt_trichotomous {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    lexLt f x i j ∨ i = j ∨ lexLt f x j i := by
  by_cases heq : (f i).eval x = (f j).eval x
  · exact (lt_trichotomy i j).imp (fun h => Or.inr ⟨heq, h⟩)
      (fun h => h.imp id fun hgt => Or.inr ⟨heq.symm, hgt⟩)
  · exact (lt_or_gt_of_ne heq).elim (fun h => Or.inl (Or.inl h))
      (fun h => Or.inr (Or.inr (Or.inl h)))

private lemma card_filter_lexLt_lt {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) [DecidableRel (lexLt f x)] (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => lexLt f x j i).card < m := by
  have hss : (Finset.univ.filter fun j : Fin m => lexLt f x j i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hi : i ∈ Finset.univ.filter (fun j : Fin m => lexLt f x j i) := by
      rw [heq]
      exact Finset.mem_univ i
    exact lexLt_irrefl f x i (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss

/-- The rank of `i : Fin m` under `lexLt f x`: the number of items strictly preceding `i`. -/
private noncomputable def lexRank {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i : Fin m) : Fin m :=
  open Classical in
  ⟨(Finset.univ.filter fun j : Fin m => lexLt f x j i).card, card_filter_lexLt_lt f x i⟩

private lemma lexRank_lt_of_lexLt {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) {i j : Fin m} (h : lexLt f x i j) :
    lexRank f x i < lexRank f x j := by
  classical
  unfold lexRank
  change (Finset.univ.filter fun k : Fin m => lexLt f x k i).card <
    (Finset.univ.filter fun k : Fin m => lexLt f x k j).card
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk => ?_, fun heq => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      lexLt_trans f x (Finset.mem_filter.mp hk).2 h⟩
  · have hi : i ∈ Finset.univ.filter (fun k : Fin m => lexLt f x k j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [← heq] at hi
    exact lexLt_irrefl f x i (Finset.mem_filter.mp hi).2

private theorem lexRank_injective {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) : Function.Injective (lexRank f x) := by
  intro i j hij
  rcases lexLt_trichotomous f x i j with h | h | h
  · exact absurd hij (ne_of_lt (lexRank_lt_of_lexLt f x h))
  · exact h
  · exact absurd hij.symm (ne_of_lt (lexRank_lt_of_lexLt f x h))

/-- The unique rank permutation `Equiv.Perm (Fin m)` matching `lexLt f x`. -/
noncomputable def lexRankPerm {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (lexRank f x) ((Finite.injective_iff_bijective).mp (lexRank_injective f x))

/-- `lexRankPerm f x` strictly reflects and preserves `lexLt f x`. -/
theorem lexRankPerm_lt_iff {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    lexRankPerm f x i < lexRankPerm f x j ↔ lexLt f x i j := by
  constructor
  · intro hlt
    rcases lexLt_trichotomous f x i j with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (lexRank_lt_of_lexLt f x h) (not_lt.mpr (le_of_lt hlt))
  · exact lexRank_lt_of_lexLt f x

/-- One-query ternary comparison for `lexLt`: compares `(f i).eval x - (f j).eval x` against `0`
and breaks `.eq` ties by `decide (i < j)` with zero extra queries. -/
private def compareLexQ {n r m : ℕ} (f : Fin m → LinearQuery n r) (i j : Fin m) :
    FreeM (LinearSignQuery n (r + r)) Bool := do
  let ord ← LinearSignQuery.askM ((f i).sub (f j))
  match ord with
  | .lt => return true
  | .gt => return false
  | .eq => return decide (i < j)

private theorem eval_compareLexQ {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLexQ f i j).eval (honestLinearOracle x) = true ↔ lexLt f x i j := by
  unfold compareLexQ
  rw [FreeM.eval_bind]
  change (match compare (((f i).sub (f j)).eval x) 0 with
    | .lt => (pure true : FreeM _ Bool)
    | .gt => pure false
    | .eq => pure (decide (i < j))).eval (honestLinearOracle x) = true ↔ lexLt f x i j
  rw [LinearQuery.eval_sub]
  rcases lt_trichotomy ((f i).eval x) ((f j).eval x) with hlt | heq | hgt
  · have hsub : (f i).eval x - (f j).eval x < 0 := sub_lt_zero.mpr hlt
    rw [compare_lt_iff_lt.mpr hsub, FreeM.eval_pure]
    exact ⟨fun _ => Or.inl hlt, fun _ => rfl⟩
  · have hsub : (f i).eval x - (f j).eval x = 0 := sub_eq_zero.mpr heq
    rw [compare_eq_iff_eq.mpr hsub, FreeM.eval_pure, decide_eq_true_eq]
    constructor
    · intro hij; exact Or.inr ⟨heq, hij⟩
    · rintro (h | ⟨_, hij⟩)
      · exact absurd h (by rw [heq]; exact lt_irrefl _)
      · exact hij
  · have hsub : 0 < (f i).eval x - (f j).eval x := sub_pos.mpr hgt
    rw [compare_gt_iff_gt.mpr hsub, FreeM.eval_pure]
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · rintro (h | ⟨heq, _⟩)
      · exact absurd (lt_trans h hgt) (lt_irrefl _)
      · exact absurd hgt (by rw [heq]; exact lt_irrefl _)

private theorem countQueries_compareLexQ {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLexQ f i j).countQueries (honestLinearOracle x) = 1 := by
  unfold compareLexQ
  rw [FreeM.countQueries_bind]
  change 1 + (match compare (((f i).sub (f j)).eval x) 0 with
    | .lt => (pure true : FreeM _ Bool)
    | .gt => pure false
    | .eq => pure (decide (i < j))).countQueries (honestLinearOracle x) = 1
  cases compare (((f i).sub (f j)).eval x) 0 <;> rfl

/-- The insertion slot of `u` into a list `sorted` according to permutation `π`:
the number of elements `a ∈ sorted` with `π a < π u`. -/
private def slot {m : ℕ} (π : Equiv.Perm (Fin m)) (sorted : List (Fin m)) (u : Fin m) : ℕ :=
  (sorted.filter fun a => decide (π a < π u)).length

private lemma slot_le_length {m : ℕ} (π : Equiv.Perm (Fin m)) (sorted : List (Fin m))
    (u : Fin m) : slot π sorted u ≤ sorted.length :=
  List.length_filter_le _ _

private lemma slot_eq_index_of_pairwise {m : ℕ} (π : Equiv.Perm (Fin m))
    (sorted : List (Fin m)) (hsorted : sorted.Pairwise fun a b => π a < π b)
    (u : Fin m) (hu : u ∉ sorted) :
    (∀ (j : ℕ) (hj : j < sorted.length), j < slot π sorted u → π sorted[j] < π u) ∧
    (∀ (j : ℕ) (hj : j < sorted.length), slot π sorted u ≤ j → π u < π sorted[j]) := by
  induction sorted with
  | nil => exact ⟨fun j hj => by simp only [List.length_nil] at hj; omega,
      fun j hj => by simp only [List.length_nil] at hj; omega⟩
  | cons a rest ih =>
    rw [List.pairwise_cons] at hsorted
    have hua : u ≠ a := fun h => hu (by simp only [h, List.mem_cons, true_or])
    have hurest : u ∉ rest := fun h => hu (List.mem_cons_of_mem a h)
    obtain ⟨ih1, ih2⟩ := ih hsorted.2 hurest
    unfold slot at ih1 ih2 ⊢
    rw [List.filter_cons]
    by_cases hlt : π a < π u
    · simp only [hlt, decide_true, ↓reduceIte, List.length_cons]
      refine ⟨fun j hj hjs => ?_, fun j hj hjs => ?_⟩
      · cases j with
        | zero => exact hlt
        | succ j' => exact ih1 j' (Nat.lt_of_succ_lt_succ hj) (by omega)
      · cases j with
        | zero => omega
        | succ j' => exact ih2 j' (Nat.lt_of_succ_lt_succ hj) (by omega)
    · have hgt : π u < π a :=
        lt_of_le_of_ne (not_lt.mp hlt) fun heq => hua (π.injective heq)
      have hall : ∀ b ∈ rest, ¬ (π b < π u) := fun b hb =>
        not_lt.mpr (le_of_lt (lt_trans hgt (hsorted.1 b hb)))
      have hfilt : (rest.filter fun b => decide (π b < π u)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp only [decide_eq_true_eq]
        exact hall b hb
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hfilt, List.length_nil]
      refine ⟨fun j _ hjs => by omega, fun j hj _ => ?_⟩
      cases j with
      | zero => exact hgt
      | succ j' =>
        have hj' : j' < rest.length := by
          simp only [List.length_cons] at hj; omega
        have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
        exact lt_trans hgt (hsorted.1 rest[j'] hmem)

/-- Count of surviving permutations in `Γ` placing `u` at insertion slot `t`. -/
private def slotCount {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (t : ℕ) : ℕ :=
  (Γ.filter fun π => slot π sorted u = t).card

/-- Prefix sum `∑ j < t, slotCount Γ sorted u j`. -/
private def slotPrefix {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, slotCount Γ sorted u j

/-- Integer midpoint `2 * P(t) + c(t)` of slot `t` in `[0, 2 * Γ.card]`. -/
private def slotMid {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (t : ℕ) : ℕ :=
  2 * slotPrefix Γ sorted u t + slotCount Γ sorted u t

private lemma slotPrefix_succ {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) (t : ℕ) :
    slotPrefix Γ sorted u (t + 1) = slotPrefix Γ sorted u t + slotCount Γ sorted u t := by
  simp only [slotPrefix, Finset.sum_range_succ]

private lemma slotPrefix_mono {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) {a b : ℕ} (hab : a ≤ b) :
    slotPrefix Γ sorted u a ≤ slotPrefix Γ sorted u b := by
  unfold slotPrefix
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma slotPrefix_total {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) :
    slotPrefix Γ sorted u (sorted.length + 1) = Γ.card := by
  unfold slotPrefix slotCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hπ, _⟩; exact hπ
    · intro hπ
      exact ⟨slot π sorted u, Nat.lt_succ_of_le (slot_le_length π sorted u), hπ, rfl⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro π ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact hab (h1.symm.trans h2)

private lemma slotMid_dist {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) {a b : ℕ} (hab : a < b) :
    slotMid Γ sorted u a + slotCount Γ sorted u a + slotCount Γ sorted u b ≤
      slotMid Γ sorted u b := by
  have hle : slotPrefix Γ sorted u (a + 1) ≤ slotPrefix Γ sorted u b :=
    slotPrefix_mono Γ sorted u hab
  rw [slotPrefix_succ] at hle
  unfold slotMid
  omega

private lemma slotMid_le_two_mul_card {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) {t : ℕ} (ht : t ≤ sorted.length) :
    slotMid Γ sorted u t ≤ 2 * Γ.card := by
  have h1 : slotPrefix Γ sorted u (t + 1) ≤ slotPrefix Γ sorted u (sorted.length + 1) :=
    slotPrefix_mono Γ sorted u (Nat.succ_le_succ ht)
  rw [slotPrefix_succ, slotPrefix_total] at h1
  unfold slotMid
  omega

/-- Active slots in `[0, sorted.length]` whose midpoint lies in `[L, R]`. -/
private def activeSlotsIn {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m))
    (u : Fin m) (L R : ℕ) : List ℕ :=
  (List.range (sorted.length + 1)).filter fun t =>
    decide (0 < slotCount Γ sorted u t ∧ L ≤ slotMid Γ sorted u t ∧ slotMid Γ sorted u t ≤ R)

/-- Pure-`ℕ` dyadic-midpoint bisection isolating the insertion slot of `u` into `sorted`. -/
private def dyadicFind {n r m : ℕ} (f : Fin m → LinearQuery n r)
    (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m)
    (L R : ℕ) : FreeM (LinearSignQuery n (r + r)) ℕ :=
  match activeSlotsIn Γ sorted u L R with
  | [] => pure 0
  | [t] => pure t
  | t₁ :: t₂ :: rest =>
    if hLR : L < R then
      match (t₁ :: t₂ :: rest).filter fun t => decide (slotMid Γ sorted u t ≤ (L + R) / 2) with
      | [] => dyadicFind f Γ sorted u ((L + R) / 2 + 1) R
      | _ :: _ =>
        match (t₁ :: t₂ :: rest).filter fun t => decide ((L + R) / 2 < slotMid Γ sorted u t) with
        | [] => dyadicFind f Γ sorted u L ((L + R) / 2)
        | j :: _ =>
          if hj : 0 < j ∧ j - 1 < sorted.length then do
            let isLt ← compareLexQ f u sorted[j - 1]
            if isLt then
              dyadicFind f Γ sorted u L ((L + R) / 2)
            else
              dyadicFind f Γ sorted u ((L + R) / 2 + 1) R
          else
            pure t₁
    else
      pure t₁
termination_by R - L
decreasing_by all_goals omega

private lemma activeSlotsIn_sorted {m : ℕ} (Γ : Finset (Equiv.Perm (Fin m)))
    (sorted : List (Fin m)) (u : Fin m) (L R : ℕ) :
    (activeSlotsIn Γ sorted u L R).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_activeSlotsIn {m : ℕ} {Γ : Finset (Equiv.Perm (Fin m))}
    {sorted : List (Fin m)} {u : Fin m} {L R t : ℕ} :
    t ∈ activeSlotsIn Γ sorted u L R ↔
      t ≤ sorted.length ∧ 0 < slotCount Γ sorted u t ∧
      L ≤ slotMid Γ sorted u t ∧ slotMid Γ sorted u t ≤ R := by
  simp only [activeSlotsIn, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff]

private lemma dyadicFind_pow_step {q cnt sub d : ℕ}
    (hdist : cnt < d) (hsub : 2 * sub ≤ d)
    (hcnt : q = 0 ∨ 2 ^ q * cnt ≤ 2 * sub) :
    2 ^ (1 + q) * cnt ≤ 2 * d := by
  rcases hcnt with rfl | hpow
  · simp only [add_zero, pow_one]
    omega
  · calc 2 ^ (1 + q) * cnt = 2 * (2 ^ q * cnt) := by rw [pow_add, pow_one, mul_assoc]
      _ ≤ 2 * (2 * sub) := Nat.mul_le_mul_left 2 hpow
      _ ≤ 2 * d := by omega

private lemma dyadicFind_cmp_iff {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (sorted : List (Fin m)) (u : Fin m)
    (x : Fin n → G) (hsorted : sorted.Pairwise fun a b => lexLt f x a b) (hu : u ∉ sorted)
    {j : ℕ} (hj : 0 < j ∧ j - 1 < sorted.length) :
    (compareLexQ f u sorted[j - 1]).eval (honestLinearOracle x) = true ↔
      slot (lexRankPerm f x) sorted u < j := by
  have hsortedπ : sorted.Pairwise fun a b => lexRankPerm f x a < lexRankPerm f x b :=
    hsorted.imp fun h => (lexRankPerm_lt_iff f x _ _).mpr h
  have hslot_idx := slot_eq_index_of_pairwise (lexRankPerm f x) sorted hsortedπ u hu
  rw [eval_compareLexQ, ← lexRankPerm_lt_iff]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    exact lt_asymm hlt (hslot_idx.1 (j - 1) hj.2 (by omega))
  · intro hlt
    exact hslot_idx.2 (j - 1) hj.2 (by omega)

private lemma dyadicFind_active_bounds {m : ℕ} {Γ : Finset (Equiv.Perm (Fin m))}
    {sorted : List (Fin m)} {u : Fin m} {L R pos t₁ t₂ : ℕ} {rest : List ℕ}
    (hact : activeSlotsIn Γ sorted u L R = t₁ :: t₂ :: rest)
    (hpos : pos ∈ activeSlotsIn Γ sorted u L R) :
    L < R ∧ slotCount Γ sorted u pos < R - L := by
  have hact_pw : (t₁ :: t₂ :: rest).Pairwise (· < ·) := by
    rw [← hact]
    exact activeSlotsIn_sorted Γ sorted u L R
  have hpos_info := mem_activeSlotsIn.mp hpos
  rw [hact] at hpos
  have ht₁ := mem_activeSlotsIn.mp (by rw [hact]; exact List.mem_cons_self)
  have ht₂ := mem_activeSlotsIn.mp (by rw [hact]; exact List.mem_cons_of_mem t₁ List.mem_cons_self)
  have hdist12 := slotMid_dist Γ sorted u ((List.pairwise_cons.mp hact_pw).1 t₂ List.mem_cons_self)
  refine ⟨by omega, ?_⟩
  by_cases hpt₁ : pos = t₁
  · rw [hpt₁]
    omega
  · have hmem' : pos ∈ t₂ :: rest := (List.mem_cons.mp hpos).resolve_left hpt₁
    have hdist := slotMid_dist Γ sorted u ((List.pairwise_cons.mp hact_pw).1 pos hmem')
    omega

private lemma dyadicFind_split_bounds {m : ℕ} {Γ : Finset (Equiv.Perm (Fin m))}
    {sorted : List (Fin m)} {u : Fin m} {L R mid l₀ j : ℕ} {xs lrest rrest : List ℕ}
    (hact : activeSlotsIn Γ sorted u L R = xs)
    (hleft : xs.filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) = l₀ :: lrest)
    (hright : xs.filter (fun t => decide (mid < slotMid Γ sorted u t)) = j :: rrest) :
    (0 < j ∧ j - 1 < sorted.length) ∧ mid < slotMid Γ sorted u j := by
  have hl₀_mem : l₀ ∈ xs.filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) := by
    rw [hleft]
    exact List.mem_cons_self
  have hj_mem : j ∈ xs.filter (fun t => decide (mid < slotMid Γ sorted u t)) := by
    rw [hright]
    exact List.mem_cons_self
  have hl₀_le : slotMid Γ sorted u l₀ ≤ mid :=
    decide_eq_true_eq.mp (List.mem_filter.mp hl₀_mem).2
  have hj_gt : mid < slotMid Γ sorted u j :=
    decide_eq_true_eq.mp (List.mem_filter.mp hj_mem).2
  have hj_info := mem_activeSlotsIn.mp (by rw [hact]; exact (List.mem_filter.mp hj_mem).1)
  have hl₀_lt_j : l₀ < j := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · omega
    · have hdist := slotMid_dist Γ sorted u hlt
      omega
  exact ⟨by omega, hj_gt⟩

private lemma dyadicFind_spec {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r)
    (Γ : Finset (Equiv.Perm (Fin m))) (sorted : List (Fin m)) (u : Fin m) (x : Fin n → G)
    (hsorted : sorted.Pairwise fun a b => lexLt f x a b) (hu : u ∉ sorted)
    (hmem : lexRankPerm f x ∈ Γ) :
    ∀ L R,
      L ≤ slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) →
      slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ R →
      let pos := slot (lexRankPerm f x) sorted u
      let p := dyadicFind f Γ sorted u L R
      p.eval (honestLinearOracle x) = pos ∧
      (p.countQueries (honestLinearOracle x) = 0 ∨
        2 ^ p.countQueries (honestLinearOracle x) * slotCount Γ sorted u pos ≤ 2 * (R - L)) := by
  set π := lexRankPerm f x
  set pos := slot π sorted u
  have hpos_le : pos ≤ sorted.length := slot_le_length π sorted u
  have hpos_cnt : 0 < slotCount Γ sorted u pos :=
    Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
  intro L R hL hR
  induction hlen : R - L using Nat.strong_induction_on generalizing L R with
  | _ d ih =>
    have hpos_active : pos ∈ activeSlotsIn Γ sorted u L R :=
      mem_activeSlotsIn.mpr ⟨hpos_le, hpos_cnt, hL, hR⟩
    dsimp only
    unfold dyadicFind
    have hact_pw : (activeSlotsIn Γ sorted u L R).Pairwise (· < ·) :=
      activeSlotsIn_sorted Γ sorted u L R
    cases hact : activeSlotsIn Γ sorted u L R with
    | nil =>
      rw [hact] at hpos_active
      exact absurd hpos_active List.not_mem_nil
    | cons t₁ tail =>
      cases tail with
      | nil =>
        rw [hact] at hpos_active
        exact ⟨by simp only [FreeM.eval_pure, List.mem_singleton.mp hpos_active], Or.inl rfl⟩
      | cons t₂ rest =>
        obtain ⟨hLR, hpos_dist⟩ := dyadicFind_active_bounds hact hpos_active
        rw [hact] at hpos_active hact_pw
        simp only [hLR, ↓reduceDIte]
        set mid := (L + R) / 2
        cases hleft : (t₁ :: t₂ :: rest).filter (fun t => decide (slotMid Γ sorted u t ≤ mid)) with
        | nil =>
          have hpos_gt_mid : mid < slotMid Γ sorted u pos := by
            by_contra hle
            push Not at hle
            have hm : pos ∈ (t₁ :: t₂ :: rest).filter
                (fun t => decide (slotMid Γ sorted u t ≤ mid)) :=
              List.mem_filter.mpr ⟨hpos_active, decide_eq_true hle⟩
            rw [hleft] at hm
            exact List.not_mem_nil hm
          obtain ⟨hev, hcnt⟩ := ih (R - (mid + 1)) (by omega) (mid + 1) R hpos_gt_mid hR rfl
          exact ⟨hev, hcnt.imp_right fun h => h.trans (Nat.mul_le_mul_left 2 (by omega))⟩
        | cons l₀ lrest =>
          cases hright :
              (t₁ :: t₂ :: rest).filter (fun t => decide (mid < slotMid Γ sorted u t)) with
          | nil =>
            have hpos_le_mid : slotMid Γ sorted u pos ≤ mid := by
              by_contra hgt
              push Not at hgt
              have hm : pos ∈ (t₁ :: t₂ :: rest).filter
                  (fun t => decide (mid < slotMid Γ sorted u t)) :=
                List.mem_filter.mpr ⟨hpos_active, decide_eq_true hgt⟩
              rw [hright] at hm
              exact List.not_mem_nil hm
            obtain ⟨hev, hcnt⟩ := ih (mid - L) (by omega) L mid hL hpos_le_mid rfl
            exact ⟨hev, hcnt.imp_right fun h => h.trans (Nat.mul_le_mul_left 2 (by omega))⟩
          | cons j rrest =>
            obtain ⟨hj_bounds, hj_gt⟩ := dyadicFind_split_bounds hact hleft hright
            dsimp only
            rw [dite_eq_left hj_bounds]
            simp only [FreeM.eval_bind, FreeM.countQueries_bind, countQueries_compareLexQ]
            have hcmp_iff := dyadicFind_cmp_iff f sorted u x hsorted hu hj_bounds
            by_cases hpos_lt_j : pos < j
            · simp only [hcmp_iff.mpr hpos_lt_j, ↓reduceIte]
              have hpos_le_mid : slotMid Γ sorted u pos ≤ mid := by
                by_contra hgt
                push Not at hgt
                have hpos_r : pos ∈ j :: rrest :=
                  hright ▸ List.mem_filter.mpr ⟨hpos_active, decide_eq_true hgt⟩
                have hr_pw : (j :: rrest).Pairwise (· < ·) :=
                  hright ▸ List.Pairwise.filter _ hact_pw
                rcases List.mem_cons.mp hpos_r with rfl | hmem_r
                · exact lt_irrefl _ hpos_lt_j
                · exact lt_asymm hpos_lt_j ((List.pairwise_cons.mp hr_pw).1 pos hmem_r)
              obtain ⟨hev, hcnt⟩ := ih (mid - L) (by omega) L mid hL hpos_le_mid rfl
              exact ⟨hev, Or.inr (dyadicFind_pow_step (by omega) (by omega) hcnt)⟩
            · have hcmp_f :
                  (compareLexQ f u sorted[j - 1]).eval (honestLinearOracle x) = false :=
                Bool.eq_false_iff.mpr fun hv => hpos_lt_j (hcmp_iff.mp hv)
              simp only [hcmp_f, Bool.false_eq_true, ↓reduceIte]
              have hpos_gt_mid : mid < slotMid Γ sorted u pos := by
                rcases eq_or_lt_of_le (not_lt.mp hpos_lt_j) with rfl | hlt
                · exact hj_gt
                · have hdist := slotMid_dist Γ sorted u hlt
                  omega
              obtain ⟨hev, hcnt⟩ := ih (R - (mid + 1)) (by omega) (mid + 1) R hpos_gt_mid hR rfl
              exact ⟨hev, Or.inr (dyadicFind_pow_step (by omega) (by omega) hcnt)⟩

/-- Insert `u` at position `pos` in a list `xs`. -/
private def insertAt {α : Type*} : List α → ℕ → α → List α
  | xs, 0, u => u :: xs
  | [], _ + 1, u => [u]
  | x :: xs, pos + 1, u => x :: insertAt xs pos u

private lemma insertAt_perm {α : Type*} (xs : List α) (pos : ℕ) (u : α) :
    (insertAt xs pos u).Perm (u :: xs) := by
  induction xs generalizing pos with
  | nil => cases pos <;> exact List.Perm.refl _
  | cons x xs ih =>
    cases pos with
    | zero => exact List.Perm.refl _
    | succ pos =>
      exact ((ih pos).cons x).trans (List.Perm.swap u x xs)

private lemma insertAt_pairwise {α : Type*} {R : α → α → Prop}
    (xs : List α) (hxs : xs.Pairwise R) (pos : ℕ) (u : α)
    (hbefore : ∀ (j : ℕ) (hj : j < xs.length), j < pos → R xs[j] u)
    (hafter : ∀ (j : ℕ) (hj : j < xs.length), pos ≤ j → R u xs[j]) :
    (insertAt xs pos u).Pairwise R := by
  induction xs generalizing pos with
  | nil => cases pos <;> exact List.pairwise_singleton R u
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    cases pos with
    | zero =>
      rw [insertAt, List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hxs⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hafter 0 (by simp only [List.length_cons]; omega) (Nat.zero_le _)
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact hafter (j + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hj)
          (Nat.zero_le _)
    | succ pos =>
      rw [insertAt, List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih hxs.2 pos
        (fun j hj hjp => hbefore (j + 1)
          (by simpa only [List.length_cons] using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjp))
        (fun j hj hjp => hafter (j + 1)
          (by simpa only [List.length_cons] using Nat.succ_lt_succ hj) (Nat.succ_le_succ hjp))⟩
      have hy' : y ∈ u :: xs := (insertAt_perm xs pos u).subset hy
      rcases List.mem_cons.mp hy' with rfl | hmem
      · exact hbefore 0 (by simp only [List.length_cons]; omega) (Nat.zero_lt_succ _)
      · exact hxs.1 y hmem

/-- Recursive insertion loop of Fredman sorting, inserting items `k, k + 1, ..., m - 1`
into `sorted` while shrinking the consistent permutation family `Γ`. -/
private def fredmanInsertLoop {n r m : ℕ} (f : Fin m → LinearQuery n r)
    (k : ℕ) (sorted : List (Fin m)) (Γ : Finset (Equiv.Perm (Fin m))) :
    FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  if hk : k < m then do
    let u : Fin m := ⟨k, hk⟩
    let pos ← dyadicFind f Γ sorted u 0 (2 * Γ.card)
    let sorted' := insertAt sorted pos u
    let Γ' := Γ.filter fun π => slot π sorted u = pos
    fredmanInsertLoop f (k + 1) sorted' Γ'
  else
    pure sorted
termination_by m - k
decreasing_by omega

/-- Pure-`ℕ` dyadic-midpoint Fredman sorting program in `FreeM (LinearSignQuery n (r + r))`. -/
def fredmanSort {n r m : ℕ} (f : Fin m → LinearQuery n r)
    (Γ : Finset (Equiv.Perm (Fin m))) : FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  if hm : 0 < m then
    fredmanInsertLoop f 1 [⟨0, hm⟩] Γ
  else
    pure []

private lemma fredmanInsertLoop_spec {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    ∀ (k : ℕ) (_hk : k ≤ m) (sorted : List (Fin m)) (Γ : Finset (Equiv.Perm (Fin m))),
      sorted.Pairwise (lexLt f x) →
      sorted.Perm ((List.finRange m).take k) →
      lexRankPerm f x ∈ Γ →
      let out := (fredmanInsertLoop f k sorted Γ).eval (honestLinearOracle x)
      let q := (fredmanInsertLoop f k sorted Γ).countQueries (honestLinearOracle x)
      out.Pairwise (lexLt f x) ∧ out.Perm (List.finRange m) ∧
        2 ^ q ≤ 4 ^ (m - k) * Γ.card := by
  intro k hk sorted Γ hpw hperm hmem
  induction hrem : m - k generalizing k sorted Γ with
  | zero =>
    have hkm : k = m := by omega
    subst hkm
    unfold fredmanInsertLoop
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure, pow_zero,
      one_mul]
    rw [List.take_of_length_le (by simp only [List.length_finRange, le_refl])] at hperm
    exact ⟨hpw, hperm, Finset.card_pos.mpr ⟨lexRankPerm f x, hmem⟩⟩
  | succ rem ih =>
    have hlt : k < m := by omega
    set u : Fin m := ⟨k, hlt⟩
    have hu_not_mem : u ∉ sorted := by
      intro hmem_u
      have hmem_take : u ∈ (List.finRange m).take k := hperm.subset hmem_u
      rw [List.mem_iff_getElem] at hmem_take
      obtain ⟨j, hj, hjeq⟩ := hmem_take
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hj
      rw [List.getElem_take, List.getElem_finRange] at hjeq
      have hval : j = k := congrArg Fin.val hjeq
      omega
    have hpos_le : slot (lexRankPerm f x) sorted u ≤ sorted.length :=
      slot_le_length _ _ _
    have hmid_le : slotMid Γ sorted u (slot (lexRankPerm f x) sorted u) ≤ 2 * Γ.card :=
      slotMid_le_two_mul_card Γ sorted u hpos_le
    obtain ⟨hfind_ev, hfind_q⟩ :=
      dyadicFind_spec f Γ sorted u x hpw hu_not_mem hmem 0 (2 * Γ.card) (Nat.zero_le _) hmid_le
    set pos := slot (lexRankPerm f x) sorted u
    set sorted' := insertAt sorted pos u
    set Γ' := Γ.filter fun π => slot π sorted u = pos
    have hsorted_π : sorted.Pairwise fun a b => lexRankPerm f x a < lexRankPerm f x b :=
      hpw.imp fun h => (lexRankPerm_lt_iff f x _ _).mpr h
    have hslot_idx := slot_eq_index_of_pairwise (lexRankPerm f x) sorted hsorted_π u hu_not_mem
    have hpw' : sorted'.Pairwise (lexLt f x) :=
      insertAt_pairwise sorted hpw pos u
        (fun j hj hjp => (lexRankPerm_lt_iff f x _ _).mp (hslot_idx.1 j hj hjp))
        (fun j hj hjp => (lexRankPerm_lt_iff f x _ _).mp (hslot_idx.2 j hj hjp))
    have htake_succ : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [u] := by
      rw [List.take_add_one,
        List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact hlt)]
      simp only [Option.toList_some, List.getElem_finRange]
      rfl
    have hperm' : sorted'.Perm ((List.finRange m).take (k + 1)) := by
      rw [htake_succ]
      exact (insertAt_perm sorted pos u).trans
        ((hperm.cons u).trans (List.perm_append_singleton u _).symm)
    have hmem' : lexRankPerm f x ∈ Γ' := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    obtain ⟨ih_pw, ih_perm, ih_q⟩ :=
      ih (k + 1) (by omega) sorted' Γ' hpw' hperm' hmem' (by omega)
    unfold fredmanInsertLoop
    simp only [hlt, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    have hfind_ev' : (dyadicFind f Γ sorted ⟨k, hlt⟩ 0 (2 * Γ.card)).eval
        (honestLinearOracle x) = pos := hfind_ev
    rw [hfind_ev']
    refine ⟨ih_pw, ih_perm, ?_⟩
    set q₁ := (dyadicFind f Γ sorted u 0 (2 * Γ.card)).countQueries (honestLinearOracle x)
    set q₂ := (fredmanInsertLoop f (k + 1) sorted' Γ').countQueries (honestLinearOracle x)
    have hstep : 2 ^ q₁ * Γ'.card ≤ 4 * Γ.card := by
      rcases hfind_q with h0 | hpow
      · rw [h0, pow_zero, one_mul]
        have hsub : Γ'.card ≤ Γ.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      · rw [Nat.sub_zero] at hpow
        change 2 ^ q₁ * slotCount Γ sorted u pos ≤ 4 * Γ.card
        omega
    have hmul : 2 ^ (q₁ + q₂) ≤ 4 ^ (rem + 1) * Γ.card := by
      calc 2 ^ (q₁ + q₂)
          = 2 ^ q₁ * 2 ^ q₂ := pow_add 2 q₁ q₂
        _ ≤ 2 ^ q₁ * (4 ^ rem * Γ'.card) := Nat.mul_le_mul_left _ ih_q
        _ = 4 ^ rem * (2 ^ q₁ * Γ'.card) := by ring
        _ ≤ 4 ^ rem * (4 * Γ.card) := Nat.mul_le_mul_left _ hstep
        _ = 4 ^ (rem + 1) * Γ.card := by rw [pow_succ]; ring
    exact hmul

private lemma fredmanSort_pos_spec {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hm : 0 < m) (hmem : lexRankPerm f x ∈ Γ) :
    let out := (fredmanSort f Γ).eval (honestLinearOracle x)
    out.Pairwise (lexLt f x) ∧ out.Perm (List.finRange m) ∧
      2 ^ (fredmanSort f Γ).countQueries (honestLinearOracle x) ≤ 4 ^ (m - 1) * Γ.card := by
  unfold fredmanSort
  simp only [hm, ↓reduceDIte]
  have htake1 : (List.finRange m).take 1 = [⟨0, hm⟩] := by
    cases m with
    | zero => exact absurd hm (lt_irrefl 0)
    | succ m' => rw [List.finRange_succ, List.take_succ_cons, List.take_zero]; rfl
  exact fredmanInsertLoop_spec f x 1 hm [⟨0, hm⟩] Γ (List.pairwise_singleton _ _)
    (by rw [htake1]) hmem

/-- Correctness of `fredmanSort`: returns a permutation of `List.finRange m` sorted strictly
by `lexLt f x` (and hence non-decreasingly by `(f ·).eval x`). -/
theorem eval_fredmanSort {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hmem : lexRankPerm f x ∈ Γ) :
    let out := (fredmanSort f Γ).eval (honestLinearOracle x)
    out.Pairwise (lexLt f x) ∧ out.Perm (List.finRange m) := by
  by_cases hm : 0 < m
  · obtain ⟨hpw, hperm, _⟩ := fredmanSort_pos_spec f Γ x hm hmem
    exact ⟨hpw, hperm⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    unfold fredmanSort
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, List.finRange_zero]
    exact ⟨List.Pairwise.nil, List.Perm.refl []⟩

/-- Fredman's sorting theorem (Fredman, 1976): sorting `m` linear forms whose realized rank
permutation lies in `Γ` takes at most `Nat.log 2 Γ.card + 2 * (m - 1)` ternary linear queries. -/
theorem countQueries_fredmanSort_le {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (Γ : Finset (Equiv.Perm (Fin m)))
    (x : Fin n → G) (hmem : lexRankPerm f x ∈ Γ) :
    (fredmanSort f Γ).countQueries (honestLinearOracle x) ≤
      Nat.log 2 Γ.card + 2 * (m - 1) := by
  by_cases hm : 0 < m
  · obtain ⟨_, _, hpow⟩ := fredmanSort_pos_spec f Γ x hm hmem
    set q := (fredmanSort f Γ).countQueries (honestLinearOracle x)
    have h4 : (4 : ℕ) ^ (m - 1) = 2 ^ (2 * (m - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [h4] at hpow
    have hcard_lt : Γ.card < 2 ^ (Nat.log 2 Γ.card + 1) :=
      Nat.lt_pow_succ_log_self (by decide) Γ.card
    have hlt : 2 ^ q < 2 ^ (Nat.log 2 Γ.card + 2 * (m - 1) + 1) := by
      calc 2 ^ q
          ≤ 2 ^ (2 * (m - 1)) * Γ.card := hpow
        _ < 2 ^ (2 * (m - 1)) * 2 ^ (Nat.log 2 Γ.card + 1) :=
            Nat.mul_lt_mul_of_pos_left hcard_lt (by positivity)
        _ = 2 ^ (Nat.log 2 Γ.card + 2 * (m - 1) + 1) := by
            rw [← pow_add]; congr 1; omega
    have hq_lt : q < Nat.log 2 Γ.card + 2 * (m - 1) + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  · unfold fredmanSort
    simp only [hm, ↓reduceDIte, FreeM.countQueries_pure, Nat.zero_le]

/-! ### Section 3: Zaslavsky Ternary Hyperplane-Arrangement Bound -/

/-- The ternary sign pattern of `x : Fin d → K` with respect to `m` homogeneous linear forms. -/
@[expose] def signPattern {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin m → Fin d → K) (x : Fin d → K) : Fin m → Ordering :=
  fun i => compare (∑ j : Fin d, v i j * x j) 0

/-- The finite set of all ternary sign patterns realized by `x : Fin d → K`. -/
noncomputable def ternarySignPatterns {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin m → Fin d → K) : Finset (Fin m → Ordering) :=
  open Classical in
  Finset.univ.filter fun σ => ∃ x : Fin d → K, signPattern v x = σ

/-- Membership characterization for `ternarySignPatterns`. -/
theorem mem_ternarySignPatterns {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    {v : Fin m → Fin d → K} {σ : Fin m → Ordering} :
    σ ∈ ternarySignPatterns v ↔ ∃ x : Fin d → K, signPattern v x = σ := by
  unfold ternarySignPatterns
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Zaslavsky's ternary hyperplane-arrangement recurrence:
`T(m, 0) = 1`, `T(0, d) = 1`, `T(m + 1, d + 1) = T(m, d + 1) + 2 * T(m, d)`. -/
def zaslavskyCount : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | m + 1, d + 1 => zaslavskyCount m (d + 1) + 2 * zaslavskyCount m d

/-- Exact closed form: `zaslavskyCount m d = ∑ j ∈ Finset.range (d + 1), 2 ^ j * m.choose j`. -/
theorem zaslavskyCount_eq_sum (m d : ℕ) :
    zaslavskyCount m d = ∑ j ∈ Finset.range (d + 1), 2 ^ j * Nat.choose m j := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero =>
      rw [zaslavskyCount, show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
      rfl
    | succ d =>
      rw [zaslavskyCount, Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, mul_one, Nat.choose_zero_succ, mul_zero,
        Finset.sum_const_zero, zero_add]
  | succ m ihm =>
    cases d with
    | zero =>
      rw [zaslavskyCount, show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
      simp only [pow_zero, Nat.choose_zero_right, mul_one]
    | succ d =>
      rw [zaslavskyCount, ihm (d + 1), ihm d]
      rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
      simp only [pow_zero, Nat.choose_zero_right, mul_one]
      have h1 : (∑ k ∈ Finset.range (d + 1), 2 ^ (k + 1) * Nat.choose (m + 1) (k + 1)) =
          (∑ k ∈ Finset.range (d + 1), 2 ^ (k + 1) * Nat.choose m (k + 1)) +
          2 * ∑ k ∈ Finset.range (d + 1), 2 ^ k * Nat.choose m k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, pow_succ']
        ring
      rw [h1]
      omega

/-- Polynomial bound: `zaslavskyCount m d ≤ (2 * m + 1) ^ d`. -/
theorem zaslavskyCount_le_pow (m d : ℕ) :
    zaslavskyCount m d ≤ (2 * m + 1) ^ d := by
  rw [zaslavskyCount_eq_sum, add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch_m : Nat.choose m j ≤ m ^ j := by
    calc Nat.choose m j
        ≤ Nat.factorial j * Nat.choose m j :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      _ = m.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose m j).symm
      _ ≤ m ^ j := Nat.descFactorial_le_pow m j
  have hch_d : 1 ≤ Nat.choose d j := Nat.choose_pos hjd
  calc 2 ^ j * Nat.choose m j
      ≤ 2 ^ j * m ^ j := Nat.mul_le_mul_left _ hch_m
    _ = (2 * m) ^ j * 1 := by rw [mul_pow, mul_one]
    _ ≤ (2 * m) ^ j * Nat.choose d j := Nat.mul_le_mul_left _ hch_d
    _ = (2 * m) ^ j * 1 ^ (d - j) * Nat.choose d j := by rw [one_pow, mul_one]

private lemma pos_comb_compare {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d : K} (hc : 0 < c) (hd : 0 < d) (heq : compare a 0 = compare b 0) :
    compare (c * a + d * b) 0 = compare a 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b < 0 := by
      rw [compare_lt_iff_lt.mpr ha] at heq
      exact compare_lt_iff_lt.mp heq.symm
    have hca : c * a < 0 := mul_neg_of_pos_of_neg hc ha
    have hdb : d * b < 0 := mul_neg_of_pos_of_neg hd hb
    rw [compare_lt_iff_lt.mpr ha, compare_lt_iff_lt.mpr (add_neg hca hdb)]
  · have hb : b = 0 := by
      rw [compare_eq_iff_eq.mpr rfl] at heq
      exact compare_eq_iff_eq.mp heq.symm
    subst hb
    simp only [mul_zero, add_zero]
  · have hb : 0 < b := by
      rw [compare_gt_iff_gt.mpr ha] at heq
      exact compare_gt_iff_gt.mp heq.symm
    have hca : 0 < c * a := mul_pos hc ha
    have hdb : 0 < d * b := mul_pos hd hb
    rw [compare_gt_iff_gt.mpr ha, compare_gt_iff_gt.mpr (add_pos hca hdb)]

private lemma signPattern_fiber_card_le {K : Type*} [CommRing K] [LinearOrder K] {m d : ℕ}
    (v : Fin (m + 1) → Fin d → K) :
    let v' : Fin m → Fin d → K := fun i => v i.castSucc
    let res : (Fin (m + 1) → Ordering) → (Fin m → Ordering) := fun σ i => σ i.castSucc
    let B := (ternarySignPatterns v').filter fun τ =>
      2 ≤ ((ternarySignPatterns v).filter fun σ => res σ = τ).card
    (ternarySignPatterns v).card ≤ (ternarySignPatterns v').card + 2 * B.card := by
  classical
  intro v' res B
  set S := ternarySignPatterns v
  set S' := ternarySignPatterns v'
  have hmaps : ∀ σ ∈ S, res σ ∈ S' := by
    intro σ hσ
    obtain ⟨x, rfl⟩ := mem_ternarySignPatterns.mp hσ
    exact mem_ternarySignPatterns.mpr ⟨x, rfl⟩
  have hpart : S.card = ∑ τ ∈ S', (S.filter fun σ => res σ = τ).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hσ => ⟨res σ, hmaps σ hσ, hσ, rfl⟩, fun ⟨_, _, hσ, _⟩ => hσ⟩
    · intro τ₁ _ τ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib_le3 : ∀ τ ∈ S', (S.filter fun σ => res σ = τ).card ≤ 3 := by
    intro τ _
    have hinj : Set.InjOn (fun σ : Fin (m + 1) → Ordering => σ (Fin.last m))
        (S.filter fun σ => res σ = τ) := by
      intro σ₁ h₁ σ₂ h₂ hlast
      have hr₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have hr₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      funext i
      exact Fin.lastCases hlast (fun j => congrFun (hr₁.trans hr₂.symm) j) i
    calc (S.filter fun σ => res σ = τ).card
        = ((S.filter fun σ => res σ = τ).image fun σ => σ (Fin.last m)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Ordering := Finset.card_le_univ _
      _ = 3 := rfl
  rw [hpart]
  have hsum_le : ∑ τ ∈ S', (S.filter fun σ => res σ = τ).card ≤
      ∑ τ ∈ S', (1 + if τ ∈ B then 2 else 0) := by
    refine Finset.sum_le_sum fun τ hτ => ?_
    by_cases hB : τ ∈ B
    · simp only [hB, ↓reduceIte]
      exact hfib_le3 τ hτ
    · simp only [hB, ↓reduceIte, add_zero]
      have hlt : ¬ (2 ≤ (S.filter fun σ => res σ = τ).card) := fun h =>
        hB (Finset.mem_filter.mpr ⟨hτ, h⟩)
      omega
  calc ∑ τ ∈ S', (S.filter fun σ => res σ = τ).card
      ≤ ∑ τ ∈ S', (1 + if τ ∈ B then 2 else 0) := hsum_le
    _ = (∑ _τ ∈ S', 1) + ∑ τ ∈ S', (if τ ∈ B then 2 else 0) := Finset.sum_add_distrib
    _ = S'.card + 2 * B.card := by
        have hBsub : B ⊆ S' := Finset.filter_subset _ S'
        simp only [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBsub]
        ring

private lemma signPattern_zero_section {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (v' : Fin m → Fin d → K) (w : Fin d → K)
    {τ : Fin m → Ordering} {x₁ x₂ : Fin d → K}
    (hr₁ : signPattern v' x₁ = τ) (hr₂ : signPattern v' x₂ = τ)
    (hlast_ne : compare (∑ j, w j * x₁ j) 0 ≠ compare (∑ j, w j * x₂ j) 0) :
    ∃ y : Fin d → K, (∑ j, w j * y j) = 0 ∧ signPattern v' y = τ := by
  set a₁ := ∑ j, w j * x₁ j
  set a₂ := ∑ j, w j * x₂ j
  have hcomb : ∀ c₁ c₂ : K, 0 < c₁ → 0 < c₂ → c₁ * a₁ + c₂ * a₂ = 0 →
      ∃ y : Fin d → K, (∑ j, w j * y j) = 0 ∧ signPattern v' y = τ := by
    intro c₁ c₂ hc₁ hc₂ hzero
    have hlin : ∀ u : Fin d → K,
        (∑ j, u j * (c₁ * x₁ j + c₂ * x₂ j)) =
          c₁ * (∑ j, u j * x₁ j) + c₂ * (∑ j, u j * x₂ j) := fun u => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨fun j => c₁ * x₁ j + c₂ * x₂ j, (hlin w).trans hzero, funext fun i => ?_⟩
    change compare (∑ j, v' i j * (c₁ * x₁ j + c₂ * x₂ j)) 0 = τ i
    rw [hlin (v' i), pos_comb_compare hc₁ hc₂ ((congrFun hr₁ i).trans (congrFun hr₂ i).symm)]
    exact congrFun hr₁ i
  by_cases ha₁ : a₁ = 0
  · exact ⟨x₁, ha₁, hr₁⟩
  · by_cases ha₂ : a₂ = 0
    · exact ⟨x₂, ha₂, hr₂⟩
    · rcases lt_or_gt_of_ne ha₁ with h1lt | h1gt
      · have h2gt : 0 < a₂ := (lt_or_gt_of_ne ha₂).resolve_left fun h2lt =>
          hlast_ne ((compare_lt_iff_lt.mpr h1lt).trans (compare_lt_iff_lt.mpr h2lt).symm)
        exact hcomb a₂ (-a₁) h2gt (neg_pos.mpr h1lt) (by ring)
      · have h2lt : a₂ < 0 := (lt_or_gt_of_ne ha₂).resolve_right fun h2gt =>
          hlast_ne ((compare_gt_iff_gt.mpr h1gt).trans (compare_gt_iff_gt.mpr h2gt).symm)
        exact hcomb (-a₂) a₁ (neg_pos.mpr h2lt) h1gt (by ring)

private lemma signPattern_contract_subset {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (v' : Fin m → Fin (d + 1) → K) (w : Fin (d + 1) → K)
    {k : Fin (d + 1)} (hwk : w k ≠ 0) {y : Fin (d + 1) → K} (hy0 : (∑ j, w j * y j) = 0) :
    let v'' : Fin m → Fin d → K := fun i j =>
      v' i (k.succAbove j) - v' i k * (w k)⁻¹ * w (k.succAbove j)
    signPattern v'' (fun j => y (k.succAbove j)) = signPattern v' y := by
  intro v''
  have hyk : y k = -(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) := by
    rw [Fin.sum_univ_succAbove _ k] at hy0
    have hwk_mul : w k * y k = -∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) :=
      eq_neg_of_add_eq_zero_left hy0
    calc y k = (w k)⁻¹ * (w k * y k) := by rw [inv_mul_cancel_left₀ hwk]
      _ = (w k)⁻¹ * (-∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j)) := by rw [hwk_mul]
      _ = -(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j) := by ring
  funext i
  change compare (∑ j : Fin d, v'' i j * y (k.succAbove j)) 0 =
    compare (∑ j : Fin (d + 1), v' i j * y j) 0
  congr 1
  rw [Fin.sum_univ_succAbove (fun j => v' i j * y j) k, hyk]
  simp only [v'', sub_mul, Finset.sum_sub_distrib]
  rw [show v' i k * (-(w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j)) =
      -(v' i k * (w k)⁻¹ * ∑ j : Fin d, w (k.succAbove j) * y (k.succAbove j)) by ring,
    Finset.mul_sum]
  have hrearr : (∑ j : Fin d, v' i k * (w k)⁻¹ * w (k.succAbove j) * y (k.succAbove j)) =
      ∑ j : Fin d, v' i k * (w k)⁻¹ * (w (k.succAbove j) * y (k.succAbove j)) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hrearr]
  ring

/-- Zaslavsky's ternary hyperplane-arrangement theorem (Zaslavsky, 1975): over any ordered field
`K`, `m` homogeneous linear forms in `d` variables realize at most `zaslavskyCount m d` ternary
sign patterns (with zero general-position hypothesis). -/
theorem card_ternarySignPatterns_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m d : ℕ} (v : Fin m → Fin d → K) :
    (ternarySignPatterns v).card ≤ zaslavskyCount m d := by
  classical
  induction m generalizing d with
  | zero =>
    have hle : (ternarySignPatterns v).card ≤ Fintype.card (Fin 0 → Ordering) :=
      Finset.card_le_univ _
    have hcard : Fintype.card (Fin 0 → Ordering) = 1 := by
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero]
    cases d <;> rw [zaslavskyCount] <;> omega
  | succ m ihm =>
    cases d with
    | zero =>
      rw [zaslavskyCount]
      have hsub : ternarySignPatterns v ⊆ {signPattern v Fin.elim0} := by
        intro σ hσ
        obtain ⟨x, rfl⟩ := mem_ternarySignPatterns.mp hσ
        rw [show x = Fin.elim0 from funext fun i => i.elim0]
        exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
    | succ d =>
      rw [zaslavskyCount]
      set v' : Fin m → Fin (d + 1) → K := fun i => v i.castSucc
      set w : Fin (d + 1) → K := v (Fin.last m)
      set res : (Fin (m + 1) → Ordering) → (Fin m → Ordering) := fun σ i => σ i.castSucc
      set B := (ternarySignPatterns v').filter fun τ =>
        2 ≤ ((ternarySignPatterns v).filter fun σ => res σ = τ).card
      have hB_pair : ∀ τ ∈ B, ∃ x₁ x₂ : Fin (d + 1) → K,
          signPattern v' x₁ = τ ∧ signPattern v' x₂ = τ ∧
          compare (∑ j, w j * x₁ j) 0 ≠ compare (∑ j, w j * x₂ j) 0 := by
        intro τ hτ
        obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp
          (Nat.lt_of_lt_of_le Nat.one_lt_two (Finset.mem_filter.mp hτ).2)
        obtain ⟨x₁, hx₁⟩ := mem_ternarySignPatterns.mp (Finset.mem_filter.mp hσ₁).1
        obtain ⟨x₂, hx₂⟩ := mem_ternarySignPatterns.mp (Finset.mem_filter.mp hσ₂).1
        refine ⟨x₁, x₂, by rw [← (Finset.mem_filter.mp hσ₁).2, ← hx₁]; rfl,
          by rw [← (Finset.mem_filter.mp hσ₂).2, ← hx₂]; rfl, fun heq => hne ?_⟩
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun
          ((Finset.mem_filter.mp hσ₁).2.trans (Finset.mem_filter.mp hσ₂).2.symm) j) i
        rw [← hx₁, ← hx₂]
        exact heq
      have hB_le : B.card ≤ zaslavskyCount m d := by
        by_cases hw : ∀ k : Fin (d + 1), w k = 0
        · have hB_empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ => by
            obtain ⟨x₁, x₂, _, _, hne⟩ := hB_pair τ hτ
            simp only [hw, zero_mul, Finset.sum_const_zero] at hne
            exact hne rfl
          rw [hB_empty, Finset.card_empty]
          exact Nat.zero_le _
        · push Not at hw
          obtain ⟨k, hwk⟩ := hw
          set v'' : Fin m → Fin d → K := fun i j =>
            v' i (k.succAbove j) - v' i k * (w k)⁻¹ * w (k.succAbove j)
          refine (Finset.card_le_card fun τ hτ => ?_).trans (ihm v'')
          obtain ⟨x₁, x₂, hr₁, hr₂, hlast_ne⟩ := hB_pair τ hτ
          obtain ⟨y, hy0, hyτ⟩ := signPattern_zero_section v' w hr₁ hr₂ hlast_ne
          exact mem_ternarySignPatterns.mpr
            ⟨fun j => y (k.succAbove j), (signPattern_contract_subset v' w hwk hy0).trans hyτ⟩
      exact (signPattern_fiber_card_le v).trans
        (Nat.add_le_add (ihm v') (Nat.mul_le_mul_left 2 hB_le))

/-- The finite set of all lexicographic rank permutations of `f : Fin m → LinearQuery n r`
realized over an ordered field `K`. -/
noncomputable def realizableLexPerms (K : Type*) [Field K] [LinearOrder K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) : Finset (Equiv.Perm (Fin m)) :=
  open Classical in
  Finset.univ.filter fun π => ∃ x : Fin n → K, lexRankPerm f x = π

/-- Membership characterization for `realizableLexPerms`. -/
theorem mem_realizableLexPerms {K : Type*} [Field K] [LinearOrder K]
    {n r m : ℕ} {f : Fin m → LinearQuery n r} {π : Equiv.Perm (Fin m)} :
    π ∈ realizableLexPerms K f ↔ ∃ x : Fin n → K, lexRankPerm f x = π := by
  unfold realizableLexPerms
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every input `x : Fin n → K` realizes a permutation in `realizableLexPerms K f`. -/
theorem lexRankPerm_mem_realizableLexPerms (K : Type*) [Field K] [LinearOrder K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) (x : Fin n → K) :
    lexRankPerm f x ∈ realizableLexPerms K f :=
  mem_realizableLexPerms.mpr ⟨x, rfl⟩

private theorem card_lt_pairs_eq_choose_two (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card = Nat.choose m 2 := by
  have hbij : (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := by
        rw [heq]; exact Finset.mem_insert_self _ _
      have hm4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := by
        rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
      ext <;> omega
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- If every form `f i` is supported inside `S : Finset (Fin n)`, then the number of realized
rank permutations is bounded by `zaslavskyCount (m.choose 2) S.card`. -/
theorem card_realizableLexPerms_le (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r m : ℕ} (f : Fin m → LinearQuery n r) (S : Finset (Fin n))
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ S → (f i).weights j = 0) :
    (realizableLexPerms K f).card ≤ zaslavskyCount (Nat.choose m 2) S.card := by
  classical
  set pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs_card : pairs.card = Nat.choose m 2 := card_lt_pairs_eq_choose_two m
  set ePairs : Fin (Nat.choose m 2) ≃ pairs := (pairs.equivFin.trans (finCongr hpairs_card)).symm
  set eS : Fin S.card ≃ S := S.equivFin.symm
  set v : Fin (Nat.choose m 2) → Fin S.card → K := fun idx t =>
    (((f (ePairs idx).val.fst).weights (eS t).val -
      (f (ePairs idx).val.snd).weights (eS t).val : ℤ) : K)
  have heval_eq : ∀ (x : Fin n → K) (idx : Fin (Nat.choose m 2)),
      (∑ t : Fin S.card, v idx t * x (eS t).val) =
        (f (ePairs idx).val.fst).eval x - (f (ePairs idx).val.snd).eval x := by
    intro x idx
    have hsum_S : ∀ i : Fin m,
        (f i).eval x = ∑ t : Fin S.card, ((f i).weights (eS t).val : K) * x (eS t).val := by
      intro i
      unfold LinearQuery.eval
      have hsub : (∑ j : Fin n, (f i).weights j • x j) =
          ∑ j ∈ S, (f i).weights j • x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
        rw [hsupp i j hj, zero_zsmul]
      rw [hsub]
      rw [← Finset.sum_attach S]
      refine (Equiv.sum_comp eS (fun j : S => (f i).weights j.val • x j.val)).symm.trans ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [zsmul_eq_mul]
    rw [hsum_S, hsum_S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v, Int.cast_sub, sub_mul]
  have hle_pats : (realizableLexPerms K f).card ≤ (ternarySignPatterns v).card := by
    have hmem_ex : ∀ π : realizableLexPerms K f, ∃ x : Fin n → K, lexRankPerm f x = π.val := by
      intro π
      have hp := π.property
      unfold realizableLexPerms at hp
      exact (Finset.mem_filter.mp hp).2
    choose wit hwit using hmem_ex
    let φ : realizableLexPerms K f → ternarySignPatterns v := fun π =>
      ⟨signPattern v (fun t => wit π (eS t).val),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => wit π (eS t).val, rfl⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro π₁ π₂ hφ
      have hsig : signPattern v (fun t => wit π₁ (eS t).val) =
          signPattern v (fun t => wit π₂ (eS t).val) := congrArg Subtype.val hφ
      have hlex_iff : ∀ a b : Fin m, lexLt f (wit π₁) a b ↔ lexLt f (wit π₂) a b := by
        have hlt_iff : ∀ a b : Fin m, a < b →
            compare ((f a).eval (wit π₁) - (f b).eval (wit π₁)) 0 =
            compare ((f a).eval (wit π₂) - (f b).eval (wit π₂)) 0 := by
          intro a b hab
          set p : pairs := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
          set idx : Fin (Nat.choose m 2) := ePairs.symm p
          have hp_eq : ePairs idx = p := ePairs.apply_symm_apply p
          have h1 := congrFun hsig idx
          simp only [signPattern, heval_eq, hp_eq] at h1
          exact h1
        have himp : ∀ x₁ x₂ : Fin n → K,
            (∀ u v : Fin m, u < v →
              compare ((f u).eval x₁ - (f v).eval x₁) 0 =
                compare ((f u).eval x₂ - (f v).eval x₂) 0) →
            ∀ a b : Fin m, lexLt f x₁ a b → lexLt f x₂ a b := by
          intro x₁ x₂ hcmp a b hlt
          rcases lt_trichotomy a b with hab | rfl | hba
          · have hc := hcmp a b hab
            rcases hlt with h | ⟨heq, _⟩
            · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr h)] at hc
              exact Or.inl (sub_lt_zero.mp (compare_lt_iff_lt.mp hc.symm))
            · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq)] at hc
              exact Or.inr ⟨sub_eq_zero.mp (compare_eq_iff_eq.mp hc.symm), hab⟩
          · exact absurd hlt (lexLt_irrefl f _ a)
          · have hc := hcmp b a hba
            rcases hlt with h | ⟨_, h⟩
            · rw [compare_gt_iff_gt.mpr (sub_pos.mpr h)] at hc
              exact Or.inl (sub_pos.mp (compare_gt_iff_gt.mp hc.symm))
            · exact absurd (lt_trans h hba) (lt_irrefl _)
        exact fun a b => ⟨himp _ _ hlt_iff a b, himp _ _ (fun u v h => (hlt_iff u v h).symm) a b⟩
      apply Subtype.ext
      rw [← hwit π₁, ← hwit π₂]
      ext i
      change (Finset.univ.filter fun j : Fin m => lexLt f (wit π₁) j i).card =
        (Finset.univ.filter fun j : Fin m => lexLt f (wit π₂) j i).card
      refine congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlex_iff j i
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simpa only [Fintype.card_coe] using hcard
  exact hle_pats.trans (card_ternarySignPatterns_le v)

/-- Combined Fredman + Zaslavsky query bound: sorting `m` linear forms supported on `S` over an
ordered field `K` uses at most `2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1)` queries. -/
theorem countQueries_fredmanSort_realizable_le (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n r m : ℕ} (f : Fin m → LinearQuery n r) (S : Finset (Fin n))
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ S → (f i).weights j = 0) (x : Fin n → K) :
    (fredmanSort f (realizableLexPerms K f)).countQueries (honestLinearOracle x) ≤
      2 * S.card * Nat.clog 2 (m + 1) + 2 * (m - 1) := by
  have hfred := countQueries_fredmanSort_le f (realizableLexPerms K f) x
    (lexRankPerm_mem_realizableLexPerms K f x)
  have hcard := (card_realizableLexPerms_le K f S hsupp).trans
    (zaslavskyCount_le_pow (Nat.choose m 2) S.card)
  have h2m : 2 * Nat.choose m 2 + 1 ≤ (m + 1) ^ 2 := by
    have hch : 2 * Nat.choose m 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    rw [hch]
    cases m with
    | zero => simp only [zero_mul, zero_add, one_pow, le_refl]
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have hpow_le : (realizableLexPerms K f).card ≤ 2 ^ (2 * S.card * Nat.clog 2 (m + 1)) := by
    calc (realizableLexPerms K f).card
        ≤ (2 * Nat.choose m 2 + 1) ^ S.card := hcard
      _ ≤ ((m + 1) ^ 2) ^ S.card := Nat.pow_le_pow_left h2m S.card
      _ ≤ ((2 ^ Nat.clog 2 (m + 1)) ^ 2) ^ S.card :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (m + 1)) 2) S.card
      _ = 2 ^ (2 * S.card * Nat.clog 2 (m + 1)) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hlog : Nat.log 2 (realizableLexPerms K f).card ≤ 2 * S.card * Nat.clog 2 (m + 1) := by
    have h1 := Nat.log_mono_right (b := 2) hpow_le
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  omega

/-! ### Section 4: Tie-Cycle Monotonicity, Binary Search, and Linear-Form Sorting -/

/-- Pure merge of two lists under an arbitrary Boolean comparator `cmp`. -/
private def pureMerge {α : Type*} (cmp : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if cmp x y then x :: pureMerge cmp xs (y :: ys)
    else y :: pureMerge cmp (x :: xs) ys

/-- Pure mergesort under an arbitrary Boolean comparator `cmp` (used for zero-query sorting
of block sumsets from pre-computed difference ranks). -/
private def pureMergeSort {α : Type*} (cmp : α → α → Bool) : List α → List α
  | [] => []
  | [a] => [a]
  | x :: y :: zs =>
    let half := (x :: y :: zs).length / 2
    let left := (x :: y :: zs).take half
    let right := (x :: y :: zs).drop half
    pureMerge cmp (pureMergeSort cmp left) (pureMergeSort cmp right)
termination_by l => l.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

private lemma pureMerge_perm {α : Type*} (cmp : α → α → Bool) (xs ys : List α) :
    (pureMerge cmp xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp only [pureMerge, List.nil_append, List.Perm.refl]
  | cons x xs ihx =>
    induction ys with
    | nil => simp only [pureMerge, List.append_nil, List.Perm.refl]
    | cons y ys ihy =>
      rw [pureMerge]
      split_ifs
      · exact (ihx (y :: ys)).cons x
      · exact ((ihy).cons y).trans
          (List.perm_middle.symm.trans (List.Perm.refl _))

/-- `pureMergeSort cmp xs` is always a permutation of `xs`. -/
private theorem pureMergeSort_perm {α : Type*} (cmp : α → α → Bool) (xs : List α) :
    (pureMergeSort cmp xs).Perm xs := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => rw [pureMergeSort]
    | [a] => rw [pureMergeSort]
    | x :: y :: zs =>
      rw [pureMergeSort]
      set l := x :: y :: zs
      set half := l.length / 2
      have hl : (l.take half).length < n := by
        simp only [List.length_take, half, l, List.length_cons] at hn ⊢; omega
      have hr : (l.drop half).length < n := by
        simp only [List.length_drop, half, l, List.length_cons] at hn ⊢; omega
      have hp1 := ih _ hl (l.take half) rfl
      have hp2 := ih _ hr (l.drop half) rfl
      refine (pureMerge_perm cmp _ _).trans ?_
      refine (hp1.append hp2).trans ?_
      rw [List.take_append_drop]

private lemma pairwise_pureMerge_of_strict_on {α G : Type*} [LinearOrder G]
    (P : α → Prop) (val : α → G) (cmp : α → α → Bool)
    (hcmp_true : ∀ a b, P a → P b → cmp a b = true → val a ≤ val b)
    (hcmp_false : ∀ a b, P a → P b → cmp a b = false → val b ≤ val a)
    (xs ys : List α)
    (hPxs : ∀ a ∈ xs, P a) (hPys : ∀ a ∈ ys, P a)
    (hxs : xs.Pairwise fun a b => val a ≤ val b)
    (hys : ys.Pairwise fun a b => val a ≤ val b) :
    (pureMerge cmp xs ys).Pairwise fun a b => val a ≤ val b := by
  induction xs generalizing ys with
  | nil => simpa only [pureMerge] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa only [pureMerge] using hxs
    | cons y ys ihy =>
      rw [pureMerge]
      have hxs' := List.pairwise_cons.mp hxs
      have hys' := List.pairwise_cons.mp hys
      have hPx : P x := hPxs x List.mem_cons_self
      have hPy : P y := hPys y List.mem_cons_self
      cases h : cmp x y
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hyx : val y ≤ val x := hcmp_false x y hPx hPy h
        refine ⟨fun z hz => ?_, ihy (fun a ha => hPys a (List.mem_cons_of_mem y ha)) hys'.2⟩
        have hz' : z ∈ (x :: xs) ++ ys := (pureMerge_perm cmp (x :: xs) ys).subset hz
        rcases List.mem_append.mp hz' with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hyx
          · exact hyx.trans (hxs'.1 z hzx')
        · exact hys'.1 z hzy
      · simp only [↓reduceIte, List.pairwise_cons]
        have hxy : val x ≤ val y := hcmp_true x y hPx hPy h
        refine ⟨fun z hz => ?_, ihx (y :: ys)
          (fun a ha => hPxs a (List.mem_cons_of_mem x ha)) hPys hxs'.2 hys⟩
        have hz' : z ∈ xs ++ (y :: ys) := (pureMerge_perm cmp xs (y :: ys)).subset hz
        rcases List.mem_append.mp hz' with hzx | hzy
        · exact hxs'.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hxy
          · exact hxy.trans (hys'.1 z hzy')

/-- **Tie-Cycle Monotonicity Lemma:** `pureMergeSort cmp xs` produces a list monotonically
non-decreasing in `val` whenever `cmp` agrees with `val` on all strict inequalities on elements
satisfying `P`, without requiring transitivity or antisymmetry of `cmp` on tied values. -/
private theorem pairwise_pureMergeSort_of_strict {α G : Type*} [LinearOrder G]
    (P : α → Prop) (val : α → G) (cmp : α → α → Bool)
    (hcmp_true : ∀ a b, P a → P b → cmp a b = true → val a ≤ val b)
    (hcmp_false : ∀ a b, P a → P b → cmp a b = false → val b ≤ val a)
    (xs : List α) (hP : ∀ a ∈ xs, P a) :
    (pureMergeSort cmp xs).Pairwise fun a b => val a ≤ val b := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    match xs with
    | [] => rw [pureMergeSort]; exact List.Pairwise.nil
    | [_] => rw [pureMergeSort]; exact List.pairwise_singleton _ _
    | x :: y :: zs =>
      rw [pureMergeSort]
      set l := x :: y :: zs
      set half := l.length / 2
      have hl : (l.take half).length < n := by
        simp only [List.length_take, half, l, List.length_cons] at hn ⊢; omega
      have hr : (l.drop half).length < n := by
        simp only [List.length_drop, half, l, List.length_cons] at hn ⊢; omega
      have hPl : ∀ a ∈ l.take half, P a := fun a ha => hP a (List.mem_of_mem_take ha)
      have hPr : ∀ a ∈ l.drop half, P a := fun a ha => hP a (List.mem_of_mem_drop ha)
      exact pairwise_pureMerge_of_strict_on P val cmp hcmp_true hcmp_false _ _
        (fun a ha => hPl a ((pureMergeSort_perm cmp _).subset ha))
        (fun a ha => hPr a ((pureMergeSort_perm cmp _).subset ha))
        (ih _ hl (l.take half) hPl rfl) (ih _ hr (l.drop half) hPr rfl)

/-- Ternary binary search on a sorted list `xs` over interval `[lo, hi)`, testing whether any
item `a` in `xs[lo..hi)` satisfies `(key a).eval x + target.eval x = 0`. -/
private def ternarySearchRange {α : Type} {n s₁ s₂ s : ℕ} (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α)
    (lo hi : ℕ) : FreeM (LinearSignQuery n s) Bool :=
  if hlt : lo < hi then
    let mid := (lo + hi) / 2
    if hmid : mid < xs.length then do
      let ord ← LinearSignQuery.askM (((key xs[mid]).add target).weaken hs)
      match ord with
      | .eq => pure true
      | .lt => ternarySearchRange hs key target xs (mid + 1) hi
      | .gt => ternarySearchRange hs key target xs lo mid
    else
      pure false
  else
    pure false
termination_by hi - lo
decreasing_by all_goals omega

/-- Ternary binary search over all of `xs`. -/
private def ternarySearchSorted {α : Type} {n s₁ s₂ s : ℕ} (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α) :
    FreeM (LinearSignQuery n s) Bool :=
  ternarySearchRange hs key target xs 0 xs.length

private lemma ternarySearchRange_spec {α : Type} {n s₁ s₂ s : ℕ} {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    ∀ lo hi, hi ≤ xs.length →
      ((ternarySearchRange hs key target xs lo hi).eval (honestLinearOracle x) = true ↔
        ∃ j : ℕ, ∃ (hj : j < xs.length), lo ≤ j ∧ j < hi ∧
          (key xs[j]).eval x + target.eval x = 0) ∧
      (ternarySearchRange hs key target xs lo hi).countQueries (honestLinearOracle x) ≤
        if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  have hmono : ∀ {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length),
      i ≤ j → (key xs[i]).eval x ≤ (key xs[j]).eval x := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hxs i j hi hj hlt
  intro lo hi hhi
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    unfold ternarySearchRange
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid : mid < xs.length := by omega
      simp only [hlt, hmid, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind,
        eval_askM, countQueries_askM, LinearQuery.eval_weaken, LinearQuery.eval_add, ↓reduceIte]
      have hlog_step : ∀ k' : ℕ, 2 * k' ≤ hi - lo →
          1 + (if 0 < k' then Nat.log 2 k' + 1 else 0) ≤ Nat.log 2 (hi - lo) + 1 := by
        intro k' h2k
        by_cases hk : 0 < k'
        · simp only [hk, ↓reduceIte]
          have h1 : Nat.log 2 (2 * k') ≤ Nat.log 2 (hi - lo) :=
            Nat.log_mono_right (b := 2) h2k
          rw [Nat.mul_comm 2 k', Nat.log_mul_base (by decide : 1 < 2) (by omega)] at h1
          omega
        · simp only [hk, ↓reduceIte, add_zero]
          omega
      rcases lt_trichotomy ((key xs[mid]).eval x + target.eval x) 0 with hsm | hsm | hsm
      · rw [compare_lt_iff_lt.mpr hsm]
        dsimp only
        obtain ⟨ih_ev, ih_q⟩ := ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi rfl
        refine ⟨?_, ?_⟩
        · rw [ih_ev]
          constructor
          · rintro ⟨j, hj, hj1, hj2, hjeq⟩
            exact ⟨j, hj, by omega, hj2, hjeq⟩
          · rintro ⟨j, hj, hj1, hj2, hjeq⟩
            have hjm : mid < j := by
              by_contra hle
              push Not at hle
              have := hmono hj hmid hle
              have : (key xs[j]).eval x + target.eval x < 0 :=
                lt_of_le_of_lt (add_le_add_left this _) hsm
              exact ne_of_lt this hjeq
            exact ⟨j, hj, by omega, hj2, hjeq⟩
        · have hle := hlog_step (hi - (mid + 1)) (by omega)
          rw [hd] at hle
          have hq : (ternarySearchRange hs key target xs (mid + 1) hi).countQueries
              (honestLinearOracle x) ≤
              if 0 < hi - (mid + 1) then Nat.log 2 (hi - (mid + 1)) + 1 else 0 := by
            by_cases h' : mid + 1 < hi
            · have hpos : 0 < hi - (mid + 1) := by omega
              simp only [h', hpos, ↓reduceIte] at ih_q ⊢; exact ih_q
            · have hpos : ¬ (0 < hi - (mid + 1)) := by omega
              simp only [h', hpos, ↓reduceIte] at ih_q ⊢; exact ih_q
          omega
      · rw [compare_eq_iff_eq.mpr hsm]
        dsimp only
        simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
        exact ⟨⟨fun _ => ⟨mid, hmid, by omega, by omega, hsm⟩, fun _ => trivial⟩, by omega⟩
      · rw [compare_gt_iff_gt.mpr hsm]
        dsimp only
        obtain ⟨ih_ev, ih_q⟩ := ih (mid - lo) (by omega) lo mid (by omega) rfl
        refine ⟨?_, ?_⟩
        · rw [ih_ev]
          constructor
          · rintro ⟨j, hj, hj1, hj2, hjeq⟩
            exact ⟨j, hj, hj1, by omega, hjeq⟩
          · rintro ⟨j, hj, hj1, hj2, hjeq⟩
            have hjm : j < mid := by
              by_contra hge
              push Not at hge
              have := hmono hmid hj hge
              have : 0 < (key xs[j]).eval x + target.eval x :=
                lt_of_lt_of_le hsm (add_le_add_left this _)
              exact ne_of_gt this hjeq
            exact ⟨j, hj, hj1, hjm, hjeq⟩
        · have hle := hlog_step (mid - lo) (by omega)
          rw [hd] at hle
          have hq : (ternarySearchRange hs key target xs lo mid).countQueries
              (honestLinearOracle x) ≤
              if 0 < mid - lo then Nat.log 2 (mid - lo) + 1 else 0 := by
            by_cases h' : lo < mid
            · have hpos : 0 < mid - lo := by omega
              simp only [h', hpos, ↓reduceIte] at ih_q ⊢; exact ih_q
            · have hpos : ¬ (0 < mid - lo) := by omega
              simp only [h', hpos, ↓reduceIte] at ih_q ⊢; exact ih_q
          omega
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure,
        Bool.false_eq_true, false_iff, not_exists, le_refl, and_true]
      rintro j _ ⟨hj1, hj2, _⟩
      omega

private theorem eval_ternarySearchSorted {α : Type} {n s₁ s₂ s : ℕ} {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (ternarySearchSorted hs key target xs).eval (honestLinearOracle x) = true ↔
      ∃ a ∈ xs, (key a).eval x + target.eval x = 0 := by
  have h := (ternarySearchRange_spec hs key target xs x hxs 0 xs.length le_rfl).1
  rw [ternarySearchSorted, h]
  constructor
  · rintro ⟨j, hj, _, _, hjeq⟩
    exact ⟨xs[j], List.getElem_mem hj, hjeq⟩
  · rintro ⟨a, ha, haeq⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨j, hj, Nat.zero_le _, hj, haeq⟩

private theorem countQueries_ternarySearchSorted_le {α : Type} {n s₁ s₂ s : ℕ} {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (ternarySearchSorted hs key target xs).countQueries (honestLinearOracle x) ≤
      if 0 < xs.length then Nat.log 2 xs.length + 1 else 0 := by
  simpa only [ternarySearchSorted, Nat.sub_zero] using
    (ternarySearchRange_spec hs key target xs x hxs 0 xs.length le_rfl).2

/-- Filtered binary search on a sorted list `xs`: finds the lower bound `lo` via
`Cslib.Query.lowerBoundBy`, selects the first item `a` in `xs.drop lo` satisfying `good a`
(zero queries), and tests `(key a).eval x + target.eval x = 0` with one query. -/
private def searchSortedFiltered {α : Type} {n s₁ s₂ s : ℕ} (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (good : α → Bool)
    (xs : List α) : FreeM (LinearSignQuery n s) Bool := do
  let lo ← Cslib.Query.lowerBoundBy
    (fun idx =>
      if h : idx < xs.length then do
        let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
        return (ord == Ordering.lt)
      else
        pure false)
    0 xs.length
  match (xs.drop lo).find? good with
  | none => pure false
  | some a => do
    let ord ← LinearSignQuery.askM (((key a).add target).weaken hs)
    return (ord == Ordering.eq)

private theorem eval_searchSortedFiltered {α : Type} {n s₁ s₂ s : ℕ} {G : Type*}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (good : α → Bool)
    (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (searchSortedFiltered hs key target good xs).eval (honestLinearOracle x) = true ↔
      ∃ a ∈ xs, good a = true ∧ (key a).eval x + target.eval x = 0 := by
  have hmono_val : ∀ {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length),
      i ≤ j → (key xs[i]).eval x ≤ (key xs[j]).eval x := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hxs i j hi hj hlt
  unfold searchSortedFiltered
  rw [FreeM.eval_bind, Cslib.Query.eval_lowerBoundBy]
  set probe : ℕ → Bool := fun idx =>
    (if h : idx < xs.length then do
      let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
      return (ord == Ordering.lt)
    else pure false).eval (honestLinearOracle x)
  have hprobe_eq : ∀ (idx : ℕ) (hidx : idx < xs.length),
      probe idx = true ↔ (key xs[idx]).eval x + target.eval x < 0 := by
    intro idx hidx
    simp only [probe, hidx, ↓reduceDIte, FreeM.eval_bind, eval_askM, FreeM.eval_pure, beq_iff_eq,
      LinearQuery.eval_weaken, LinearQuery.eval_add, compare_lt_iff_lt]
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < xs.length → probe m' = true → probe m = true := by
    intro m m' _ hmm' hm' hpm'
    have hm : m < xs.length := lt_of_le_of_lt hmm' hm'
    rw [hprobe_eq m hm]
    rw [hprobe_eq m' hm'] at hpm'
    exact lt_of_le_of_lt (add_le_add_left (hmono_val hm hm' hmm') _) hpm'
  obtain ⟨_, hlo_le, hlo_lt, hlo_ge⟩ := Cslib.Algorithms.Lean.lowerBound_spec probe hanti
  set lo := Cslib.Algorithms.Lean.lowerBound probe 0 xs.length
  have hlo_le' : lo ≤ xs.length := by simpa only [Nat.zero_le, max_eq_right] using hlo_le
  cases hfind : (xs.drop lo).find? good with
  | none =>
    dsimp only
    simp only [FreeM.eval_pure, Bool.false_eq_true, false_iff, not_exists]
    intro a ⟨ha, hga, ha0⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hjlo : j < lo
    · have hlt := (hprobe_eq j hj).mp (hlo_lt j (Nat.zero_le _) hjlo)
      exact ne_of_lt hlt ha0
    · have hmem_drop : xs[j] ∈ xs.drop lo := by
        rw [List.mem_iff_getElem]
        refine ⟨j - lo, by simp only [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1; omega
      have hbad := List.find?_eq_none.mp hfind xs[j] hmem_drop
      exact hbad hga
  | some a =>
    dsimp only
    simp only [FreeM.eval_bind, eval_askM, FreeM.eval_pure, beq_iff_eq,
      LinearQuery.eval_weaken, LinearQuery.eval_add, compare_eq_iff_eq]
    have hgood_a : good a = true := List.find?_some hfind
    have hmem_drop : a ∈ xs.drop lo := List.mem_of_find?_eq_some hfind
    have hmem_xs : a ∈ xs := List.mem_of_mem_drop hmem_drop
    constructor
    · intro heq
      exact ⟨a, hmem_xs, hgood_a, heq⟩
    · rintro ⟨b, hb, hgb, hb0⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      have hlo_le_j : lo ≤ j := by
        by_contra hlt
        push Not at hlt
        have hneg := (hprobe_eq j hj).mp (hlo_lt j (Nat.zero_le _) hlt)
        exact ne_of_lt hneg hb0
      -- `a` is the FIRST element of `xs.drop lo` with `good = true`, so its index is `≤ j`.
      obtain ⟨_, t, ht_len, ht_get, ht_prev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hlo_t : lo + t < xs.length := by simp only [List.length_drop] at ht_len; omega
      have ha_eq : xs[lo + t] = a := by
        simpa only [List.getElem_drop] using ht_get
      have hge0 : 0 ≤ (key a).eval x + target.eval x := by
        rw [← ha_eq]
        have hfalse := hlo_ge (lo + t) (by omega) hlo_t
        by_contra hneg
        push Not at hneg
        have htrue := (hprobe_eq (lo + t) hlo_t).mpr hneg
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
      have ht_le_j : lo + t ≤ j := by
        by_contra hgt
        push Not at hgt
        have hlt_t : j - lo < t := by omega
        have hbad := ht_prev (j - lo) hlt_t
        have heq_idx : lo + (j - lo) = j := by omega
        simp only [List.getElem_drop, heq_idx, hgb, Bool.not_true, Bool.false_eq_true] at hbad
      have hle0 : (key a).eval x + target.eval x ≤ 0 := by
        rw [← ha_eq, ← hb0]
        exact add_le_add_left (hmono_val hlo_t hj ht_le_j) _
      exact le_antisymm hle0 hge0

private theorem countQueries_searchSortedFiltered_le {α : Type} {n s₁ s₂ s : ℕ} {G : Type*}
    [AddCommGroup G] [LinearOrder G] (hs : s₁ + s₂ ≤ s)
    (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (good : α → Bool)
    (xs : List α) (x : Fin n → G) :
    (searchSortedFiltered hs key target good xs).countQueries (honestLinearOracle x) ≤
      if 0 < xs.length then Nat.log 2 xs.length + 2 else 0 := by
  unfold searchSortedFiltered
  rw [FreeM.countQueries_bind]
  by_cases hlen : 0 < xs.length
  · simp only [hlen, ↓reduceIte]
    have hlb := Cslib.Query.countQueries_lowerBoundBy_le (honestLinearOracle x)
      (fun idx =>
        if h : idx < xs.length then do
          let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
          return (ord == .lt)
        else pure false)
      (c := 1) (lo := 0) (hi := xs.length) fun m _ hm => by
        simp only [hm, ↓reduceDIte, FreeM.countQueries_bind, countQueries_askM,
          FreeM.countQueries_pure, add_zero, le_refl]
    simp only [Nat.sub_zero, one_mul] at hlb
    set lo := (Cslib.Query.lowerBoundBy
      (fun idx =>
        if h : idx < xs.length then do
          let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
          return (ord == Ordering.lt)
        else pure false)
      0 xs.length).eval (honestLinearOracle x)
    have htail : (match (xs.drop lo).find? good with
        | none => (pure false : FreeM _ Bool)
        | some a => do
          let ord ← LinearSignQuery.askM (((key a).add target).weaken hs)
          return (ord == Ordering.eq)).countQueries (honestLinearOracle x) ≤ 1 := by
      cases (xs.drop lo).find? good with
      | none => exact Nat.zero_le 1
      | some a =>
        simp only [FreeM.countQueries_bind, countQueries_askM, FreeM.countQueries_pure,
          add_zero, le_refl]
    omega
  · have hlen0 : xs.length = 0 := Nat.eq_zero_of_not_pos hlen
    have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hxs0
    simp only [List.length_nil, lt_irrefl, ↓reduceIte,
      Cslib.Query.countQueries_lowerBoundBy_of_le _ _ le_rfl, zero_add, List.drop_nil,
      List.find?_nil, FreeM.countQueries_pure, le_refl]

/-- One-query `≤` comparator for linear forms `f`: compares `(f i).eval x - (f j).eval x`
against `0`, returning `true` on `.lt` or `.eq`. -/
private def compareLeQ {n r m : ℕ} (f : Fin m → LinearQuery n r) (i j : Fin m) :
    FreeM (LinearSignQuery n (r + r)) Bool := do
  let ord ← LinearSignQuery.askM ((f i).sub (f j))
  match ord with
  | .gt => return false
  | _ => return true

private theorem eval_compareLeQ {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLeQ f i j).eval (honestLinearOracle x) = true ↔ (f i).eval x ≤ (f j).eval x := by
  unfold compareLeQ
  simp only [FreeM.eval_bind, eval_askM, LinearQuery.eval_sub]
  rcases lt_trichotomy ((f i).eval x) ((f j).eval x) with hlt | heq | hgt
  · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hlt), FreeM.eval_pure]
    exact ⟨fun _ => le_of_lt hlt, fun _ => rfl⟩
  · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq), FreeM.eval_pure]
    exact ⟨fun _ => le_of_eq heq, fun _ => rfl⟩
  · rw [compare_gt_iff_gt.mpr (sub_pos.mpr hgt), FreeM.eval_pure]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (not_le.mpr hgt)⟩

private theorem countQueries_compareLeQ {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLeQ f i j).countQueries (honestLinearOracle x) = 1 := by
  unfold compareLeQ
  rw [FreeM.countQueries_bind, countQueries_askM, eval_askM]
  cases compare (((f i).sub (f j)).eval x) 0 <;> rfl

/-- Sort `Fin m` by linear forms `f` using `List.mergeSortM` and `compareLeQ`. -/
private def sortIndicesByLinear {n r m : ℕ} (f : Fin m → LinearQuery n r) :
    FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  List.mergeSortM (List.finRange m) (compareLeQ f)

private theorem eval_sortIndicesByLinear {n r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    let out := (sortIndicesByLinear f).eval (honestLinearOracle x)
    (out.Pairwise fun a b => (f a).eval x ≤ (f b).eval x) ∧ out.Perm (List.finRange m) := by
  unfold sortIndicesByLinear
  rw [Cslib.Query.eval_mergeSortM]
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have htrans : ∀ a b c : Fin m,
      (compareLeQ f a b).eval (honestLinearOracle x) = true →
      (compareLeQ f b c).eval (honestLinearOracle x) = true →
      (compareLeQ f a c).eval (honestLinearOracle x) = true := fun a b c hab hbc =>
    (eval_compareLeQ f x a c).mpr
      (((eval_compareLeQ f x a b).mp hab).trans ((eval_compareLeQ f x b c).mp hbc))
  have htot : ∀ a b : Fin m,
      ((compareLeQ f a b).eval (honestLinearOracle x) ||
      (compareLeQ f b a).eval (honestLinearOracle x)) = true := fun a b => by
    rw [Bool.or_eq_true]
    rcases le_total ((f a).eval x) ((f b).eval x) with h | h
    · exact Or.inl ((eval_compareLeQ f x a b).mpr h)
    · exact Or.inr ((eval_compareLeQ f x b a).mpr h)
  exact (List.pairwise_mergeSort htrans htot _).imp fun h => (eval_compareLeQ f x _ _).mp h

private theorem countQueries_sortIndicesByLinear_le {n r m : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    (sortIndicesByLinear f).countQueries (honestLinearOracle x) ≤ m * Nat.clog 2 m := by
  unfold sortIndicesByLinear
  have h := Cslib.Query.mergeSortM_countQueries_le (honestLinearOracle x) (List.finRange m)
    (compareLeQ f) fun a b => (countQueries_compareLeQ f x a b).le
  simpa only [List.length_finRange] using h

/-! ### Section 5: Unified Block-Difference & Staircase Search Engine -/

/-- A tagged intra-block difference descriptor `(isV, block, lo, hi)` representing either
`U[block * s + hi] - U[block * s + lo]` (`isV = false`) or
`V[block * s + hi] - V[block * s + lo]` (`isV = true`) for `lo < hi`. -/
private structure DiffEntry (g s : ℕ) where
  /-- `false` for a `U`-block difference, `true` for a `V`-block difference. -/
  isV : Bool
  /-- Block index in `Fin g`. -/
  block : Fin g
  /-- Lower offset inside the block. -/
  lo : Fin s
  /-- Upper offset inside the block. -/
  hi : Fin s
  deriving DecidableEq

/-- An index pair `(leftIdx, rightIdx)` in a block sumset `U_p + V_q`. -/
private structure BlockPair (N : ℕ) where
  /-- Index into `U : Fin N → ...`. -/
  leftIdx : Fin N
  /-- Index into `V : Fin N → ...`. -/
  rightIdx : Fin N
  deriving DecidableEq

/-- All strictly increasing offset pairs `(lo, hi)` in `Fin s` with `lo < hi`. -/
private def blockOffsetPairs (s : ℕ) : List (Fin s × Fin s) :=
  (List.finRange s).flatMap fun u₁ =>
    ((List.finRange s).filter fun u₂ => decide (u₁ < u₂)).map fun u₂ => (u₁, u₂)

private lemma mem_blockOffsetPairs {s : ℕ} {p : Fin s × Fin s} :
    p ∈ blockOffsetPairs s ↔ p.fst < p.snd := by
  unfold blockOffsetPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨u₁, u₂, hlt, heq⟩
    rw [← heq]; exact hlt
  · intro hlt
    exact ⟨p.fst, p.snd, hlt, rfl⟩

private lemma length_blockOffsetPairs (s : ℕ) :
    2 * (blockOffsetPairs s).length = s * (s - 1) := by
  have hnodup : (blockOffsetPairs s).Nodup := by
    unfold blockOffsetPairs
    rw [List.nodup_flatMap]
    refine ⟨fun u₁ _ => ?_, ?_⟩
    · refine List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) ?_
      exact List.Nodup.filter _ (List.nodup_finRange s)
    · refine (List.nodup_finRange s).imp ?_
      intro a b hab
      refine List.disjoint_left.mpr fun p hpa hpb => ?_
      simp only [List.mem_map] at hpa hpb
      obtain ⟨_, _, rfl⟩ := hpa
      obtain ⟨_, _, heq⟩ := hpb
      exact hab (Prod.mk.inj heq).1.symm
  have hcard : (blockOffsetPairs s).length =
      (Finset.univ.filter fun p : Fin s × Fin s => p.fst < p.snd).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext p
    simp only [List.mem_toFinset, mem_blockOffsetPairs, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [hcard]
  have hbij : (Finset.univ.filter fun p : Fin s × Fin s => p.fst < p.snd).card =
      Nat.choose s 2 := card_lt_pairs_eq_choose_two s
  rw [hbij, Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]

/-- Complete list of `g * s * (s - 1)` intra-block difference entries for `U` and `V`. -/
private def diffEntries (g s : ℕ) : List (DiffEntry g s) :=
  let uList := (List.finRange g).flatMap fun p =>
    (blockOffsetPairs s).map fun pr => DiffEntry.mk false p pr.fst pr.snd
  let vList := (List.finRange g).flatMap fun q =>
    (blockOffsetPairs s).map fun pr => DiffEntry.mk true q pr.fst pr.snd
  uList ++ vList

private lemma length_diffEntries (g s : ℕ) :
    (diffEntries g s).length = g * (s * (s - 1)) := by
  unfold diffEntries
  have h1 : ((List.finRange g).flatMap fun p =>
      (blockOffsetPairs s).map fun pr => DiffEntry.mk false p pr.fst pr.snd).length =
      g * (blockOffsetPairs s).length := by
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul]
  have h2 : ((List.finRange g).flatMap fun q =>
      (blockOffsetPairs s).map fun pr => DiffEntry.mk true q pr.fst pr.snd).length =
      g * (blockOffsetPairs s).length := by
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul]
  rw [List.length_append, h1, h2]
  have hp := length_blockOffsetPairs s
  nlinarith

private lemma mem_diffEntries_u {g s : ℕ} (p : Fin g) {lo hi : Fin s} (hlt : lo < hi) :
    DiffEntry.mk false p lo hi ∈ diffEntries g s := by
  unfold diffEntries
  refine List.mem_append_left _ ?_
  rw [List.mem_flatMap]
  refine ⟨p, List.mem_finRange p, ?_⟩
  rw [List.mem_map]
  exact ⟨(lo, hi), mem_blockOffsetPairs.mpr hlt, rfl⟩

private lemma mem_diffEntries_v {g s : ℕ} (q : Fin g) {lo hi : Fin s} (hlt : lo < hi) :
    DiffEntry.mk true q lo hi ∈ diffEntries g s := by
  unfold diffEntries
  refine List.mem_append_right _ ?_
  rw [List.mem_flatMap]
  refine ⟨q, List.mem_finRange q, ?_⟩
  rw [List.mem_map]
  exact ⟨(lo, hi), mem_blockOffsetPairs.mpr hlt, rfl⟩

/-- The `(r + r)`-linear form associated to a `DiffEntry` on arrays `U, V : Fin N → LinearQuery`. -/
private def diffEntryForm {n_vars r N g s : ℕ} (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (e : DiffEntry g s) :
    LinearQuery n_vars (r + r) :=
  let iHi : Fin N := ⟨min (e.block.val * s + e.hi.val) (N - 1), by omega⟩
  let iLo : Fin N := ⟨min (e.block.val * s + e.lo.val) (N - 1), by omega⟩
  if e.isV then (V iHi).sub (V iLo) else (U iHi).sub (U iLo)

/-- Indexed family of difference forms on `Fin (diffEntries g s).length`. -/
private def diffForms {n_vars r N : ℕ} (g s : ℕ) (hN : 0 < N) (U V : Fin N → LinearQuery n_vars r) :
    Fin (diffEntries g s).length → LinearQuery n_vars (r + r) :=
  fun idx => diffEntryForm hN U V (diffEntries g s)[idx.val]

private lemma diffForms_support {n_vars r N : ℕ} (g s : ℕ) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (S : Finset (Fin n_vars))
    (hU : ∀ i j, j ∉ S → (U i).weights j = 0)
    (hV : ∀ i j, j ∉ S → (V i).weights j = 0) :
    ∀ idx j, j ∉ S → (diffForms g s hN U V idx).weights j = 0 := by
  intro idx j hj
  unfold diffForms diffEntryForm
  split_ifs
  · change (V _).weights j - (V _).weights j = 0
    rw [hV _ j hj, hV _ j hj, sub_self]
  · change (U _).weights j - (U _).weights j = 0
    rw [hU _ j hj, hU _ j hj, sub_self]

/-- Zero-query comparator on block `(p, q)` sum pairs `BlockPair N`, derived from the
sorted list `sortedEntries` of difference entries produced by `fredmanSort`. -/
private def blockSumCmp {N g s : ℕ} (sortedEntries : List (DiffEntry g s))
    (p q : Fin g) (a b : BlockPair N) : Bool :=
  let u₁ := a.leftIdx.val - p.val * s
  let u₂ := b.leftIdx.val - p.val * s
  let v₁ := a.rightIdx.val - q.val * s
  let v₂ := b.rightIdx.val - q.val * s
  if u₁ ≤ u₂ ∧ v₁ ≤ v₂ then true
  else if u₂ ≤ u₁ ∧ v₂ ≤ v₁ then false
  else if h1 : u₁ < u₂ ∧ v₂ < v₁ ∧ u₂ < s ∧ v₁ < s then
    let eU := DiffEntry.mk false p ⟨u₁, by omega⟩ ⟨u₂, by omega⟩
    let eV := DiffEntry.mk true q ⟨v₂, by omega⟩ ⟨v₁, by omega⟩
    decide (sortedEntries.idxOf eV ≤ sortedEntries.idxOf eU)
  else if h2 : u₂ < u₁ ∧ v₁ < v₂ ∧ u₁ < s ∧ v₂ < s then
    let eU := DiffEntry.mk false p ⟨u₂, by omega⟩ ⟨u₁, by omega⟩
    let eV := DiffEntry.mk true q ⟨v₁, by omega⟩ ⟨v₂, by omega⟩
    decide (sortedEntries.idxOf eU ≤ sortedEntries.idxOf eV)
  else false

private lemma sortedEntries_idxOf_le_imp {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] (hN : 0 < N) (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    {e₁ e₂ : DiffEntry g s} (he₁ : e₁ ∈ diffEntries g s) (he₂ : e₂ ∈ diffEntries g s) :
    let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
    sortedEntries.idxOf e₁ ≤ sortedEntries.idxOf e₂ →
      (diffEntryForm hN U V e₁).eval x ≤ (diffEntryForm hN U V e₂).eval x := by
  intro sortedEntries hle
  have hmem₁ : e₁ ∈ sortedEntries := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₁
    exact List.mem_map.mpr ⟨⟨i, hi⟩, hperm.symm.subset (List.mem_finRange ⟨i, hi⟩), rfl⟩
  have hmem₂ : e₂ ∈ sortedEntries := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₂
    exact List.mem_map.mpr ⟨⟨i, hi⟩, hperm.symm.subset (List.mem_finRange ⟨i, hi⟩), rfl⟩
  have hi₁ : sortedEntries.idxOf e₁ < sortedEntries.length :=
    List.idxOf_lt_length_iff.mpr hmem₁
  have hi₂ : sortedEntries.idxOf e₂ < sortedEntries.length :=
    List.idxOf_lt_length_iff.mpr hmem₂
  have hget₁ : sortedEntries[sortedEntries.idxOf e₁] = e₁ := List.getElem_idxOf hi₁
  have hget₂ : sortedEntries[sortedEntries.idxOf e₂] = e₂ := List.getElem_idxOf hi₂
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : e₁ = e₂ := by rw [← hget₁, ← hget₂]; congr 1
    rw [this]
  · have hlen_eq : sortedEntries.length = sortedD.length := List.length_map _
    have hd₁ : sortedEntries.idxOf e₁ < sortedD.length := by omega
    have hd₂ : sortedEntries.idxOf e₂ < sortedD.length := by omega
    have hlex := List.pairwise_iff_getElem.mp hpw
      (sortedEntries.idxOf e₁) (sortedEntries.idxOf e₂) hd₁ hd₂ hlt
    have heq₁ : (diffEntries g s)[sortedD[sortedEntries.idxOf e₁].val] = e₁ := by
      simpa only [sortedEntries, List.getElem_map] using hget₁
    have heq₂ : (diffEntries g s)[sortedD[sortedEntries.idxOf e₂].val] = e₂ := by
      simpa only [sortedEntries, List.getElem_map] using hget₂
    dsimp only [diffForms, lexLt] at hlex
    rw [heq₁, heq₂] at hlex
    rcases hlex with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h

/-- All exact (unclamped) index pairs in block `(p, q)` of `Fin N × Fin N`. -/
private def blockPairList (N s : ℕ) {g : ℕ} (p q : Fin g) : List (BlockPair N) :=
  let row := (List.finRange N).filter fun i =>
    decide (p.val * s ≤ i.val ∧ i.val < (p.val + 1) * s)
  let col := (List.finRange N).filter fun j =>
    decide (q.val * s ≤ j.val ∧ j.val < (q.val + 1) * s)
  row.flatMap fun i => col.map fun j => BlockPair.mk i j

private lemma mem_blockPairList {N g s : ℕ} {p q : Fin g} {pr : BlockPair N} :
    pr ∈ blockPairList N s p q ↔
      (p.val * s ≤ pr.leftIdx.val ∧ pr.leftIdx.val < (p.val + 1) * s) ∧
      (q.val * s ≤ pr.rightIdx.val ∧ pr.rightIdx.val < (q.val + 1) * s) := by
  unfold blockPairList
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i, hi, j, hj, heq⟩
    rw [← heq]; exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨pr.leftIdx, hi, pr.rightIdx, hj, rfl⟩

private lemma length_blockPairList_le {N g s : ℕ} (p q : Fin g) :
    (blockPairList N s p q).length ≤ s * s := by
  have hfilter_le : ∀ k : ℕ,
      ((List.finRange N).filter fun i : Fin N =>
        decide (k * s ≤ i.val ∧ i.val < (k + 1) * s)).length ≤ s := by
    intro k
    have hnodup : ((List.finRange N).filter fun i : Fin N =>
        decide (k * s ≤ i.val ∧ i.val < (k + 1) * s)).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange N)
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : (((List.finRange N).filter fun i : Fin N =>
        decide (k * s ≤ i.val ∧ i.val < (k + 1) * s)).toFinset.image Fin.val) ⊆
        Finset.Ico (k * s) ((k + 1) * s) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
        true_and] at hi
      exact Finset.mem_Ico.mpr hi
    have hico : (Finset.Ico (k * s) ((k + 1) * s)).card ≤ s := by
      rw [Nat.card_Ico, Nat.add_mul, one_mul]; omega
    have hcard := (Finset.card_le_card hsub).trans hico
    rwa [Finset.card_image_of_injective _ Fin.val_injective] at hcard
  unfold blockPairList
  simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
    smul_eq_mul]
  exact Nat.mul_le_mul (hfilter_le p.val) (hfilter_le q.val)

private lemma add_le_add_of_sub_le_sub {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {a₁ a₂ b₁ b₂ : G} (h : b₁ - b₂ ≤ a₂ - a₁) :
    a₁ + b₁ ≤ a₂ + b₂ := by
  have h1 : b₁ ≤ a₂ - a₁ + b₂ := sub_le_iff_le_add.mp h
  have h2 : a₁ + b₁ ≤ a₁ + (a₂ - a₁ + b₂) := add_le_add_right h1 a₁
  have h3 : a₁ + (a₂ - a₁ + b₂) = a₂ + b₂ := by
    rw [← add_assoc, add_sub_cancel]
  rwa [h3] at h2

private theorem blockSumCmp_diff_step {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    {e₁ e₂ : DiffEntry g s} (he₁ : e₁ ∈ diffEntries g s) (he₂ : e₂ ∈ diffEntries g s)
    {uL uR vL vR : G}
    (hev₁ : (diffEntryForm hN U V e₁).eval x = vL - vR)
    (hev₂ : (diffEntryForm hN U V e₂).eval x = uR - uL) :
    let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]'idx.isLt
    (decide (sortedEntries.idxOf e₁ ≤ sortedEntries.idxOf e₂) = true → uL + vL ≤ uR + vR) ∧
    (decide (sortedEntries.idxOf e₁ ≤ sortedEntries.idxOf e₂) = false → uR + vR ≤ uL + vL) := by
  intro sortedEntries
  constructor
  · intro ht
    have hle := sortedEntries_idxOf_le_imp hN U V x sortedD hpw hperm he₁ he₂
      (decide_eq_true_eq.mp ht)
    rw [hev₁, hev₂] at hle
    exact add_le_add_of_sub_le_sub hle
  · intro hf
    have hlt : sortedEntries.idxOf e₂ < sortedEntries.idxOf e₁ := by
      have hnot : ¬ sortedEntries.idxOf e₁ ≤ sortedEntries.idxOf e₂ := by
        intro hle; rw [decide_eq_true hle] at hf; exact Bool.false_ne_true hf.symm
      omega
    have hle := sortedEntries_idxOf_le_imp hN U V x sortedD hpw hperm he₂ he₁ (le_of_lt hlt)
    rw [hev₂, hev₁] at hle
    simpa only [add_comm] using add_le_add_of_sub_le_sub hle

private lemma blockSumCmp_respects_of_dom {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (p q : Fin g) {a b : BlockPair N}
    (ha : a ∈ blockPairList N s p q) (hb : b ∈ blockPairList N s p q)
    (hdom_ab : a.leftIdx.val ≤ b.leftIdx.val → a.rightIdx.val ≤ b.rightIdx.val →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x)
    (hdom_ba : b.leftIdx.val ≤ a.leftIdx.val → b.rightIdx.val ≤ a.rightIdx.val →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) :
    let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
    (blockSumCmp sortedEntries p q a b = true →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x) ∧
    (blockSumCmp sortedEntries p q a b = false →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) := by
  intro sortedEntries
  obtain ⟨⟨haL1, haL2⟩, ⟨haR1, haR2⟩⟩ := mem_blockPairList.mp ha
  obtain ⟨⟨hbL1, hbL2⟩, ⟨hbR1, hbR2⟩⟩ := mem_blockPairList.mp hb
  rw [Nat.add_mul, one_mul] at haL2 haR2 hbL2 hbR2
  set u₁ := a.leftIdx.val - p.val * s
  set u₂ := b.leftIdx.val - p.val * s
  set v₁ := a.rightIdx.val - q.val * s
  set v₂ := b.rightIdx.val - q.val * s
  have hu₁ : u₁ < s := by omega
  have hu₂ : u₂ < s := by omega
  have hv₁ : v₁ < s := by omega
  have hv₂ : v₂ < s := by omega
  have haL_eq : (⟨min (p.val * s + u₁) (N - 1), by omega⟩ : Fin N) = a.leftIdx :=
    Fin.ext (by dsimp only; omega)
  have hbL_eq : (⟨min (p.val * s + u₂) (N - 1), by omega⟩ : Fin N) = b.leftIdx :=
    Fin.ext (by dsimp only; omega)
  have haR_eq : (⟨min (q.val * s + v₁) (N - 1), by omega⟩ : Fin N) = a.rightIdx :=
    Fin.ext (by dsimp only; omega)
  have hbR_eq : (⟨min (q.val * s + v₂) (N - 1), by omega⟩ : Fin N) = b.rightIdx :=
    Fin.ext (by dsimp only; omega)
  unfold blockSumCmp
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ => hdom_ab (by omega) (by omega), fun hf => False.elim hf⟩
  · exact ⟨fun ht => False.elim ht, fun _ => hdom_ba (by omega) (by omega)⟩
  · refine blockSumCmp_diff_step hN U V x sortedD hpw hperm
      (mem_diffEntries_v q (show (⟨v₂, by omega⟩ : Fin s) < ⟨v₁, h3.2.2.2⟩ from h3.2.1))
      (mem_diffEntries_u p (show (⟨u₁, by omega⟩ : Fin s) < ⟨u₂, h3.2.2.1⟩ from h3.1)) ?_ ?_
    · unfold diffEntryForm
      simp only [↓reduceIte, LinearQuery.eval_sub]
      rw [haR_eq, hbR_eq]
    · unfold diffEntryForm
      simp only [Bool.false_eq_true, ↓reduceIte, LinearQuery.eval_sub]
      rw [hbL_eq, haL_eq]
  · have hstep := blockSumCmp_diff_step hN U V x sortedD hpw hperm
      (mem_diffEntries_u p (show (⟨u₂, by omega⟩ : Fin s) < ⟨u₁, h4.2.2.1⟩ from h4.1))
      (mem_diffEntries_v q (show (⟨v₁, by omega⟩ : Fin s) < ⟨v₂, h4.2.2.2⟩ from h4.2.1))
      (by
        unfold diffEntryForm
        simp only [Bool.false_eq_true, ↓reduceIte, LinearQuery.eval_sub]
        rw [haL_eq, hbL_eq])
      (by
        unfold diffEntryForm
        simp only [↓reduceIte, LinearQuery.eval_sub]
        rw [hbR_eq, haR_eq])
    exact ⟨fun ht => by simpa only [add_comm] using hstep.1 ht,
      fun hf => by simpa only [add_comm] using hstep.2 hf⟩
  · exfalso
    omega

private lemma blockSumCmp_respects {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (hU_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x)
    (hV_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (p q : Fin g) {a b : BlockPair N}
    (ha : a ∈ blockPairList N s p q) (hb : b ∈ blockPairList N s p q) :
    let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
    (blockSumCmp sortedEntries p q a b = true →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x) ∧
    (blockSumCmp sortedEntries p q a b = false →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) :=
  blockSumCmp_respects_of_dom hN U V x sortedD hpw hperm p q ha hb
    (fun hL hR => add_le_add (hU_mono _ _ hL) (hV_mono _ _ hR))
    (fun hL hR => add_le_add (hU_mono _ _ hL) (hV_mono _ _ hR))

/-- Staircase block walk for a single target `w : LinearQuery n_vars 1` across the `g × g`
block grid, using pre-sorted block sumsets `sortedBlock p q`. -/
private def staircaseWalk {n_vars r N g : ℕ} (s : ℕ) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : BlockPair N → Bool)
    (p q : ℕ) (hp : p < g) (hq : q < g) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool :=
  have hs_sum : (r + r) + 1 ≤ r + r + (r + r) := by omega
  let key : BlockPair N → LinearQuery n_vars (r + r) :=
    fun pr => (U pr.leftIdx).add (V pr.rightIdx)
  let blkProg :=
    if strictMode then
      searchSortedFiltered hs_sum key w good (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
    else
      ternarySearchSorted hs_sum key w (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
  blkProg >>= fun found =>
    if found then
      pure true
    else
      let aMax : Fin N := ⟨min ((p + 1) * s - 1) (N - 1), by omega⟩
      let bMin : Fin N := ⟨min (q * s) (N - 1), by omega⟩
      LinearSignQuery.askM ((((U aMax).add (V bMin)).add w).weaken hs_sum) >>= fun corner =>
        match corner with
        | .lt =>
          if hp' : p + 1 < g then
            staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) q hp' hq
          else
            pure false
        | .gt =>
          if hq' : 0 < q then
            staircaseWalk s hr hN hg U V w sortedBlock strictMode good p (q - 1) hp (by omega)
          else
            pure false
        | .eq =>
          if strictMode then
            if hpq : p + 1 < g ∧ 0 < q then
              staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) (q - 1) hpq.1
                (by omega)
            else
              pure false
          else
            pure true
termination_by (g - 1 - p) + q
decreasing_by all_goals omega

private lemma staircaseBlock_spec {n_vars r N g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : ℕ) (hs_sum : (r + r) + 1 ≤ r + r + (r + r))
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1) (x : Fin n_vars → G)
    (blk : List (BlockPair N)) (pF qF : Fin g)
    (hperm : blk.Perm (blockPairList N s pF qF))
    (hsort : blk.Pairwise fun a b =>
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x)
    (strictMode : Bool) (good : BlockPair N → Bool)
    (hgood_all : strictMode = false → ∀ pr, good pr = true) :
    let key : BlockPair N → LinearQuery n_vars (r + r) :=
      fun pr => (U pr.leftIdx).add (V pr.rightIdx)
    let blkProg :=
      if strictMode then searchSortedFiltered hs_sum key w good blk
      else ternarySearchSorted hs_sum key w blk
    (blkProg.eval (honestLinearOracle x) = true ↔
      ∃ pr ∈ blockPairList N s pF qF,
        good pr = true ∧ (U pr.leftIdx).eval x + (V pr.rightIdx).eval x + w.eval x = 0) ∧
    blkProg.countQueries (honestLinearOracle x) ≤
      Nat.log 2 (s * s) + (if strictMode then 2 else 1) := by
  intro key blkProg
  have hkey_ev : ∀ pr, (key pr).eval x = (U pr.leftIdx).eval x + (V pr.rightIdx).eval x := fun _ =>
    LinearQuery.eval_add _ _ _
  have hsort_key : blk.Pairwise fun a b => (key a).eval x ≤ (key b).eval x := by
    simpa only [hkey_ev] using hsort
  have hlen_blk : blk.length ≤ s * s := by
    rw [hperm.length_eq]
    exact length_blockPairList_le pF qF
  have hlog_le : Nat.log 2 blk.length ≤ Nat.log 2 (s * s) := Nat.log_mono_right (b := 2) hlen_blk
  refine ⟨?_, ?_⟩
  · cases hsM : strictMode
    · simp only [blkProg, hsM, Bool.false_eq_true, ↓reduceIte]
      rw [eval_ternarySearchSorted hs_sum key w blk x hsort_key]
      constructor
      · rintro ⟨pr, hpr, hsum⟩
        exact ⟨pr, hperm.subset hpr, hgood_all hsM pr, by rwa [← hkey_ev]⟩
      · rintro ⟨pr, hpr, _, hsum⟩
        exact ⟨pr, hperm.symm.subset hpr, by rwa [hkey_ev]⟩
    · simp only [blkProg, hsM, ↓reduceIte]
      rw [eval_searchSortedFiltered hs_sum key w good blk x hsort_key]
      constructor
      · rintro ⟨pr, hpr, hgd, hsum⟩
        exact ⟨pr, hperm.subset hpr, hgd, by rwa [← hkey_ev]⟩
      · rintro ⟨pr, hpr, hgd, hsum⟩
        exact ⟨pr, hperm.symm.subset hpr, hgd, by rwa [hkey_ev]⟩
  · cases hsM : strictMode
    · simp only [blkProg, hsM, Bool.false_eq_true, ↓reduceIte]
      have h1 := countQueries_ternarySearchSorted_le hs_sum key w blk x hsort_key
      split_ifs at h1 <;> omega
    · simp only [blkProg, hsM, ↓reduceIte]
      have h1 := countQueries_searchSortedFiltered_le hs_sum key w good blk x
      split_ifs at h1 <;> omega

private lemma staircase_row_col_elim {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] (hs : 1 ≤ s) (hN : 0 < N)
    (hgs_lt : (g - 1) * s < N)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1) (x : Fin n_vars → G)
    (good : BlockPair N → Bool) {p q : ℕ} (hq : q < g)
    (hinv : ∀ i j : Fin N, (i.val < p * s ∨ (q + 1) * s ≤ j.val) →
      good (BlockPair.mk i j) = true → (U i).eval x + (V j).eval x + w.eval x ≠ 0)
    (hno_blk : ∀ i j : Fin N, p * s ≤ i.val → i.val < (p + 1) * s →
      q * s ≤ j.val → j.val < (q + 1) * s → good (BlockPair.mk i j) = true →
      (U i).eval x + (V j).eval x + w.eval x ≠ 0) :
    let aMax : Fin N := ⟨min ((p + 1) * s - 1) (N - 1), by omega⟩
    let bMin : Fin N := ⟨min (q * s) (N - 1), by omega⟩
    ((∀ i j : Fin N, i ≤ aMax → j < bMin → (U i).eval x + (V j).eval x + w.eval x < 0) →
      ∀ i j : Fin N, i.val < (p + 1) * s → good (BlockPair.mk i j) = true →
        (U i).eval x + (V j).eval x + w.eval x ≠ 0) ∧
    ((∀ i j : Fin N, aMax < i → bMin ≤ j → 0 < (U i).eval x + (V j).eval x + w.eval x) →
      ∀ i j : Fin N, q * s ≤ j.val → good (BlockPair.mk i j) = true →
        (U i).eval x + (V j).eval x + w.eval x ≠ 0) := by
  intro aMax bMin
  have hqs_le : q * s ≤ N - 1 := by
    have hmul := Nat.mul_le_mul_right s (by omega : q ≤ g - 1)
    omega
  have hpos_ps : 0 < (p + 1) * s := Nat.mul_pos (Nat.succ_pos p) hs
  refine ⟨fun hlt i j hi hgd => ?_, fun hgt i j hj hgd => ?_⟩
  · by_cases hip : i.val < p * s
    · exact hinv i j (Or.inl hip) hgd
    · by_cases hjhi : (q + 1) * s ≤ j.val
      · exact hinv i j (Or.inr hjhi) hgd
      · by_cases hjlo : q * s ≤ j.val
        · exact hno_blk i j (by omega) hi hjlo (by omega) hgd
        · have hi_le : i ≤ aMax := by
            change i.val ≤ min ((p + 1) * s - 1) (N - 1)
            have := i.isLt
            omega
          have hj_lt : j < bMin := by
            change j.val < min (q * s) (N - 1)
            omega
          exact ne_of_lt (hlt i j hi_le hj_lt)
  · by_cases hjhi : (q + 1) * s ≤ j.val
    · exact hinv i j (Or.inr hjhi) hgd
    · by_cases hip : i.val < p * s
      · exact hinv i j (Or.inl hip) hgd
      · by_cases hilo : i.val < (p + 1) * s
        · exact hno_blk i j (by omega) hilo hj (by omega) hgd
        · have hi_gt : aMax < i := by
            change min ((p + 1) * s - 1) (N - 1) < i.val
            omega
          have hj_ge : bMin ≤ j := by
            change min (q * s) (N - 1) ≤ j.val
            omega
          exact ne_of_gt (hgt i j hi_gt hj_ge)

private lemma staircaseWalk_eq_step {n_vars r N g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {s p q d : ℕ} (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (hp : p < g) (hq : q < g) (hNg : N ≤ g * s) (hd : (g - 1 - p) + q = d)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1) (x : Fin n_vars → G)
    (hU_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x)
    (hV_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : BlockPair N → Bool)
    (hstrict : strictMode = true →
      (∀ i j : Fin N, i < j → (U i).eval x < (U j).eval x) ∧
      (∀ i j : Fin N, i < j → (V i).eval x < (V j).eval x))
    (hgood_all : strictMode = false → ∀ pr, good pr = true)
    {aMax bMin : Fin N} (hc : (U aMax).eval x + (V bMin).eval x + w.eval x = 0)
    (hrow_bad_of : (∀ i j : Fin N, i ≤ aMax → j < bMin →
      (U i).eval x + (V j).eval x + w.eval x < 0) →
      ∀ i j : Fin N, i.val < (p + 1) * s → good (BlockPair.mk i j) = true →
        (U i).eval x + (V j).eval x + w.eval x ≠ 0)
    (hcol_bad_of : (∀ i j : Fin N, aMax < i → bMin ≤ j →
      0 < (U i).eval x + (V j).eval x + w.eval x) →
      ∀ i j : Fin N, q * s ≤ j.val → good (BlockPair.mk i j) = true →
        (U i).eval x + (V j).eval x + w.eval x ≠ 0)
    {qBlk : ℕ}
    (hblk_step : qBlk + 1 ≤ Nat.log 2 (s * s) + (if strictMode then 3 else 2))
    (hih : ∀ (hpq : p + 1 < g ∧ 0 < q),
      (∀ i j : Fin N, (i.val < (p + 1) * s ∨ (q - 1 + 1) * s ≤ j.val) →
        good (BlockPair.mk i j) = true → (U i).eval x + (V j).eval x + w.eval x ≠ 0) →
      ((staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) (q - 1) hpq.1
          (by omega)).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin N, good (BlockPair.mk i j) = true ∧
          (U i).eval x + (V j).eval x + w.eval x = 0) ∧
      (staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) (q - 1) hpq.1
          (by omega)).countQueries (honestLinearOracle x) ≤
        ((g - 1 - (p + 1)) + (q - 1) + 1) *
          (Nat.log 2 (s * s) + (if strictMode then 3 else 2))) :
    let prog := if strictMode then
        if hpq : p + 1 < g ∧ 0 < q then
          staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) (q - 1) hpq.1
            (by omega)
        else pure false
      else pure true
    (prog.eval (honestLinearOracle x) = true ↔
      ∃ i j : Fin N, good (BlockPair.mk i j) = true ∧
        (U i).eval x + (V j).eval x + w.eval x = 0) ∧
    qBlk + (1 + prog.countQueries (honestLinearOracle x)) ≤
      (d + 1) * (Nat.log 2 (s * s) + (if strictMode then 3 else 2)) := by
  intro prog
  cases strictMode with
  | false =>
    simp only [prog, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure,
      add_zero, true_iff] at hblk_step ⊢
    have h1_le : Nat.log 2 (s * s) + 2 ≤ (d + 1) * (Nat.log 2 (s * s) + 2) := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right (Nat.log 2 (s * s) + 2) (by omega : 1 ≤ d + 1)
    exact ⟨⟨aMax, bMin, hgood_all rfl _, hc⟩, by omega⟩
  | true =>
    simp only [prog, ↓reduceIte] at hblk_step hih ⊢
    obtain ⟨hU_st, hV_st⟩ := hstrict rfl
    have hrow_bad := hrow_bad_of fun i j hi hj => hc ▸
      add_lt_add_left (add_lt_add_of_le_of_lt (hU_mono i aMax hi) (hV_st j bMin hj)) _
    have hcol_bad := hcol_bad_of fun i j hi hj => hc ▸
      add_lt_add_left (add_lt_add_of_lt_of_le (hU_st aMax i hi) (hV_mono bMin j hj)) _
    by_cases hpq : p + 1 < g ∧ 0 < q
    · rw [dite_eq_left hpq]
      obtain ⟨ih_ev, ih_q⟩ := hih hpq fun i j hij hgd => hij.elim (fun hi => hrow_bad i j hi hgd)
        (fun hj => hcol_bad i j (Nat.sub_add_cancel hpq.2 ▸ hj) hgd)
      have hmul : (Nat.log 2 (s * s) + 3) +
          ((g - 1 - (p + 1)) + (q - 1) + 1) * (Nat.log 2 (s * s) + 3) ≤
          (d + 1) * (Nat.log 2 (s * s) + 3) := by
        rw [add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right (Nat.log 2 (s * s) + 3) (by omega)
      exact ⟨ih_ev, by omega⟩
    · simp only [hpq, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero,
        Bool.false_eq_true, false_iff, not_exists]
      have h1_le : Nat.log 2 (s * s) + 3 ≤ (d + 1) * (Nat.log 2 (s * s) + 3) := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (Nat.log 2 (s * s) + 3) (by omega : 1 ≤ d + 1)
      refine ⟨fun i j ⟨hgd, hsum⟩ => ?_, by omega⟩
      by_cases hp' : p + 1 < g
      · have hq0 : q = 0 := by omega
        exact hcol_bad i j (by rw [hq0, zero_mul]; exact Nat.zero_le _) hgd hsum
      · have hpg : p + 1 = g := by omega
        exact hrow_bad i j (hpg ▸ lt_of_lt_of_le i.isLt hNg) hgd hsum

private lemma staircaseWalk_spec {n_vars r N g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (hNg : N ≤ g * s) (hgs_lt : (g - 1) * s < N)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1)
    (x : Fin n_vars → G)
    (hU_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x)
    (hV_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (hperm_blk : ∀ p q : Fin g, (sortedBlock p q).Perm (blockPairList N s p q))
    (hsort_blk : ∀ p q : Fin g, (sortedBlock p q).Pairwise fun a b =>
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x)
    (strictMode : Bool) (good : BlockPair N → Bool)
    (hstrict : strictMode = true →
      (∀ i j : Fin N, i < j → (U i).eval x < (U j).eval x) ∧
      (∀ i j : Fin N, i < j → (V i).eval x < (V j).eval x))
    (hgood_all : strictMode = false → ∀ pr, good pr = true) :
    ∀ (p q : ℕ) (hp : p < g) (hq : q < g),
      (∀ i j : Fin N, (i.val < p * s ∨ (q + 1) * s ≤ j.val) →
        good (BlockPair.mk i j) = true → (U i).eval x + (V j).eval x + w.eval x ≠ 0) →
      ((staircaseWalk s hr hN hg U V w sortedBlock strictMode good p q hp hq).eval
          (honestLinearOracle x) = true ↔
        ∃ i j : Fin N, good (BlockPair.mk i j) = true ∧
          (U i).eval x + (V j).eval x + w.eval x = 0) ∧
      (staircaseWalk s hr hN hg U V w sortedBlock strictMode good p q hp hq).countQueries
          (honestLinearOracle x) ≤
        ((g - 1 - p) + q + 1) *
          (Nat.log 2 (s * s) + (if strictMode then 3 else 2)) := by
  have hs_sum : (r + r) + 1 ≤ r + r + (r + r) := by omega
  let key : BlockPair N → LinearQuery n_vars (r + r) := fun pr => (U pr.leftIdx).add (V pr.rightIdx)
  intro p q hp hq hinv
  induction hd : (g - 1 - p) + q using Nat.strong_induction_on generalizing p q with
  | _ d ih =>
    unfold staircaseWalk
    dsimp only
    rw [FreeM.eval_bind, FreeM.countQueries_bind]
    obtain ⟨hblk_ev, hblk_q⟩ := staircaseBlock_spec s hs_sum U V w x (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
      ⟨p, hp⟩ ⟨q, hq⟩ (hperm_blk _ _) (hsort_blk _ _) strictMode good hgood_all
    set blkProg :=
      if strictMode then searchSortedFiltered hs_sum key w good (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
      else ternarySearchSorted hs_sum key w (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
    set stepQ := Nat.log 2 (s * s) + (if strictMode then 3 else 2)
    have hblk_step : blkProg.countQueries (honestLinearOracle x) + 1 ≤ stepQ := by
      dsimp only [stepQ]
      split_ifs at hblk_q ⊢ <;> omega
    have h1_le : stepQ ≤ (d + 1) * stepQ := by
      simpa only [one_mul] using Nat.mul_le_mul_right stepQ (by omega : 1 ≤ d + 1)
    by_cases hfound : blkProg.eval (honestLinearOracle x) = true
    · simp only [hfound, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero]
      obtain ⟨pr, _, hgd, hsum⟩ := hblk_ev.mp hfound
      exact ⟨⟨fun _ => ⟨pr.leftIdx, pr.rightIdx, hgd, hsum⟩, fun _ => trivial⟩, by omega⟩
    · simp only [Bool.eq_false_iff.mpr hfound, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind,
        FreeM.countQueries_bind, eval_askM, countQueries_askM, LinearQuery.eval_weaken,
        LinearQuery.eval_add]
      have hno_blk : ∀ i j : Fin N, p * s ≤ i.val → i.val < (p + 1) * s →
          q * s ≤ j.val → j.val < (q + 1) * s → good (BlockPair.mk i j) = true →
          (U i).eval x + (V j).eval x + w.eval x ≠ 0 := fun i j hi1 hi2 hj1 hj2 hgd hsum =>
        hfound (hblk_ev.mpr ⟨BlockPair.mk i j,
          mem_blockPairList.mpr ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hgd, hsum⟩)
      obtain ⟨hrow_bad_of, hcol_bad_of⟩ :=
        staircase_row_col_elim hs hN hgs_lt U V w x good hq hinv hno_blk
      set aMax : Fin N := ⟨min ((p + 1) * s - 1) (N - 1), by omega⟩
      set bMin : Fin N := ⟨min (q * s) (N - 1), by omega⟩
      have hstep_mul (d' : ℕ) (hd' : d' < d) : stepQ + (d' + 1) * stepQ ≤ (d + 1) * stepQ := by
        rw [add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right stepQ (by omega)
      rcases lt_trichotomy ((U aMax).eval x + (V bMin).eval x + w.eval x) 0 with hc | hc | hc
      · rw [compare_lt_iff_lt.mpr hc]
        dsimp only
        have hrow_bad := hrow_bad_of fun i j hi hj => lt_of_le_of_lt
          (add_le_add_left (add_le_add (hU_mono i aMax hi) (hV_mono j bMin (le_of_lt hj))) _) hc
        by_cases hp' : p + 1 < g
        · simp only [hp', ↓reduceDIte]
          obtain ⟨ih_ev, ih_q⟩ := ih ((g - 1 - (p + 1)) + q) (by omega) (p + 1) q hp' hq
            (fun i j hij hgd => hij.elim (fun hi => hrow_bad i j hi hgd)
              (fun hj => hinv i j (Or.inr hj) hgd)) rfl
          have hmul := hstep_mul ((g - 1 - (p + 1)) + q) (by omega)
          exact ⟨ih_ev, by omega⟩
        · simp only [hp', ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero,
            Bool.false_eq_true, false_iff, not_exists]
          refine ⟨fun i j ⟨hgd, hsum⟩ => hrow_bad i j ?_ hgd hsum, by omega⟩
          rw [show p + 1 = g by omega]
          exact lt_of_lt_of_le i.isLt hNg
      · rw [compare_eq_iff_eq.mpr hc]
        exact staircaseWalk_eq_step hr hN hg hp hq hNg hd U V w x hU_mono hV_mono sortedBlock
          strictMode good hstrict hgood_all hc hrow_bad_of hcol_bad_of hblk_step
          fun hpq hinv' => ih ((g - 1 - (p + 1)) + (q - 1)) (by omega) (p + 1) (q - 1)
            hpq.1 (by omega) hinv' rfl
      · rw [compare_gt_iff_gt.mpr hc]
        dsimp only
        have hcol_bad := hcol_bad_of fun i j hi hj => lt_of_lt_of_le hc
          (add_le_add_left (add_le_add (hU_mono aMax i (le_of_lt hi)) (hV_mono bMin j hj)) _)
        by_cases hq' : 0 < q
        · simp only [hq', ↓reduceDIte]
          obtain ⟨ih_ev, ih_q⟩ := ih ((g - 1 - p) + (q - 1)) (by omega) p (q - 1) hp (by omega)
            (fun i j hij hgd => hij.elim (fun hi => hinv i j (Or.inl hi) hgd)
              (fun hj => hcol_bad i j (Nat.sub_add_cancel hq' ▸ hj) hgd)) rfl
          have hmul := hstep_mul ((g - 1 - p) + (q - 1)) (by omega)
          exact ⟨ih_ev, by omega⟩
        · simp only [hq', ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero,
            Bool.false_eq_true, false_iff, not_exists]
          refine ⟨fun i j ⟨hgd, hsum⟩ => hcol_bad i j ?_ hgd hsum, by omega⟩
          rw [show q = 0 by omega, zero_mul]
          exact Nat.zero_le _

/-- Loop over all `w ∈ W` running `staircaseWalk` from the top-right corner `(0, g - 1)`. -/
private def gpSearchLoop {n_vars r N M g : ℕ} (s : ℕ) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool) (k : ℕ) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool :=
  if hk : k < M then do
    let found ← staircaseWalk s hr hN hg U V (W ⟨k, hk⟩) sortedBlock strictMode
      (fun pr => good pr.leftIdx pr.rightIdx ⟨k, hk⟩) 0 (g - 1) hg (by omega)
    if found then return true
    else gpSearchLoop s hr hN hg U V W sortedBlock strictMode good (k + 1)
  else
    return false
termination_by M - k
decreasing_by omega

/-- Unified block-difference staircase search engine: given sorted `U, V : Fin N → LinearQuery`
and target array `W : Fin M → LinearQuery`, uses `fredmanSort` on `D_U ∪ D_V` and runs
`staircaseWalk` for each `w ∈ W` in `(4 * r)`-linear queries. -/
private noncomputable def gpThreeWaySearch {n_vars r N M : ℕ} (hr : 1 ≤ r) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (s : ℕ) (hs : 1 ≤ s) (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool := do
  let g := (N + s - 1) / s
  have hg : 0 < g := Nat.div_pos (by omega) hs
  let fD := diffForms g s hN U V
  let sortedD ← fredmanSort fD (realizableLexPerms ℝ fD)
  let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
  let sortedBlock : Fin g → Fin g → List (BlockPair N) := fun p q =>
    pureMergeSort (blockSumCmp sortedEntries p q) (blockPairList N s p q)
  gpSearchLoop s hr hN hg U V W sortedBlock strictMode good 0

private lemma ceil_div_le_div_succ {N s : ℕ} (hs : 0 < s) : (N + s - 1) / s ≤ N / s + 1 := by
  have h2 := Nat.div_le_div_right (c := s) (by omega : N + s - 1 ≤ N + s)
  rwa [Nat.add_div_right N hs] at h2

private lemma ceil_div_mul_le {N s : ℕ} (hs : 0 < s) : (N + s - 1) / s * s ≤ N + s := by
  have h1 : s * ((N + s - 1) / s) + (N + s - 1) % s = N + s - 1 := Nat.div_add_mod (N + s - 1) s
  have h2 : (N + s - 1) / s * s = s * ((N + s - 1) / s) := mul_comm _ _
  omega

private lemma le_ceil_div_mul {N s : ℕ} (hs : 0 < s) : N ≤ (N + s - 1) / s * s := by
  have h1 : s * ((N + s - 1) / s) + (N + s - 1) % s = N + s - 1 := Nat.div_add_mod (N + s - 1) s
  have h2 : (N + s - 1) % s < s := Nat.mod_lt (N + s - 1) hs
  have h3 : (N + s - 1) / s * s = s * ((N + s - 1) / s) := mul_comm _ _
  omega

private lemma lt_succ_div_mul {a s : ℕ} (hs : 0 < s) : a < (a / s + 1) * s := by
  have h1 : s * (a / s) + a % s = a := Nat.div_add_mod a s
  have h2 : a % s < s := Nat.mod_lt a hs
  have h3 : (a / s + 1) * s = s * (a / s) + s := by ring
  omega

private lemma fredmanSort_diffForms_spec {n_vars r N : ℕ} (g s : ℕ) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0) (x : Fin n_vars → ℝ) :
    let fD := diffForms g s hN U V
    let prog := fredmanSort fD (realizableLexPerms ℝ fD)
    (prog.eval (honestLinearOracle x)).Pairwise (lexLt fD x) ∧
    (prog.eval (honestLinearOracle x)).Perm (List.finRange (diffEntries g s).length) ∧
    prog.countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) := by
  intro fD prog
  obtain ⟨hD_pw, hD_perm⟩ := eval_fredmanSort fD (realizableLexPerms ℝ fD) x
    (lexRankPerm_mem_realizableLexPerms ℝ fD x)
  have hD_q := countQueries_fredmanSort_realizable_le ℝ fD S_UV
    (diffForms_support g s hN U V S_UV hU_supp hV_supp) x
  exact ⟨hD_pw, hD_perm, by simpa only [length_diffEntries] using hD_q⟩

private lemma gpSearchLoop_spec {n_vars r N M g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (hNg : N ≤ g * s) (hgs_lt : (g - 1) * s < N)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (hperm_blk : ∀ p q : Fin g, (sortedBlock p q).Perm (blockPairList N s p q))
    (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool) (x : Fin n_vars → G)
    (hU_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x)
    (hV_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x)
    (hsort_blk : ∀ p q : Fin g, (sortedBlock p q).Pairwise fun a b =>
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x)
    (hstrict : strictMode = true →
      (∀ i j : Fin N, i < j → (U i).eval x < (U j).eval x) ∧
      (∀ i j : Fin N, i < j → (V i).eval x < (V j).eval x))
    (hgood_all : strictMode = false → ∀ i j k, good i j k = true) :
    ∀ k ≤ M,
      ((gpSearchLoop s hr hN hg U V W sortedBlock strictMode good k).eval
          (honestLinearOracle x) = true ↔
        ∃ i j : Fin N, ∃ w : Fin M, k ≤ w.val ∧ good i j w = true ∧
          (U i).eval x + (V j).eval x + (W w).eval x = 0) ∧
      (gpSearchLoop s hr hN hg U V W sortedBlock strictMode good k).countQueries
          (honestLinearOracle x) ≤
        (M - k) * ((2 * g - 1) * (Nat.log 2 (s * s) + (if strictMode then 3 else 2))) := by
  intro k hkM
  induction hrem : M - k generalizing k with
  | zero =>
    have hk_eq : k = M := by omega
    subst hk_eq
    unfold gpSearchLoop
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure,
      Bool.false_eq_true, false_iff, not_exists, zero_mul, le_refl, and_true]
    intro i j w hw
    omega
  | succ rem ih =>
    have hk : k < M := by omega
    unfold gpSearchLoop
    simp only [hk, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    have hinv0 : ∀ i j : Fin N, (i.val < 0 * s ∨ (g - 1 + 1) * s ≤ j.val) →
        good i j ⟨k, hk⟩ = true → (U i).eval x + (V j).eval x + (W ⟨k, hk⟩).eval x ≠ 0 := by
      intro i j hij _
      rcases hij with hi | hj
      · omega
      · rw [Nat.sub_add_cancel hg] at hj
        have := lt_of_lt_of_le j.isLt hNg
        omega
    obtain ⟨hwalk_ev, hwalk_q⟩ := staircaseWalk_spec s hs hr hN hg hNg hgs_lt U V (W ⟨k, hk⟩) x
      hU_mono hV_mono sortedBlock hperm_blk hsort_blk strictMode
      (fun pr => good pr.leftIdx pr.rightIdx ⟨k, hk⟩) hstrict
      (fun hfalse pr => hgood_all hfalse pr.leftIdx pr.rightIdx ⟨k, hk⟩)
      0 (g - 1) hg (by omega) hinv0
    rw [show (g - 1 - 0) + (g - 1) + 1 = 2 * g - 1 by omega] at hwalk_q
    set wProg := staircaseWalk s hr hN hg U V (W ⟨k, hk⟩) sortedBlock strictMode
      (fun pr => good pr.leftIdx pr.rightIdx ⟨k, hk⟩) 0 (g - 1) hg (by omega)
    set stepB := (2 * g - 1) * (Nat.log 2 (s * s) + (if strictMode then 3 else 2))
    by_cases hf : wProg.eval (honestLinearOracle x) = true
    · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      obtain ⟨i, j, hgd, hsum⟩ := hwalk_ev.mp hf
      have h1 : stepB ≤ (rem + 1) * stepB := by
        simpa only [one_mul] using Nat.mul_le_mul_right stepB (by omega : 1 ≤ rem + 1)
      exact ⟨⟨i, j, ⟨k, hk⟩, le_rfl, hgd, hsum⟩, by omega⟩
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih_ev, ih_q⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · rw [ih_ev]
        constructor
        · rintro ⟨i, j, w, hw, hgd, hsum⟩
          exact ⟨i, j, w, by omega, hgd, hsum⟩
        · rintro ⟨i, j, w, hw, hgd, hsum⟩
          by_cases hwk : w.val = k
          · have hweq : w = ⟨k, hk⟩ := Fin.ext hwk
            subst hweq
            exact absurd (hwalk_ev.mpr ⟨i, j, hgd, hsum⟩) hf
          · exact ⟨i, j, w, by omega, hgd, hsum⟩
      · have hmul : stepB + rem * stepB = (rem + 1) * stepB := by
          rw [add_comm, ← Nat.succ_mul]
        omega

private theorem gpThreeWaySearch_spec {n_vars r N M : ℕ} (hr : 1 ≤ r) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0)
    (s : ℕ) (hs : 1 ≤ s) (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool)
    (x : Fin n_vars → ℝ)
    (hU_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x)
    (hV_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x)
    (hstrict : strictMode = true →
      (∀ i j : Fin N, i < j → (U i).eval x < (U j).eval x) ∧
      (∀ i j : Fin N, i < j → (V i).eval x < (V j).eval x))
    (hgood_all : strictMode = false → ∀ i j k, good i j k = true) :
    let g := (N + s - 1) / s
    let prog := gpThreeWaySearch hr hN U V W s hs strictMode good
    (prog.eval (honestLinearOracle x) = true ↔
      ∃ i j : Fin N, ∃ k : Fin M, good i j k = true ∧
        (U i).eval x + (V j).eval x + (W k).eval x = 0) ∧
    prog.countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        M * ((2 * g - 1) * (Nat.log 2 (s * s) + (if strictMode then 3 else 2))) := by
  intro g prog
  have hg : 0 < g := Nat.div_pos (by omega) hs
  have hNg : N ≤ g * s := le_ceil_div_mul hs
  have hgs_lt : (g - 1) * s < N := by
    have h4 : (g - 1) * s + s = g * s := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hg]
    have h5 : s * g + (N + s - 1) % s = N + s - 1 := Nat.div_add_mod (N + s - 1) s
    have h3 : g * s = s * g := mul_comm g s
    omega
  set fD := diffForms g s hN U V
  obtain ⟨hD_pw, hD_perm, hD_q⟩ := fredmanSort_diffForms_spec g s hN U V S_UV hU_supp hV_supp x
  set sortedD := (fredmanSort fD (realizableLexPerms ℝ fD)).eval (honestLinearOracle x)
  set sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
  set sortedBlock : Fin g → Fin g → List (BlockPair N) := fun p q =>
    pureMergeSort (blockSumCmp sortedEntries p q) (blockPairList N s p q)
  have hperm_blk : ∀ p q : Fin g, (sortedBlock p q).Perm (blockPairList N s p q) := fun p q =>
    pureMergeSort_perm _ _
  have hsort_blk : ∀ p q : Fin g, (sortedBlock p q).Pairwise fun a b =>
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x := fun p q =>
    pairwise_pureMergeSort_of_strict (fun pr => pr ∈ blockPairList N s p q)
      (fun pr => (U pr.leftIdx).eval x + (V pr.rightIdx).eval x)
      (blockSumCmp sortedEntries p q)
      (fun a b ha hb ht => (blockSumCmp_respects hN U V x hU_mono hV_mono sortedD hD_pw hD_perm
        p q ha hb).1 ht)
      (fun a b ha hb hf => (blockSumCmp_respects hN U V x hU_mono hV_mono sortedD hD_pw hD_perm
        p q ha hb).2 hf)
      (blockPairList N s p q) (fun _ ha => ha)
  obtain ⟨hl_ev, hl_q⟩ := gpSearchLoop_spec s hs hr hN hg hNg hgs_lt U V W sortedBlock hperm_blk
    strictMode good x hU_mono hV_mono hsort_blk hstrict hgood_all 0 (Nat.zero_le M)
  dsimp only [prog]
  unfold gpThreeWaySearch
  dsimp only
  rw [FreeM.eval_bind, FreeM.countQueries_bind]
  refine ⟨?_, ?_⟩
  · rw [hl_ev]
    exact ⟨fun ⟨i, j, w, _, hgd, hsum⟩ => ⟨i, j, w, hgd, hsum⟩,
      fun ⟨i, j, w, hgd, hsum⟩ => ⟨i, j, w, Nat.zero_le _, hgd, hsum⟩⟩
  · simp only [Nat.sub_zero] at hl_q
    exact Nat.add_le_add hD_q hl_q

/-! ### Section 6: Real-Analysis Helpers & 4-Linear Decision Trees for 3SUM -/

/-- Discrete log parameter `⌊log₂ (n + 2)⌋ + 1`. -/
private def logParam (n : ℕ) : ℕ :=
  Nat.log 2 (n + 2) + 1

/-- Block size `min n (max 1 ⌊√(n * logParam n)⌋)` for 4-linear 3SUM and Convolution-3SUM. -/
private def gpBlockSize (n : ℕ) : ℕ :=
  min n (max 1 (Nat.sqrt (n * logParam n)))

private lemma three_le_logParam {n : ℕ} (hn : 2 ≤ n) : 3 ≤ logParam n := by
  unfold logParam
  have h1 : 2 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  omega

private lemma five_le_logParam {n : ℕ} (hn : 16 ≤ n) : 5 ≤ logParam n := by
  unfold logParam
  have h1 : 4 ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
  omega

private lemma pow_two_gt_mul_three (k : ℕ) (hk : 5 ≤ k) : 3 * k + 2 < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk5 : 5 ≤ k
    · have := ih hk5
      rw [pow_succ]; omega
    · have hk4 : k = 4 := by omega
      subst hk4; decide

private lemma three_mul_logParam_le {n : ℕ} (hn : 16 ≤ n) : 3 * logParam n ≤ n := by
  have h5 : 5 ≤ logParam n := five_le_logParam hn
  by_contra hlt
  push Not at hlt
  have hpow_le : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hlog_ge : 4 ≤ Nat.log 2 (n + 2) := by unfold logParam at h5; omega
  have hlt_pow : 3 * (Nat.log 2 (n + 2) + 1) + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
    pow_two_gt_mul_three (Nat.log 2 (n + 2) + 1) (by omega)
  -- Actually `n < 3 * logParam n = 3 * (Nat.log 2 (n + 2) + 1)` vs `2 ^ Nat.log 2 (n + 2) ≤ n + 2`:
  -- Wait: for `k = Nat.log 2 (n + 2) ≥ 4`, check `k = 4`: `n + 2 ≥ 16`, `3 * 5 = 15 ≤ 16 ≤ n`!
  -- For `k ≥ 5`: `3 * (k + 1) + 2 ≤ 2 ^ k` for `k ≥ 5`!
  by_cases hk5 : 5 ≤ Nat.log 2 (n + 2)
  · have h5' : 3 * Nat.log 2 (n + 2) + 2 < 2 ^ Nat.log 2 (n + 2) :=
      pow_two_gt_mul_three (Nat.log 2 (n + 2)) hk5
    by_cases hk6 : 6 ≤ Nat.log 2 (n + 2)
    · have h6 : ∀ m, 6 ≤ m → 3 * (m + 1) + 2 < 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hm6 : 6 ≤ m
          · have := ihm hm6; rw [pow_succ]; omega
          · have hm5 : m = 5 := by omega
            subst hm5; decide
      have := h6 (Nat.log 2 (n + 2)) hk6
      unfold logParam at hlt
      omega
    · have hk_eq : Nat.log 2 (n + 2) = 5 := by omega
      unfold logParam at hlt
      rw [hk_eq] at hpow_le hlt
      omega
  · have hk_eq : Nat.log 2 (n + 2) = 4 := by omega
    unfold logParam at hlt
    rw [hk_eq] at hlt
    omega

private lemma two_mul_logParam_le {n : ℕ} (hn : 2 ≤ n) : 2 * logParam n ≤ 3 * n := by
  by_cases h16 : 16 ≤ n
  · have := three_mul_logParam_le h16; omega
  · have hlt : Nat.log 2 (n + 2) < 5 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
    by_cases h6 : 6 ≤ n
    · unfold logParam; omega
    · have hlt3 : Nat.log 2 (n + 2) < 3 :=
        (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
      unfold logParam; omega

private lemma nat_log_le_real_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have h3 := Real.logb_le_logb_of_le h2 (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one h2, mul_one] at h3

private lemma nat_le_real_logb_of_pow {n k : ℕ} (hpow : 2 ^ k ≤ n + 2) :
    (k : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  have h1 : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
    nat_log_le_real_logb (by omega)
  have h2 : (k : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) :=
    Nat.cast_le.mpr ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow)
  linarith

private lemma two_le_real_logb {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  simpa only [Nat.cast_ofNat] using nat_le_real_logb_of_pow (n := n) (k := 2) (by omega)

private lemma four_le_real_logb {n : ℕ} (hn : 16 ≤ n) :
    (4 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  simpa only [Nat.cast_ofNat] using nat_le_real_logb_of_pow (n := n) (k := 4) (by omega)

private lemma sqrt_mul_lt_succ_of_lt {s n L : ℕ} (h : n * L < (s + 1) * (s + 1)) :
    Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 := by
  rw [Real.sqrt_lt' (by positivity), sq]
  have hc : ((n * L : ℕ) : ℝ) < (((s + 1) * (s + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc

private lemma nat_le_sqrt_mul_of_sq_le {s n L : ℕ} (hsq : s * s ≤ n * L) :
    (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := by
  rw [Real.le_sqrt (by positivity) (by positivity), sq]
  have hcast : ((s * s : ℕ) : ℝ) ≤ ((n * L : ℕ) : ℝ) := Nat.cast_le.mpr hsq
  simpa only [Nat.cast_mul] using hcast

private lemma div_le_mul_div_of_lower {N s : ℕ} {α β M : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hM : 0 < M) (hinv : α * β = 1) (hlow : α * M ≤ (s : ℝ)) :
    ((N / s : ℕ) : ℝ) ≤ β * ((N : ℝ) / M) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hdiv_le : ((N / s : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    exact_mod_cast Nat.div_mul_le_self N s
  have h1 : (N : ℝ) / (s : ℝ) ≤ (N : ℝ) / (α * M) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hα hM) hlow
  have h2 : (N : ℝ) / (α * M) = β * ((N : ℝ) / M) := by
    have hβ : β = 1 / α := eq_one_div_of_mul_eq_one_right hinv
    rw [hβ]
    field_simp
  linarith

private lemma real_rpow_three_halves (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.sqrt_eq_rpow]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul]
    rw [Real.zero_rpow (by norm_num)]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one]

private lemma real_rpow_odd_half (r n : ℕ) :
    (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) = (n : ℝ) ^ r * Real.sqrt (n : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num), mul_zero]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show ((2 * r + 1 : ℝ) / 2) = (r : ℝ) + (1 / 2 : ℝ) by ring, Real.rpow_add hpos,
      Real.rpow_natCast]

private lemma clog_le_logParam (n : ℕ) :
    Nat.clog 2 (n + 1) ≤ logParam n := by
  unfold logParam
  refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  omega

private lemma nat_log_mul_logParam_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 (n * logParam n) < 2 * logParam n := by
  have h1 : n + 2 < 2 ^ logParam n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hL : logParam n ≤ n + 2 := by
    by_cases h16 : 16 ≤ n
    · have := three_mul_logParam_le h16; omega
    · by_cases h6 : 6 ≤ n
      · have hlt : Nat.log 2 (n + 2) < 5 :=
          (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
        unfold logParam; omega
      · have hlt : Nat.log 2 (n + 2) < 3 :=
          (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
        unfold logParam; omega
  have hmul : n * logParam n < 2 ^ (2 * logParam n) := by
    calc n * logParam n
        ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) hL
      _ < 2 ^ logParam n * 2 ^ logParam n := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (2 * logParam n) := by rw [← pow_add, two_mul]
  exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (by have := three_le_logParam hn; exact Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))).mpr
    hmul

private lemma sqrt_logParam_le_three_fifths {n : ℕ} (h16 : 16 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (3 / 5 : ℝ) * Real.sqrt (n : ℝ) := by
  have h3L := three_mul_logParam_le h16
  have h1 : (logParam n : ℝ) ≤ (9 / 25 : ℝ) * (n : ℝ) := by cast_linarith
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (by norm_num),
    show Real.sqrt (9 / 25 : ℝ) = (3 / 5 : ℝ) by
      rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
  exact h2

private lemma sqrt_logParam_le_nine_eighths_logb {n : ℕ} (h16 : 16 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog4 := four_le_real_logb h16
  have hlog_nat := nat_log_le_real_logb (n := n + 2) (by omega)
  have hLdef : (logParam n : ℝ) = (Nat.log 2 (n + 2) : ℝ) + 1 := by
    unfold logParam; rw [Nat.cast_add, Nat.cast_one]
  have hL_le : (logParam n : ℝ) ≤ (81 / 64 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by linarith
  have h2 := Real.sqrt_le_sqrt hL_le
  rw [Real.sqrt_mul (by norm_num),
    show Real.sqrt (81 / 64 : ℝ) = (9 / 8 : ℝ) by
      rw [show (81 / 64 : ℝ) = (9 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
  exact h2

private lemma mul_logParam_le_three_fifths_X {n : ℕ} (h16 : 16 ≤ n) :
    (n : ℝ) * (logParam n : ℝ) ≤
      (3 / 5 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)) := by
  have hsq : Real.sqrt (logParam n : ℝ) * Real.sqrt (logParam n : ℝ) = (logParam n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have h1 := sqrt_logParam_le_three_fifths h16
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)) (Real.sqrt_nonneg (logParam n : ℝ))
  nlinarith [hsq]

private lemma mul_logParam_le_logb {n : ℕ} (h16 : 16 ≤ n) :
    (n : ℝ) * (logParam n : ℝ) ≤
      (27 / 40 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) *
        Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))) := by
  have h1 := mul_logParam_le_three_fifths_X h16
  have h2 := sqrt_logParam_le_nine_eighths_logb h16
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n : ℝ)))
  nlinarith

private lemma real_le_of_sq_nat_le {n q c : ℕ} (hn : 2 ≤ n) (hsq : q ^ 2 ≤ 2 * c ^ 2 * n ^ 3) :
    (q : ℝ) ≤ (c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog2 : (2 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := two_le_real_logb hn
  have h1 : (q : ℝ) ^ 2 ≤ 2 * (c : ℝ) ^ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hsq
  have h2 : ((c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))) ^ 2 =
      (c : ℝ) ^ 2 * (n : ℝ) ^ 3 * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
    ring
  have hsq_real : (q : ℝ) ^ 2 ≤ ((c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))) ^ 2 := by
    rw [h2]
    have hnn : 0 ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 3 := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ (c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by positivity
  nlinarith [sq_nonneg ((q : ℝ) - (c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
    Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)))]

/-- Discrete block-parameter bounds for `n ≥ 16`: `s = √(n * L) ≥ 8`, `s < n`,
`g * s * (s - 1) ≤ 2 * n * s`, `clog 2 (g * s * (s - 1) + 1) ≤ 2 * L + 1`, and log bounds. -/
private lemma gp_large_block_nat {n : ℕ} (h16 : 16 ≤ n) :
    let L := logParam n
    let s := gpBlockSize n
    let g := (n + s - 1) / s
    8 ≤ s ∧ s < n ∧ s * s ≤ n * L ∧ n * L < (s + 1) * (s + 1) ∧
    g ≤ n / s + 1 ∧ g * (s * (s - 1)) ≤ 2 * n * s ∧
    Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * L + 1 ∧
    Nat.log 2 (s * s) < 2 * L ∧ Nat.log 2 s < L := by
  set L := logParam n
  set s := gpBlockSize n
  set g := (n + s - 1) / s
  have hL5 : 5 ≤ L := five_le_logParam h16
  have h3L : 3 * L ≤ n := three_mul_logParam_le h16
  have hs_lt : Nat.sqrt (n * L) < n := by
    rw [Nat.sqrt_lt']
    nlinarith
  have hs_ge8 : 8 ≤ Nat.sqrt (n * L) := by
    rw [Nat.le_sqrt]
    nlinarith
  have hs_eq : s = Nat.sqrt (n * L) := by
    change min n (max 1 (Nat.sqrt (n * L))) = Nat.sqrt (n * L)
    rw [max_eq_right (by omega), min_eq_right (le_of_lt hs_lt)]
  have hs8 : 8 ≤ s := hs_eq ▸ hs_ge8
  have hsq_le : s * s ≤ n * L := hs_eq ▸ Nat.sqrt_le (n * L)
  have hlt_succ : n * L < (s + 1) * (s + 1) := hs_eq ▸ Nat.lt_succ_sqrt (n * L)
  have hgs_le : g * s ≤ n + s := ceil_div_mul_le (by omega)
  have hm_le : g * (s * (s - 1)) ≤ 2 * n * s := by
    rw [show g * (s * (s - 1)) = (g * s) * (s - 1) by ring]
    calc (g * s) * (s - 1) ≤ (n + s) * s := Nat.mul_le_mul hgs_le (by omega)
      _ ≤ (n + n) * s := Nat.mul_le_mul_right s (by omega)
      _ = 2 * n * s := by ring
  have hpowL : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hclog_m : Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * L + 1 := by
    have h2 : g * (s * (s - 1)) + 1 ≤ 2 * n * n + 1 := by
      have : 2 * n * s ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) (by omega)
      omega
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    calc g * (s * (s - 1)) + 1 ≤ 2 * n * n + 1 := h2
      _ ≤ 2 * ((n + 2) * (n + 2)) := by nlinarith
      _ ≤ 2 * (2 ^ L * 2 ^ L) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul (le_of_lt hpowL) (le_of_lt hpowL))
      _ = 2 ^ (2 * L + 1) := by rw [← pow_add, ← two_mul, ← pow_succ']
  have hlog_ss_lt : Nat.log 2 (s * s) < 2 * L :=
    lt_of_le_of_lt (Nat.log_mono_right (b := 2) hsq_le) (nat_log_mul_logParam_lt (by omega))
  have hlog_s_lt : Nat.log 2 s < L :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega)
  exact ⟨hs8, by omega, hsq_le, hlt_succ, ceil_div_le_div_succ (by omega), hm_le, hclog_m,
    hlog_ss_lt, hlog_s_lt⟩

/-- Shared large-`n` block-term bound: for `n ≥ 16`, `s = gpBlockSize n`, `g = (n + s - 1) / s`,
we bound `s`, `n / s`, `g * s * (s - 1)`, and `n * (2 * g - 1) * (Nat.log 2 (s * s) + k)`. -/
private lemma gp_large_terms {n : ℕ} (h16 : 16 ≤ n) :
    let L := logParam n
    let s := gpBlockSize n
    let g := (n + s - 1) / s
    let X := (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)
    ((g * (s * (s - 1)) - 1 : ℕ) : ℝ) ≤ 2 * X ∧
    Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * L + 1 ∧
    ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤ (63 / 10 : ℝ) * X ∧
    ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)) : ℕ) : ℝ) ≤ 7 * X ∧
    ((n * ((2 * g - 1) * (Nat.log 2 s + 1)) : ℕ) : ℝ) ≤ (4 : ℝ) * X := by
  intro L s g X
  have hL5 : 5 ≤ L := five_le_logParam h16
  obtain ⟨hs8, _, hsq_le, hlt_succ_sq, hg_le, hm_le, hclog_m, hlog_ss_lt, hlog_s_lt⟩ :=
    gp_large_block_nat h16
  change 8 ≤ s at hs8
  change s * s ≤ n * L at hsq_le
  change n * L < (s + 1) * (s + 1) at hlt_succ_sq
  change g ≤ n / s + 1 at hg_le
  change g * (s * (s - 1)) ≤ 2 * n * s at hm_le
  change Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * L + 1 at hclog_m
  change Nat.log 2 (s * s) < 2 * L at hlog_ss_lt
  change Nat.log 2 s < L at hlog_s_lt
  have hX_eq : (n : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) = X := by
    rw [Real.sqrt_mul (by positivity)]
    ring
  have hsq_real : (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := nat_le_sqrt_mul_of_sq_le hsq_le
  have hsqrt_lt : Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 :=
    sqrt_mul_lt_succ_of_lt hlt_succ_sq
  have hs_lower : (8 / 9 : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) ≤ (s : ℝ) := by cast_linarith
  have hdiv_sqrt : ((n / s : ℕ) : ℝ) ≤
      (9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) :=
    div_le_mul_div_of_lower (N := n) (by omega) (by norm_num) (by positivity) (by norm_num) hs_lower
  have hmul_div : (n : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ) = X := by
    have hsq : Real.sqrt ((n : ℝ) * (L : ℝ)) * Real.sqrt ((n : ℝ) * (L : ℝ)) =
        (n : ℝ) * (L : ℝ) := Real.mul_self_sqrt (by positivity)
    have hpos_sq : 0 < Real.sqrt ((n : ℝ) * (L : ℝ)) := by positivity
    field_simp
    rw [← hX_eq]
    nlinarith [hsq]
  have hnL_le : (n : ℝ) * (L : ℝ) ≤ (3 / 5 : ℝ) * X := mul_logParam_le_three_fifths_X h16
  have hm_real : ((g * (s * (s - 1)) - 1 : ℕ) : ℝ) ≤ 2 * X := by
    have h2 : ((g * (s * (s - 1)) - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) * (s : ℝ) := by
      have hc : ((g * (s * (s - 1)) - 1 : ℕ) : ℝ) ≤ ((2 * n * s : ℕ) : ℝ) :=
        Nat.cast_le.mpr ((Nat.sub_le _ 1).trans hm_le)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
    rw [← hX_eq]
    nlinarith [hsq_real]
  have hstair_gen : ∀ (B : ℕ) (c : ℝ), (B : ℝ) ≤ c * (L : ℝ) →
      ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤ ((9 / 4 : ℝ) * c + (3 / 5 : ℝ) * c) * X := by
    intro B c hc
    have hnat : n * ((2 * g - 1) * B) ≤ n * (2 * (n / s) + 1) * B := by
      calc n * ((2 * g - 1) * B)
          ≤ n * ((2 * (n / s) + 1) * B) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_right B (by omega))
        _ = n * (2 * (n / s) + 1) * B := by ring
    have hreal : ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * ((n / s : ℕ) : ℝ) + 1) * (B : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr hnat
    have hA : 2 * ((n / s : ℕ) : ℝ) + 1 ≤
        2 * ((9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ)))) + 1 := by linarith
    have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)) hc
      (Nat.cast_nonneg B) (by positivity)
    have hstep2 : (n : ℝ) * (2 * ((9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ)))) + 1) *
          (c * (L : ℝ)) =
        (9 / 4 : ℝ) * c * ((n : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ)) +
        c * ((n : ℝ) * (L : ℝ)) := by ring
    have hc_nn : 0 ≤ c := by cast_nlinarith
    rw [hstep2, hmul_div] at hstep1
    nlinarith [hreal, hstep1, hnL_le]
  have hX_nn : 0 ≤ X := by positivity
  have hfin : ∀ (B M : ℕ) (c K : ℝ), B ≤ M → (M : ℝ) ≤ c * (L : ℝ) →
      ((9 / 4 : ℝ) * c + (3 / 5 : ℝ) * c) ≤ K → ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤ K * X :=
    fun B M c K hBM hMc hcK =>
      (hstair_gen B c ((Nat.cast_le.mpr hBM).trans hMc)).trans (by nlinarith)
  refine ⟨hm_real, hclog_m,
    hfin _ (2 * L + 1) (11 / 5) (63 / 10) (by omega) (by cast_linarith) (by norm_num),
    hfin _ (2 * L + 2) (12 / 5) 7 (by omega) (by cast_linarith) (by norm_num),
    hfin _ L 1 4 (by omega) (by linarith) (by norm_num)⟩

/-- Symbolic bounds on `logParam n`, `gpBlockSize n`, and `g = (n + s - 1) / s` for `2 ≤ n < 16`,
avoiding kernel reduction of `Nat.log` and `Nat.sqrt`. -/
private lemma small_gp_bounds {n : ℕ} (hn : 2 ≤ n) (h16 : n < 16) :
    let L := logParam n
    let s := gpBlockSize n
    let g := (n + s - 1) / s
    (L ≤ if n < 6 then 3 else if n < 14 then 4 else 5) ∧
    (g ≤ if n < 4 then 1 else 2) ∧
    (s ≤ if n < 4 then n else if n < 6 then 3 else if n < 9 then 5 else if n < 14 then 7 else 8) ∧
    (Nat.clog 2 n ≤ if n < 3 then 1 else if n < 5 then 2 else if n < 9 then 3 else 4) := by
  set L := logParam n
  set s := gpBlockSize n
  set g := (n + s - 1) / s
  have hL_le : L ≤ if n < 6 then 3 else if n < 14 then 4 else 5 := by
    unfold L logParam
    split_ifs with h6 h14
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : n + 2 < 2 ^ 3)
      omega
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : n + 2 < 2 ^ 4)
      omega
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : n + 2 < 2 ^ 5)
      omega
  have hL_ge : (if n < 6 then 3 else if n < 14 then 4 else 5) ≤ L := by
    unfold L logParam
    split_ifs with h6 h14
    · have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : 2 ^ 2 ≤ n + 2)
      omega
    · have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : 2 ^ 3 ≤ n + 2)
      omega
    · have := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 2 ≠ 0)).mpr
        (by omega : 2 ^ 4 ≤ n + 2)
      omega
  have hL_eq : L = if n < 6 then 3 else if n < 14 then 4 else 5 := le_antisymm hL_le hL_ge
  have hs_lo : (if n < 4 then n else if n < 6 then 3 else if n < 9 then 4 else
      if n < 13 then 6 else if n < 14 then 7 else 8) ≤ s := by
    change _ ≤ min n (max 1 (Nat.sqrt (n * L)))
    refine le_min ?_ (le_trans ?_ (le_max_right 1 _))
    · split_ifs <;> omega
    · rw [Nat.le_sqrt, hL_eq]
      split_ifs <;> nlinarith
  have hs_hi : s ≤ if n < 4 then n else if n < 6 then 3 else if n < 9 then 5 else
      if n < 14 then 7 else 8 := by
    change min n (max 1 (Nat.sqrt (n * L))) ≤ _
    by_cases h4 : n < 4
    · simp only [h4, ↓reduceIte]; exact min_le_left _ _
    · simp only [h4, ↓reduceIte]
      refine (min_le_right _ _).trans (max_le (by split_ifs <;> omega) ?_)
      have hlt : Nat.sqrt (n * L) < (if n < 6 then 3 else if n < 9 then 5 else
          if n < 14 then 7 else 8) + 1 := by
        rw [Nat.sqrt_lt', hL_eq]
        split_ifs <;> nlinarith
      omega
  have hg_le : g ≤ if n < 4 then 1 else 2 := by
    unfold g
    by_cases h4 : n < 4
    · simp only [h4, ↓reduceIte] at hs_lo ⊢
      have hs_eq : s = n := le_antisymm (min_le_left _ _) hs_lo
      rw [hs_eq]
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
    · simp only [h4, ↓reduceIte] at hs_lo ⊢
      refine Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_)
      split_ifs at hs_lo <;> omega
  have hclog_le : Nat.clog 2 n ≤
      if n < 3 then 1 else if n < 5 then 2 else if n < 9 then 3 else 4 := by
    split_ifs <;> exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  exact ⟨hL_le, hg_le, hs_hi, hclog_le⟩

private lemma small_gp_concrete {n : ℕ} (hn : 2 ≤ n) (h16 : n < 16) :
    let s := gpBlockSize n
    let g := (n + s - 1) / s
    (2 * n * Nat.clog 2 n +
      4 * n * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
      n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2))) ^ 2 ≤ 2 * 24 ^ 2 * n ^ 3 ∧
    (2 * (g * (s * (s - 1)) - 1) +
      n * ((2 * g - 1) * (Nat.log 2 (s * s) + 3))) ^ 2 ≤ 2 * 13 ^ 2 * n ^ 3 ∧
    (4 * n * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
      n * ((2 * g - 1) * (Nat.log 2 s + 1))) ^ 2 ≤ 2 * 20 ^ 2 * n ^ 3 := by
  have h_all : ∀ (m gB sB cN cM lSS lS : ℕ),
      (m + gpBlockSize m - 1) / gpBlockSize m ≤ gB →
      gpBlockSize m ≤ sB → Nat.clog 2 m ≤ cN →
      gB * (sB * (sB - 1)) + 1 ≤ 2 ^ cM →
      sB * sB < 2 ^ (lSS + 1) →
      sB < 2 ^ (lS + 1) →
      (2 * m * cN + 4 * m * cM + 2 * (gB * (sB * (sB - 1))) +
        m * ((2 * gB - 1) * (lSS + 2))) ^ 2 ≤ 2 * 24 ^ 2 * m ^ 3 →
      (2 * (gB * (sB * (sB - 1))) +
        m * ((2 * gB - 1) * (lSS + 3))) ^ 2 ≤ 2 * 13 ^ 2 * m ^ 3 →
      (4 * m * cM + 2 * (gB * (sB * (sB - 1))) +
        m * ((2 * gB - 1) * (lS + 1))) ^ 2 ≤ 2 * 20 ^ 2 * m ^ 3 →
      let s := gpBlockSize m
      let g := (m + s - 1) / s
      (2 * m * Nat.clog 2 m +
        4 * m * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        m * ((2 * g - 1) * (Nat.log 2 (s * s) + 2))) ^ 2 ≤ 2 * 24 ^ 2 * m ^ 3 ∧
      (2 * (g * (s * (s - 1)) - 1) +
        m * ((2 * g - 1) * (Nat.log 2 (s * s) + 3))) ^ 2 ≤ 2 * 13 ^ 2 * m ^ 3 ∧
      (4 * m * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        m * ((2 * g - 1) * (Nat.log 2 s + 1))) ^ 2 ≤ 2 * 20 ^ 2 * m ^ 3 := by
    intro m gB sB cN cM lSS lS hgB hsB hcN hcM hlSS hlS hb1 hb2 hb3
    dsimp only
    set s := gpBlockSize m
    set g := (m + s - 1) / s
    have hm : g * (s * (s - 1)) ≤ gB * (sB * (sB - 1)) :=
      Nat.mul_le_mul hgB (Nat.mul_le_mul hsB (by omega))
    have hcM' : Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ cM :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have hlSS' : Nat.log 2 (s * s) ≤ lSS := by
      have hs2 : s * s ≤ sB * sB := Nat.mul_le_mul hsB hsB
      by_cases h0 : s * s = 0
      · rw [h0, Nat.log_zero_right]; omega
      · have hlt : s * s < 2 ^ (lSS + 1) := by omega
        have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt
        omega
    have hlS' : Nat.log 2 s ≤ lS := by
      by_cases h0 : s = 0
      · rw [h0, Nat.log_zero_right]; omega
      · have hlt : s < 2 ^ (lS + 1) := by omega
        have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt
        omega
    have hm1 : 2 * m * Nat.clog 2 m ≤ 2 * m * cN := Nat.mul_le_mul_left _ hcN
    have hm2 : 4 * m * Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 4 * m * cM :=
      Nat.mul_le_mul_left _ hcM'
    have hm3 : m * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) ≤ m * ((2 * gB - 1) * (lSS + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have hm4 : m * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)) ≤ m * ((2 * gB - 1) * (lSS + 3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have hm5 : m * ((2 * g - 1) * (Nat.log 2 s + 1)) ≤ m * ((2 * gB - 1) * (lS + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    exact ⟨(Nat.pow_le_pow_left (by omega) 2).trans hb1,
      (Nat.pow_le_pow_left (by omega) 2).trans hb2,
      (Nat.pow_le_pow_left (by omega) 2).trans hb3⟩
  obtain ⟨_, hg_le, hs_le, hclog_n⟩ := small_gp_bounds hn h16
  refine h_all n _ _ _
    (if n < 3 then 2 else if n < 4 then 3 else if n < 6 then 4 else if n < 9 then 6 else 7)
    (if n < 3 then 2 else if n < 6 then 3 else if n < 9 then 4 else if n < 14 then 5 else 6)
    (if n < 6 then 1 else if n < 14 then 2 else 3)
    hg_le hs_le hclog_n ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · interval_cases n <;> decide

private lemma gp_X_to_logb {n : ℕ} {q cX cLog : ℝ} (h16 : 16 ≤ n)
    (hqX : q ≤ cX * ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)))
    (hcX : 0 ≤ cX) (hcoef : (9 / 8 : ℝ) * cX ≤ cLog) :
    q ≤ cLog * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hX_logb : (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ) ≤
      (9 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))) := by
    have := mul_le_mul_of_nonneg_left (sqrt_logParam_le_nine_eighths_logb h16)
      (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n : ℝ)))
    linarith
  have hnn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
    positivity
  nlinarith

private lemma gp_large_linear_comb {n q a b : ℕ} {cStair cX cLog : ℝ} (h16 : 16 ≤ n)
    (hq : let s := gpBlockSize n
      let g := (n + s - 1) / s
      q ≤ a * n * logParam n + 4 * n + 2 * (g * (s * (s - 1)) - 1) + b)
    (hb : (b : ℝ) ≤ cStair * ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)))
    (hc1 : ((3 / 5 : ℝ) * ((a : ℝ) + 4 / 5) + 4 + cStair) ≤ cX)
    (hcX : 0 ≤ cX) (hcoef : (9 / 8 : ℝ) * cX ≤ cLog) :
    (q : ℝ) ≤ cLog * ((n : ℝ) * Real.sqrt (n : ℝ)) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  set L := logParam n
  set X := (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)
  obtain ⟨hm_r, _, _, _, _⟩ := gp_large_terms h16
  have hL5 : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast five_le_logParam h16
  have hq_r : (q : ℝ) ≤ (a : ℝ) * ((n : ℝ) * (L : ℝ)) + 4 * (n : ℝ) +
      2 * (((n + gpBlockSize n - 1) / gpBlockSize n *
        (gpBlockSize n * (gpBlockSize n - 1)) - 1 : ℕ) : ℝ) + (b : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hc
    linarith
  have hnL_le : (n : ℝ) * (L : ℝ) ≤ (3 / 5 : ℝ) * X := mul_logParam_le_three_fifths_X h16
  have h4n : 4 * (n : ℝ) ≤ (4 / 5 : ℝ) * ((n : ℝ) * (L : ℝ)) := by nlinarith
  have hX_nn : 0 ≤ X := by positivity
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  exact gp_X_to_logb h16 (cX := cX) (by nlinarith) hcX hcoef

private lemma gp_threeHalf_bound_of_cases {n q c : ℕ} (hn : 2 ≤ n)
    (hlarge : 16 ≤ n → (q : ℝ) ≤ (c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)))
    (hsmall : n < 16 → q ^ 2 ≤ 2 * c ^ 2 * n ^ 3) :
    (q : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]
  rw [hcast, real_rpow_three_halves]
  by_cases h16 : 16 ≤ n
  · exact hlarge h16
  · exact real_le_of_sq_nat_le (c := c) hn (hsmall (by omega))

private lemma gpBlockSize_one : gpBlockSize 1 = 1 :=
  min_eq_left (le_max_left 1 _)

private lemma one_le_sqrt_logb_add_two (n : ℕ) :
    (1 : ℝ) ≤ Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one] using nat_le_real_logb_of_pow (n := n) (k := 1) (by omega)
  rw [show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by rw [Nat.cast_add, Nat.cast_ofNat]]
  exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt h1)

private lemma real_le_of_le_const_sqrt {q c : ℕ} (hq : q ≤ c) :
    (q : ℝ) ≤ (c : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (Real.logb 2 (((1 : ℕ) : ℝ) + 2)) := by
  have hsqrt := one_le_sqrt_logb_add_two 1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsqrt ⊢
  cast_nlinarith

private lemma nat_le_of_gp_one {q k c : ℕ} (hk : k ≤ c)
    (hq : let s := gpBlockSize 1
      let g := (1 + s - 1) / s
      q ≤ k + (4 * 1 * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1))) :
    q ≤ c := by
  have hc : Nat.clog 2 1 = 0 := by decide
  rw [gpBlockSize_one] at hq
  simp only [Nat.add_sub_cancel, Nat.div_one, Nat.sub_self, mul_zero, zero_add, hc] at hq
  omega

private lemma threeSum_real_bound_core {n : ℕ} (hn : 2 ≤ n)
    (q : ℕ)
    (hq : let s := gpBlockSize n
      let g := (n + s - 1) / s
      q ≤ 2 * n * Nat.clog 2 n +
        4 * n * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2))) :
    (q : ℝ) ≤ 24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  simpa only [Nat.cast_ofNat] using gp_threeHalf_bound_of_cases (c := 24) hn
    (fun h16 => by
      obtain ⟨_, hclog_m, hstair_r, _, _⟩ := gp_large_terms h16
      have h1 := Nat.mul_le_mul_left (2 * n)
        ((Nat.clog_mono_right 2 (by omega : n ≤ n + 1)).trans (clog_le_logParam n))
      have h2 := Nat.mul_le_mul_left (4 * n) hclog_m
      refine gp_large_linear_comb (a := 10) (cStair := 63 / 10) (cX := 18) h16 ?_ hstair_r
        (by norm_num) (by norm_num) (by norm_num)
      dsimp only at hq h2 ⊢
      linarith)
    (fun hlt => (Nat.pow_le_pow_left hq 2).trans (small_gp_concrete hn hlt).1)

/-! #### 6.1: 3-Set Real 3SUM (4-Linear Decision Tree) -/

/-- Three-set 3SUM predicate: there exist `i, j, k : Fin n` with `A i + B j + C k = 0`. -/
@[expose] def HasThreeSetSum {n : ℕ} {G : Type*} [AddCommMonoid G] (A B C : Fin n → G) : Prop :=
  ∃ i j k : Fin n, A i + B j + C k = 0

/-- Pack three arrays `A, B, C : Fin n → G` into a single vector `Fin (3 * n) → G`. -/
@[expose] def concat3 {n : ℕ} {G : Type*} (A B C : Fin n → G) (idx : Fin (3 * n)) : G :=
  if h1 : idx.val < n then
    A ⟨idx.val, h1⟩
  else if h2 : idx.val < 2 * n then
    B ⟨idx.val - n, by omega⟩
  else
    C ⟨idx.val - 2 * n, by omega⟩

/-- Coordinate index of `A i` inside `Fin (3 * n)`. -/
private def idxA {n : ℕ} (i : Fin n) : Fin (3 * n) := ⟨i.val, by omega⟩

/-- Coordinate index of `B j` inside `Fin (3 * n)`. -/
private def idxB {n : ℕ} (j : Fin n) : Fin (3 * n) := ⟨n + j.val, by omega⟩

/-- Coordinate index of `C k` inside `Fin (3 * n)`. -/
private def idxC {n : ℕ} (k : Fin n) : Fin (3 * n) := ⟨2 * n + k.val, by omega⟩

private lemma concat3_idxA {n : ℕ} {G : Type*} (A B C : Fin n → G) (i : Fin n) :
    concat3 A B C (idxA i) = A i := by
  unfold concat3 idxA
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

private lemma concat3_idxB {n : ℕ} {G : Type*} (A B C : Fin n → G) (j : Fin n) :
    concat3 A B C (idxB j) = B j := by
  unfold concat3 idxB
  have h1 : ¬ (n + j.val < n) := by omega
  have h2 : n + j.val < 2 * n := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private lemma concat3_idxC {n : ℕ} {G : Type*} (A B C : Fin n → G) (k : Fin n) :
    concat3 A B C (idxC k) = C k := by
  unfold concat3 idxC
  have h1 : ¬ (2 * n + k.val < n) := by omega
  have h2 : ¬ (2 * n + k.val < 2 * n) := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- Deterministic 4-linear decision tree for 3-set Real 3SUM on `concat3 A B C`. -/
noncomputable def realThreeSetSum4Linear (n : ℕ) : FreeM (LinearSignQuery (3 * n) 4) Bool :=
  if hn : 0 < n then do
    let fA : Fin n → LinearQuery (3 * n) 1 := fun i => LinearQuery.coord (idxA i)
    let fB : Fin n → LinearQuery (3 * n) 1 := fun j => LinearQuery.coord (idxB j)
    let fC : Fin n → LinearQuery (3 * n) 1 := fun k => LinearQuery.coord (idxC k)
    let ordA ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fA)
    let ordB ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fB)
    if hlen : ordA.length = n ∧ ordB.length = n then
      let U : Fin n → LinearQuery (3 * n) 1 := fun i => fA (ordA[i.val]'(by omega))
      let V : Fin n → LinearQuery (3 * n) 1 := fun j => fB (ordB[j.val]'(by omega))
      let s := gpBlockSize n
      have hs : 1 ≤ s := by
        unfold s gpBlockSize
        exact le_min hn (le_max_left 1 _)
      gpThreeWaySearch (r := 1) le_rfl hn U V fC s hs false (fun _ _ _ => true)
    else
      pure false
  else
    pure false

private lemma card_concat3_firstTwo (n : ℕ) :
    (Finset.univ.filter fun idx : Fin (3 * n) => idx.val < 2 * n).card = 2 * n := by
  have hbij : (Finset.univ.filter fun idx : Fin (3 * n) => idx.val < 2 * n).card =
      (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_bij (fun idx h => ⟨idx.val, (Finset.mem_filter.mp h).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma concat3_coord_supp {n : ℕ} {idx j : Fin (3 * n)} (hidx : idx.val < 2 * n)
    (hj : j ∉ Finset.univ.filter fun t : Fin (3 * n) => t.val < 2 * n) :
    (LinearQuery.coord idx).weights j = 0 := by
  have hne : j ≠ idx := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq ▸ hidx⟩)
  change (if j = idx then (1 : ℤ) else 0) = 0
  simp only [hne, ↓reduceIte]

private lemma realThreeSetSum4Linear_pos_spec {n : ℕ} (hn : 0 < n) (A B C : Fin n → ℝ) :
    let s := gpBlockSize n
    let g := (n + s - 1) / s
    ((realThreeSetSum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeSetSum A B C) ∧
    (realThreeSetSum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) ≤
      2 * n * Nat.clog 2 n + 4 * n * Nat.clog 2 (g * (s * (s - 1)) + 1) +
        2 * (g * (s * (s - 1)) - 1) + n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) := by
  intro s g
  unfold realThreeSetSum4Linear
  simp only [hn, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind, eval_weakenLinear,
    countQueries_weakenLinear]
  set x := concat3 A B C
  set fA : Fin n → LinearQuery (3 * n) 1 := fun i => LinearQuery.coord (idxA i)
  set fB : Fin n → LinearQuery (3 * n) 1 := fun j => LinearQuery.coord (idxB j)
  set fC : Fin n → LinearQuery (3 * n) 1 := fun k => LinearQuery.coord (idxC k)
  obtain ⟨hA_pw, hA_perm⟩ := eval_sortIndicesByLinear fA x
  obtain ⟨hB_pw, hB_perm⟩ := eval_sortIndicesByLinear fB x
  set ordA := (sortIndicesByLinear fA).eval (honestLinearOracle x)
  set ordB := (sortIndicesByLinear fB).eval (honestLinearOracle x)
  have hlen : ordA.length = n ∧ ordB.length = n :=
    ⟨by rw [hA_perm.length_eq, List.length_finRange],
     by rw [hB_perm.length_eq, List.length_finRange]⟩
  rw [dite_eq_left hlen]
  set U : Fin n → LinearQuery (3 * n) 1 := fun i => fA (ordA[i.val]'(by omega))
  set V : Fin n → LinearQuery (3 * n) 1 := fun j => fB (ordB[j.val]'(by omega))
  have hmono : ∀ (f : Fin n → LinearQuery (3 * n) 1) (ord : List (Fin n)),
      ord.Pairwise (fun a b => (f a).eval x ≤ (f b).eval x) → (hl : ord.length = n) →
      ∀ i j : Fin n, i ≤ j → (f (ord[i.val]'(by omega))).eval x ≤
        (f (ord[j.val]'(by omega))).eval x := fun f ord hpw hl i j hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt
  set S_UV : Finset (Fin (3 * n)) := Finset.univ.filter fun idx => idx.val < 2 * n
  have hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0 := fun i j hj =>
    concat3_coord_supp (by simp only [idxA]; omega) hj
  have hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0 := fun i j hj =>
    concat3_coord_supp (by simp only [idxB]; omega) hj
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  obtain ⟨hgp_ev, hgp_q⟩ := gpThreeWaySearch_spec (r := 1) le_rfl hn U V fC S_UV hU_supp hV_supp
    s hs false (fun _ _ _ => true) x (hmono fA ordA hA_pw hlen.1) (hmono fB ordB hB_pw hlen.2)
    (fun h => absurd h Bool.false_ne_true) (fun _ _ _ _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [hgp_ev]
    constructor
    · rintro ⟨i, j, k, _, hsum⟩
      refine ⟨ordA[i.val]'(by omega), ordB[j.val]'(by omega), k, ?_⟩
      simpa only [U, V, fA, fB, fC, x, LinearQuery.eval_coord, concat3_idxA, concat3_idxB,
        concat3_idxC] using hsum
    · rintro ⟨i, j, k, hsum⟩
      obtain ⟨pi, hpi, rfl⟩ := List.mem_iff_getElem.mp (hA_perm.symm.subset (List.mem_finRange i))
      obtain ⟨pj, hpj, rfl⟩ := List.mem_iff_getElem.mp (hB_perm.symm.subset (List.mem_finRange j))
      refine ⟨⟨pi, by omega⟩, ⟨pj, by omega⟩, k, rfl, ?_⟩
      simpa only [U, V, fA, fB, fC, x, LinearQuery.eval_coord, concat3_idxA, concat3_idxB,
        concat3_idxC] using hsum
  · simp only [Bool.false_eq_true, ↓reduceIte, S_UV, card_concat3_firstTwo] at hgp_q
    have hqA := countQueries_sortIndicesByLinear_le fA x
    have hqB := countQueries_sortIndicesByLinear_le fB x
    have h2n : 2 * n * Nat.clog 2 n = n * Nat.clog 2 n + n * Nat.clog 2 n := by ring
    have h4n : 2 * (2 * n) = 4 * n := by ring
    rw [h4n] at hgp_q
    dsimp only [s, g] at hgp_q ⊢
    omega

/-- Correctness of the 4-linear decision tree for 3-set Real 3SUM. -/
theorem eval_realThreeSetSum4Linear (n : ℕ) (A B C : Fin n → ℝ) :
    (realThreeSetSum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeSetSum A B C := by
  by_cases hn : 0 < n
  · exact (realThreeSetSum4Linear_pos_spec hn A B C).1
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    unfold realThreeSetSum4Linear
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasThreeSetSum, not_exists]
    intro i; exact i.elim0

/-- Subquadratic query bound for 4-linear 3-set Real 3SUM:
at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeSetSum4Linear_le {n : ℕ} (A B C : Fin n → ℝ) :
    ((realThreeSetSum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    simp [realThreeSetSum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    have hq := (realThreeSetSum4Linear_pos_spec (by omega : 0 < 1) A B C).2
    have h1 : (realThreeSetSum4Linear 1).countQueries
        (honestLinearOracle (concat3 A B C)) ≤ 24 := by
      have hl : Nat.log 2 (gpBlockSize 1 * gpBlockSize 1) = 0 := by
        rw [gpBlockSize_one]
        decide
      have hc1 : Nat.clog 2 1 = 0 := by decide
      refine nat_le_of_gp_one (k := 2) (by omega) ?_
      rw [hl, hc1, gpBlockSize_one] at hq
      simp only [Nat.add_sub_cancel, Nat.div_one, Nat.sub_self, mul_zero, zero_add] at hq ⊢
      omega
    simpa only [Nat.cast_ofNat] using real_le_of_le_const_sqrt (c := 24) h1
  | n + 2 =>
    exact threeSum_real_bound_core (by omega) _ (realThreeSetSum4Linear_pos_spec (by omega) A B C).2

/-! #### 6.2: Distinct-Position Real & Unrestricted-Integer 3SUM (4-Linear Decision Tree) -/

/-- Distinct-position 3SUM over an arbitrary additive monoid `G`: there exist three pairwise
distinct indices `i, j, k : Fin n` with `x i + x j + x k = 0`. -/
@[expose] def HasDistinctThreeSum {n : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin n → G) : Prop :=
  ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i + x j + x k = 0

/-- Equivalence between `Cslib.Algorithms.ThreeSum.HasSolution` on `ℤ` and `HasDistinctThreeSum`
on `ℝ` via the embedding `ℤ ↪ ℝ`. -/
theorem hasSolution_iff_hasDistinctThreeSum_real {n : ℕ} (x : Fin n → ℤ) :
    Cslib.Algorithms.ThreeSum.HasSolution x ↔ HasDistinctThreeSum (fun i => (x i : ℝ)) := by
  unfold Cslib.Algorithms.ThreeSum.HasSolution HasDistinctThreeSum
  constructor <;> rintro ⟨i, j, k, hij, hjk, hik, hsum⟩ <;> refine ⟨i, j, k, hij, hjk, hik, ?_⟩
  · have h := congrArg (Int.cast (R := ℝ)) hsum
    simpa only [Int.cast_add, Int.cast_zero] using h
  · refine Int.cast_injective (α := ℝ) ?_
    simpa only [Int.cast_add, Int.cast_zero] using hsum

/-- A value run produced by run-length compression of a sorted index list. -/
private structure ValueRun (n : ℕ) where
  /-- Canonical index representing the value of this run. -/
  rep : Fin n
  /-- Optional second distinct index with the same value (when multiplicity `≥ 2`). -/
  dup : Option (Fin n)
  /-- `true` iff the run contains at least three distinct indices. -/
  hasThree : Bool
  deriving DecidableEq

/-- Helper loop for run-length compression on a sorted list of indices. -/
private def compressRunsAux {n : ℕ} (cur : ValueRun n) :
    List (Fin n) → FreeM (LinearSignQuery n 4) (List (ValueRun n))
  | [] => pure [cur]
  | i :: rest => do
    let ord ← LinearSignQuery.askM
      (((LinearQuery.coord cur.rep).sub (LinearQuery.coord i)).weaken (by decide : 1 + 1 ≤ 4))
    match ord with
    | .eq =>
      let cur' : ValueRun n :=
        match cur.dup with
        | none => { cur with dup := some i }
        | some _ => { cur with hasThree := true }
      compressRunsAux cur' rest
    | _ => do
      let tail ← compressRunsAux { rep := i, dup := none, hasThree := false } rest
      return cur :: tail

/-- Run-length compression of a sorted index list in at most `ord.length - 1` 2-linear queries. -/
private def compressRuns {n : ℕ} : List (Fin n) → FreeM (LinearSignQuery n 4) (List (ValueRun n))
  | [] => pure []
  | i :: rest => compressRunsAux { rep := i, dup := none, hasThree := false } rest

private lemma valueRun_valid_of_inv {n : ℕ} {G : Type*} (x : Fin n → G)
    {cur : ValueRun n} {Scur : List (Fin n)} (hnd : Scur.Nodup)
    (hval : ∀ a ∈ Scur, x a = x cur.rep)
    (hdup : ∀ d, cur.dup = some d → d ∈ Scur ∧ d ≠ cur.rep)
    (h3 : cur.hasThree = true ↔ 3 ≤ Scur.length) :
    (∀ d, cur.dup = some d → d ≠ cur.rep ∧ x d = x cur.rep) ∧
    (cur.hasThree = true → ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      x a = x cur.rep ∧ x b = x cur.rep ∧ x c = x cur.rep) := by
  refine ⟨fun d hd => ⟨(hdup d hd).2, hval d (hdup d hd).1⟩, fun htr => ?_⟩
  have hlen3 : 3 ≤ Scur.length := h3.mp htr
  match Scur with
  | a :: b :: c :: _ =>
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun h => hnd1.1 (by simp only [h, List.mem_cons, true_or])
    have hac : a ≠ c := fun h => hnd1.1 (by simp only [h, List.mem_cons, true_or, or_true])
    have hbc : b ≠ c := fun h => hnd2.1 (by simp only [h, List.mem_cons, true_or])
    exact ⟨a, b, c, hab, hbc, hac, hval a List.mem_cons_self,
      hval b (List.mem_cons_of_mem _ List.mem_cons_self),
      hval c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | [] | [_] | [_, _] => simp only [List.length_nil, List.length_cons] at hlen3; omega

private lemma two_le_length_of_mem_ne {α : Type*} {l : List α} {a b : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ l.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hab, List.toFinset_card_of_nodup hnd] at hle

private lemma three_le_length_of_mem_ne {α : Type*} {l : List α} {a b c : α}
    (hnd : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 3 ≤ l.length := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ l.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [List.mem_toFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac⟩
  have hle := Finset.card_le_card hsub
  rwa [hcard3, List.toFinset_card_of_nodup hnd] at hle

private structure RunInv {n : ℕ} {G : Type*} (x : Fin n → G) (cur : ValueRun n)
    (Scur : List (Fin n)) : Prop where
  nodup : Scur.Nodup
  rep_mem : cur.rep ∈ Scur
  val_eq : ∀ a ∈ Scur, x a = x cur.rep
  dup_spec : ∀ d, cur.dup = some d → d ∈ Scur ∧ d ≠ cur.rep
  dup_of_two : 2 ≤ Scur.length → cur.dup.isSome
  hasThree_iff : cur.hasThree = true ↔ 3 ≤ Scur.length

private lemma runInv_singleton {n : ℕ} {G : Type*} (x : Fin n → G) (i : Fin n) :
    RunInv x { rep := i, dup := none, hasThree := false } [i] where
  nodup := List.nodup_singleton i
  rep_mem := List.mem_cons_self
  val_eq a ha := by rw [List.mem_singleton.mp ha]
  dup_spec _ hd := by cases hd
  dup_of_two h := by simp only [List.length_singleton] at h; omega
  hasThree_iff := by simp only [Bool.false_eq_true, List.length_singleton, false_iff]; omega

private lemma runInv_push_eq {n : ℕ} {G : Type*} (x : Fin n → G) {cur : ValueRun n}
    {Scur : List (Fin n)} {i : Fin n} (hinv : RunInv x cur Scur) (hi : i ∉ Scur)
    (heq : x cur.rep = x i) :
    let cur' : ValueRun n :=
      match cur.dup with
      | none => { cur with dup := some i }
      | some _ => { cur with hasThree := true }
    cur'.rep = cur.rep ∧ RunInv x cur' (i :: Scur) := by
  intro cur'
  have hr_eq : cur'.rep = cur.rep := by cases hcd : cur.dup <;> simp only [cur', hcd]
  refine ⟨hr_eq, List.nodup_cons.mpr ⟨hi, hinv.nodup⟩,
    hr_eq ▸ List.mem_cons_of_mem i hinv.rep_mem, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hr_eq]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact heq.symm
    · exact hinv.val_eq a ha'
  · cases hcd : cur.dup with
    | none =>
      intro d hd
      have hdeq : d = i := by
        simp only [cur', hcd, Option.some.injEq] at hd
        exact hd.symm
      subst hdeq
      rw [hr_eq]
      exact ⟨List.mem_cons_self, fun h => hi (h ▸ hinv.rep_mem)⟩
    | some d₀ =>
      intro d hd
      have hdeq : d = d₀ := by
        simp only [cur', hcd, Option.some.injEq] at hd
        exact hd.symm
      subst hdeq
      rw [hr_eq]
      exact ⟨List.mem_cons_of_mem i (hinv.dup_spec d hcd).1, (hinv.dup_spec d hcd).2⟩
  · intro _
    cases hcd : cur.dup <;> simp only [cur', hcd, Option.isSome_some]
  · cases hcd : cur.dup with
    | none =>
      simp only [cur', hcd]
      have hlen1 : Scur.length < 2 := by
        by_contra hge
        push Not at hge
        have hsome := hinv.dup_of_two hge
        rw [hcd] at hsome
        exact Bool.false_ne_true hsome
      have hcur3 : cur.hasThree = false := by
        cases h : cur.hasThree
        · rfl
        · have := hinv.hasThree_iff.mp h
          omega
      simp only [hcur3, Bool.false_eq_true, List.length_cons, false_iff]
      omega
    | some d₀ =>
      simp only [cur', hcd, true_iff, List.length_cons]
      have hd0 := hinv.dup_spec d₀ hcd
      have hlen2 := two_le_length_of_mem_ne hinv.nodup hd0.1 hinv.rep_mem hd0.2
      omega

private lemma compressRunsAux_flush_dup_tri {n : ℕ} {G : Type*} [LinearOrder G]
    (x : Fin n → G) {cur : ValueRun n} {Scur tail : List (Fin n)} {tailRuns : List (ValueRun n)}
    (hinv : RunInv x cur Scur) (hlt_all : ∀ b ∈ tail, x cur.rep < x b)
    (ih_dup : ∀ a b, a ∈ tail → b ∈ tail → a ≠ b → x a = x b →
      ∃ r ∈ tailRuns, x a = x r.rep ∧ r.dup.isSome)
    (ih_tri : ∀ a b c, a ∈ tail → b ∈ tail → c ∈ tail → a ≠ b → b ≠ c → a ≠ c →
      x a = x b → x b = x c → ∃ r ∈ tailRuns, x a = x r.rep ∧ r.hasThree = true) :
    (∀ a b, a ∈ Scur ++ tail → b ∈ Scur ++ tail → a ≠ b → x a = x b →
      ∃ r ∈ cur :: tailRuns, x a = x r.rep ∧ r.dup.isSome) ∧
    (∀ a b c, a ∈ Scur ++ tail → b ∈ Scur ++ tail → c ∈ Scur ++ tail →
      a ≠ b → b ≠ c → a ≠ c → x a = x b → x b = x c →
      ∃ r ∈ cur :: tailRuns, x a = x r.rep ∧ r.hasThree = true) := by
  refine ⟨fun a b ha hb hab hxab => ?_, fun a b c ha hb hc hab hbc hac hxab hxbc => ?_⟩
  · rcases List.mem_append.mp ha with haS | haR <;>
      rcases List.mem_append.mp hb with hbS | hbR
    · exact ⟨cur, List.mem_cons_self, hinv.val_eq a haS,
        hinv.dup_of_two (two_le_length_of_mem_ne hinv.nodup haS hbS hab)⟩
    · exact absurd (by rw [← hinv.val_eq a haS, hxab]) (ne_of_lt (hlt_all b hbR))
    · exact absurd (by rw [← hinv.val_eq b hbS, ← hxab]) (ne_of_lt (hlt_all a haR))
    · obtain ⟨r, hr, hxr, hdp⟩ := ih_dup a b haR hbR hab hxab
      exact ⟨r, List.mem_cons_of_mem cur hr, hxr, hdp⟩
  · rcases List.mem_append.mp ha with haS | haR
    · have hbS : b ∈ Scur := (List.mem_append.mp hb).resolve_right fun hbR =>
        ne_of_lt (hlt_all b hbR) (by rw [← hinv.val_eq a haS, hxab])
      have hcS : c ∈ Scur := (List.mem_append.mp hc).resolve_right fun hcR =>
        ne_of_lt (hlt_all c hcR) (by rw [← hinv.val_eq a haS, hxab, hxbc])
      exact ⟨cur, List.mem_cons_self, hinv.val_eq a haS,
        hinv.hasThree_iff.mpr (three_le_length_of_mem_ne hinv.nodup haS hbS hcS hab hbc hac)⟩
    · have hbR : b ∈ tail := (List.mem_append.mp hb).resolve_left fun hbS =>
        ne_of_lt (hlt_all a haR) (by rw [← hinv.val_eq b hbS, ← hxab])
      have hcR : c ∈ tail := (List.mem_append.mp hc).resolve_left fun hcS =>
        ne_of_lt (hlt_all a haR) (by rw [← hinv.val_eq c hcS, ← hxbc, ← hxab])
      obtain ⟨r, hr, hxr, htr⟩ := ih_tri a b c haR hbR hcR hab hbc hac hxab hxbc
      exact ⟨r, List.mem_cons_of_mem cur hr, hxr, htr⟩

private lemma compressRunsAux_spec {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : Fin n → G) :
    ∀ (rest : List (Fin n)) (cur : ValueRun n) (Scur : List (Fin n)),
      RunInv x cur Scur →
      (∀ a ∈ Scur, ∀ b ∈ rest, a ≠ b) →
      (rest.Pairwise fun a b => x a ≤ x b) →
      rest.Nodup →
      (∀ b ∈ rest, x cur.rep ≤ x b) →
      let runs := (compressRunsAux cur rest).eval (honestLinearOracle x)
      (runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) ∧
      (∀ r ∈ runs, x cur.rep ≤ x r.rep) ∧
      runs.length ≤ rest.length + 1 ∧
      (∀ r ∈ runs,
        (∀ d, r.dup = some d → d ≠ r.rep ∧ x d = x r.rep) ∧
        (r.hasThree = true → ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          x a = x r.rep ∧ x b = x r.rep ∧ x c = x r.rep)) ∧
      (∀ a ∈ Scur ++ rest, ∃ r ∈ runs, x a = x r.rep) ∧
      (∀ a b, a ∈ Scur ++ rest → b ∈ Scur ++ rest → a ≠ b → x a = x b →
        ∃ r ∈ runs, x a = x r.rep ∧ r.dup.isSome) ∧
      (∀ a b c, a ∈ Scur ++ rest → b ∈ Scur ++ rest → c ∈ Scur ++ rest →
        a ≠ b → b ≠ c → a ≠ c → x a = x b → x b = x c →
        ∃ r ∈ runs, x a = x r.rep ∧ r.hasThree = true) ∧
      (compressRunsAux cur rest).countQueries (honestLinearOracle x) ≤ rest.length := by
  intro rest
  induction rest with
  | nil =>
    intro cur Scur hinv _ _ _ _
    simp only [compressRunsAux, FreeM.eval_pure, FreeM.countQueries_pure, List.length_nil,
      List.append_nil, zero_add, List.pairwise_singleton, true_and, List.mem_singleton,
      exists_eq_left, forall_eq, Nat.zero_le, and_true]
    exact ⟨le_rfl, le_rfl,
      valueRun_valid_of_inv x hinv.nodup hinv.val_eq hinv.dup_spec hinv.hasThree_iff,
      fun a ha => hinv.val_eq a ha,
      fun a b ha hb hab _ => ⟨hinv.val_eq a ha,
        hinv.dup_of_two (two_le_length_of_mem_ne hinv.nodup ha hb hab)⟩,
      fun a b c ha hb hc hab hbc hac _ _ => ⟨hinv.val_eq a ha,
        hinv.hasThree_iff.mpr (three_le_length_of_mem_ne hinv.nodup ha hb hc hab hbc hac)⟩⟩
  | cons i rest ih =>
    intro cur Scur hinv hdisj hpw_r hnd_r hle_r
    have hpw_r' := List.pairwise_cons.mp hpw_r
    have hnd_r' := List.nodup_cons.mp hnd_r
    have hle_i : x cur.rep ≤ x i := hle_r i List.mem_cons_self
    have hi_not_S : i ∉ Scur := fun h => hdisj i h i List.mem_cons_self rfl
    unfold compressRunsAux
    simp only [FreeM.eval_bind, FreeM.countQueries_bind, eval_askM, countQueries_askM,
      LinearQuery.eval_weaken, LinearQuery.eval_sub, LinearQuery.eval_coord]
    rcases eq_or_lt_of_le hle_i with heq | hlt
    · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr heq)]
      dsimp only
      obtain ⟨hr_eq, hinv'⟩ := runInv_push_eq x hinv hi_not_S heq
      set cur' : ValueRun n :=
        match cur.dup with
        | none => { cur with dup := some i }
        | some _ => { cur with hasThree := true }
      have hdisj' : ∀ a ∈ i :: Scur, ∀ b ∈ rest, a ≠ b := fun a ha b hb =>
        (List.mem_cons.mp ha).elim (fun h => fun he => hnd_r'.1 (h ▸ he ▸ hb))
          (fun ha' => hdisj a ha' b (List.mem_cons_of_mem i hb))
      have hle_r' : ∀ b ∈ rest, x cur'.rep ≤ x b := fun b hb =>
        hr_eq ▸ hle_r b (List.mem_cons_of_mem i hb)
      obtain ⟨ih_pw, ih_ge, ih_len, ih_valid, ih_mem, ih_dup, ih_tri, ih_q⟩ :=
        ih cur' (i :: Scur) hinv' hdisj' hpw_r'.2 hnd_r'.2 hle_r'
      have hmem_eq : ∀ z, z ∈ Scur ++ i :: rest → z ∈ (i :: Scur) ++ rest := fun z hz =>
        (List.mem_append.mp hz).elim
          (fun hS => List.mem_append_left rest (List.mem_cons_of_mem i hS))
          (fun hR => (List.mem_cons.mp hR).elim
            (fun h => h ▸ List.mem_append_left rest List.mem_cons_self)
            (List.mem_append_right (i :: Scur)))
      refine ⟨ih_pw, fun r hr => hr_eq ▸ ih_ge r hr,
        by simp only [List.length_cons]; omega, ih_valid,
        fun a ha => ih_mem a (hmem_eq a ha),
        fun a b ha hb => ih_dup a b (hmem_eq a ha) (hmem_eq b hb),
        fun a b c ha hb hc => ih_tri a b c (hmem_eq a ha) (hmem_eq b hb) (hmem_eq c hc),
        by simp only [List.length_cons]; omega⟩
    · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hlt)]
      dsimp only
      simp only [FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      set cur₁ : ValueRun n := { rep := i, dup := none, hasThree := false }
      obtain ⟨ih_pw, ih_ge, ih_len, ih_valid, ih_mem, ih_dup, ih_tri, ih_q⟩ :=
        ih cur₁ [i] (runInv_singleton x i)
          (fun a ha b hb => by rw [List.mem_singleton.mp ha]; exact fun h => hnd_r'.1 (h ▸ hb))
          hpw_r'.2 hnd_r'.2 (fun b hb => hpw_r'.1 b hb)
      have hlt_all : ∀ b ∈ i :: rest, x cur.rep < x b := fun b hb =>
        (List.mem_cons.mp hb).elim (fun h => h ▸ hlt)
          (fun hb' => lt_of_lt_of_le hlt (hpw_r'.1 b hb'))
      have hcur_valid :=
        valueRun_valid_of_inv x hinv.nodup hinv.val_eq hinv.dup_spec hinv.hasThree_iff
      obtain ⟨hdup_flush, htri_flush⟩ := compressRunsAux_flush_dup_tri x hinv hlt_all
        (fun a b ha hb => ih_dup a b (List.singleton_append.symm ▸ ha)
          (List.singleton_append.symm ▸ hb))
        (fun a b c ha hb hc => ih_tri a b c (List.singleton_append.symm ▸ ha)
          (List.singleton_append.symm ▸ hb) (List.singleton_append.symm ▸ hc))
      refine ⟨List.pairwise_cons.mpr ⟨fun r hr => lt_of_lt_of_le hlt (ih_ge r hr), ih_pw⟩,
        fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ le_rfl)
          (fun hr' => le_of_lt (lt_of_lt_of_le hlt (ih_ge r hr'))),
        by simp only [List.length_cons]; omega,
        fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ hcur_valid) (ih_valid r),
        fun a ha => (List.mem_append.mp ha).elim
          (fun haS => ⟨cur, List.mem_cons_self, hinv.val_eq a haS⟩)
          (fun haR => let ⟨r, hr, hxr⟩ := ih_mem a (List.singleton_append.symm ▸ haR)
            ⟨r, List.mem_cons_of_mem cur hr, hxr⟩),
        hdup_flush, htri_flush, by simp only [List.length_cons]; omega⟩

private lemma compressRuns_sorted_spec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    let ord := (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).eval
      (honestLinearOracle x)
    let runs := (compressRuns ord).eval (honestLinearOracle x)
    (runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) ∧
    runs.length ≤ n ∧
    (∀ r ∈ runs,
      (∀ d, r.dup = some d → d ≠ r.rep ∧ x d = x r.rep) ∧
      (r.hasThree = true → ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        x a = x r.rep ∧ x b = x r.rep ∧ x c = x r.rep)) ∧
    (∀ a : Fin n, ∃ r ∈ runs, x a = x r.rep) ∧
    (∀ a b : Fin n, a ≠ b → x a = x b → ∃ r ∈ runs, x a = x r.rep ∧ r.dup.isSome) ∧
    (∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → x a = x b → x b = x c →
      ∃ r ∈ runs, x a = x r.rep ∧ r.hasThree = true) ∧
    (compressRuns ord).countQueries (honestLinearOracle x) ≤ n - 1 := by
  intro ord runs
  obtain ⟨hord_pw, hord_perm⟩ := eval_sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i) x
  have hord_perm' : ord.Perm (List.finRange n) := hord_perm
  have hord_nd : ord.Nodup := hord_perm'.nodup_iff.mpr (List.nodup_finRange n)
  have hord_len : ord.length = n := by rw [hord_perm'.length_eq, List.length_finRange]
  have hord_pw_x : ord.Pairwise fun a b => x a ≤ x b :=
    hord_pw.imp fun h => by simpa only [LinearQuery.eval_coord] using h
  cases hord_eq : ord with
  | nil => rw [hord_eq] at hord_len; simp only [List.length_nil] at hord_len; omega
  | cons i₀ rest =>
    rw [hord_eq] at hord_nd hord_len hord_pw_x hord_perm'
    have hnd' := List.nodup_cons.mp hord_nd
    have hpw' := List.pairwise_cons.mp hord_pw_x
    set cur₀ : ValueRun n := { rep := i₀, dup := none, hasThree := false }
    obtain ⟨h1, _, h2, h3, h4, h5, h6, hq⟩ := compressRunsAux_spec x rest cur₀ [i₀]
      (runInv_singleton x i₀)
      (fun a ha b hb => by rw [List.mem_singleton.mp ha]; exact fun h => hnd'.1 (h ▸ hb))
      hpw'.2 hnd'.2 (fun b hb => hpw'.1 b hb)
    have hmem_all : ∀ a : Fin n, a ∈ [i₀] ++ rest := fun a => by
      simpa only [List.singleton_append] using hord_perm'.symm.subset (List.mem_finRange a)
    simp only [List.length_cons] at hord_len
    dsimp only [runs]
    rw [hord_eq]
    exact ⟨h1, h2.trans (by omega), h3, fun a => h4 a (hmem_all a),
      fun a b => h5 a b (hmem_all a) (hmem_all b),
      fun a b c => h6 a b c (hmem_all a) (hmem_all b) (hmem_all c), hq.trans (by omega)⟩

private lemma realThreeSum4Linear_case3_spec {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hR : 3 ≤ runs.length) (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) :
    let U : Fin runs.length → LinearQuery n 1 := fun i => LinearQuery.coord runs[i.val].rep
    let s := gpBlockSize runs.length
    let g := (runs.length + s - 1) / s
    let prog := gpThreeWaySearch (r := 1) le_rfl (by omega : 0 < runs.length) U U U s
      (le_min (by omega) (le_max_left 1 _)) true (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c))
    (prog.eval (honestLinearOracle x) = true ↔
      ∃ a b c : Fin runs.length, (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
        x runs[a.val].rep + x runs[b.val].rep + x runs[c.val].rep = 0) ∧
    prog.countQueries (honestLinearOracle x) ≤
      2 * n * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        runs.length * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)) := by
  intro U s g prog
  have hU_st : ∀ i j : Fin runs.length, i < j → (U i).eval x < (U j).eval x := fun i j hij => by
    simp only [U, LinearQuery.eval_coord]
    exact List.pairwise_iff_getElem.mp hruns_pw i.val j.val i.isLt j.isLt hij
  have hU_mono : ∀ i j : Fin runs.length, i ≤ j → (U i).eval x ≤ (U j).eval x := fun i j hij =>
    (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hU_st i j h))
  obtain ⟨hev, hq⟩ := gpThreeWaySearch_spec (r := 1) le_rfl (by omega : 0 < runs.length)
    U U U Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
    (fun _ _ h => absurd (Finset.mem_univ _) h) s (le_min (by omega) (le_max_left 1 _)) true
    (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c)) x hU_mono hU_mono
    (fun _ => ⟨hU_st, hU_st⟩) (fun h => absurd h.symm Bool.false_ne_true)
  refine ⟨by simpa only [decide_eq_true_eq, U, LinearQuery.eval_coord] using hev,
    by simpa only [Finset.card_univ, Fintype.card_fin, ↓reduceIte] using hq⟩

/-- Check Case 2 (`a, a, -2a` with `a ≠ 0` and multiplicity `≥ 2`) across all runs. -/
private def checkDupRuns {n : ℕ} (allRuns : List (ValueRun n)) :
    List (ValueRun n) → FreeM (LinearSignQuery n 4) Bool
  | [] => pure false
  | r :: rest =>
    match r.dup with
    | none => checkDupRuns allRuns rest
    | some d => do
      let found ← searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns
      if found then return true else checkDupRuns allRuns rest

private lemma checkDupRuns_spec {n : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (x : Fin n → G) (allRuns : List (ValueRun n))
    (hsorted : allRuns.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep) :
    ∀ (sub : List (ValueRun n)),
      ((checkDupRuns allRuns sub).eval (honestLinearOracle x) = true ↔
        ∃ r ∈ sub, ∃ d, r.dup = some d ∧ ∃ q ∈ allRuns,
          q.rep ≠ r.rep ∧ x q.rep + (x r.rep + x d) = 0) ∧
      (checkDupRuns allRuns sub).countQueries (honestLinearOracle x) ≤
        sub.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := by
  have hle_pw : allRuns.Pairwise fun r₁ r₂ =>
      (LinearQuery.coord r₁.rep).eval x ≤ (LinearQuery.coord r₂.rep).eval x :=
    hsorted.imp fun h => le_of_lt (by simpa only [LinearQuery.eval_coord] using h)
  intro sub
  induction sub with
  | nil =>
    simp only [checkDupRuns, FreeM.eval_pure, FreeM.countQueries_pure, Bool.false_eq_true,
      List.not_mem_nil, false_and, exists_false, List.length_nil, zero_mul, le_refl, and_self]
  | cons r rest ih =>
    unfold checkDupRuns
    cases hd : r.dup with
    | none =>
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [ih.1]
        constructor
        · rintro ⟨r', hr', d, hd', hq⟩
          exact ⟨r', List.mem_cons_of_mem r hr', d, hd', hq⟩
        · rintro ⟨r', hr', d, hd', hq⟩
          rcases List.mem_cons.mp hr' with rfl | hr''
          · rw [hd] at hd'; cases hd'
          · exact ⟨r', hr'', d, hd', hq⟩
      · calc (checkDupRuns allRuns rest).countQueries (honestLinearOracle x)
            ≤ rest.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := ih.2
          _ ≤ (r :: rest).length *
              (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) :=
            Nat.mul_le_mul_right _ (by simp only [List.length_cons]; omega)
    | some d =>
      dsimp only
      rw [FreeM.eval_bind, FreeM.countQueries_bind]
      have hsf_ev := eval_searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns x hle_pw
      have hsf_q := countQueries_searchSortedFiltered_le (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns x
      set sProg := searchSortedFiltered (by decide : 1 + (1 + 1) ≤ 4)
        (fun q : ValueRun n => LinearQuery.coord q.rep)
        ((LinearQuery.coord r.rep).add (LinearQuery.coord d))
        (fun q => decide (q.rep ≠ r.rep)) allRuns
      by_cases hf : sProg.eval (honestLinearOracle x) = true
      · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
        obtain ⟨q, hq, hne, hsum⟩ := hsf_ev.mp hf
        simp only [decide_eq_true_eq, LinearQuery.eval_coord, LinearQuery.eval_add] at hne hsum
        refine ⟨⟨r, List.mem_cons_self, d, hd, q, hq, hne, hsum⟩, ?_⟩
        have hlen1 : 1 ≤ (r :: rest).length := by simp only [List.length_cons]; omega
        have h1 := Nat.mul_le_mul_right
          (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) hlen1
        rw [one_mul] at h1
        omega
      · have hf' : sProg.eval (honestLinearOracle x) = false := Bool.eq_false_iff.mpr hf
        simp only [hf', Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [ih.1]
          constructor
          · rintro ⟨r', hr', d', hd', hq⟩
            exact ⟨r', List.mem_cons_of_mem r hr', d', hd', hq⟩
          · rintro ⟨r', hr', d', hd', q, hq, hne, hsum⟩
            rcases List.mem_cons.mp hr' with rfl | hr''
            · rw [hd] at hd'
              have hdeq : d = d' := Option.some.inj hd'
              subst hdeq
              have htrue : sProg.eval (honestLinearOracle x) = true := hsf_ev.mpr
                ⟨q, hq, decide_eq_true hne, by
                  simpa only [LinearQuery.eval_coord, LinearQuery.eval_add] using hsum⟩
              exact absurd htrue hf
            · exact ⟨r', hr'', d', hd', q, hq, hne, hsum⟩
        · have hmul : (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) +
              rest.length * (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) =
              (r :: rest).length *
                (if 0 < allRuns.length then Nat.log 2 allRuns.length + 2 else 0) := by
            simp only [List.length_cons]
            rw [Nat.add_mul, one_mul, add_comm]
          omega

/-- Deterministic 4-linear decision tree for distinct-position Real 3SUM (`HasDistinctThreeSum`)
and unrestricted-universe integer 3SUM (`Cslib.Algorithms.ThreeSum.HasSolution`). -/
noncomputable def realThreeSum4Linear (n : ℕ) : FreeM (LinearSignQuery n 4) Bool :=
  if hn : 3 ≤ n then do
    let fX : Fin n → LinearQuery n 1 := fun i => LinearQuery.coord i
    let ord ← weakenLinear (by decide : 1 + 1 ≤ 4) (sortIndicesByLinear fX)
    let runs ← compressRuns ord
    let hasZeroTriple ← searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep)
      (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs
    if hasZeroTriple then
      return true
    else do
      let hasDupTriple ← checkDupRuns runs runs
      if hasDupTriple then
        return true
      else if hR : 3 ≤ runs.length then
        let U : Fin runs.length → LinearQuery n 1 := fun i => LinearQuery.coord runs[i.val].rep
        let s := gpBlockSize runs.length
        have hs : 1 ≤ s := le_min (by omega) (le_max_left 1 _)
        gpThreeWaySearch (r := 1) le_rfl (by omega : 0 < runs.length) U U U s hs true
          (fun a b c => decide (a ≠ b ∧ b ≠ c ∧ a ≠ c))
      else
        return false
  else
    pure false

private lemma distinctThreeSum_case3_iff {n : ℕ} (x : Fin n → ℝ) (runs : List (ValueRun n))
    (hruns_pw : runs.Pairwise fun r₁ r₂ => x r₁.rep < x r₂.rep)
    (hruns_mem : ∀ a : Fin n, ∃ r ∈ runs, x a = x r.rep)
    (hno_same_val : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      x i + x j + x k = 0 → x i ≠ x j ∧ x j ≠ x k ∧ x i ≠ x k) :
    (∃ a b c : Fin runs.length, (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧
      x runs[a.val].rep + x runs[b.val].rep + x runs[c.val].rep = 0) ↔
      HasDistinctThreeSum x := by
  constructor
  · rintro ⟨a, b, c, hgd, hsum⟩
    have hinj : ∀ u v : Fin runs.length, u ≠ v → runs[u.val].rep ≠ runs[v.val].rep :=
      fun u v huv heq => (lt_or_gt_of_ne huv).elim
        (fun hlt => ne_of_lt (List.pairwise_iff_getElem.mp hruns_pw u.val v.val u.isLt
          v.isLt hlt) (congrArg x heq))
        (fun hgt => ne_of_gt (List.pairwise_iff_getElem.mp hruns_pw v.val u.val v.isLt
          u.isLt hgt) (congrArg x heq))
    exact ⟨runs[a.val].rep, runs[b.val].rep, runs[c.val].rep,
      hinj a b hgd.1, hinj b c hgd.2.1, hinj a c hgd.2.2, hsum⟩
  · rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
    obtain ⟨hxij, hxjk, hxik⟩ := hno_same_val i j k hij hjk hik hsum
    obtain ⟨ri, hri, hxi⟩ := hruns_mem i
    obtain ⟨rj, hrj, hxj⟩ := hruns_mem j
    obtain ⟨rk, hrk, hxk⟩ := hruns_mem k
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hri
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hrj
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hrk
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩,
      ⟨fun h => hxij (by obtain rfl : a = b := congrArg Fin.val h; rw [hxi, hxj]),
       fun h => hxjk (by obtain rfl : b = c := congrArg Fin.val h; rw [hxj, hxk]),
       fun h => hxik (by obtain rfl : a = c := congrArg Fin.val h; rw [hxi, hxk])⟩,
      by linarith⟩

/-- Correctness of the 4-linear decision tree for distinct-position Real 3SUM. -/
theorem eval_realThreeSum4Linear (n : ℕ) (x : Fin n → ℝ) :
    (realThreeSum4Linear n).eval (honestLinearOracle x) = true ↔ HasDistinctThreeSum x := by
  unfold realThreeSum4Linear
  by_cases hn : 3 ≤ n
  · simp only [hn, ↓reduceDIte, FreeM.eval_bind, eval_weakenLinear]
    set fX : Fin n → LinearQuery n 1 := fun i => LinearQuery.coord i
    set ord := (sortIndicesByLinear fX).eval (honestLinearOracle x)
    set runs := (compressRuns ord).eval (honestLinearOracle x)
    obtain ⟨hruns_pw, hruns_len, hruns_valid, hruns_mem, hruns_dup, hruns_tri, _⟩ :=
      compressRuns_sorted_spec (by omega) x
    have hruns_le : runs.Pairwise fun r₁ r₂ =>
        (LinearQuery.coord r₁.rep).eval x ≤ (LinearQuery.coord r₂.rep).eval x :=
      hruns_pw.imp fun h => le_of_lt (by simpa only [LinearQuery.eval_coord] using h)
    have hzero_ev := eval_searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs x hruns_le
    set pZero := searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs
    by_cases hz : pZero.eval (honestLinearOracle x) = true
    · simp only [hz, ↓reduceIte, FreeM.eval_pure, true_iff]
      obtain ⟨r, hr, htr, hxr0⟩ := hzero_ev.mp hz
      simp only [LinearQuery.eval_coord, LinearQuery.eval_zero, add_zero] at hxr0
      obtain ⟨a, b, c, hab, hbc, hac, hxa, hxb, hxc⟩ := (hruns_valid r hr).2 htr
      exact ⟨a, b, c, hab, hbc, hac, by linarith⟩
    · simp only [Bool.eq_false_iff.mpr hz, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind]
      have hdup_ev := (checkDupRuns_spec x runs hruns_pw runs).1
      set pDup := checkDupRuns runs runs
      by_cases hd : pDup.eval (honestLinearOracle x) = true
      · simp only [hd, ↓reduceIte, FreeM.eval_pure, true_iff]
        obtain ⟨r, hr, d, hdp, q, hq, hne, hsum⟩ := hdup_ev.mp hd
        obtain ⟨hdne, hxd⟩ := (hruns_valid r hr).1 d hdp
        have hq_ne_d : q.rep ≠ d := by
          intro heq
          have hxrq : x q.rep = x r.rep := by rw [heq, hxd]
          obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.mp hq
          obtain ⟨ir, hir, rfl⟩ := List.mem_iff_getElem.mp hr
          rcases lt_trichotomy iq ir with hlt | rfl | hgt
          · exact ne_of_lt (List.pairwise_iff_getElem.mp hruns_pw iq ir hiq hir hlt) hxrq
          · exact hne rfl
          · exact ne_of_gt (List.pairwise_iff_getElem.mp hruns_pw ir iq hir hiq hgt) hxrq
        exact ⟨r.rep, d, q.rep, hdne.symm, hq_ne_d.symm, hne.symm, by linarith⟩
      · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte]
        have hno_same_val : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
            x i + x j + x k = 0 → x i ≠ x j ∧ x j ≠ x k ∧ x i ≠ x k := by
          have hpair_ne : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
              x a + x b + x c = 0 → x a ≠ x b := by
            intro a b c hab hbc hac hsum hxab
            by_cases hxbc : x b = x c
            · obtain ⟨r, hr, hxr, htr⟩ := hruns_tri a b c hab hbc hac hxab hxbc
              exact hz (hzero_ev.mpr ⟨r, hr, htr, by
                simp only [LinearQuery.eval_coord, LinearQuery.eval_zero, add_zero]
                linarith⟩)
            · obtain ⟨r, hr, hxr, hdp⟩ := hruns_dup a b hab hxab
              obtain ⟨d, hdeq⟩ := Option.isSome_iff_exists.mp hdp
              obtain ⟨_, hxd⟩ := (hruns_valid r hr).1 d hdeq
              obtain ⟨q, hq, hxq⟩ := hruns_mem c
              have hqne : q.rep ≠ r.rep := fun h => hxbc (by rw [← hxab, hxr, ← h, ← hxq])
              exact hd (hdup_ev.mpr ⟨r, hr, d, hdeq, q, hq, hqne, by linarith⟩)
          intro i j k hij hjk hik hsum
          exact ⟨hpair_ne i j k hij hjk hik hsum,
            hpair_ne j k i hjk hik.symm hij.symm (by linarith),
            hpair_ne i k j hik hjk.symm hij (by linarith)⟩
        by_cases hR : 3 ≤ runs.length
        · simp only [hR, ↓reduceDIte]
          exact (realThreeSum4Linear_case3_spec x runs hR hruns_pw).1.trans
            (distinctThreeSum_case3_iff x runs hruns_pw hruns_mem hno_same_val)
        · simp only [hR, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff]
          rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
          obtain ⟨hxij, hxjk, hxik⟩ := hno_same_val i j k hij hjk hik hsum
          obtain ⟨ri, hri, hxi⟩ := hruns_mem i
          obtain ⟨rj, hrj, hxj⟩ := hruns_mem j
          obtain ⟨rk, hrk, hxk⟩ := hruns_mem k
          have hne_ij : ri ≠ rj := fun h => hxij (by rw [hxi, hxj, h])
          have hne_jk : rj ≠ rk := fun h => hxjk (by rw [hxj, hxk, h])
          have hne_ik : ri ≠ rk := fun h => hxik (by rw [hxi, hxk, h])
          have hri' : ri ∈ runs.toFinset := List.mem_toFinset.mpr hri
          have hrj' : rj ∈ runs.toFinset := List.mem_toFinset.mpr hrj
          have hrk' : rk ∈ runs.toFinset := List.mem_toFinset.mpr hrk
          have hle := List.toFinset_card_le runs
          have h3 : 3 ≤ runs.toFinset.card := by finset_card
          omega
  · simp only [hn, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasDistinctThreeSum, not_exists]
    rintro i j k ⟨hij, hjk, hik, _⟩
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have h1 : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have h2 : j.val ≠ k.val := Fin.val_ne_of_ne hjk
    have h3 : i.val ≠ k.val := Fin.val_ne_of_ne hik
    omega

/-- Correctness of the 4-linear decision tree for unrestricted-universe integer 3SUM
(`Cslib.Algorithms.ThreeSum.HasSolution`). -/
theorem eval_realThreeSum4Linear_int (n : ℕ) (x : Fin n → ℤ) :
    (realThreeSum4Linear n).eval (honestLinearOracle fun i => (x i : ℝ)) = true ↔
      Cslib.Algorithms.ThreeSum.HasSolution x :=
  (eval_realThreeSum4Linear n (fun i => (x i : ℝ))).trans
    (hasSolution_iff_hasDistinctThreeSum_real x).symm

private lemma linear_nlog_bound_real_le {n a b c : ℕ} (hn : 3 ≤ n)
    (hlarge : ((a : ℝ) + (b : ℝ) / 5) * (27 / 40 : ℝ) ≤ (c : ℝ))
    (hsmall : ∀ m : ℕ, 3 ≤ m → m < 16 →
      (a * m * (if m < 6 then 3 else if m < 14 then 4 else 5) + b * m) ^ 2 ≤ 2 * c ^ 2 * m ^ 3) :
    ((a * n * logParam n + b * n : ℕ) : ℝ) ≤
      (c : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  by_cases h16 : 16 ≤ n
  · have hL5 : (5 : ℝ) ≤ (logParam n : ℝ) := by exact_mod_cast five_le_logParam h16
    have hnL := mul_logParam_le_logb h16
    have hbn : (b : ℝ) * (n : ℝ) ≤ ((b : ℝ) / 5) * ((n : ℝ) * (logParam n : ℝ)) := by
      have hbn_nn : (0 : ℝ) ≤ (b : ℝ) * (n : ℝ) := by positivity
      nlinarith
    have hnn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
      positivity
    have hcast : ((a * n * logParam n + b * n : ℕ) : ℝ) =
        (a : ℝ) * ((n : ℝ) * (logParam n : ℝ)) + (b : ℝ) * (n : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul]; ring
    rw [hcast]
    nlinarith
  · obtain ⟨hL_le, _, _, _⟩ := small_gp_bounds (by omega) (by omega : n < 16)
    have hub : a * n * logParam n + b * n ≤
        a * n * (if n < 6 then 3 else if n < 14 then 4 else 5) + b * n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (a * n) hL_le) _
    exact real_le_of_sq_nat_le (c := c) (by omega)
      ((Nat.pow_le_pow_left hub 2).trans (hsmall n hn (by omega)))

private lemma distinctThreeSum_prefix_real_le {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n * logParam n + 3 * n : ℕ) : ℝ) ≤
      5 * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  simpa only [Nat.cast_ofNat] using linear_nlog_bound_real_le (a := 2) (b := 3) (c := 5) hn
    (by norm_num) fun m hm h16 => by split_ifs <;> nlinarith

private lemma distinctThreeSum_case3_term1_real_le {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n * (2 * logParam n + 1) : ℕ) : ℝ) ≤
      6 * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have heq : 2 * n * (2 * logParam n + 1) = 4 * n * logParam n + 2 * n := by ring
  rw [heq]
  simpa only [Nat.cast_ofNat] using linear_nlog_bound_real_le (a := 4) (b := 2) (c := 6) hn
    (by norm_num) fun m hm h16 => by split_ifs <;> nlinarith

private lemma distinctThreeSum_case3_term2_real_le {R : ℕ} (hR : 3 ≤ R) :
    let s := gpBlockSize R
    let g := (R + s - 1) / s
    ((2 * (g * (s * (s - 1)) - 1) + R * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)) : ℕ) : ℝ) ≤
      13 * ((R : ℝ) * Real.sqrt (R : ℝ)) * Real.sqrt (Real.logb 2 ((R + 2 : ℕ) : ℝ)) := by
  intro s g
  by_cases h16 : 16 ≤ R
  · set LR := logParam R
    set XR := (R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (LR : ℝ)
    obtain ⟨hm_r, _, _, hstair_r, _⟩ := gp_large_terms h16
    have hsum : ((2 * (g * (s * (s - 1)) - 1) +
          R * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)) : ℕ) : ℝ) ≤ 11 * XR := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact gp_X_to_logb h16 hsum (by norm_num) (by norm_num)
  · have hsq : (2 * (g * (s * (s - 1)) - 1) +
        R * ((2 * g - 1) * (Nat.log 2 (s * s) + 3))) ^ 2 ≤ 2 * 13 ^ 2 * R ^ 3 :=
      (small_gp_concrete (by omega) (by omega)).2.1
    simpa only [Nat.cast_ofNat] using real_le_of_sq_nat_le (c := 13) (by omega) hsq

private lemma clog_gpBlock_le {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) :
    let s := gpBlockSize R
    let g := (R + s - 1) / s
    Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * logParam n + 1 := by
  intro s g
  have hs_le_R : s ≤ R := min_le_left _ _
  have hs_pos : 1 ≤ s := le_min hR (le_max_left 1 _)
  have hgs_le : g * s ≤ R + s := ceil_div_mul_le hs_pos
  have hmR : g * (s * (s - 1)) ≤ 2 * n * n := by
    rw [show g * (s * (s - 1)) = (g * s) * (s - 1) by ring]
    calc (g * s) * (s - 1) ≤ (R + s) * s := Nat.mul_le_mul hgs_le (by omega)
      _ ≤ (n + n) * n := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * n * n := by ring
  have h1 : n + 2 < 2 ^ logParam n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
  calc g * (s * (s - 1)) + 1 ≤ 2 * n * n + 1 := by omega
    _ ≤ 2 * ((n + 2) * (n + 2)) := by nlinarith
    _ ≤ 2 * (2 ^ logParam n * 2 ^ logParam n) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (le_of_lt h1) (le_of_lt h1))
    _ = 2 ^ (2 * logParam n + 1) := by rw [← pow_add, ← two_mul, ← pow_succ']

private lemma distinctThreeSum_prefix_nat_le {n : ℕ} (hn3 : 3 ≤ n) :
    n * Nat.clog 2 n + (n - 1) + (Nat.log 2 n + 2) + n * (Nat.log 2 n + 2) ≤
      2 * n * logParam n + 3 * n := by
  have hclog_n : Nat.clog 2 n ≤ logParam n :=
    (Nat.clog_mono_right 2 (by omega : n ≤ n + 1)).trans (clog_le_logParam n)
  have hlog_n : Nat.log 2 n + 1 ≤ logParam n := by
    unfold logParam
    have := Nat.log_mono_right (b := 2) (by omega : n ≤ n + 2)
    omega
  have h1 : n * Nat.clog 2 n ≤ n * logParam n := Nat.mul_le_mul_left n hclog_n
  have h2 : n * (Nat.log 2 n + 2) ≤ n * logParam n + n := by
    have hmul := Nat.mul_le_mul_left n hlog_n
    have hexp : n * (Nat.log 2 n + 2) = n * (Nat.log 2 n + 1) + n := by ring
    omega
  have h3 : Nat.log 2 n + 2 ≤ n + 1 := by
    have hlog_le : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (b := 2) (by omega)
    by_cases h16 : 16 ≤ n
    · have := three_mul_logParam_le h16
      unfold logParam at this
      omega
    · obtain ⟨hL_le, _, _, _⟩ := small_gp_bounds (n := n) (by omega) (by omega)
      unfold logParam at hL_le
      split_ifs at hL_le <;> omega
  have h4 : 2 * n * logParam n = n * logParam n + n * logParam n := by ring
  omega

private lemma distinctThreeSum_countQueries_nat_le {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → ℝ) :
    let ord := (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).eval
      (honestLinearOracle x)
    let R := ((compressRuns ord).eval (honestLinearOracle x)).length
    R ≤ n ∧
    (realThreeSum4Linear n).countQueries (honestLinearOracle x) ≤
      (2 * n * logParam n + 3 * n) +
      (if 3 ≤ R then
        let s := gpBlockSize R
        let g := (R + s - 1) / s
        2 * n * (2 * logParam n + 1) +
        (2 * (g * (s * (s - 1)) - 1) + R * ((2 * g - 1) * (Nat.log 2 (s * s) + 3)))
      else 0) := by
  intro ord R
  unfold realThreeSum4Linear
  simp only [hn3, ↓reduceDIte, FreeM.countQueries_bind, eval_weakenLinear,
    countQueries_weakenLinear]
  set runs := (compressRuns ord).eval (honestLinearOracle x)
  obtain ⟨hruns_pw, hruns_len, _, _, _, _, hruns_q⟩ := compressRuns_sorted_spec (by omega) x
  have hq_sort := countQueries_sortIndicesByLinear_le (fun i : Fin n => LinearQuery.coord i) x
  have hq_zero := countQueries_searchSortedFiltered_le (by decide : 1 + 0 ≤ 4)
    (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0) (fun r => r.hasThree)
    runs x
  have hq_dup := (checkDupRuns_spec x runs hruns_pw runs).2
  have hlog_r : Nat.log 2 runs.length ≤ Nat.log 2 n := Nat.log_mono_right (b := 2) hruns_len
  have hq_zero' : (searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs).countQueries (honestLinearOracle x) ≤ Nat.log 2 n + 2 := by
    split_ifs at hq_zero <;> omega
  have hq_dup' : (checkDupRuns runs runs).countQueries (honestLinearOracle x) ≤
      n * (Nat.log 2 n + 2) :=
    hq_dup.trans (Nat.mul_le_mul hruns_len (by split_ifs <;> omega))
  have hpref := distinctThreeSum_prefix_nat_le hn3
  have hruns_q' : (compressRuns ord).countQueries (honestLinearOracle x) ≤ n - 1 := hruns_q
  refine ⟨hruns_len, ?_⟩
  by_cases hz : (searchSortedFiltered (by decide : 1 + 0 ≤ 4)
      (fun r : ValueRun n => LinearQuery.coord r.rep) (LinearQuery.zero n 0)
      (fun r => r.hasThree) runs).eval (honestLinearOracle x) = true
  · rw [ite_eq_left hz, FreeM.countQueries_pure]
    change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
      ((compressRuns ord).countQueries _ + _) ≤ _
    omega
  · rw [ite_eq_right hz, FreeM.countQueries_bind]
    by_cases hd : (checkDupRuns runs runs).eval (honestLinearOracle x) = true
    · rw [ite_eq_left hd, FreeM.countQueries_pure, add_zero]
      change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
        ((compressRuns ord).countQueries _ + _) ≤ _
      omega
    · rw [ite_eq_right hd]
      by_cases hR : 3 ≤ R
      · have hR' : 3 ≤ runs.length := hR
        rw [dite_eq_left hR', ite_eq_left hR]
        have hcase3 := (realThreeSum4Linear_case3_spec x runs hR' hruns_pw).2
        have hclog_mR := clog_gpBlock_le (R := runs.length) (by omega) hruns_len
        have hm1 : 2 * n * Nat.clog 2
            ((runs.length + gpBlockSize runs.length - 1) / gpBlockSize runs.length *
              (gpBlockSize runs.length * (gpBlockSize runs.length - 1)) + 1) ≤
            2 * n * (2 * logParam n + 1) := Nat.mul_le_mul_left (2 * n) hclog_mR
        change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
          ((compressRuns ord).countQueries _ + _) ≤
          (2 * n * logParam n + 3 * n) +
          (2 * n * (2 * logParam n + 1) +
            (2 * ((runs.length + gpBlockSize runs.length - 1) / gpBlockSize runs.length *
              (gpBlockSize runs.length * (gpBlockSize runs.length - 1)) - 1) +
            runs.length * ((2 * ((runs.length + gpBlockSize runs.length - 1) /
              gpBlockSize runs.length) - 1) *
              (Nat.log 2 (gpBlockSize runs.length * gpBlockSize runs.length) + 3))))
        omega
      · have hR' : ¬ (3 ≤ runs.length) := hR
        rw [dite_eq_right hR', ite_eq_right hR, FreeM.countQueries_pure, add_zero, add_zero]
        change (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).countQueries _ +
          ((compressRuns ord).countQueries _ + _) ≤ _
        omega

/-- Subquadratic query bound for 4-linear distinct-position Real 3SUM:
at most `24 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeSum4Linear_le {n : ℕ} (x : Fin n → ℝ) :
    ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
      24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  by_cases hn3 : 3 ≤ n
  · obtain ⟨hRn, htot_nat⟩ := distinctThreeSum_countQueries_nat_le hn3 x
    set ord := (sortIndicesByLinear (fun i : Fin n => LinearQuery.coord i)).eval
      (honestLinearOracle x)
    set R := ((compressRuns ord).eval (honestLinearOracle x)).length
    have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]
    rw [hcast, real_rpow_three_halves]
    have hpref_r := distinctThreeSum_prefix_real_le hn3
    have hnn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) :=
      by positivity
    by_cases hR3 : 3 ≤ R
    · simp only [hR3, ↓reduceIte] at htot_nat
      have htot_r : ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
          ((2 * n * logParam n + 3 * n : ℕ) : ℝ) +
          ((2 * n * (2 * logParam n + 1) : ℕ) : ℝ) +
          ((2 * ((R + gpBlockSize R - 1) / gpBlockSize R *
            (gpBlockSize R * (gpBlockSize R - 1)) - 1) +
            R * ((2 * ((R + gpBlockSize R - 1) / gpBlockSize R) - 1) *
              (Nat.log 2 (gpBlockSize R * gpBlockSize R) + 3)) : ℕ) : ℝ) := by
        have hc := (Nat.cast_le (α := ℝ)).mpr htot_nat
        simpa only [Nat.cast_add, add_assoc] using hc
      have ht1 := distinctThreeSum_case3_term1_real_le hn3
      have ht2 := distinctThreeSum_case3_term2_real_le hR3
      have hmonoR : (R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt (Real.logb 2 ((R + 2 : ℕ) : ℝ)) ≤
          (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
        have hRn' : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hRn
        have hlog : Real.logb 2 ((R + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (Nat.cast_le.mpr (by omega : R + 2 ≤ n + 2))
        exact mul_le_mul (mul_le_mul hRn' (Real.sqrt_le_sqrt hRn') (Real.sqrt_nonneg _)
          (Nat.cast_nonneg n)) (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _) (by positivity)
      linarith
    · simp only [hR3, ↓reduceIte, add_zero] at htot_nat
      have htot_r : ((realThreeSum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
          ((2 * n * logParam n + 3 * n : ℕ) : ℝ) := Nat.cast_le.mpr htot_nat
      linarith
  · unfold realThreeSum4Linear
    simp only [hn3, ↓reduceDIte, FreeM.countQueries_pure, Nat.cast_zero]
    have := one_le_sqrt_logb_add_two n
    positivity

/-! ### Section 7: 4-Linear Decision Trees for Real & Integer Convolution-3SUM -/

/-- Three-array Convolution-3SUM predicate: there exist `i, j : Fin n` with `i + j < n` and
`A i + B j = C (i + j)`. -/
@[expose] def HasThreeArrayConvolution {n : ℕ} {G : Type*} [AddCommMonoid G]
    (A B C : Fin n → G) : Prop :=
  ∃ i j : Fin n, ∃ h : i.val + j.val < n, A i + B j = C ⟨i.val + j.val, h⟩

/-- One-array Convolution-3SUM predicate on `Fin n → G`. -/
@[expose] def HasRealConvolution {n : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin n → G) : Prop :=
  HasThreeArrayConvolution x x x

/-- Equivalence between `Cslib.Algorithms.ThreeSum.Convolution` on `ℕ → ℤ` and
`HasRealConvolution` on `Fin n → ℝ`. -/
theorem convolution_iff_hasRealConvolution (n : ℕ) (x : ℕ → ℤ) :
    Cslib.Algorithms.ThreeSum.Convolution n x ↔
      HasRealConvolution (fun i : Fin n => (x i.val : ℝ)) := by
  unfold Cslib.Algorithms.ThreeSum.Convolution HasRealConvolution HasThreeArrayConvolution
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, ?_⟩
    have h := congrArg (Int.cast (R := ℝ)) hsum
    simpa only [Int.cast_add] using h
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨i.val, j.val, hij, ?_⟩
    refine Int.cast_injective (α := ℝ) ?_
    simpa only [Int.cast_add] using hsum

/-- Anti-diagonal index pairs in block `(p, q)` summing to `k`. -/
private def antiDiagPairs (n s : ℕ) {g : ℕ} (p q : Fin g) (k : ℕ) : List (BlockPair n) :=
  (blockPairList n s p q).filter fun pr => decide (pr.leftIdx.val + pr.rightIdx.val = k)

private lemma mem_antiDiagPairs {n g s : ℕ} {p q : Fin g} {k : ℕ} {pr : BlockPair n} :
    pr ∈ antiDiagPairs n s p q k ↔
      pr ∈ blockPairList n s p q ∧ pr.leftIdx.val + pr.rightIdx.val = k := by
  simp only [antiDiagPairs, List.mem_filter, decide_eq_true_eq]

private lemma length_antiDiagPairs_le {n g s : ℕ} (p q : Fin g) (k : ℕ) :
    (antiDiagPairs n s p q k).length ≤ s := by
  have hnd_blk : (blockPairList n s p q).Nodup := by
    unfold blockPairList
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => List.Nodup.map (fun _ _ h => BlockPair.mk.inj h |>.2)
        (List.Nodup.filter _ (List.nodup_finRange n)), ?_⟩
    refine (List.Nodup.filter _ (List.nodup_finRange n)).imp ?_
    intro a b hab
    refine List.disjoint_left.mpr fun pr hpa hpb => ?_
    simp only [List.mem_map] at hpa hpb
    obtain ⟨_, _, rfl⟩ := hpa
    obtain ⟨_, _, heq⟩ := hpb
    exact hab (BlockPair.mk.inj heq).1.symm
  have hnd : (antiDiagPairs n s p q k).Nodup := List.Nodup.filter _ hnd_blk
  rw [← List.toFinset_card_of_nodup hnd]
  have hinj : Set.InjOn (fun pr : BlockPair n => pr.leftIdx.val)
      (antiDiagPairs n s p q k).toFinset := by
    intro a ha b hb heq
    have ha' := mem_antiDiagPairs.mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
    have hb' := mem_antiDiagPairs.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hb))
    cases a with
    | mk aL aR =>
      cases b with
      | mk bL bR =>
        dsimp only at heq ha' hb'
        have hL : aL = bL := Fin.ext heq
        have hR : aR = bR := Fin.ext (by omega)
        rw [hL, hR]
  have hsub : ((antiDiagPairs n s p q k).toFinset.image fun pr => pr.leftIdx.val) ⊆
      Finset.Ico (p.val * s) ((p.val + 1) * s) := by
    intro m hm
    obtain ⟨pr, hpr, rfl⟩ := Finset.mem_image.mp hm
    have h1 := mem_blockPairList.mp (mem_antiDiagPairs.mp (List.mem_toFinset.mp hpr)).1
    exact Finset.mem_Ico.mpr h1.1
  have hico : (Finset.Ico (p.val * s) ((p.val + 1) * s)).card ≤ s := by
    rw [Nat.card_Ico, Nat.add_mul, one_mul]; omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans hico

/-- On an anti-diagonal `i + j = k`, `blockSumCmp` respects true sums `U i + V j` WITHOUT
requiring `U` or `V` to be sorted. -/
private lemma blockSumCmp_respects_antiDiag {n_vars n g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hn : 0 < n)
    (U V : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hn U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (p q : Fin g) (k : ℕ) {a b : BlockPair n}
    (ha : a ∈ antiDiagPairs n s p q k) (hb : b ∈ antiDiagPairs n s p q k) :
    let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
    (blockSumCmp sortedEntries p q a b = true →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x) ∧
    (blockSumCmp sortedEntries p q a b = false →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) := by
  obtain ⟨ha_blk, ha_sum⟩ := mem_antiDiagPairs.mp ha
  obtain ⟨hb_blk, hb_sum⟩ := mem_antiDiagPairs.mp hb
  exact blockSumCmp_respects_of_dom hn U V x sortedD hpw hperm p q ha_blk hb_blk
    (fun hL hR => by rw [Fin.ext (by omega : a.leftIdx.val = b.leftIdx.val),
      Fin.ext (by omega : a.rightIdx.val = b.rightIdx.val)])
    (fun hL hR => by rw [Fin.ext (by omega : b.leftIdx.val = a.leftIdx.val),
      Fin.ext (by omega : b.rightIdx.val = a.rightIdx.val)])

/-- Inner block-pair loop for Convolution-3SUM at fixed target index `k` with `t = k / s`:
tests anti-diagonal `(p, t - p)` and (when `p < t`) `(p, t - 1 - p)` for `p` up to `t`. -/
private def convBlockLoop {n_vars n g : ℕ} (s : ℕ)
    (U V : Fin n → LinearQuery n_vars 1) (target : LinearQuery n_vars 1)
    (sortedEntries : List (DiffEntry g s)) (k t : ℕ) (ht : t < g) (p : ℕ) :
    FreeM (LinearSignQuery n_vars 4) Bool :=
  if hp : p ≤ t then do
    let pF : Fin g := ⟨p, by omega⟩
    let q1 : Fin g := ⟨t - p, by omega⟩
    let key : BlockPair n → LinearQuery n_vars 2 := fun pr => (U pr.leftIdx).add (V pr.rightIdx)
    let diag1 := pureMergeSort (blockSumCmp sortedEntries pF q1) (antiDiagPairs n s pF q1 k)
    let f1 ← ternarySearchSorted (by decide : 2 + 1 ≤ 4) key target.neg diag1
    if f1 then
      return true
    else if hpt : p < t then do
      let q2 : Fin g := ⟨t - 1 - p, by omega⟩
      let diag2 := pureMergeSort (blockSumCmp sortedEntries pF q2) (antiDiagPairs n s pF q2 k)
      let f2 ← ternarySearchSorted (by decide : 2 + 1 ≤ 4) key target.neg diag2
      if f2 then return true
      else convBlockLoop s U V target sortedEntries k t ht (p + 1)
    else
      convBlockLoop s U V target sortedEntries k t ht (p + 1)
  else
    pure false
termination_by t + 1 - p
decreasing_by all_goals omega

/-- Outer loop over all target indices `k : Fin n` for Convolution-3SUM. -/
private def convOuterLoop {n_vars n g : ℕ} (s : ℕ) (hg : ∀ k < n, k / s < g)
    (U V W : Fin n → LinearQuery n_vars 1) (sortedEntries : List (DiffEntry g s)) (k : ℕ) :
    FreeM (LinearSignQuery n_vars 4) Bool :=
  if hk : k < n then do
    let found ← convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0
    if found then return true
    else convOuterLoop s hg U V W sortedEntries (k + 1)
  else
    pure false
termination_by n - k
decreasing_by omega

/-- Unified 4-linear Convolution-3SUM decision tree for any triple of 1-linear arrays `U, V, W`
without sorting `U` or `V`. -/
private noncomputable def convSearchCore {n_vars n : ℕ} (hn : 0 < n)
    (U V W : Fin n → LinearQuery n_vars 1) : FreeM (LinearSignQuery n_vars 4) Bool := do
  let s := gpBlockSize n
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  let g := (n + s - 1) / s
  have hg : ∀ k < n, k / s < g := fun k hk =>
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le hk (le_ceil_div_mul hs))
  let fD := diffForms g s hn U V
  let sortedD ← fredmanSort fD (realizableLexPerms ℝ fD)
  let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
  convOuterLoop s hg U V W sortedEntries 0

private lemma div_add_div_eq_or_pred {a b s : ℕ} (hs : 0 < s) :
    a / s + b / s = (a + b) / s ∨ a / s + b / s + 1 = (a + b) / s := by
  have h1 : s * (a / s) + a % s = a := Nat.div_add_mod a s
  have h2 : s * (b / s) + b % s = b := Nat.div_add_mod b s
  have h3 : s * ((a + b) / s) + (a + b) % s = a + b := Nat.div_add_mod (a + b) s
  have hm1 : a % s < s := Nat.mod_lt a hs
  have hm2 : b % s < s := Nat.mod_lt b hs
  have hm3 : (a + b) % s < s := Nat.mod_lt (a + b) hs
  have hpq : s * (a / s + b / s) + (a % s + b % s) = s * ((a + b) / s) + (a + b) % s := by
    rw [mul_add]
    omega
  by_contra hneither
  push Not at hneither
  rcases lt_or_gt_of_ne hneither.1 with hlt1 | hgt1
  · have hmul := Nat.mul_le_mul_left s (by omega : a / s + b / s + 2 ≤ (a + b) / s)
    rw [mul_add, mul_add] at hmul
    omega
  · have hmul := Nat.mul_le_mul_left s (by omega : (a + b) / s + 1 ≤ a / s + b / s)
    rw [mul_add, mul_one] at hmul
    omega

private lemma convDiagSearch_spec {n_vars n g s : ℕ} (hn : 0 < n)
    (U V : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedD : List (Fin (diffEntries g s).length))
    (hD_pw : sortedD.Pairwise (lexLt (diffForms g s hn U V) x))
    (hD_perm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (pF qF : Fin g) (k : ℕ) (w : LinearQuery n_vars 1) :
    let sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
    let key : BlockPair n → LinearQuery n_vars 2 := fun pr => (U pr.leftIdx).add (V pr.rightIdx)
    let diag := pureMergeSort (blockSumCmp sortedEntries pF qF) (antiDiagPairs n s pF qF k)
    ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag).eval
        (honestLinearOracle x) = true ↔
      ∃ pr ∈ antiDiagPairs n s pF qF k,
        (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
    (ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag).countQueries
        (honestLinearOracle x) ≤ Nat.log 2 s + 1 := by
  intro sortedEntries key diag
  have hsort : diag.Pairwise fun a b => (key a).eval x ≤ (key b).eval x := by
    have h1 := pairwise_pureMergeSort_of_strict (fun pr => pr ∈ antiDiagPairs n s pF qF k)
      (fun pr => (U pr.leftIdx).eval x + (V pr.rightIdx).eval x)
      (blockSumCmp sortedEntries pF qF)
      (fun a b ha hb ht => (blockSumCmp_respects_antiDiag hn U V x sortedD hD_pw hD_perm
        pF qF k ha hb).1 ht)
      (fun a b ha hb hf => (blockSumCmp_respects_antiDiag hn U V x sortedD hD_pw hD_perm
        pF qF k ha hb).2 hf)
      (antiDiagPairs n s pF qF k) (fun _ ha => ha)
    exact h1.imp fun h => by simpa only [key, LinearQuery.eval_add] using h
  have hperm_d : diag.Perm (antiDiagPairs n s pF qF k) := pureMergeSort_perm _ _
  have hlen_d : diag.length ≤ s := by
    rw [hperm_d.length_eq]
    exact length_antiDiagPairs_le pF qF k
  refine ⟨?_, ?_⟩
  · rw [eval_ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag x hsort]
    constructor
    · rintro ⟨pr, hpr, hsum⟩
      simp only [key, LinearQuery.eval_add, LinearQuery.eval_neg] at hsum
      exact ⟨pr, hperm_d.subset hpr, by linarith⟩
    · rintro ⟨pr, hpr, hsum⟩
      refine ⟨pr, hperm_d.symm.subset hpr, ?_⟩
      simp only [key, LinearQuery.eval_add, LinearQuery.eval_neg]
      linarith
  · have hq := countQueries_ternarySearchSorted_le (by decide : 2 + 1 ≤ 4) key w.neg diag x hsort
    have hlog := Nat.log_mono_right (b := 2) hlen_d
    split_ifs at hq <;> omega

private lemma mem_antiDiagPairs_of_div {n g s k : ℕ} (hs : 1 ≤ s) (pF qF : Fin g)
    {i j : Fin n} (hadd : i.val + j.val = k) (hi : i.val / s = pF.val) (hj : j.val / s = qF.val) :
    BlockPair.mk i j ∈ antiDiagPairs n s pF qF k :=
  mem_antiDiagPairs.mpr ⟨mem_blockPairList.mpr
    ⟨⟨hi ▸ Nat.div_mul_le_self i.val s, hi ▸ lt_succ_div_mul hs⟩,
     ⟨hj ▸ Nat.div_mul_le_self j.val s, hj ▸ lt_succ_div_mul hs⟩⟩, hadd⟩

private lemma convBlockLoop_spec {n_vars n g s : ℕ} (hs : 1 ≤ s)
    (U V : Fin n → LinearQuery n_vars 1) (w : LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedEntries : List (DiffEntry g s))
    (hdiag_spec : ∀ (pF qF : Fin g) (k : ℕ),
      let key : BlockPair n → LinearQuery n_vars 2 := fun pr => (U pr.leftIdx).add (V pr.rightIdx)
      let diag := pureMergeSort (blockSumCmp sortedEntries pF qF) (antiDiagPairs n s pF qF k)
      ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag).eval
          (honestLinearOracle x) = true ↔
        ∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
      (ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag).countQueries
          (honestLinearOracle x) ≤ Nat.log 2 s + 1)
    (k : ℕ) (ht_lt : k / s < g) :
    ∀ p ≤ k / s + 1,
      let t := k / s
      ((convBlockLoop s U V w sortedEntries k t ht_lt p).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin n, i.val + j.val = k ∧ p ≤ i.val / s ∧
          (U i).eval x + (V j).eval x = w.eval x) ∧
      (convBlockLoop s U V w sortedEntries k t ht_lt p).countQueries (honestLinearOracle x) ≤
        (if p ≤ t then 2 * (t - p) + 1 else 0) * (Nat.log 2 s + 1) := by
  let key : BlockPair n → LinearQuery n_vars 2 := fun pr => (U pr.leftIdx).add (V pr.rightIdx)
  intro p hp_le t
  induction hrem : t + 1 - p generalizing p hp_le with
  | zero =>
    have hgt : ¬ (p ≤ t) := by omega
    unfold convBlockLoop
    simp only [hgt, ↓reduceDIte, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure,
      Bool.false_eq_true, false_iff, not_exists, zero_mul, le_refl, and_true]
    rintro i j ⟨hsum, hdiv, _⟩
    have hle_t : i.val / s ≤ t := Nat.div_le_div_right (by omega : i.val ≤ k)
    omega
  | succ rem ih =>
    have hp : p ≤ t := by omega
    unfold convBlockLoop
    simp only [hp, ↓reduceDIte, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind]
    set pF : Fin g := ⟨p, by omega⟩
    have hhit : ∀ (qF : Fin g),
        (∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) →
        ∃ i j : Fin n, i.val + j.val = k ∧ p ≤ i.val / s ∧
          (U i).eval x + (V j).eval x = w.eval x := by
      rintro qF ⟨pr, hpr, hsum⟩
      obtain ⟨hblk, hadd⟩ := mem_antiDiagPairs.mp hpr
      obtain ⟨⟨hp1, _⟩, _⟩ := mem_blockPairList.mp hblk
      exact ⟨pr.leftIdx, pr.rightIdx, hadd, (Nat.le_div_iff_mul_le hs).mpr hp1, hsum⟩
    set q1 : Fin g := ⟨t - p, by omega⟩
    obtain ⟨hd1_ev, hd1_q⟩ := hdiag_spec pF q1 k
    set diag1 := pureMergeSort (blockSumCmp sortedEntries pF q1) (antiDiagPairs n s pF q1 k)
    by_cases hf1 : (ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag1).eval
        (honestLinearOracle x) = true
    · rw [ite_eq_left hf1]
      simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      refine ⟨hhit q1 (hd1_ev.mp hf1), hd1_q.trans ?_⟩
      simpa only [one_mul] using
        Nat.mul_le_mul_right (Nat.log 2 s + 1) (by omega : 1 ≤ 2 * (t - p) + 1)
    · rw [ite_eq_right hf1]
      by_cases hpt : p < t
      · simp only [hpt, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
        set q2 : Fin g := ⟨t - 1 - p, by omega⟩
        obtain ⟨hd2_ev, hd2_q⟩ := hdiag_spec pF q2 k
        set diag2 := pureMergeSort (blockSumCmp sortedEntries pF q2) (antiDiagPairs n s pF q2 k)
        by_cases hf2 : (ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag2).eval
            (honestLinearOracle x) = true
        · rw [ite_eq_left hf2]
          simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
          refine ⟨hhit q2 (hd2_ev.mp hf2), (Nat.add_le_add hd1_q hd2_q).trans ?_⟩
          rw [← two_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        · rw [ite_eq_right hf2]
          obtain ⟨ih_ev, ih_q⟩ := ih (p + 1) (by omega) (by omega)
          simp only [show p + 1 ≤ t by omega, ↓reduceIte] at ih_q
          refine ⟨ih_ev.trans ⟨fun ⟨i, j, hadd, hdiv, hsum⟩ => ⟨i, j, hadd, by omega, hsum⟩,
            fun ⟨i, j, hadd, hdiv, hsum⟩ => ?_⟩, ?_⟩
          · by_cases hidiv : i.val / s = p
            · rcases hadd ▸ div_add_div_eq_or_pred (a := i.val) (b := j.val) hs with hq1 | hq2
              · exact absurd (hd1_ev.mpr ⟨BlockPair.mk i j,
                  mem_antiDiagPairs_of_div hs pF q1 hadd hidiv (by dsimp [q1]; omega), hsum⟩) hf1
              · exact absurd (hd2_ev.mpr ⟨BlockPair.mk i j,
                  mem_antiDiagPairs_of_div hs pF q2 hadd hidiv (by dsimp [q2]; omega), hsum⟩) hf2
            · exact ⟨i, j, hadd, by omega, hsum⟩
          · have hmul : 2 * (Nat.log 2 s + 1) + (2 * (t - (p + 1)) + 1) * (Nat.log 2 s + 1) =
                (2 * (t - p) + 1) * (Nat.log 2 s + 1) := by
              rw [← add_mul]
              congr 1
              omega
            exact (Nat.add_le_add hd1_q (Nat.add_le_add hd2_q ih_q)).trans (by omega)
      · simp only [hpt, ↓reduceDIte]
        obtain ⟨ih_ev, ih_q⟩ := ih (p + 1) (by omega) (by omega)
        simp only [show ¬ (p + 1 ≤ t) by omega, ↓reduceIte, zero_mul] at ih_q
        refine ⟨ih_ev.trans ⟨fun ⟨i, j, hadd, hdiv, hsum⟩ => ⟨i, j, hadd, by omega, hsum⟩,
          fun ⟨i, j, hadd, hdiv, hsum⟩ => ?_⟩, ?_⟩
        · have hidiv : i.val / s = p := by
            have hle_t : i.val / s ≤ t := Nat.div_le_div_right (by omega : i.val ≤ k)
            omega
          have hdiv_sum : i.val / s + j.val / s = t ∨ i.val / s + j.val / s + 1 = t := by
            simpa only [hadd] using div_add_div_eq_or_pred (a := i.val) (b := j.val) hs
          have hjdiv : j.val / s = q1.val := by
            have hpeqt : p = t := by omega
            change j.val / s = t - p
            rw [hidiv, hpeqt] at hdiv_sum
            rw [hpeqt, Nat.sub_self]
            exact hdiv_sum.elim
              (fun h => Nat.add_left_cancel (h.trans (Nat.add_zero t).symm))
              (fun h => absurd h (Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ _))))
          exact absurd (hd1_ev.mpr ⟨BlockPair.mk i j,
            mem_antiDiagPairs_of_div hs pF q1 hadd hidiv hjdiv, hsum⟩) hf1
        · have h1 : (2 * (t - p) + 1) * (Nat.log 2 s + 1) = Nat.log 2 s + 1 := by
            rw [show 2 * (t - p) + 1 = 1 by omega, one_mul]
          exact (Nat.add_le_add hd1_q ih_q).trans (by omega)

private lemma convOuterLoop_spec {n_vars n g s : ℕ} (hs : 1 ≤ s) (hg : ∀ k < n, k / s < g)
    (U V W : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedEntries : List (DiffEntry g s))
    (hdiag_spec : ∀ (pF qF : Fin g) (k : ℕ) (w : LinearQuery n_vars 1),
      let key : BlockPair n → LinearQuery n_vars 2 := fun pr => (U pr.leftIdx).add (V pr.rightIdx)
      let diag := pureMergeSort (blockSumCmp sortedEntries pF qF) (antiDiagPairs n s pF qF k)
      ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag).eval
          (honestLinearOracle x) = true ↔
        ∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
      (ternarySearchSorted (by decide : 2 + 1 ≤ 4) key w.neg diag).countQueries
          (honestLinearOracle x) ≤ Nat.log 2 s + 1) :
    ∀ k ≤ n,
      ((convOuterLoop s hg U V W sortedEntries k).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin n, ∃ h : i.val + j.val < n, k ≤ i.val + j.val ∧
          (U i).eval x + (V j).eval x = (W ⟨i.val + j.val, h⟩).eval x) ∧
      (convOuterLoop s hg U V W sortedEntries k).countQueries (honestLinearOracle x) ≤
        (n - k) * ((2 * g - 1) * (Nat.log 2 s + 1)) := by
  intro k hkn
  induction hrem : n - k generalizing k hkn with
  | zero =>
    have hk_eq : k = n := by omega
    subst hk_eq
    unfold convOuterLoop
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure,
      Bool.false_eq_true, false_iff, not_exists, zero_mul, le_refl, and_true]
    rintro i j h ⟨hge, _⟩
    omega
  | succ rem ih =>
    have hk : k < n := by omega
    unfold convOuterLoop
    simp only [hk, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    obtain ⟨hb_ev, hb_q⟩ := convBlockLoop_spec hs U V (W ⟨k, hk⟩) x sortedEntries
      (fun pF qF k' => hdiag_spec pF qF k' (W ⟨k, hk⟩)) k (hg k hk) 0 (Nat.zero_le _)
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hb_q
    have hb_q' :
        (convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0).countQueries
          (honestLinearOracle x) ≤ (2 * g - 1) * (Nat.log 2 s + 1) :=
      hb_q.trans (Nat.mul_le_mul_right _ (by have := hg k hk; omega))
    set bProg := convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0
    set stepB := (2 * g - 1) * (Nat.log 2 s + 1)
    by_cases hf : bProg.eval (honestLinearOracle x) = true
    · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      obtain ⟨i, j, hadd, _, hsum⟩ := hb_ev.mp hf
      have h1 : stepB ≤ (rem + 1) * stepB := by
        simpa only [one_mul] using Nat.mul_le_mul_right stepB (by omega : 1 ≤ rem + 1)
      exact ⟨⟨i, j, by omega, by omega, by simpa only [hadd] using hsum⟩, by omega⟩
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih_ev, ih_q⟩ := ih (k + 1) (by omega)
        (by rw [← Nat.sub_sub, hrem, Nat.add_sub_cancel])
      refine ⟨ih_ev.trans ⟨fun ⟨i, j, h, hge, hsum⟩ => ⟨i, j, h, by omega, hsum⟩,
        fun ⟨i, j, h, hge, hsum⟩ => ?_⟩, ?_⟩
      · by_cases hkeq : i.val + j.val = k
        · exact absurd (hb_ev.mpr ⟨i, j, hkeq, Nat.zero_le _, by
            simpa only [hkeq] using hsum⟩) hf
        · exact ⟨i, j, h, by omega, hsum⟩
      · have hmul : stepB + rem * stepB = (rem + 1) * stepB := by
          rw [add_comm, ← Nat.succ_mul]
        omega

private lemma convSearchCore_spec {n_vars n : ℕ} (hn : 0 < n)
    (U V W : Fin n → LinearQuery n_vars 1) (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0)
    (x : Fin n_vars → ℝ) :
    let s := gpBlockSize n
    let g := (n + s - 1) / s
    ((convSearchCore hn U V W).eval (honestLinearOracle x) = true ↔
      ∃ i j : Fin n, ∃ h : i.val + j.val < n,
        (U i).eval x + (V j).eval x = (W ⟨i.val + j.val, h⟩).eval x) ∧
    (convSearchCore hn U V W).countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        n * ((2 * g - 1) * (Nat.log 2 s + 1)) := by
  intro s g
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  have hg : ∀ k < n, k / s < g := fun k hk =>
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le hk (le_ceil_div_mul hs))
  set fD := diffForms g s hn U V
  obtain ⟨hD_pw, hD_perm, hD_q⟩ := fredmanSort_diffForms_spec g s hn U V S_UV hU_supp hV_supp x
  set sortedD := (fredmanSort fD (realizableLexPerms ℝ fD)).eval (honestLinearOracle x)
  set sortedEntries := sortedD.map fun idx => (diffEntries g s)[idx.val]
  obtain ⟨ho_ev, ho_q⟩ := convOuterLoop_spec hs hg U V W x sortedEntries
    (fun pF qF k w => convDiagSearch_spec hn U V x sortedD hD_pw hD_perm pF qF k w) 0
    (Nat.zero_le n)
  unfold convSearchCore
  dsimp only
  rw [FreeM.eval_bind, FreeM.countQueries_bind]
  refine ⟨?_, ?_⟩
  · rw [ho_ev]
    exact ⟨fun ⟨i, j, h, _, hsum⟩ => ⟨i, j, h, hsum⟩,
      fun ⟨i, j, h, hsum⟩ => ⟨i, j, h, Nat.zero_le _, hsum⟩⟩
  · simp only [Nat.sub_zero] at ho_q
    exact Nat.add_le_add hD_q ho_q

private lemma conv3Sum_real_bound_core {n : ℕ} (hn : 2 ≤ n) (q : ℕ)
    (hq : let s := gpBlockSize n
      let g := (n + s - 1) / s
      q ≤ 4 * n * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
        n * ((2 * g - 1) * (Nat.log 2 s + 1))) :
    (q : ℝ) ≤ 20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  simpa only [Nat.cast_ofNat] using gp_threeHalf_bound_of_cases (c := 20) hn
    (fun h16 => by
      obtain ⟨_, hclog_m, _, _, hconv_r⟩ := gp_large_terms h16
      have h2 := Nat.mul_le_mul_left (4 * n) hclog_m
      refine gp_large_linear_comb (a := 8) (cStair := 4) (cX := 14) h16 ?_ hconv_r
        (by norm_num) (by norm_num) (by norm_num)
      dsimp only at hq h2 ⊢
      linarith)
    (fun hlt => (Nat.pow_le_pow_left hq 2).trans (small_gp_concrete hn hlt).2.2)

/-- Deterministic 4-linear decision tree for 3-array Real Convolution-3SUM on `concat3 A B C`. -/
noncomputable def realThreeArrayConv3Sum4Linear (n : ℕ) :
    FreeM (LinearSignQuery (3 * n) 4) Bool :=
  if hn : 0 < n then
    convSearchCore hn
      (fun i => LinearQuery.coord (idxA i))
      (fun j => LinearQuery.coord (idxB j))
      (fun k => LinearQuery.coord (idxC k))
  else
    pure false

/-- Correctness of the 4-linear decision tree for 3-array Real Convolution-3SUM. -/
theorem eval_realThreeArrayConv3Sum4Linear (n : ℕ) (A B C : Fin n → ℝ) :
    (realThreeArrayConv3Sum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeArrayConvolution A B C := by
  unfold realThreeArrayConv3Sum4Linear
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have hsp := (convSearchCore_spec hn
      (fun i => LinearQuery.coord (idxA i))
      (fun j => LinearQuery.coord (idxB j))
      (fun k => LinearQuery.coord (idxC k))
      Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) (concat3 A B C)).1
    rw [hsp]
    simp only [LinearQuery.eval_coord, concat3_idxA, concat3_idxB, concat3_idxC,
      HasThreeArrayConvolution]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasThreeArrayConvolution, not_exists]
    intro i; exact i.elim0

private lemma conv3Sum_real_bound_one {n_vars : ℕ}
    (U V W : Fin 1 → LinearQuery n_vars 1) (x : Fin n_vars → ℝ) :
    ((convSearchCore (by omega : 0 < 1) U V W).countQueries (honestLinearOracle x) : ℝ) ≤
      20 * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 (((1 : ℕ) : ℝ) + 2)) := by
  have hq := (convSearchCore_spec (by omega : 0 < 1) U V W
    Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
    (fun _ _ h => absurd (Finset.mem_univ _) h) x).2
  have h1 : (convSearchCore (by omega : 0 < 1) U V W).countQueries (honestLinearOracle x) ≤ 20 := by
    have hc : Nat.clog 2 1 = 0 := by decide
    have hl : Nat.log 2 1 = 0 := by decide
    rw [gpBlockSize_one] at hq
    simp only [Nat.add_sub_cancel, Nat.div_one, Nat.sub_self, mul_zero, zero_add, hc, hl] at hq
    omega
  simpa only [Nat.cast_ofNat] using real_le_of_le_const_sqrt (c := 20) h1

/-- Subquadratic query bound for 4-linear 3-array Real Convolution-3SUM:
at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeArrayConv3Sum4Linear_le {n : ℕ} (A B C : Fin n → ℝ) :
    ((realThreeArrayConv3Sum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    simp [realThreeArrayConv3Sum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    unfold realThreeArrayConv3Sum4Linear
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    exact conv3Sum_real_bound_one _ _ _ (concat3 A B C)
  | n + 2 =>
    have hpos : 0 < n + 2 := by omega
    refine conv3Sum_real_bound_core (by omega) _ ?_
    unfold realThreeArrayConv3Sum4Linear
    simp only [hpos, ↓reduceDIte]
    set S_UV : Finset (Fin (3 * (n + 2))) := Finset.univ.filter fun idx => idx.val < 2 * (n + 2)
    have hq := (convSearchCore_spec hpos
      (fun i => LinearQuery.coord (idxA i))
      (fun j => LinearQuery.coord (idxB j))
      (fun k => LinearQuery.coord (idxC k))
      S_UV (fun i j hj => concat3_coord_supp (by simp only [idxA]; omega) hj)
      (fun i j hj => concat3_coord_supp (by simp only [idxB]; omega) hj) (concat3 A B C)).2
    rw [card_concat3_firstTwo (n + 2), show 2 * (2 * (n + 2)) = 4 * (n + 2) by ring] at hq
    exact hq

/-- Deterministic 4-linear decision tree for one-array Real & Integer Convolution-3SUM. -/
noncomputable def realConv3Sum4Linear (n : ℕ) : FreeM (LinearSignQuery n 4) Bool :=
  if hn : 0 < n then
    convSearchCore hn LinearQuery.coord LinearQuery.coord LinearQuery.coord
  else
    pure false

/-- Correctness of the 4-linear decision tree for one-array Real Convolution-3SUM. -/
theorem eval_realConv3Sum4Linear (n : ℕ) (x : Fin n → ℝ) :
    (realConv3Sum4Linear n).eval (honestLinearOracle x) = true ↔ HasRealConvolution x := by
  unfold realConv3Sum4Linear
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    have hsp := (convSearchCore_spec hn LinearQuery.coord LinearQuery.coord LinearQuery.coord
      Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) x).1
    rw [hsp]
    simp only [LinearQuery.eval_coord, HasRealConvolution, HasThreeArrayConvolution]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp only [lt_irrefl, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff,
      HasRealConvolution, HasThreeArrayConvolution, not_exists]
    intro i; exact i.elim0

/-- Correctness of the 4-linear decision tree for unrestricted-universe integer Convolution-3SUM
(`Cslib.Algorithms.ThreeSum.Convolution`). -/
theorem eval_realConv3Sum4Linear_int (n : ℕ) (x : ℕ → ℤ) :
    (realConv3Sum4Linear n).eval (honestLinearOracle fun i : Fin n => (x i.val : ℝ)) = true ↔
      Cslib.Algorithms.ThreeSum.Convolution n x :=
  (eval_realConv3Sum4Linear n (fun i : Fin n => (x i.val : ℝ))).trans
    (convolution_iff_hasRealConvolution n x).symm

/-- Subquadratic query bound for 4-linear one-array Real Convolution-3SUM:
at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realConv3Sum4Linear_le {n : ℕ} (x : Fin n → ℝ) :
    ((realConv3Sum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
      20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    simp [realConv3Sum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    unfold realConv3Sum4Linear
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    exact conv3Sum_real_bound_one _ _ _ x
  | n + 2 =>
    have hpos : 0 < n + 2 := by omega
    refine conv3Sum_real_bound_core (by omega) _ ?_
    unfold realConv3Sum4Linear
    simp only [hpos, ↓reduceDIte]
    have hq := (convSearchCore_spec hpos LinearQuery.coord LinearQuery.coord LinearQuery.coord
      Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) x).2
    simp only [Finset.card_univ, Fintype.card_fin] at hq
    have h24 : 2 * (n + 2) * Nat.clog 2
        ((n + 2 + gpBlockSize (n + 2) - 1) / gpBlockSize (n + 2) *
          (gpBlockSize (n + 2) * (gpBlockSize (n + 2) - 1)) + 1) ≤
        4 * (n + 2) * Nat.clog 2
        ((n + 2 + gpBlockSize (n + 2) - 1) / gpBlockSize (n + 2) *
          (gpBlockSize (n + 2) * (gpBlockSize (n + 2) - 1)) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Section 8: Deterministic Linear Decision Trees for Even & Odd Real `k`-SUM -/

/-- `k`-array `k`-SUM predicate over an additive monoid `G`: there exists a tuple
`idx : Fin k → Fin n` with `∑ t : Fin k, A t (idx t) = 0`. -/
@[expose] def HasKSum {k n : ℕ} {G : Type*} [AddCommMonoid G] (A : Fin k → Fin n → G) : Prop :=
  ∃ idx : Fin k → Fin n, ∑ t : Fin k, A t (idx t) = 0

/-- Pack `k` arrays `A : Fin k → Fin n → G` into a single vector `Fin (k * n) → G`. -/
@[expose] def concatK {k n : ℕ} {G : Type*} (A : Fin k → Fin n → G) (idx : Fin (k * n)) : G :=
  let pr := finProdFinEquiv.symm idx
  A pr.fst pr.snd

private lemma concatK_apply {k n : ℕ} {G : Type*} (A : Fin k → Fin n → G)
    (t : Fin k) (i : Fin n) :
    concatK A (finProdFinEquiv (t, i)) = A t i := by
  unfold concatK
  simp only [Equiv.symm_apply_apply]

/-- Canonical bijection `Fin (n ^ r) ≃ (Fin r → Fin n)` indexing all `r`-tuples. -/
private noncomputable def tupleEquiv (r n : ℕ) : Fin (n ^ r) ≃ (Fin r → Fin n) :=
  (Fintype.equivFinOfCardEq (by simp only [Fintype.card_fun, Fintype.card_fin])).symm

/-! #### 8.1: Even Real `k`-SUM (`k = 2 r ≥ 4`, `k`-Linear in `O_k(n^{k/2})` Queries) -/

/-- Combined list of `n ^ r` left half-sums and `n ^ r` negated right half-sums for `2 * r`-SUM. -/
private noncomputable def evenKSumForms (r n : ℕ) :
    Fin (n ^ r + n ^ r) → LinearQuery ((2 * r) * n) r := fun idx =>
  if h : idx.val < n ^ r then
    let u := tupleEquiv r n ⟨idx.val, h⟩
    LinearQuery.sumCoords fun t : Fin r => finProdFinEquiv (⟨t.val, by omega⟩, u t)
  else
    let v := tupleEquiv r n ⟨idx.val - n ^ r, by omega⟩
    (LinearQuery.sumCoords fun t : Fin r =>
      finProdFinEquiv (⟨r + t.val, by omega⟩, v t)).neg

/-- Scan adjacent elements of a sorted list of tagged indices, testing equality whenever two
adjacent entries come from opposite halves (`idx < half` vs `idx ≥ half`). -/
private def scanOppositeHalf {n_vars r half : ℕ} (F : Fin (half + half) → LinearQuery n_vars r) :
    List (Fin (half + half)) → FreeM (LinearSignQuery n_vars (r + r)) Bool
  | [] => pure false
  | [_] => pure false
  | a :: b :: rest =>
    if decide (a.val < half) != decide (b.val < half) then do
      let ord ← LinearSignQuery.askM ((F a).sub (F b))
      match ord with
      | .eq => return true
      | _ => scanOppositeHalf F (b :: rest)
    else
      scanOppositeHalf F (b :: rest)

private lemma scanOppositeHalf_spec {n_vars r half : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G]
    (F : Fin (half + half) → LinearQuery n_vars r) (x : Fin n_vars → G) :
    ∀ (l : List (Fin (half + half))),
      (l.Pairwise fun a b => (F a).eval x ≤ (F b).eval x) →
      ((scanOppositeHalf F l).eval (honestLinearOracle x) = true ↔
        ∃ a ∈ l, ∃ b ∈ l, a.val < half ∧ half ≤ b.val ∧ (F a).eval x = (F b).eval x) ∧
      (scanOppositeHalf F l).countQueries (honestLinearOracle x) ≤ l.length := by
  intro l
  induction l with
  | nil =>
    intro _
    simp only [scanOppositeHalf, FreeM.eval_pure, FreeM.countQueries_pure, Bool.false_eq_true,
      List.not_mem_nil, false_and, exists_false, List.length_nil, le_refl, and_self]
  | cons a tail ih =>
    cases tail with
    | nil =>
      intro _
      simp only [scanOppositeHalf, FreeM.eval_pure, FreeM.countQueries_pure, Bool.false_eq_true,
        false_iff, List.mem_singleton, List.length_singleton, Nat.zero_le, and_true]
      rintro ⟨u, rfl, v, rfl, h1, h2, _⟩
      omega
    | cons b rest =>
      intro hpw
      have hpw' := List.pairwise_cons.mp hpw
      have hab_le : (F a).eval x ≤ (F b).eval x := hpw'.1 b List.mem_cons_self
      obtain ⟨ih_ev, ih_q⟩ := ih hpw'.2
      unfold scanOppositeHalf
      have hle_tail : ∀ z ∈ b :: rest, (F b).eval x ≤ (F z).eval x := fun z hz =>
        (List.mem_cons.mp hz).elim (fun h => h ▸ le_rfl) ((List.pairwise_cons.mp hpw'.2).1 z)
      have hdrop_a :
          (∀ v ∈ b :: rest, a.val < half → half ≤ v.val → (F a).eval x = (F v).eval x →
            ∃ u ∈ b :: rest, ∃ v ∈ b :: rest, u.val < half ∧ half ≤ v.val ∧
              (F u).eval x = (F v).eval x) →
          (∀ u ∈ b :: rest, u.val < half → half ≤ a.val → (F u).eval x = (F a).eval x →
            ∃ u ∈ b :: rest, ∃ v ∈ b :: rest, u.val < half ∧ half ≤ v.val ∧
              (F u).eval x = (F v).eval x) →
          ((scanOppositeHalf F (b :: rest)).eval (honestLinearOracle x) = true ↔
            ∃ u ∈ a :: b :: rest, ∃ v ∈ a :: b :: rest, u.val < half ∧ half ≤ v.val ∧
              (F u).eval x = (F v).eval x) :=
        fun hL hR => ih_ev.trans ⟨fun ⟨u, hu, v, hv, hu1, hv1, huv⟩ =>
            ⟨u, List.mem_cons_of_mem a hu, v, List.mem_cons_of_mem a hv, hu1, hv1, huv⟩,
          fun ⟨u, hu, v, hv, hu1, hv1, huv⟩ => by
            rcases List.mem_cons.mp hu with rfl | hu'
            · rcases List.mem_cons.mp hv with rfl | hv'
              · omega
              · exact hL v hv' hu1 hv1 huv
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact hR u hu' hu1 hv1 huv
              · exact ⟨u, hu', v, hv', hu1, hv1, huv⟩⟩
      by_cases hopp : (decide (a.val < half) != decide (b.val < half)) = true
      · simp only [hopp, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind, eval_askM,
          countQueries_askM, LinearQuery.eval_sub]
        have htags : (a.val < half ∧ half ≤ b.val) ∨ (b.val < half ∧ half ≤ a.val) := by
          by_cases ha : a.val < half <;> by_cases hb : b.val < half
          · simp only [ha, hb, decide_true, bne_self_eq_false, Bool.false_eq_true] at hopp
          · exact Or.inl ⟨ha, by omega⟩
          · exact Or.inr ⟨hb, by omega⟩
          · simp only [ha, hb, decide_false, bne_self_eq_false, Bool.false_eq_true] at hopp
        rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
        · rw [compare_eq_iff_eq.mpr (sub_eq_zero.mpr hab_eq)]
          dsimp only
          simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
          refine ⟨?_, by simp only [List.length_cons]; omega⟩
          rcases htags with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem a List.mem_cons_self,
              ha, hb, hab_eq⟩
          · exact ⟨b, List.mem_cons_of_mem a List.mem_cons_self, a, List.mem_cons_self,
              hb, ha, hab_eq.symm⟩
        · rw [compare_lt_iff_lt.mpr (sub_lt_zero.mpr hab_lt)]
          dsimp only
          exact ⟨hdrop_a (fun _ hv' _ _ huv => absurd huv (ne_of_lt (lt_of_lt_of_le hab_lt
              (hle_tail _ hv')))) (fun _ hu' _ _ huv => absurd huv.symm (ne_of_lt
              (lt_of_lt_of_le hab_lt (hle_tail _ hu')))),
            by simp only [List.length_cons] at ih_q ⊢; omega⟩
      · rw [ite_eq_right hopp]
        have hsame : (a.val < half ↔ b.val < half) := by
          by_cases ha : a.val < half <;> by_cases hb : b.val < half <;> simp [ha, hb] at hopp ⊢
        exact ⟨hdrop_a (fun v hv' hu1 hv1 huv => ⟨b, List.mem_cons_self, v, hv', hsame.mp hu1, hv1,
              le_antisymm (hle_tail v hv') (huv ▸ hab_le)⟩)
            (fun u hu' hu1 hv1 huv => ⟨u, hu', b, List.mem_cons_self, hu1, by omega,
              le_antisymm (huv.symm ▸ hab_le) (hle_tail u hu')⟩),
          by simp only [List.length_cons] at ih_q ⊢; omega⟩

/-- Deterministic `k`-linear (`k = 2 * r`) decision tree for even Real `k`-SUM via
`fredmanSort` on `L ∪ (-R)` followed by a linear adjacent-tag scan. Correctness
(`eval_realEvenKSum`) holds for all `r`; the `O_k(n^{k/2})` query bound
(`countQueries_realEvenKSum_le`) requires `k = 2 * r ≥ 4` (`r ≥ 2`), whereas at `k = 2` (`r = 1`),
`realEvenKSum 1 n` makes `Θ(n log n)` queries. -/
noncomputable def realEvenKSum (r n : ℕ) : FreeM (LinearSignQuery ((2 * r) * n) (r + r)) Bool := do
  let F := evenKSumForms r n
  let sorted ← fredmanSort F (realizableLexPerms ℝ F)
  scanOppositeHalf F sorted

private lemma pairwise_le_of_lexLt {n_vars r m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    {f : Fin m → LinearQuery n_vars r} {x : Fin n_vars → G} {l : List (Fin m)}
    (hpw : l.Pairwise (lexLt f x)) : l.Pairwise fun a b => (f a).eval x ≤ (f b).eval x :=
  hpw.imp fun h => h.elim le_of_lt (fun h' => le_of_eq h'.1)

/-- Correctness of the `k`-linear decision tree for even Real `k`-SUM (`k = 2 * r`, all `r`). -/
theorem eval_realEvenKSum (r n : ℕ) (A : Fin (2 * r) → Fin n → ℝ) :
    (realEvenKSum r n).eval (honestLinearOracle (concatK A)) = true ↔ HasKSum A := by
  unfold realEvenKSum
  rw [FreeM.eval_bind]
  set x := concatK A
  set F := evenKSumForms r n
  obtain ⟨hsort_pw, hsort_perm⟩ := eval_fredmanSort F (realizableLexPerms ℝ F) x
    (lexRankPerm_mem_realizableLexPerms ℝ F x)
  rw [(scanOppositeHalf_spec F x _ (pairwise_le_of_lexLt hsort_pw)).1]
  have hFeval_lo : ∀ (a : Fin (n ^ r + n ^ r)) (ha : a.val < n ^ r),
      (F a).eval x = ∑ t : Fin r, A ⟨t.val, by omega⟩ (tupleEquiv r n ⟨a.val, ha⟩ t) := by
    intro a ha
    unfold F evenKSumForms
    simp only [ha, ↓reduceDIte, LinearQuery.eval_sumCoords, x, concatK_apply]
  have hFeval_hi : ∀ (b : Fin (n ^ r + n ^ r)) (hb : n ^ r ≤ b.val),
      (F b).eval x =
        -∑ t : Fin r, A ⟨r + t.val, by omega⟩ (tupleEquiv r n ⟨b.val - n ^ r, by omega⟩ t) := by
    intro b hb
    unfold F evenKSumForms
    have hnot : ¬ (b.val < n ^ r) := by omega
    simp only [hnot, ↓reduceDIte, LinearQuery.eval_neg, LinearQuery.eval_sumCoords, x,
      concatK_apply]
  have hsplit_sum : ∀ (idx : Fin (2 * r) → Fin n),
      ∑ t : Fin (2 * r), A t (idx t) =
        (∑ t : Fin r, A ⟨t.val, by omega⟩ (idx ⟨t.val, by omega⟩)) +
        (∑ t : Fin r, A ⟨r + t.val, by omega⟩ (idx ⟨r + t.val, by omega⟩)) := by
    intro idx
    have heq : ∑ t : Fin (2 * r), A t (idx t) =
        ∑ t : Fin (r + r), A (finCongr (by omega : r + r = 2 * r) t)
          (idx (finCongr (by omega : r + r = 2 * r) t)) :=
      (Equiv.sum_comp (finCongr (by omega : r + r = 2 * r)) fun t => A t (idx t)).symm
    rw [heq, Fin.sum_univ_add]
    rfl
  constructor
  · rintro ⟨a, _, b, _, ha, hb, heq⟩
    rw [hFeval_lo a ha, hFeval_hi b hb] at heq
    set u := tupleEquiv r n ⟨a.val, ha⟩
    set v := tupleEquiv r n ⟨b.val - n ^ r, by omega⟩
    refine ⟨fun t : Fin (2 * r) =>
      if h : t.val < r then u ⟨t.val, h⟩ else v ⟨t.val - r, by omega⟩, ?_⟩
    rw [hsplit_sum]
    have h1 : (∑ t : Fin r, A ⟨t.val, by omega⟩
        (if h : t.val < r then u ⟨t.val, h⟩ else v ⟨t.val - r, by omega⟩)) =
        ∑ t : Fin r, A ⟨t.val, by omega⟩ (u t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [t.isLt, ↓reduceDIte, Fin.eta]
    have h2 : (∑ t : Fin r, A ⟨r + t.val, by omega⟩
        (if h : r + t.val < r then u ⟨r + t.val, h⟩ else v ⟨r + t.val - r, by omega⟩)) =
        ∑ t : Fin r, A ⟨r + t.val, by omega⟩ (v t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnot : ¬ (r + t.val < r) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    rw [h1, h2]
    linarith
  · rintro ⟨idx, hsum⟩
    set u : Fin r → Fin n := fun t => idx ⟨t.val, by omega⟩
    set v : Fin r → Fin n := fun t => idx ⟨r + t.val, by omega⟩
    set ia := (tupleEquiv r n).symm u
    set ib := (tupleEquiv r n).symm v
    set a : Fin (n ^ r + n ^ r) := ⟨ia.val, by omega⟩
    set b : Fin (n ^ r + n ^ r) := ⟨n ^ r + ib.val, by omega⟩
    have hb_ge : n ^ r ≤ b.val := Nat.le_add_right _ _
    refine ⟨a, hsort_perm.symm.subset (List.mem_finRange a),
      b, hsort_perm.symm.subset (List.mem_finRange b), ia.isLt, hb_ge, ?_⟩
    rw [hFeval_lo a ia.isLt, hFeval_hi b hb_ge]
    have hu_eq : tupleEquiv r n ⟨a.val, ia.isLt⟩ = u := by
      simpa only [a, Fin.eta] using (tupleEquiv r n).apply_symm_apply u
    have hv_eq : tupleEquiv r n ⟨b.val - n ^ r, by omega⟩ = v := by
      have hsub : (⟨b.val - n ^ r, by omega⟩ : Fin (n ^ r)) = ib := by
        ext; simp only [b, Nat.add_sub_cancel_left]
      rw [hsub]
      exact (tupleEquiv r n).apply_symm_apply v
    rw [hu_eq, hv_eq]
    rw [hsplit_sum] at hsum
    linarith

/-- Sharp `O_k(n^{k/2})` query bound for even Real `k`-SUM (`k = 2 * r ≥ 4`, `r ≥ 2`), shaving the
full `log n` factor off naive meet-in-the-middle: at most `((2 * r) ^ 2 + 4 * r + 6) * n ^ r`
ternary `k`-linear queries for all `n` (at `k = 2`, `r = 1`, `realEvenKSum 1 n` makes
`Θ(n log n)` queries). -/
theorem countQueries_realEvenKSum_le {r n : ℕ} (hr : 2 ≤ r)
    (A : Fin (2 * r) → Fin n → ℝ) :
    (realEvenKSum r n).countQueries (honestLinearOracle (concatK A)) ≤
      ((2 * r) ^ 2 + 4 * r + 6) * n ^ r := by
  unfold realEvenKSum
  rw [FreeM.countQueries_bind]
  set x := concatK A
  set F := evenKSumForms r n
  obtain ⟨hsort_pw, hsort_perm⟩ := eval_fredmanSort F (realizableLexPerms ℝ F) x
    (lexRankPerm_mem_realizableLexPerms ℝ F x)
  have hq_sort := countQueries_fredmanSort_realizable_le ℝ F Finset.univ
    (fun _ _ h => absurd (Finset.mem_univ _) h) x
  have hq_scan := (scanOppositeHalf_spec F x _ (pairwise_le_of_lexLt hsort_pw)).2
  rw [hsort_perm.length_eq, List.length_finRange] at hq_scan
  simp only [Finset.card_univ, Fintype.card_fin] at hq_sort
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_pow (by omega : 0 < r), mul_zero] at hq_sort hq_scan ⊢
    omega
  have hclog_n : Nat.clog 2 (n + 1) ≤ n := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have hpow_le : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => omega
      | succ k ihk =>
        intro _
        by_cases hk : 1 ≤ k
        · have := ihk hk; rw [pow_succ]; omega
        · have hk0 : k = 0 := by omega
          subst hk0; decide
    exact hpow_le n hn
  have hclog_m : Nat.clog 2 (n ^ r + n ^ r + 1) ≤ r * n + 2 := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h1 : n + 1 ≤ 2 ^ n := by
      have := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
      exact this.trans (Nat.pow_le_pow_right (by omega) hclog_n)
    have hnr : n ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    have hnr2 : (n + 1) ^ r ≤ 2 ^ (r * n) := by
      calc (n + 1) ^ r
          ≤ (2 ^ n) ^ r := Nat.pow_le_pow_left h1 r
        _ = 2 ^ (r * n) := by rw [← pow_mul, mul_comm]
    have hpos : 1 ≤ 2 ^ (r * n) := Nat.one_le_pow _ _ (by omega)
    calc n ^ r + n ^ r + 1
        ≤ 2 ^ (r * n) + 2 ^ (r * n) + 2 ^ (r * n) := by omega
      _ ≤ 4 * 2 ^ (r * n) := by omega
      _ = 2 ^ (r * n + 2) := by rw [pow_add]; ring
  have hn2_le : n * n ≤ n ^ r := by
    have h1 : n ^ 2 ≤ n ^ r := Nat.pow_le_pow_right hn hr
    simpa only [sq] using h1
  have hn_le : n ≤ n ^ r := by
    have h1 : n ^ 1 ≤ n ^ r := Nat.pow_le_pow_right hn (by omega)
    simpa only [pow_one] using h1
  have hterm1 : 2 * (2 * r * n) * Nat.clog 2 (n ^ r + n ^ r + 1) ≤
      ((2 * r) ^ 2 + 4 * r) * n ^ r := by
    have h1 := Nat.mul_le_mul_left (2 * (2 * r * n)) hclog_m
    have h2 : 2 * (2 * r * n) * (r * n + 2) = 4 * r ^ 2 * (n * n) + 8 * r * n := by ring
    have h3 : 4 * r ^ 2 * (n * n) ≤ 4 * r ^ 2 * n ^ r := Nat.mul_le_mul_left _ hn2_le
    by_cases hn1 : n = 1
    · subst hn1
      simp only [one_pow, mul_one] at hq_sort ⊢
      have hc3 : Nat.clog 2 (1 + 1 + 1) ≤ 2 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by decide)
      have hm := Nat.mul_le_mul_left (2 * (2 * r)) hc3
      nlinarith
    · have hn2 : 2 ≤ n := by omega
      have h2n_le : 2 * n ≤ n * n := by nlinarith
      have h8rn : 8 * r * n ≤ 4 * r * n ^ r := by
        have h1' : 8 * r * n = 4 * r * (2 * n) := by ring
        rw [h1']
        exact Nat.mul_le_mul_left (4 * r) (h2n_le.trans hn2_le)
      have hexp : ((2 * r) ^ 2 + 4 * r) * n ^ r = 4 * r ^ 2 * n ^ r + 4 * r * n ^ r := by ring
      omega
  have h2m : 2 * (n ^ r + n ^ r - 1) + (n ^ r + n ^ r) ≤ 6 * n ^ r := by omega
  have hexp_tot : ((2 * r) ^ 2 + 4 * r + 6) * n ^ r =
      ((2 * r) ^ 2 + 4 * r) * n ^ r + 6 * n ^ r := by
    ring
  omega

/-! #### 8.2: Odd Real `k`-SUM (`k = 2 r + 1 ≥ 3`, `(2 k - 2)`-Linear in `O_k(n^{k/2} √log n)`) -/

/-- Block size `min (n ^ r) (max 1 ⌊√(n * logParam n)⌋)` for odd `k = 2 * r + 1`-SUM. -/
private def oddKSumBlockSize (r n : ℕ) : ℕ :=
  min (n ^ r) (max 1 (Nat.sqrt (n * logParam n)))

/-- Deterministic `(2 * k - 2)`-linear (`k = 2 * r + 1 ≥ 3`, `r ≥ 1`, so `4 * r`-linear) decision
tree for odd Real `k`-SUM on `concatK A`, achieving `O_k(n^{k/2} √(log₂ (n + 2)))` queries. -/
noncomputable def realOddKSum (r n : ℕ) :
    FreeM (LinearSignQuery ((2 * r + 1) * n) (r + r + (r + r))) Bool :=
  if h : 1 ≤ r ∧ 0 < n then do
    let U₀ : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun i =>
      LinearQuery.sumCoords fun t : Fin r =>
        finProdFinEquiv (⟨t.val, by omega⟩, tupleEquiv r n i t)
    let V₀ : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun j =>
      LinearQuery.sumCoords fun t : Fin r =>
        finProdFinEquiv (⟨r + t.val, by omega⟩, tupleEquiv r n j t)
    let W : Fin n → LinearQuery ((2 * r + 1) * n) 1 := fun k =>
      LinearQuery.coord (finProdFinEquiv (⟨2 * r, by omega⟩, k))
    let ordU ← weakenLinear (by omega : r + r ≤ r + r + (r + r))
      (fredmanSort U₀ (realizableLexPerms ℝ U₀))
    let ordV ← weakenLinear (by omega : r + r ≤ r + r + (r + r))
      (fredmanSort V₀ (realizableLexPerms ℝ V₀))
    if hlen : ordU.length = n ^ r ∧ ordV.length = n ^ r then
      let U : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun i => U₀ (ordU[i.val]'(by omega))
      let V : Fin (n ^ r) → LinearQuery ((2 * r + 1) * n) r := fun j => V₀ (ordV[j.val]'(by omega))
      let s := oddKSumBlockSize r n
      have hNr : 0 < n ^ r := Nat.pow_pos h.2
      have hs : 1 ≤ s := le_min hNr (le_max_left 1 _)
      gpThreeWaySearch h.1 hNr U V W s hs false (fun _ _ _ => true)
    else
      pure false
  else
    pure false

private theorem mono_of_pairwise_lexLt {n_vars r N : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    {f : Fin N → LinearQuery n_vars r} {x : Fin n_vars → G} {ord : List (Fin N)}
    (hpw : ord.Pairwise (lexLt f x)) (hlen : ord.length = N) :
    ∀ i j : Fin N, i ≤ j → (f (ord[i.val]'(by omega))).eval x ≤
      (f (ord[j.val]'(by omega))).eval x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h

private theorem oddKSum_nL_le_X {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    (h2L3n : 2 * logParam n ≤ 3 * n) :
    let N := n ^ r
    let L := logParam n
    let X := (N : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)
    (n : ℝ) * (L : ℝ) ≤ (5 / 4 : ℝ) * X := by
  intro N L X
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by
    have : n ≤ n ^ r := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hr
    exact_mod_cast this
  have hsqrtL_le_n : Real.sqrt (L : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (L : ℝ) ≤ (25 / 16 : ℝ) * (n : ℝ) := by cast_linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt (25 / 16 : ℝ) = (5 / 4 : ℝ) by
        rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    exact h2
  have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt (by positivity)
  have h1 : (n : ℝ) * (L : ℝ) ≤
      (5 / 4 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrtL_le_n (Nat.cast_nonneg n)) (Real.sqrt_nonneg (L : ℝ))
    nlinarith [hsq]
  have h2 : (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) ≤ X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_N (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  linarith

private lemma card_finProd_fst_Ico {K n lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ K) :
    (Finset.univ.filter fun idx : Fin (K * n) =>
      lo ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < hi).card =
      (hi - lo) * n := by
  have hbij : (Finset.univ.filter fun idx : Fin (K * n) =>
      lo ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < hi).card =
      (Finset.univ : Finset (Fin (hi - lo) × Fin n)).card := by
    refine Finset.card_bij (fun idx h =>
      (⟨(finProdFinEquiv.symm idx).fst.val - lo, by have := (Finset.mem_filter.mp h).2; omega⟩,
       (finProdFinEquiv.symm idx).snd)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have h1 : (finProdFinEquiv.symm a).fst = (finProdFinEquiv.symm b).fst :=
        Fin.ext (by have := Fin.mk.inj (Prod.mk.inj heq).1; omega)
      exact finProdFinEquiv.symm.injective (Prod.ext h1 (Prod.mk.inj heq).2)
    · intro pr _
      refine ⟨finProdFinEquiv (⟨lo + pr.fst.val, by omega⟩, pr.snd), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]; omega
      · simp only [Equiv.symm_apply_apply, Nat.add_sub_cancel_left, Fin.eta]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma sumCoords_finProd_supp {K n r lo hi : ℕ}
    (coord : Fin r → Fin K × Fin n) (hcoord : ∀ t, lo ≤ (coord t).1.val ∧ (coord t).1.val < hi)
    {j : Fin (K * n)}
    (hj : j ∉ Finset.univ.filter fun idx : Fin (K * n) =>
      lo ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < hi) :
    (LinearQuery.sumCoords fun t : Fin r => finProdFinEquiv (coord t)).weights j = 0 := by
  have hnot : ¬ (lo ≤ (finProdFinEquiv.symm j).fst.val ∧
      (finProdFinEquiv.symm j).fst.val < hi) := fun hc =>
    hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
  change ∑ t : Fin r, (if j = finProdFinEquiv (coord t) then (1 : ℤ) else 0) = 0
  refine Finset.sum_eq_zero fun t _ => ?_
  have hne : j ≠ finProdFinEquiv (coord t) := fun heq => by
    have h1 := congrArg (fun z => (finProdFinEquiv.symm z).fst.val) heq
    simp only [Equiv.symm_apply_apply] at h1
    have := hcoord t; omega
  simp only [hne, ↓reduceIte]

private lemma oddKSum_hasKSum_iff_threeWay {r n : ℕ}
    (A : Fin (2 * r + 1) → Fin n → ℝ)
    (ordU ordV : List (Fin (n ^ r)))
    (hU_perm : ordU.Perm (List.finRange (n ^ r))) (hV_perm : ordV.Perm (List.finRange (n ^ r)))
    (hlen : ordU.length = n ^ r ∧ ordV.length = n ^ r) :
    (∃ i j : Fin (n ^ r), ∃ k : Fin n,
      (∑ t : Fin r, A ⟨t.val, by omega⟩ (tupleEquiv r n (ordU[i.val]'(by omega)) t)) +
      (∑ t : Fin r, A ⟨r + t.val, by omega⟩ (tupleEquiv r n (ordV[j.val]'(by omega)) t)) +
      A ⟨2 * r, by omega⟩ k = 0) ↔ HasKSum A := by
  have hsplit : ∀ (idx : Fin (2 * r + 1) → Fin n),
      ∑ t : Fin (2 * r + 1), A t (idx t) =
        (∑ t : Fin r, A ⟨t.val, by omega⟩ (idx ⟨t.val, by omega⟩)) +
        (∑ t : Fin r, A ⟨r + t.val, by omega⟩ (idx ⟨r + t.val, by omega⟩)) +
        A ⟨2 * r, by omega⟩ (idx ⟨2 * r, by omega⟩) := by
    intro idx
    rw [Fin.sum_univ_castSucc]
    congr 1
    have heq : ∑ t : Fin (2 * r), A t.castSucc (idx t.castSucc) =
        ∑ t : Fin (r + r), A (finCongr (by omega : r + r = 2 * r) t).castSucc
          (idx (finCongr (by omega : r + r = 2 * r) t).castSucc) :=
      (Equiv.sum_comp (finCongr (by omega : r + r = 2 * r))
        fun t => A t.castSucc (idx t.castSucc)).symm
    rw [heq, Fin.sum_univ_add]
    rfl
  constructor
  · rintro ⟨i, j, k, hsum⟩
    set u := tupleEquiv r n (ordU[i.val]'(by omega))
    set v := tupleEquiv r n (ordV[j.val]'(by omega))
    refine ⟨fun t : Fin (2 * r + 1) =>
      if h1 : t.val < r then u ⟨t.val, h1⟩
      else if h2 : t.val < 2 * r then v ⟨t.val - r, by omega⟩
      else k, ?_⟩
    rw [hsplit]
    have h1 : (∑ t : Fin r, A ⟨t.val, by omega⟩
        (if h1 : t.val < r then u ⟨t.val, h1⟩
         else if h2 : t.val < 2 * r then v ⟨t.val - r, by omega⟩ else k)) =
        ∑ t : Fin r, A ⟨t.val, by omega⟩ (u t) :=
      Finset.sum_congr rfl fun t _ => by simp only [t.isLt, ↓reduceDIte, Fin.eta]
    have h2 : (∑ t : Fin r, A ⟨r + t.val, by omega⟩
        (if h1 : r + t.val < r then u ⟨r + t.val, h1⟩
         else if h2 : r + t.val < 2 * r then v ⟨r + t.val - r, by omega⟩ else k)) =
        ∑ t : Fin r, A ⟨r + t.val, by omega⟩ (v t) :=
      Finset.sum_congr rfl fun t _ => by
        have hn1 : ¬ (r + t.val < r) := by omega
        have hn2 : r + t.val < 2 * r := by omega
        simp only [hn1, hn2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have h3 : (if h1 : 2 * r < r then u ⟨2 * r, h1⟩
        else if h2 : 2 * r < 2 * r then v ⟨2 * r - r, by omega⟩ else k) = k := by
      have hn1 : ¬ (2 * r < r) := by omega
      have hn2 : ¬ (2 * r < 2 * r) := by omega
      simp only [hn1, hn2, ↓reduceDIte]
    rw [h1, h2, h3]
    exact hsum
  · rintro ⟨idx, hsum⟩
    obtain ⟨pi, hpi, hpi_eq⟩ := List.mem_iff_getElem.mp (hU_perm.symm.subset
      (List.mem_finRange ((tupleEquiv r n).symm fun t => idx ⟨t.val, by omega⟩)))
    obtain ⟨pj, hpj, hpj_eq⟩ := List.mem_iff_getElem.mp (hV_perm.symm.subset
      (List.mem_finRange ((tupleEquiv r n).symm fun t => idx ⟨r + t.val, by omega⟩)))
    refine ⟨⟨pi, by omega⟩, ⟨pj, by omega⟩, idx ⟨2 * r, by omega⟩, ?_⟩
    simp only [hpi_eq, hpj_eq, Equiv.apply_symm_apply]
    rwa [hsplit] at hsum

private lemma realOddKSum_pos_spec {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (A : Fin (2 * r + 1) → Fin n → ℝ) :
    let N := n ^ r
    let s := oddKSumBlockSize r n
    let g := (N + s - 1) / s
    ((realOddKSum r n).eval (honestLinearOracle (concatK A)) = true ↔ HasKSum A) ∧
    (realOddKSum r n).countQueries (honestLinearOracle (concatK A)) ≤
      2 * (r * n) * Nat.clog 2 (N + 1) + 2 * (N - 1) +
        (2 * (r * n) * Nat.clog 2 (N + 1) + 2 * (N - 1) +
          (2 * (2 * r * n) * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
            n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)))) := by
  intro N s g
  have hcond : 1 ≤ r ∧ 0 < n := ⟨hr, hn⟩
  have hNr : 0 < N := Nat.pow_pos hn
  unfold realOddKSum
  rw [dite_eq_left hcond]
  simp only [FreeM.eval_bind, FreeM.countQueries_bind, eval_weakenLinear, countQueries_weakenLinear]
  set x := concatK A
  set U₀ : Fin N → LinearQuery ((2 * r + 1) * n) r := fun i =>
    LinearQuery.sumCoords fun t : Fin r =>
      finProdFinEquiv (⟨t.val, by omega⟩, tupleEquiv r n i t)
  set V₀ : Fin N → LinearQuery ((2 * r + 1) * n) r := fun j =>
    LinearQuery.sumCoords fun t : Fin r =>
      finProdFinEquiv (⟨r + t.val, by omega⟩, tupleEquiv r n j t)
  set W : Fin n → LinearQuery ((2 * r + 1) * n) 1 := fun k =>
    LinearQuery.coord (finProdFinEquiv (⟨2 * r, by omega⟩, k))
  obtain ⟨hU_pw, hU_perm⟩ := eval_fredmanSort U₀ (realizableLexPerms ℝ U₀) x
    (lexRankPerm_mem_realizableLexPerms ℝ U₀ x)
  obtain ⟨hV_pw, hV_perm⟩ := eval_fredmanSort V₀ (realizableLexPerms ℝ V₀) x
    (lexRankPerm_mem_realizableLexPerms ℝ V₀ x)
  set ordU := (fredmanSort U₀ (realizableLexPerms ℝ U₀)).eval (honestLinearOracle x)
  set ordV := (fredmanSort V₀ (realizableLexPerms ℝ V₀)).eval (honestLinearOracle x)
  have hlen : ordU.length = N ∧ ordV.length = N :=
    ⟨by rw [hU_perm.length_eq, List.length_finRange],
     by rw [hV_perm.length_eq, List.length_finRange]⟩
  rw [dite_eq_left hlen]
  set U : Fin N → LinearQuery ((2 * r + 1) * n) r := fun i => U₀ (ordU[i.val]'(by omega))
  set V : Fin N → LinearQuery ((2 * r + 1) * n) r := fun j => V₀ (ordV[j.val]'(by omega))
  set S_U : Finset (Fin ((2 * r + 1) * n)) := Finset.univ.filter fun idx =>
    0 ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < r
  set S_V : Finset (Fin ((2 * r + 1) * n)) := Finset.univ.filter fun idx =>
    r ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < 2 * r
  set S_UV : Finset (Fin ((2 * r + 1) * n)) := Finset.univ.filter fun idx =>
    0 ≤ (finProdFinEquiv.symm idx).fst.val ∧ (finProdFinEquiv.symm idx).fst.val < 2 * r
  have hU₀_supp : ∀ i j, j ∉ S_U → (U₀ i).weights j = 0 := fun _ _ hj =>
    sumCoords_finProd_supp _ (fun t => ⟨Nat.zero_le _, t.isLt⟩) hj
  have hV₀_supp : ∀ i j, j ∉ S_V → (V₀ i).weights j = 0 := fun _ _ hj =>
    sumCoords_finProd_supp _ (fun t => by dsimp only; omega) hj
  have hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0 := fun _ _ hj =>
    sumCoords_finProd_supp _ (fun t => ⟨Nat.zero_le _, by dsimp only; omega⟩) hj
  have hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0 := fun _ _ hj =>
    sumCoords_finProd_supp _ (fun t => ⟨Nat.zero_le _, by dsimp only; omega⟩) hj
  have hs : 1 ≤ s := le_min hNr (le_max_left 1 _)
  obtain ⟨hgp_ev, hgp_q⟩ := gpThreeWaySearch_spec hr hNr U V W S_UV hU_supp hV_supp s hs false
    (fun _ _ _ => true) x (mono_of_pairwise_lexLt hU_pw hlen.1)
    (mono_of_pairwise_lexLt hV_pw hlen.2) (fun h => absurd h Bool.false_ne_true)
    (fun _ _ _ _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [hgp_ev]
    simpa only [true_and, U, V, U₀, V₀, W, x, LinearQuery.eval_sumCoords, LinearQuery.eval_coord,
      concatK_apply] using oddKSum_hasKSum_iff_threeWay A ordU ordV hU_perm hV_perm hlen
  · have hSU_card : S_U.card = r * n := by
      simpa only [Nat.sub_zero] using card_finProd_fst_Ico (K := 2 * r + 1) (n := n)
        (lo := 0) (hi := r) (Nat.zero_le _) (by omega)
    have hSV_card : S_V.card = r * n := by
      simpa only [show 2 * r - r = r by omega] using card_finProd_fst_Ico (K := 2 * r + 1) (n := n)
        (lo := r) (hi := 2 * r) (by omega) (by omega)
    have hSUV_card : S_UV.card = 2 * r * n := by
      simpa only [Nat.sub_zero] using card_finProd_fst_Ico (K := 2 * r + 1) (n := n)
        (lo := 0) (hi := 2 * r) (Nat.zero_le _) (by omega)
    have hqU := countQueries_fredmanSort_realizable_le ℝ U₀ S_U hU₀_supp x
    have hqV := countQueries_fredmanSort_realizable_le ℝ V₀ S_V hV₀_supp x
    simp only [Bool.false_eq_true, ↓reduceIte, hSU_card, hSV_card, hSUV_card] at hqU hqV hgp_q
    exact Nat.add_le_add hqU (Nat.add_le_add hqV hgp_q)

/-- Correctness of the `(2 * k - 2)`-linear decision tree for odd Real `k`-SUM
(`k = 2 * r + 1 ≥ 3`, `r ≥ 1`). -/
theorem eval_realOddKSum {r n : ℕ} (hr : 1 ≤ r) (A : Fin (2 * r + 1) → Fin n → ℝ) :
    (realOddKSum r n).eval (honestLinearOracle (concatK A)) = true ↔ HasKSum A := by
  by_cases hn : 0 < n
  · exact (realOddKSum_pos_spec hr hn A).1
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    unfold realOddKSum
    have hnot : ¬ (1 ≤ r ∧ 0 < 0) := by omega
    simp only [hnot, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff, HasKSum,
      not_exists]
    intro idx; exact (idx ⟨0, by omega⟩).elim0

private lemma mul_div_sqrt_mul_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (c / Real.sqrt (a * b)) * b = c * Real.sqrt a * Real.sqrt b := by
  have hpa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_mul ha.le]
  field_simp
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  ring

private lemma oddKSumBlockSize_sq_le {r n : ℕ} (hn : 2 ≤ n) :
    oddKSumBlockSize r n * oddKSumBlockSize r n ≤ n * logParam n := by
  have hL3 : 3 ≤ logParam n := three_le_logParam hn
  have hsq2 : 2 ≤ Nat.sqrt (n * logParam n) := by rw [Nat.le_sqrt]; nlinarith
  have hs_le_sqrt : oddKSumBlockSize r n ≤ Nat.sqrt (n * logParam n) := by
    have h1 : oddKSumBlockSize r n ≤ max 1 (Nat.sqrt (n * logParam n)) := min_le_right _ _
    rwa [max_eq_right (by omega)] at h1
  exact (Nat.mul_le_mul hs_le_sqrt hs_le_sqrt).trans (Nat.sqrt_le (n * logParam n))

private lemma oddKSum_stair_real_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    let N := n ^ r
    let L := logParam n
    let s := oddKSumBlockSize r n
    let g := (N + s - 1) / s
    let X := (N : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)
    ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤ 10 * X := by
  have hpos : 0 < n := by omega
  have hNr : 0 < n ^ r := Nat.pow_pos hpos
  set N := n ^ r
  set L := logParam n
  set s := oddKSumBlockSize r n
  set g := (N + s - 1) / s
  set X := (N : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)
  have hL3 : 3 ≤ L := three_le_logParam hn
  have h2L3n : 2 * L ≤ 3 * n := two_mul_logParam_le hn
  have hs_le_sq : s * s ≤ n * L := oddKSumBlockSize_sq_le hn
  have hlog_ss : Nat.log 2 (s * s) + 2 ≤ 2 * L + 1 := by
    have h1 : Nat.log 2 (s * s) ≤ Nat.log 2 (n * L) := Nat.log_mono_right (b := 2) hs_le_sq
    have h2 : Nat.log 2 (n * L) < 2 * L := nat_log_mul_logParam_lt hn
    omega
  have hX_nn : 0 ≤ X := by positivity
  have hnL_le_X : (n : ℝ) * (L : ℝ) ≤ (5 / 4 : ℝ) * X := oddKSum_nL_le_X hr hn h2L3n
  have h2L1 : (2 * (L : ℝ) + 1) ≤ (7 / 3 : ℝ) * (L : ℝ) := by
    have hL3' : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL3
    linarith only [hL3']
  by_cases hN_le_sq : N ≤ Nat.sqrt (n * L)
  · have hs_eq : s = N := by
      unfold s oddKSumBlockSize
      rw [min_eq_left (hN_le_sq.trans (le_max_right 1 _))]
    have hg1 : g = 1 := by
      unfold g; rw [hs_eq]
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
        (Nat.div_pos (by omega) hNr)
    have hnat : n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) ≤ n * (2 * L + 1) := by
      rw [hg1, show 2 * 1 - 1 = 1 by rfl, one_mul]
      exact Nat.mul_le_mul_left n hlog_ss
    have hr1 : ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * (L : ℝ) + 1) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hc
    nlinarith only [hr1, hnL_le_X, h2L1, hX_nn, Nat.cast_nonneg (α := ℝ) n]
  · push Not at hN_le_sq
    have hsq2 : 2 ≤ Nat.sqrt (n * L) := by rw [Nat.le_sqrt]; nlinarith
    have hs_eq : s = Nat.sqrt (n * L) := by
      change min N (max 1 (Nat.sqrt (n * L))) = Nat.sqrt (n * L)
      rw [max_eq_right (by omega : 1 ≤ Nat.sqrt (n * L)), min_eq_right (le_of_lt hN_le_sq)]
    have hs2 : 2 ≤ s := by rw [hs_eq]; exact hsq2
    have hlt_succ : n * L < (s + 1) * (s + 1) := by rw [hs_eq]; exact Nat.lt_succ_sqrt (n * L)
    have hsqrt_lt : Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 :=
      sqrt_mul_lt_succ_of_lt hlt_succ
    have hs_lower : (2 / 3 : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) ≤ (s : ℝ) := by
      have hs2' : (2 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs2
      linarith only [hs2', hsqrt_lt]
    have hg_le : g ≤ N / s + 1 := ceil_div_le_div_succ (by omega)
    have hnat : n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) ≤
        n * (2 * (N / s) + 1) * (2 * L + 1) := by
      have h1 := Nat.mul_le_mul (by omega : 2 * g - 1 ≤ 2 * (N / s) + 1) hlog_ss
      calc n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2))
          ≤ n * ((2 * (N / s) + 1) * (2 * L + 1)) := Nat.mul_le_mul_left n h1
        _ = n * (2 * (N / s) + 1) * (2 * L + 1) := by ring
    have hr1 : ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤
        (n : ℝ) * (2 * ((N / s : ℕ) : ℝ) + 1) * (2 * (L : ℝ) + 1) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hc
    have hdiv_sqrt : ((N / s : ℕ) : ℝ) ≤
        (3 / 2 : ℝ) * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) :=
      div_le_mul_div_of_lower (N := N) (by omega) (by norm_num) (by positivity) (by norm_num)
        hs_lower
    have hmul_div : (n : ℝ) * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ) = X :=
      mul_div_sqrt_mul_eq (by positivity) (by positivity)
    have hA : 2 * ((N / s : ℕ) : ℝ) + 1 ≤
        3 * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) + 1 := by linarith only [hdiv_sqrt]
    have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)) h2L1
      (by positivity) (by positivity)
    have hstep2 : (n : ℝ) * (3 * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) + 1) *
          ((7 / 3 : ℝ) * (L : ℝ)) =
        7 * ((n : ℝ) * ((N : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ)) +
        (7 / 3 : ℝ) * ((n : ℝ) * (L : ℝ)) := by ring
    rw [hstep2, hmul_div] at hstep1
    linarith only [hr1, hstep1, hnL_le_X, hX_nn]

private lemma oddKSum_clog_bounds {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    let N := n ^ r
    let L := logParam n
    let s := oddKSumBlockSize r n
    let g := (N + s - 1) / s
    g * (s * (s - 1)) ≤ 2 * N * s ∧
    Nat.clog 2 (N + 1) ≤ r * L ∧
    Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * r * L + 1 := by
  have hpos : 0 < n := by omega
  have hNr : 0 < n ^ r := Nat.pow_pos hpos
  set N := n ^ r
  set L := logParam n
  set s := oddKSumBlockSize r n
  set g := (N + s - 1) / s
  have hs : 1 ≤ s := le_min hNr (le_max_left 1 _)
  have hs_le_N : s ≤ N := min_le_left _ _
  have hgs_le : g * s ≤ N + s := ceil_div_mul_le hs
  have hm_le : g * (s * (s - 1)) ≤ 2 * N * s := by
    rw [show g * (s * (s - 1)) = (g * s) * (s - 1) by ring]
    calc (g * s) * (s - 1) ≤ (N + s) * s := Nat.mul_le_mul hgs_le (by omega)
      _ ≤ (N + N) * s := Nat.mul_le_mul_right s (by omega)
      _ = 2 * N * s := by ring
  have hclog_N : Nat.clog 2 (N + 1) ≤ r * L := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have h1 : n + 1 ≤ 2 ^ L := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
      unfold L logParam
      omega
    have h2 : ∀ k : ℕ, 1 ≤ k → n ^ k + 1 ≤ (n + 1) ^ k := by
      intro k
      induction k with
      | zero => omega
      | succ k ihk =>
        intro _
        by_cases hk : 1 ≤ k
        · have hprev := ihk hk
          have hpow1 : 1 ≤ n ^ k := Nat.one_le_pow k n hpos
          rw [pow_succ, pow_succ]
          nlinarith
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [zero_add, pow_one, le_refl]
    calc N + 1 ≤ (n + 1) ^ r := h2 r hr
      _ ≤ (2 ^ L) ^ r := Nat.pow_le_pow_left h1 r
      _ = 2 ^ (r * L) := by rw [← pow_mul, mul_comm]
  have hclog_m : Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 2 * r * L + 1 := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
    have hm2 : g * (s * (s - 1)) + 1 ≤ 2 * (N + 1) * (N + 1) := by
      have : 2 * N * s ≤ 2 * N * N := Nat.mul_le_mul_left (2 * N) hs_le_N
      nlinarith
    have hN1 : N + 1 ≤ 2 ^ (r * L) :=
      (Nat.le_pow_clog (by decide : 1 < 2) (N + 1)).trans (Nat.pow_le_pow_right (by omega) hclog_N)
    calc g * (s * (s - 1)) + 1 ≤ 2 * (N + 1) * (N + 1) := hm2
      _ ≤ 2 * 2 ^ (r * L) * 2 ^ (r * L) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN1) hN1
      _ = 2 ^ (2 * r * L + 1) := by
          rw [mul_assoc, ← pow_add, ← two_mul, show 2 * (r * L) = 2 * r * L by ring, ← pow_succ']
  exact ⟨hm_le, hclog_N, hclog_m⟩

private lemma sqrt_logParam_le_five_fourths_logb {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog2 := two_le_real_logb hn
  have hlog_nat := nat_log_le_real_logb (n := n + 2) (by omega)
  have hLdef : (logParam n : ℝ) = (Nat.log 2 (n + 2) : ℝ) + 1 := by
    unfold logParam
    rw [Nat.cast_add, Nat.cast_one]
  have hL_le : (logParam n : ℝ) ≤ (25 / 16 : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    linarith only [hlog2, hlog_nat, hLdef]
  have h2 := Real.sqrt_le_sqrt hL_le
  rw [Real.sqrt_mul (by norm_num),
    show Real.sqrt (25 / 16 : ℝ) = (5 / 4 : ℝ) by
      rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
  exact h2

private lemma oddKSum_real_bound_core {r n q : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hq : let N := n ^ r
      let s := oddKSumBlockSize r n
      let g := (N + s - 1) / s
      q ≤ 2 * (r * n) * Nat.clog 2 (N + 1) + 2 * (N - 1) +
        (2 * (r * n) * Nat.clog 2 (N + 1) + 2 * (N - 1) +
          (2 * (2 * r * n) * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) +
            n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2))))) :
    (q : ℝ) ≤ (32 * (r : ℝ) ^ 2 + 24) * (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) *
      Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  set N := n ^ r
  set L := logParam n
  set s := oddKSumBlockSize r n
  set g := (N + s - 1) / s
  have hL3 : 3 ≤ L := three_le_logParam hn
  obtain ⟨hm_le, hclog_N, hclog_m⟩ := oddKSum_clog_bounds hr hn
  set X := (N : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ)
  have hX_eq : (N : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) = X := by
    rw [Real.sqrt_mul (by positivity)]
    ring
  have hX_nn : 0 ≤ X := by positivity
  have hnL_le_X : (n : ℝ) * (L : ℝ) ≤ (5 / 4 : ℝ) * X :=
    oddKSum_nL_le_X hr hn (two_mul_logParam_le hn)
  have hN_le_X : (N : ℝ) ≤ (1 / 2 : ℝ) * X := by
    have hsq_ge : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      cast_nlinarith
    rw [← hX_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsq_real : (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) :=
    nat_le_sqrt_mul_of_sq_le (oddKSumBlockSize_sq_le hn)
  have hstair_r : ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) ≤ 10 * X :=
    oddKSum_stair_real_le hr hn
  have hlog_terms : 2 * (r * n) * Nat.clog 2 (N + 1) + 2 * (r * n) * Nat.clog 2 (N + 1) +
      2 * (2 * r * n) * Nat.clog 2 (g * (s * (s - 1)) + 1) ≤ 12 * r ^ 2 * (n * L) + 4 * r * n := by
    have h1 := Nat.mul_le_mul_left (2 * (r * n)) hclog_N
    have h2 := Nat.mul_le_mul_left (2 * (2 * r * n)) hclog_m
    have h3 : 2 * (r * n) * (r * L) + 2 * (r * n) * (r * L) + 2 * (2 * r * n) * (2 * r * L + 1) =
        12 * r ^ 2 * (n * L) + 4 * r * n := by ring
    linarith only [h1, h2, h3]
  have htot_nat : q ≤ (12 * r ^ 2 * (n * L) + 4 * r * n) + (4 * N + 4 * N * s) +
      n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) := by
    have h1 : g * (s * (s - 1)) - 1 ≤ 2 * N * s := (Nat.sub_le _ 1).trans hm_le
    have hN1 : N - 1 ≤ N := Nat.sub_le N 1
    dsimp only at hq
    linarith only [hq, hlog_terms, h1, hN1]
  have htot_r : (q : ℝ) ≤
      (12 * (r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ)) + 4 * (r : ℝ) * (n : ℝ)) +
      (4 * (N : ℝ) + 4 * ((N : ℝ) * (s : ℝ))) +
      ((n * ((2 * g - 1) * (Nat.log 2 (s * s) + 2)) : ℕ) : ℝ) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr htot_nat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_assoc (4 : ℝ) (N : ℝ) (s : ℝ)] at hc
    exact hc
  have h4rn : 4 * (r : ℝ) * (n : ℝ) ≤ (4 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hL3' : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL3
    have hr_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr1]
    calc 4 * (r : ℝ) * (n : ℝ) = (4 / 3 : ℝ) * ((r : ℝ) * ((n : ℝ) * 3)) := by ring
      _ ≤ (4 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hr_sq (mul_le_mul_of_nonneg_left hL3' (Nat.cast_nonneg n))
              (by positivity) (by positivity))
            (by norm_num)
  have h4Ns : 4 * ((N : ℝ) * (s : ℝ)) ≤ 4 * X := by
    rw [← hX_eq]
    nlinarith only [hsq_real, Nat.cast_nonneg (α := ℝ) N]
  have hq_X : (q : ℝ) ≤ (20 * (r : ℝ) ^ 2 + 16) * X := by
    have h1 : (40 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) ≤
        (40 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((5 / 4 : ℝ) * X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnL_le_X (by positivity)) (by norm_num)
    have h2 : (40 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((5 / 4 : ℝ) * X)) ≤ 20 * ((r : ℝ) ^ 2 * X) := by
      have hnn : 0 ≤ (r : ℝ) ^ 2 * X := by positivity
      linarith only [hnn]
    have h3 : (12 : ℝ) * (r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ)) +
        (4 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) =
        (40 / 3 : ℝ) * ((r : ℝ) ^ 2 * ((n : ℝ) * (L : ℝ))) := by ring
    rw [show (20 * (r : ℝ) ^ 2 + 16) * X = 20 * ((r : ℝ) ^ 2 * X) + 16 * X by ring]
    linarith only [htot_r, h4rn, h4Ns, hN_le_X, hstair_r, h1, h2, h3]
  have hcast : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_ofNat]
  rw [hcast, real_rpow_odd_half]
  have hX_logb : X ≤ (5 / 4 : ℝ) * ((n : ℝ) ^ r * Real.sqrt (n : ℝ) *
      Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))) := by
    have hN_cast : (N : ℝ) = (n : ℝ) ^ r := by unfold N; rw [Nat.cast_pow]
    have hmul := mul_le_mul_of_nonneg_left (sqrt_logParam_le_five_fourths_logb hn)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Real.sqrt_nonneg (n : ℝ)))
    rw [show X = (N : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (L : ℝ) from rfl, ← hN_cast]
    linarith only [hmul]
  have hnn : 0 ≤ (n : ℝ) ^ r * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) :=
    by positivity
  have hr2_nn : 0 ≤ (r : ℝ) ^ 2 := by positivity
  have hmul_c := mul_le_mul_of_nonneg_left hX_logb (by positivity : 0 ≤ 20 * (r : ℝ) ^ 2 + 16)
  nlinarith only [hq_X, hmul_c, hnn, hr2_nn]

/-- Sub-`n^{⌈k/2⌉}` query bound for odd Real `k`-SUM (`k = 2 * r + 1 ≥ 3`, `r ≥ 1`):
at most `(32 * r ^ 2 + 24) * n ^ ((2 * r + 1) / 2) * √(log₂ (n + 2))` ternary `(2 * k - 2)`-linear
queries for all `r ≥ 1` and all `n` (beating the `Ω(n^{(k + 1) / 2})` `k`-linear barrier by
`Ω(√(n / log n))` for every odd `k ≥ 3`). -/
theorem countQueries_realOddKSum_le {r n : ℕ} (hr : 1 ≤ r)
    (A : Fin (2 * r + 1) → Fin n → ℝ) :
    ((realOddKSum r n).countQueries (honestLinearOracle (concatK A)) : ℝ) ≤
      (32 * (r : ℝ) ^ 2 + 24) * (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) *
        Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 =>
    have hnot : ¬ (1 ≤ r ∧ 0 < 0) := by omega
    simp only [realOddKSum, hnot, ↓reduceDIte, FreeM.countQueries_pure, Nat.cast_zero]
    rw [Real.zero_rpow (by positivity)]
    simp only [mul_zero, zero_mul, le_refl]
  | 1 =>
    have hq := (realOddKSum_pos_spec hr (by omega : 0 < 1) A).2
    have h1 : (realOddKSum r 1).countQueries (honestLinearOracle (concatK A)) ≤ 4 * r + 2 := by
      have hs : oddKSumBlockSize r 1 = 1 := by
        unfold oddKSumBlockSize
        simp only [one_pow]
        exact min_eq_left (le_max_left 1 _)
      have hc2 : Nat.clog 2 2 = 1 := by decide
      have hc1 : Nat.clog 2 1 = 0 := by decide
      have hl1 : Nat.log 2 1 = 0 := by decide
      rw [hs] at hq
      simp only [one_pow, mul_one, Nat.add_sub_cancel, Nat.div_one, Nat.sub_self, mul_zero,
        zero_add, hc2, hc1, hl1] at hq
      omega
    have hsqrt := one_le_sqrt_logb_add_two 1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsqrt ⊢
    cast_nlinarith [sq_nonneg ((r : ℝ) - 1)]
  | n + 2 =>
    exact oddKSum_real_bound_core hr (by omega) (realOddKSum_pos_spec hr (by omega) A).2

end Cslib.Query.ThreeSum
