/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.RaoEncodingStep
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Alweiss–Lovett–Wu–Zhang improved sunflower lemma via Shannon entropy

A family `F` of finite sets is *`κ`-spread* (`Cslib.IsSpread`) if every subset `T` is contained in
at most `κ ^ (-#T) · #F` members of `F`, written division-free as
`κ ^ #T * #(F.filter (T ⊆ ·)) ≤ #F` ([AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483
Definition 1.10, omitting the `|F| ≥ κ ^ w` size side condition as in [Rao2020]). (Unlike
`Cslib.Probability.Spread.IsSpread`, which uses Talagrand's small-parameter `q`-spread convention
on real mass functions over a `[Fintype ι]` ground set, `Cslib.IsSpread` uses the ALWZ
large-parameter `κ ≥ 1` division-free convention on finite families `F : Finset (Finset α)` over an
arbitrary ground type `α`.)

The **Alweiss–Lovett–Wu–Zhang spread lemma** ([AlweissLovettWuZhang2021], Section 1 /
arXiv:1908.08483 Definition 1.5; cf. [Rao2020], Lemma 4 for uniform fixed-size subsets) states that
for a nonempty `κ`-spread family of sets of size at most `w` with `κ ≥ spreadThreshold r w`, a
`1 / r`-random subset `W` of the ground set contains a member of `F` with probability strictly
greater than `1 - 1 / r` (`Cslib.spread_lemma`). A union bound over a uniformly random `r`-coloring
then yields `r` pairwise disjoint sets (`Cslib.exists_pairwiseDisjoint_of_isSpread`,
[AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483 Lemma 1.6; [Rao2020], Lemma 2).

Passing to a maximal heavy link reduces any `w`-uniform family of size exceeding
`improvedSunflowerBound r w = (spreadThreshold r w) ^ w` to a `spreadThreshold r w`-spread family
of nonempty sets, proving the **Alweiss–Lovett–Wu–Zhang improved sunflower lemma**
(`Cslib.containsSunflower_of_improvedSunflowerBound_lt`, [AlweissLovettWuZhang2021], Section 1;
[Rao2020], Theorem 1) with base `Θ(r · log(r w) · log(r · log(r w)))` — strictly improving the
`r`-dependence of [AlweissLovettWuZhang2021] (`(C r ^ 3 log w log log w) ^ w`) and exponentially
smaller in `w` than the Erdős–Rado factorial bound `(r - 1) ^ w * w!` (`Cslib.sunflowerBound`,
[ErdosRado1960], Theorem), as certified by
`Cslib.improvedSunflowerBound_lt_sunflowerBound_eventually`.

## Proof architecture

We use a two-stage uniform-density Shannon-entropy variant of the spread-lemma proof (after
[AlweissLovettWuZhang2021], [Rao2020], and Tao's Shannon-entropy exposition):

1. **One-round entropy contraction (`one_round_entropy_shrink`):** Given an indexed family
   `A : ι → Finset α` with `κ ^ #T * #{i | T ⊆ A i} ≤ |ι|` and an independent `q`-random subset
   `W ~ bernoulliSubsetPMF q`, let `S*(Z)` be a minimum-cardinality member `A j ⊆ Z` and
   `nextSet W i := S*(W ∪ A i) \ W`. Combining the chain rule
   (`PMF.entropy_chain_rule_deterministic`), Gibbs's inequality
   (`PMF.entropy_le_sum_mul_surprisal`), product entropy (`PMF.entropy_pi`), and `κ`-spreadness on
   `T = A i ∩ S*(W ∪ A i)` yields
   `𝔼_{W, i}[#(nextSet W i)] · log₂ κ ≤ 𝔼_i[#(A i)] · log₂(2 / q)`.
2. **Multi-round iteration (`multi_round_spread_miss_prob_le`):** Because `nextSet W i ⊆ A i` and
   `nextSet W i ∪ W` contains some `A j`, iterating `m` independent layers of density `q` preserves
   `κ`-spreadness with the exact same `κ` and contracts expected residual size by
   `(log₂(2 / q) / log₂ κ) ^ m`. Setting `q = 1 - (1 - 1 / r) ^ (1 / m)` makes the union of the `m`
   layers have the *exact* law `bernoulliSubsetPMF (1 / r)` without an auxiliary monotone coupling,
   and Markov's inequality bounds the miss probability below `1 / r`.
3. **Coloring & maximal-link reduction:** A uniform `r`-coloring `c : α → Fin r` has marginal
   `bernoulliSubsetPMF (1 / r)` on every color class, yielding `r` pairwise disjoint petals; taking
   a maximal heavy subset `T` lifts this to an `r`-sunflower with core `T` for any `w`-uniform
   family (and via size pigeonhole to any family of sets of size at most `w`).

## Scope

This module proves the spread lemma and improved sunflower lemma with the explicit computable
threshold `spreadThreshold r w = 16 * r * s * L`, where `s = Nat.clog 2 (2 * r * max 1 w)` and
`L = 2 * Nat.clog 2 (4 * r * max 1 s)`, achieving the `Θ(r log(r w) log(r log(r w)))` base and
exponentially beating `Cslib.sunflowerBound` as `w → ∞`. Because the one-round contraction
conditions on `T = A i ∩ S*(W ∪ A i)` with a single uniform layer density `q`, it retains the inner
`L = Θ(log(r log(r w)))` factor; sharper bounds removing the iterated logarithm (such as Rao's
`(C r log(r w)) ^ w` or the `O(r log w)` sharpening) can build directly on the reusable reductions
`Cslib.exists_pairwiseDisjoint_of_isSpread_fin_lift`,
`Cslib.containsSunflower_of_pow_lt_of_spread_disjoint`, and
`Cslib.containsSunflower_of_forall_card_le_of_uniform`.

## Main definitions

* `Cslib.IsSpread`: `κ`-spreadness of a finite set family ([AlweissLovettWuZhang2021], Section 1 /
  arXiv:1908.08483 Definition 1.10, omitting `|F| ≥ κ ^ w` as in [Rao2020]).
* `Cslib.bernoulliSubsetPMF`: `q`-random subset of a finite ground type.
* `Cslib.spreadThreshold`, `Cslib.improvedSunflowerBound`: explicit computable ALWZ spread
  threshold and sunflower size bound.

## Main results

* `Cslib.bernoulliSubsetPMF_apply`, `Cslib.bernoulliSubsetPMF_bind_union`,
  `Cslib.bernoulliSubsetPMF_map_compl`,
  `Cslib.bernoulliSubsetPMF_toOuterMeasure_coe_eq_ratBernProb`: point-mass formula, independent
  union-of-layers identity, complement law, and exact rational-rate agreement with
  `Cslib.SetFamily.ratBernProb` for `Cslib.bernoulliSubsetPMF`.
* `Cslib.multi_round_spread_miss_prob_le`: general `m`-round spread miss-probability bound
  `(log₂(2 / q) / log₂ κ) ^ m · w` for any `κ`-spread family of sets of size at most `w`.
* `Cslib.spread_lemma`: **Alweiss–Lovett–Wu–Zhang spread lemma** ([AlweissLovettWuZhang2021],
  Section 1 / arXiv:1908.08483 Definition 1.5; cf. [Rao2020], Lemma 4) — a `1 / r`-random subset
  contains a member of any `(spreadThreshold r w)`-spread family of sets of size at most `w` with
  probability strictly greater than `1 - 1 / r`.
* `Cslib.exists_pairwiseDisjoint_of_isSpread_fin_lift`: lifts any finite-ground-type `κ`-spread
  pairwise-disjoint extractor to an arbitrary ground type `α`.
* `Cslib.exists_pairwiseDisjoint_of_isSpread`: every `(spreadThreshold r w)`-spread family of
  nonempty sets of size at most `w` contains `r` pairwise disjoint sets ([AlweissLovettWuZhang2021],
  Section 1 / arXiv:1908.08483 Lemma 1.6; [Rao2020], Lemma 2).
* `Cslib.containsSunflower_of_pow_lt_of_spread_disjoint`: maximal heavy-link reduction from any
  `κ`-spread pairwise-disjoint extractor to the sunflower lemma for `w`-uniform families exceeding
  `κ ^ w` sets.
* `Cslib.containsSunflower_of_forall_card_le_of_uniform`: non-uniform size-pigeonhole reduction
  from any monotone uniform sunflower bound `B k` to `(w + 1) * B w`.
* `Cslib.containsSunflower_of_improvedSunflowerBound_lt`: **Alweiss–Lovett–Wu–Zhang improved
  sunflower lemma** ([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1) for `w`-uniform
  families of size strictly exceeding `improvedSunflowerBound r w`.
* `Cslib.containsSunflower_of_forall_card_le_improved`: corollary for non-uniform families of sets
  of size at most `w` exceeding `(w + 1) * improvedSunflowerBound r w`.
* `Cslib.improvedSunflowerBound_lt_sunflowerBound_eventually`: asymptotic domination over the
  Erdős–Rado bound `Cslib.sunflowerBound` ([ErdosRado1960], Theorem) for every `2 ≤ r`.

## References

* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved Bounds for the Sunflower
  Lemma*][AlweissLovettWuZhang2021], Section 1 (arXiv:1908.08483, Theorem 1.4, Definition 1.5,
  Lemma 1.6, Definition 1.10)
* [A. Rao, *Coding for Sunflowers*][Rao2020], Theorem 1, Lemma 2, and Lemma 4
* [P. Erdős, R. Rado, *Intersection Theorems for Systems of Sets*][ErdosRado1960], Theorem
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace Cslib

open Probability
open scoped Cslib.Probability.PMF

/-! ### Section 1: Spread families and explicit ALWZ parameters -/

section Definitions

variable {α : Type*} [DecidableEq α]

/-- A family `F` of finite sets is **`κ`-spread** if every subset `T` is contained in at most
`κ ^ (-#T) · #F` members of `F`, stated division-free as
`κ ^ #T * #(F.filter (T ⊆ ·)) ≤ #F` ([AlweissLovettWuZhang2021], Section 1 / arXiv:1908.08483
Definition 1.10, omitting the `|F| ≥ κ ^ w` size side condition as in [Rao2020]). -/
@[expose] def IsSpread (κ : ℝ) (F : Finset (Finset α)) : Prop :=
  ∀ T : Finset α, κ ^ T.card * (F.filter fun S => T ⊆ S).card ≤ F.card

/-- Spreadness is antitone in `κ` for `0 ≤ κ₁ ≤ κ₂`. -/
theorem IsSpread.mono {κ₁ κ₂ : ℝ} {F : Finset (Finset α)} (hκ : 0 ≤ κ₁) (hle : κ₁ ≤ κ₂)
    (h : IsSpread κ₂ F) : IsSpread κ₁ F := fun T =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hle T.card) (Nat.cast_nonneg _)).trans (h T)

/-- Equivalent negative-exponent form of `κ`-spreadness for `0 < κ`. -/
theorem IsSpread.card_filter_le {κ : ℝ} {F : Finset (Finset α)} (h : IsSpread κ F)
    (hκ : 0 < κ) (T : Finset α) :
    ((F.filter fun S => T ⊆ S).card : ℝ) ≤ κ ^ (-(T.card : ℤ)) * F.card := by
  have hpos : 0 < κ ^ T.card := pow_pos hκ T.card
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact h T

/-- The `q`-random subset of a finite ground type `α`: each element is included independently with
probability `q ∈ [0, 1]`. -/
noncomputable def bernoulliSubsetPMF [Fintype α] (q : Set.Icc (0 : ℝ) 1) :
    PMF (Finset α) :=
  (PMF.pi fun _ : α => PMF.coin q).map fun w => Finset.univ.filter fun a => w a = true

/-- Explicit computable ALWZ spread threshold
`κ(r, w) = 16 · r · s · L = Θ(r log(r w) log(r log(r w)))`, where
`s = ⌈log₂(2 r · max 1 w)⌉` and `L = 2 · ⌈log₂(4 r · max 1 s)⌉`. -/
@[expose] def spreadThreshold (r w : ℕ) : ℕ :=
  let s := Nat.clog 2 (2 * r * max 1 w)
  16 * r * s * (2 * Nat.clog 2 (4 * r * max 1 s))

/-- Explicit ALWZ improved sunflower bound `spreadThreshold r w ^ w`. -/
@[expose] def improvedSunflowerBound (r w : ℕ) : ℕ :=
  spreadThreshold r w ^ w

end Definitions

/-! ### Section 2: Bernoulli subset laws and union-of-layers identity -/

section BernoulliSubset

variable {α : Type*} [Fintype α]

/-- Bijection between `Finset α` and Boolean indicators `α → Bool`. -/
private def finsetEquivBoolFun [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun S a := decide (a ∈ S)
  invFun w := Finset.univ.filter fun a => w a = true
  left_inv S := by
    ext a
    simp
  right_inv w := by
    funext a
    cases h : w a <;> simp [h]

private theorem bernoulliSubsetPMF_eq_pi [DecidableEq α] (q : Set.Icc (0 : ℝ) 1) (Z : Finset α) :
    bernoulliSubsetPMF q Z = (PMF.pi fun _ : α => PMF.coin q) (finsetEquivBoolFun Z) := by
  change ((PMF.pi fun _ : α => PMF.coin q).map finsetEquivBoolFun.symm) Z = _
  conv_lhs => rw [← finsetEquivBoolFun.symm_apply_apply Z]
  rw [PMF.map_apply_of_injective _ finsetEquivBoolFun.symm.injective]

private theorem card_filter_mem_and_notMem [DecidableEq α] (Z : Finset α) :
    (Finset.univ.filter fun a : α => a ∈ Z).card = Z.card ∧
      (Finset.univ.filter fun a : α => a ∉ Z).card = Fintype.card α - Z.card := by
  refine ⟨?_, ?_⟩
  · congr 1
    ext a
    simp
  · rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ Z)]
    congr 1
    ext a
    simp

/-- Point-mass law of `bernoulliSubsetPMF`: each subset `Z ⊆ α` has probability
`q ^ #Z * (1 - q) ^ (|α| - #Z)`. -/
theorem bernoulliSubsetPMF_apply (q : Set.Icc (0 : ℝ) 1) (Z : Finset α) :
    (bernoulliSubsetPMF q Z).toReal =
      (q : ℝ) ^ Z.card * (1 - (q : ℝ)) ^ (Fintype.card α - Z.card) := by
  classical
  rw [bernoulliSubsetPMF_eq_pi, PMF.pi_apply, ENNReal.toReal_prod]
  have hterm (a : α) :
      (PMF.coin q (finsetEquivBoolFun Z a)).toReal = if a ∈ Z then (q : ℝ) else 1 - (q : ℝ) := by
    by_cases ha : a ∈ Z
    · simp [finsetEquivBoolFun, ha, PMF.coin_apply_toReal]
    · simp [finsetEquivBoolFun, ha, PMF.coin_apply_toReal]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    (card_filter_mem_and_notMem Z).1, (card_filter_mem_and_notMem Z).2]

private theorem mem_support_bernoulliSubsetPMF {q : Set.Icc (0 : ℝ) 1}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (Z : Finset α) :
    Z ∈ (bernoulliSubsetPMF q).support := by
  rw [PMF.mem_support_iff]
  intro h0
  have htr : (bernoulliSubsetPMF q Z).toReal = 0 := by simp [h0]
  rw [bernoulliSubsetPMF_apply] at htr
  have hpos : 0 < (q : ℝ) ^ Z.card * (1 - (q : ℝ)) ^ (Fintype.card α - Z.card) := by
    have : 0 < 1 - (q : ℝ) := by linarith
    positivity
  linarith

private theorem entropy_bernoulliSubsetPMF (q : Set.Icc (0 : ℝ) 1) :
    PMF.entropy (bernoulliSubsetPMF (α := α) q) =
      (Fintype.card α : ℝ) * (Real.binEntropy q / Real.log 2) := by
  classical
  change PMF.entropy ((PMF.pi fun _ : α => PMF.coin q).map finsetEquivBoolFun.symm) = _
  rw [PMF.entropy_map_of_injective _ finsetEquivBoolFun.symm.injective, PMF.entropy_pi]
  simp [PMF.entropy_coin]

private theorem expect_card_union_bernoulliSubsetPMF [DecidableEq α]
    (q : Set.Icc (0 : ℝ) 1) (A : Finset α) :
    ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal * ((W ∪ A).card : ℝ) =
      (q : ℝ) * Fintype.card α + (1 - (q : ℝ)) * A.card := by
  have hmap : ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal * ((W ∪ A).card : ℝ) =
      ∑ w : α → Bool, ((PMF.pi fun _ : α => PMF.coin q) w).toReal *
        ((finsetEquivBoolFun.symm w ∪ A).card : ℝ) := by
    refine Fintype.sum_equiv (finsetEquivBoolFun (α := α)) _ _ fun W => ?_
    rw [bernoulliSubsetPMF_eq_pi, finsetEquivBoolFun.symm_apply_apply]
  rw [hmap]
  have hcard (w : α → Bool) :
      ((finsetEquivBoolFun.symm w ∪ A).card : ℝ) =
        ∑ a : α, if (w a = true ∨ a ∈ A) then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 1
    congr 1
    ext a
    simp [finsetEquivBoolFun]
  simp_rw [hcard]
  rw [PMF.sum_pi_mul_sum (fun _ : α => PMF.coin q)
    (fun a b => if (b = true ∨ a ∈ A) then (1 : ℝ) else 0)]
  have hterm (a : α) :
      ∑ b : Bool, (PMF.coin q b).toReal * (if (b = true ∨ a ∈ A) then (1 : ℝ) else 0) =
        if a ∈ A then 1 else (q : ℝ) := by
    rw [Fintype.sum_bool]
    by_cases ha : a ∈ A
    · simp only [ha, or_true, ↓reduceIte, mul_one, PMF.coin_apply_toReal, Bool.false_eq_true]
      ring
    · simp [ha, PMF.coin_apply_toReal]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    (card_filter_mem_and_notMem A).1, (card_filter_mem_and_notMem A).2,
    Nat.cast_sub (Finset.card_le_univ A)]
  ring

private theorem coin_bind_or (q₁ q₂ : Set.Icc (0 : ℝ) 1) :
    ((PMF.coin q₁).bind fun b₁ => (PMF.coin q₂).map fun b₂ => b₁ || b₂) =
      PMF.coin ⟨1 - (1 - q₁) * (1 - q₂),
        ⟨by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2],
         by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2]⟩⟩ := by
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b with
  | false =>
    simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero,
      Bool.false_or, zero_add, ENNReal.toReal_mul, PMF.coin_apply_toReal]
    ring
  | true =>
    simp only [Bool.true_or, ↓reduceIte, Bool.false_or, Bool.true_eq_false, add_zero]
    have h1 : (PMF.coin q₂ true + PMF.coin q₂ false).toReal = 1 := by
      have := PMF.sum_toReal (PMF.coin q₂)
      rw [Fintype.sum_bool] at this
      rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have hnt1 : PMF.coin q₁ true * (PMF.coin q₂ true + PMF.coin q₂ false) ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    have hnt2 : PMF.coin q₁ false * PMF.coin q₂ true ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_add hnt1 hnt2, ENNReal.toReal_mul, ENNReal.toReal_mul, h1,
      PMF.coin_apply_toReal, PMF.coin_apply_toReal, PMF.coin_apply_toReal, PMF.coin_apply_toReal]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

/-- The union of two independent Bernoulli random subsets with densities `q₁` and `q₂` is a
Bernoulli random subset with density `1 - (1 - q₁)(1 - q₂)`. -/
theorem bernoulliSubsetPMF_bind_union [DecidableEq α] (q₁ q₂ : Set.Icc (0 : ℝ) 1) :
    ((bernoulliSubsetPMF (α := α) q₁).bind fun W₁ =>
      (bernoulliSubsetPMF (α := α) q₂).map fun W₂ => W₁ ∪ W₂) =
      bernoulliSubsetPMF (α := α)
        ⟨1 - (1 - q₁) * (1 - q₂),
          ⟨by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2],
           by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2]⟩⟩ := by
  let q₃ : Set.Icc (0 : ℝ) 1 :=
    ⟨1 - (1 - q₁) * (1 - q₂),
      ⟨by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2],
       by nlinarith [q₁.property.1, q₁.property.2, q₂.property.1, q₂.property.2]⟩⟩
  have hpi :
      ((PMF.pi fun _ : α => PMF.coin q₁).bind fun w₁ =>
        (PMF.pi fun _ : α => PMF.coin q₂).map fun w₂ => fun a => w₁ a || w₂ a) =
      PMF.pi fun _ : α => PMF.coin q₃ := by
    have hcomp :
        ((PMF.pi fun _ : α => PMF.coin q₁).bind fun w₁ =>
          (PMF.pi fun _ : α => PMF.coin q₂).map fun w₂ => fun a => w₁ a || w₂ a) =
        PMF.pi fun _ : α => (PMF.coin q₁).bind fun b₁ => (PMF.coin q₂).map fun b₂ => b₁ || b₂ := by
      rw [PMF.pi_bind]
      congr 1
      funext w₁
      exact (PMF.pi_map (fun _ : α => PMF.coin q₂) (fun a b₂ => w₁ a || b₂)).symm
    rw [hcomp]
    simp_rw [coin_bind_or q₁ q₂]
    rfl
  change (((PMF.pi fun _ : α => PMF.coin q₁).map finsetEquivBoolFun.symm).bind fun W₁ =>
      ((PMF.pi fun _ : α => PMF.coin q₂).map finsetEquivBoolFun.symm).map fun W₂ => W₁ ∪ W₂) =
    (PMF.pi fun _ : α => PMF.coin q₃).map finsetEquivBoolFun.symm
  rw [PMF.bind_map, ← hpi, PMF.map_bind]
  refine congrArg _ (funext fun w₁ => ?_)
  change ((PMF.pi fun _ : α => PMF.coin q₂).map finsetEquivBoolFun.symm).map
      (fun W₂ => finsetEquivBoolFun.symm w₁ ∪ W₂) =
    ((PMF.pi fun _ : α => PMF.coin q₂).map fun w₂ a => w₁ a || w₂ a).map finsetEquivBoolFun.symm
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext w₂
  ext a
  simp [finsetEquivBoolFun]

/-- Complementing a `p`-Bernoulli random subset produces a `(1 - p)`-Bernoulli random subset. -/
theorem bernoulliSubsetPMF_map_compl [DecidableEq α] (p : Set.Icc (0 : ℝ) 1) :
    (bernoulliSubsetPMF (α := α) p).map (fun W => Finset.univ \ W) =
      bernoulliSubsetPMF (α := α) ⟨1 - (p : ℝ),
        ⟨sub_nonneg.mpr p.property.2, sub_le_self 1 p.property.1⟩⟩ := by
  ext Z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hinj : Function.Injective (fun W : Finset α => Finset.univ \ W) := by
    intro W₁ W₂ heq
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using
      congrArg (fun S => Finset.univ \ S) heq
  conv_lhs => rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ Z)]
  simp only [PMF.map_apply, hinj.eq_iff, tsum_ite_eq']
  have hcard : (Finset.univ \ Z).card = Fintype.card α - Z.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hcard2 : Fintype.card α - (Fintype.card α - Z.card) = Z.card := by
    have : Z.card ≤ Fintype.card α := Finset.card_le_univ Z
    omega
  rw [bernoulliSubsetPMF_apply, bernoulliSubsetPMF_apply]
  simp only [hcard, hcard2, sub_sub_cancel]
  ring

/-- Exact agreement between `bernoulliSubsetPMF` at rational parameter `q ∈ [0, 1]` and
`Cslib.SetFamily.ratBernProb q` on every finite event `U`. -/
theorem bernoulliSubsetPMF_toOuterMeasure_coe_eq_ratBernProb (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (U : Finset (Finset α)) :
    ((bernoulliSubsetPMF (α := α) ⟨(q : ℝ),
        ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩⟩).toOuterMeasure
        (U : Set (Finset α))).toReal = (SetFamily.ratBernProb q U : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  have hsum : ∑ W : Finset α, (if W ∈ U then
      (bernoulliSubsetPMF (α := α) ⟨(q : ℝ),
        ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩⟩ W).toReal
      else 0) = (SetFamily.ratBernProb q U : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, SetFamily.ratBernProb, Rat.cast_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [bernoulliSubsetPMF_apply]
    push_cast
    rfl
  rw [← hsum]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases h : W ∈ U <;> simp only [Finset.mem_coe, h, ↓reduceIte]

end BernoulliSubset

/-! ### Section 3: One-round Shannon-entropy contraction -/

section EntropyContraction

/-- Deterministically picks a minimum-cardinality member `A j ⊆ Z` whenever at least one exists
(falling back to `∅` otherwise). -/
private noncomputable def minSubMember {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : ι → Finset α) (Z : Finset α) : Finset α :=
  let cands := Finset.univ.filter fun j : ι => A j ⊆ Z
  if h : cands.Nonempty then
    A (Classical.choose (Finset.exists_min_image cands (fun j => (A j).card) h))
  else ∅

private theorem minSubMember_subset_and_card_le {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : ι → Finset α) {Z : Finset α} {i : ι} (hi : A i ⊆ Z) :
    minSubMember A Z ⊆ Z ∧ (minSubMember A Z).card ≤ (A i).card ∧
      ∃ j : ι, minSubMember A Z = A j := by
  let cands := Finset.univ.filter fun j : ι => A j ⊆ Z
  have hne : cands.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have heq : minSubMember A Z =
      A (Classical.choose (Finset.exists_min_image cands (fun j => (A j).card) hne)) :=
    dite_eq_left hne
  have hspec := Classical.choose_spec (Finset.exists_min_image cands (fun j => (A j).card) hne)
  rw [heq]
  exact ⟨(Finset.mem_filter.mp hspec.1).2,
    hspec.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), _, rfl⟩

variable {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]

private noncomputable def bernoulliIdxJoint (q : Set.Icc (0 : ℝ) 1) : PMF (Finset α × ι) :=
  (bernoulliSubsetPMF q).bind fun W => (PMF.uniformOfFintype ι).map fun i => (W, i)

private theorem bernoulliIdxJoint_apply (q : Set.Icc (0 : ℝ) 1) (W : Finset α) (i : ι) :
    bernoulliIdxJoint q (W, i) = bernoulliSubsetPMF q W * PMF.uniformOfFintype ι i :=
  PMF.bind_map_prodMk_apply (bernoulliSubsetPMF q) (fun _ => PMF.uniformOfFintype ι) (W, i)

private theorem bernoulliIdxJoint_apply_toReal (q : Set.Icc (0 : ℝ) 1) (W : Finset α) (i : ι) :
    (bernoulliIdxJoint q (W, i)).toReal =
      (bernoulliSubsetPMF q W).toReal * (Fintype.card ι : ℝ)⁻¹ := by
  rw [bernoulliIdxJoint_apply, ENNReal.toReal_mul]
  simp [PMF.uniformOfFintype_apply]

variable [DecidableEq α]

omit [DecidableEq α] in
private theorem surprisal_bernoulliSubsetPMF {q : Set.Icc (0 : ℝ) 1}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (Z : Finset α) :
    PMF.surprisal (bernoulliSubsetPMF (α := α) q) Z =
      (Fintype.card α : ℝ) * Real.logb 2 (1 / (1 - (q : ℝ))) +
      (Z.card : ℝ) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
  have h1q : 0 < 1 - (q : ℝ) := by linarith
  have hμZ := bernoulliSubsetPMF_apply (α := α) q Z
  have hpos1 : (q : ℝ) ^ Z.card ≠ 0 := (pow_pos hq0 _).ne'
  have hpos2 : (1 - (q : ℝ)) ^ (Fintype.card α - Z.card) ≠ 0 := (pow_pos h1q _).ne'
  rw [PMF.surprisal, hμZ, Real.logb_mul hpos1 hpos2, Real.logb_pow,
    Real.logb_pow, Real.logb_div h1q.ne' hq0.ne', Real.logb_div one_ne_zero h1q.ne',
    Real.logb_one, zero_sub, Nat.cast_sub (Finset.card_le_univ Z)]
  ring

private theorem expect_card_union_bernoulliIdxJoint (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    ∑ Z : Finset α,
        (((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2) Z).toReal * (Z.card : ℝ) =
      (q : ℝ) * Fintype.card α +
      (1 - (q : ℝ)) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) := by
  have hcardι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [PMF.sum_map_mul, Fintype.sum_prod_type]
  have h1 :
      ∑ W : Finset α, ∑ i : ι,
          (bernoulliIdxJoint q (W, i)).toReal * ((W ∪ A i).card : ℝ) =
        ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ *
          ((q : ℝ) * Fintype.card α + (1 - (q : ℝ)) * (A i).card) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ W : Finset α, (bernoulliIdxJoint q (W, i)).toReal * ((W ∪ A i).card : ℝ)
        = (Fintype.card ι : ℝ)⁻¹ *
            ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal * ((W ∪ A i).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [bernoulliIdxJoint_apply_toReal]
          ring
      _ = _ := by rw [expect_card_union_bernoulliSubsetPMF q (A i)]
  rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hcardι.ne', one_mul]
  ring

/-- Gibbs's inequality step: `H(W ∪ A i) - H(W) ≤ (1 - q) E[#(A i)] log₂((1 - q) / q)`. -/
private theorem entropy_union_sub_le {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (A : ι → Finset α) :
    PMF.entropy ((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2) -
        PMF.entropy (bernoulliSubsetPMF (α := α) q) ≤
      (1 - (q : ℝ)) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
        Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsupp : ((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2).support ⊆
      (bernoulliSubsetPMF (α := α) q).support := fun Z _ =>
    mem_support_bernoulliSubsetPMF hq0 hq1 Z
  have hg := PMF.entropy_le_sum_mul_surprisal hsupp
  have hsum_surp :
      ∑ Z : Finset α,
          (((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2) Z).toReal *
            PMF.surprisal (bernoulliSubsetPMF (α := α) q) Z =
        (Fintype.card α : ℝ) * Real.logb 2 (1 / (1 - (q : ℝ))) +
        (∑ Z : Finset α,
          (((bernoulliIdxJoint q).map fun p => p.1 ∪ A p.2) Z).toReal * (Z.card : ℝ)) *
          Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
    simp_rw [surprisal_bernoulliSubsetPMF hq0 hq1, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun Z _ => by ring
  have hentW :
      PMF.entropy (bernoulliSubsetPMF (α := α) q) =
        (Fintype.card α : ℝ) * Real.logb 2 (1 / (1 - (q : ℝ))) +
        ((q : ℝ) * Fintype.card α) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
    rw [entropy_bernoulliSubsetPMF]
    have h1q : 0 < 1 - (q : ℝ) := by linarith
    have hbe : Real.binEntropy (q : ℝ) / Real.log 2 =
        Real.logb 2 (1 / (1 - (q : ℝ))) + (q : ℝ) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.logb_div one_ne_zero h1q.ne', Real.logb_one, zero_sub,
        Real.logb_div h1q.ne' hq0.ne', Real.logb, Real.logb]
      field_simp [hlog2.ne']
      ring
    rw [hbe]
    ring
  rw [hsum_surp, expect_card_union_bernoulliIdxJoint] at hg
  linarith

/-- Bijection between subsets of `B : Finset α` and Boolean indicators `B → Bool`. -/
private def subsetEquivBoolFun {α : Type*} [DecidableEq α] (B : Finset α) :
    {S : Finset α // S ⊆ B} ≃ (B → Bool) where
  toFun S a := decide (a.val ∈ S.val)
  invFun f :=
    ⟨(Finset.univ.filter fun a : B => f a = true).map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ hx => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact a.property⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, S.property hx⟩, hx, rfl⟩
  right_inv f := by
    funext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.val_inj, exists_eq_right]
    cases f a <;> simp

private theorem entropy_inter_bernoulliSubsetPMF (q : Set.Icc (0 : ℝ) 1) (B : Finset α) :
    PMF.entropy ((bernoulliSubsetPMF q).map fun W => W ∩ B) =
      (B.card : ℝ) * (Real.binEntropy (q : ℝ) / Real.log 2) := by
  classical
  let restrictBool (w : α → Bool) : B → Bool := fun a => w a.val
  have hfac : ((bernoulliSubsetPMF q).map fun W => W ∩ B) =
      ((PMF.pi fun _ : α => PMF.coin q).map restrictBool).map
        fun f => ((subsetEquivBoolFun B).symm f).val := by
    simp only [bernoulliSubsetPMF, PMF.map_comp]
    congr 1
    funext w
    ext x
    simp only [Function.comp_apply, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, subsetEquivBoolFun, Equiv.coe_fn_symm_mk, Finset.mem_map,
      Function.Embedding.coeFn_mk, restrictBool]
    constructor
    · rintro ⟨hwx, hxb⟩
      exact ⟨⟨x, hxb⟩, hwx, rfl⟩
    · rintro ⟨⟨y, hyb⟩, hwy, rfl⟩
      exact ⟨hwy, hyb⟩
  have hrestrict_law :
      (PMF.pi fun _ : α => PMF.coin q).map restrictBool = PMF.pi fun _ : B => PMF.coin q := by
    convert PMF.pi_map_restrict (· ∈ B) (fun _ : α => PMF.coin q)
  rw [hfac, hrestrict_law]
  change PMF.entropy
    ((PMF.pi fun _ : B => PMF.coin q).map (Subtype.val ∘ (subsetEquivBoolFun B).symm)) = _
  rw [PMF.entropy_map_of_injective _
    (Subtype.val_injective.comp (subsetEquivBoolFun B).symm.injective), PMF.entropy_pi]
  simp [PMF.entropy_coin]

private theorem conditionalEntropy_union_self_single_le (q : Set.Icc (0 : ℝ) 1) (B : Finset α) :
    PMF.conditionalEntropy ((bernoulliSubsetPMF q).map fun W => (W ∪ B, W)) ≤
      (B.card : ℝ) * (Real.binEntropy (q : ℝ) / Real.log 2) := by
  let μW : PMF (Finset α) := bernoulliSubsetPMF q
  have hinj : Function.Injective (fun W : Finset α => (W ∪ B, W ∩ B)) := by
    intro W₁ W₂ h
    have hU : W₁ ∪ B = W₂ ∪ B := (Prod.mk.inj h).1
    have hI : W₁ ∩ B = W₂ ∩ B := (Prod.mk.inj h).2
    ext a
    by_cases ha : a ∈ B
    · simpa [ha] using Finset.ext_iff.mp hI a
    · simpa [ha] using Finset.ext_iff.mp hU a
  have hce_eq : PMF.conditionalEntropy (μW.map fun W => (W ∪ B, W)) =
      PMF.conditionalEntropy (μW.map fun W => (W ∪ B, W ∩ B)) := by
    simp only [PMF.conditionalEntropy, PMF.map_comp]
    have h1 : PMF.entropy (μW.map fun W => (W ∪ B, W)) =
        PMF.entropy (μW.map fun W => (W ∪ B, W ∩ B)) := by
      rw [PMF.entropy_map_of_injective μW (fun _ _ h => (Prod.mk.inj h).2),
        PMF.entropy_map_of_injective μW hinj]
    rw [h1]
    rfl
  rw [hce_eq]
  have hle := PMF.conditionalEntropy_le_entropy_map_snd (μW.map fun W => (W ∪ B, W ∩ B))
  have hsnd : (μW.map fun W => (W ∪ B, W ∩ B)).map Prod.snd = μW.map fun W => W ∩ B := by
    rw [PMF.map_comp]
    rfl
  rw [hsnd] at hle
  exact hle.trans_eq (entropy_inter_bernoulliSubsetPMF q B)

private theorem entropy_union_idx_eq (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    PMF.entropy ((bernoulliIdxJoint q).map fun p => (p.1 ∪ A p.2, p.2)) =
      PMF.entropy (PMF.uniformOfFintype ι) +
        ∑ i : ι, (PMF.uniformOfFintype ι i).toReal *
          PMF.entropy ((bernoulliSubsetPMF q).map fun W => W ∪ A i) := by
  classical
  let μW : PMF (Finset α) := bernoulliSubsetPMF q
  let μI : PMF ι := PMF.uniformOfFintype ι
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  have hswap : (joint.map fun p => (p.1 ∪ A p.2, p.2)) =
      (μI.bind fun i => (μW.map fun W => W ∪ A i).map fun Z => (i, Z)).map Prod.swap := by
    ext ⟨Z, i⟩
    conv_rhs =>
      rw [show (Z, i) = Prod.swap (i, Z) from rfl,
        PMF.map_apply_of_injective _ Prod.swap_injective]
    rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    have hleft :
        ∑ W : Finset α, ∑ j : ι,
          (if (Z, i) = (W ∪ A j, j) then joint (W, j) else 0) =
        μI i * ∑ W : Finset α, if Z = W ∪ A i then μW W else 0 := by
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        have hji : joint (W, i) = μW W * μI i := bernoulliIdxJoint_apply q W i
        simp only [Prod.mk.injEq, and_true, hji]
        split_ifs <;> ring
      · intro j _ hji
        exact Finset.sum_eq_zero fun W _ => by
          split_ifs with h
          · exact absurd (Prod.mk.inj h).2.symm hji
          · rfl
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hright :
        ∑ j : ι, μI j * ((μW.map fun W => W ∪ A j).map fun Z' => (j, Z')) (i, Z) =
        μI i * ∑ W : Finset α, if Z = W ∪ A i then μW W else 0 := by
      rw [Finset.sum_eq_single i]
      · congr 1
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun W _ => by simp
      · intro j _ hji
        have hz : ((μW.map fun W => W ∪ A j).map fun Z' => (j, Z')) (i, Z) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun Z' _ => by
            split_ifs with h
            · exact absurd (Prod.mk.inj h).1.symm hji
            · rfl
        rw [hz, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    refine (Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (hleft.trans hright.symm)
    by_cases h : (Z, i) = (W ∪ A j, j) <;> simp [h]
  rw [hswap, PMF.entropy_map_of_injective _ Prod.swap_injective, PMF.entropy_bind_pair]

/-- Conditional entropy of `(W, i)` given `(W ∪ A i, i)` is at most `E[#(A i)] * h₂(q)`. -/
private theorem conditionalEntropy_union_self_le (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    PMF.conditionalEntropy ((bernoulliIdxJoint q).map fun p => ((p.1 ∪ A p.2, p.2), p)) ≤
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
        (Real.binEntropy (q : ℝ) / Real.log 2) := by
  have hcardι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let μW : PMF (Finset α) := bernoulliSubsetPMF q
  let μI : PMF ι := PMF.uniformOfFintype ι
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  have hstep :
      PMF.conditionalEntropy (joint.map fun p => ((p.1 ∪ A p.2, p.2), p)) =
        ∑ i : ι, (μI i).toReal * PMF.conditionalEntropy (μW.map fun W => (W ∪ A i, W)) := by
    simp only [PMF.conditionalEntropy, PMF.map_comp]
    have htot : PMF.entropy (joint.map fun p => ((p.1 ∪ A p.2, p.2), p)) =
        PMF.entropy μI +
          ∑ i : ι, (μI i).toReal * PMF.entropy (μW.map fun W => (W ∪ A i, W)) := by
      have h1 : PMF.entropy (joint.map fun p => ((p.1 ∪ A p.2, p.2), p)) = PMF.entropy joint :=
        PMF.entropy_map_of_injective joint fun _ _ h => (Prod.mk.inj h).2
      have h2 (i : ι) : PMF.entropy (μW.map fun W => (W ∪ A i, W)) = PMF.entropy μW :=
        PMF.entropy_map_of_injective μW fun _ _ h => (Prod.mk.inj h).2
      simp_rw [h1, h2, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      change PMF.entropy (μW.bind fun W => μI.map fun i => (W, i)) = _
      rw [PMF.entropy_prod]
      ring
    have hobs := entropy_union_idx_eq q A
    have hfst_map : (joint.map (Prod.fst ∘ fun p => ((p.1 ∪ A p.2, p.2), p))) =
        joint.map fun p => (p.1 ∪ A p.2, p.2) := rfl
    rw [hfst_map, htot, hobs]
    have hrhs :
        ∑ i : ι, (μI i).toReal *
          (PMF.entropy (μW.map fun W => (W ∪ A i, W)) - PMF.entropy (μW.map fun W => W ∪ A i)) =
        (∑ i : ι, (μI i).toReal * PMF.entropy (μW.map fun W => (W ∪ A i, W))) -
        (∑ i : ι, (μI i).toReal * PMF.entropy (μW.map fun W => W ∪ A i)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hfst2 (i : ι) : (μW.map (Prod.fst ∘ fun W => (W ∪ A i, W))) =
        μW.map fun W => W ∪ A i := rfl
    simp_rw [hfst2]
    linarith
  have hμI (i : ι) : (μI i).toReal = (Fintype.card ι : ℝ)⁻¹ := by
    simp [μI, PMF.uniformOfFintype_apply]
  rw [hstep]
  simp_rw [hμI, ← Finset.mul_sum]
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, PMF.conditionalEntropy (μW.map fun W => (W ∪ A i, W))
      ≤ (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ((A i).card : ℝ) * (Real.binEntropy (q : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          conditionalEntropy_union_self_single_le q (A i)) (inv_nonneg.mpr hcardι.le)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

private theorem conditionalEntropy_map_le_sum {γ β₁ β₂ : Type*} [Fintype β₁] [Finite β₂]
    (μ : PMF γ) (f : γ → β₁) (g : γ → β₂) (B : β₁ → ℝ)
    (hB : ∀ a ∈ (μ.map f).support,
      PMF.entropy (PMF.conditionalSnd (μ.map fun x => (f x, g x)) a) ≤ B a) :
    PMF.conditionalEntropy (μ.map fun x => (f x, g x)) ≤
      ∑ a : β₁, ((μ.map f) a).toReal * B a := by
  let := Fintype.ofFinite β₂
  rw [PMF.conditionalEntropy_eq_sum]
  have hfst : (μ.map fun x => (f x, g x)).map Prod.fst = μ.map f := by
    rw [PMF.map_comp]
    rfl
  rw [hfst]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ (μ.map f).support
  · exact mul_le_mul_of_nonneg_left (hB a ha) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem conditionalEntropy_minSubInter_le (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    PMF.conditionalEntropy
        ((bernoulliIdxJoint q).map fun p => (p.1 ∪ A p.2, A p.2 ∩ minSubMember A (p.1 ∪ A p.2))) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ) := by
  classical
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  let fZ (p : Finset α × ι) : Finset α := p.1 ∪ A p.2
  let fT (p : Finset α × ι) : Finset α := A p.2 ∩ minSubMember A (fZ p)
  have hfst : (joint.map fun p => (fZ p, fT p)).map Prod.fst = joint.map fZ := by
    rw [PMF.map_comp]
    rfl
  have hB (Z : Finset α) (hZ : Z ∈ (joint.map fZ).support) :
      PMF.entropy (PMF.conditionalSnd (joint.map fun p => (fZ p, fT p)) Z) ≤
        ((minSubMember A Z).card : ℝ) := by
    have hsupp : (PMF.conditionalSnd (joint.map fun p => (fZ p, fT p)) Z).support ⊆
        (minSubMember A Z).powerset := by
      intro T hT
      rw [PMF.mem_support_conditionalSnd_iff _ _ (hfst.symm ▸ hZ), PMF.mem_support_map_iff] at hT
      obtain ⟨p, _, hp⟩ := hT
      have hpZ : fZ p = Z := (Prod.mk.inj hp).1
      have hpT : fT p = T := (Prod.mk.inj hp).2
      rw [Finset.mem_coe, Finset.mem_powerset, ← hpT, ← hpZ]
      exact Finset.inter_subset_right
    have hle := PMF.entropy_le_logb_card_of_support_subset _ hsupp
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hle
    exact hle
  calc PMF.conditionalEntropy (joint.map fun p => (fZ p, fT p))
      ≤ ∑ Z : Finset α, ((joint.map fZ) Z).toReal * ((minSubMember A Z).card : ℝ) :=
        conditionalEntropy_map_le_sum joint fZ fT (fun Z => ((minSubMember A Z).card : ℝ)) hB
    _ = ∑ p : Finset α × ι, (joint p).toReal * ((minSubMember A (fZ p)).card : ℝ) :=
        PMF.sum_map_mul joint fZ fun Z => ((minSubMember A Z).card : ℝ)
    _ ≤ ∑ p : Finset α × ι, (joint p).toReal * ((A p.2).card : ℝ) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact Nat.cast_le.mpr (minSubMember_subset_and_card_le A Finset.subset_union_right).2.1
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ) := by
        rw [Fintype.sum_prod_type]
        dsimp only [joint]
        simp_rw [bernoulliIdxJoint_apply_toReal]
        rw [Finset.sum_comm]
        have hinner (i : ι) :
            ∑ W : Finset α,
                (bernoulliSubsetPMF q W).toReal * (Fintype.card ι : ℝ)⁻¹ * ((A i).card : ℝ) =
              (Fintype.card ι : ℝ)⁻¹ * ((A i).card : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
        simp_rw [hinner, ← Finset.mul_sum]

private theorem conditionalEntropy_idx_given_union_inter_le {κ : ℝ} (hκ : 1 < κ)
    (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α)
    (hspread : ∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
      Fintype.card ι) :
    PMF.conditionalEntropy
        ((bernoulliIdxJoint q).map fun p =>
          ((p.1 ∪ A p.2, A p.2 ∩ minSubMember A (p.1 ∪ A p.2)), p.2)) ≤
      Real.logb 2 (Fintype.card ι) -
        (∑ p : Finset α × ι, (bernoulliIdxJoint q p).toReal *
          ((A p.2 ∩ minSubMember A (p.1 ∪ A p.2)).card : ℝ)) * Real.logb 2 κ := by
  classical
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  let fZT (p : Finset α × ι) : Finset α × Finset α :=
    (p.1 ∪ A p.2, A p.2 ∩ minSubMember A (p.1 ∪ A p.2))
  have hfst : (joint.map fun p => (fZT p, p.2)).map Prod.fst = joint.map fZT := by
    rw [PMF.map_comp]
    rfl
  have hB (zt : Finset α × Finset α) (hzt : zt ∈ (joint.map fZT).support) :
      PMF.entropy (PMF.conditionalSnd (joint.map fun p => (fZT p, p.2)) zt) ≤
        Real.logb 2 (Fintype.card ι) - (zt.2.card : ℝ) * Real.logb 2 κ := by
    let sT : Finset ι := Finset.univ.filter fun i : ι => zt.2 ⊆ A i
    have hsupp : (PMF.conditionalSnd (joint.map fun p => (fZT p, p.2)) zt).support ⊆ sT := by
      intro i hi
      rw [PMF.mem_support_conditionalSnd_iff _ _ (hfst.symm ▸ hzt), PMF.mem_support_map_iff] at hi
      obtain ⟨p, _, hp⟩ := hi
      have hpT : (fZT p).2 = zt.2 := congrArg Prod.snd (Prod.mk.inj hp).1
      have hpI : p.2 = i := (Prod.mk.inj hp).2
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hpT ▸ hpI ▸ Finset.inter_subset_left⟩
    obtain ⟨i₀, hi₀⟩ := (PMF.conditionalSnd _ zt).support_nonempty
    have hsT_pos : (0 : ℝ) < sT.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i₀, hsupp hi₀⟩)
    have hle := PMF.entropy_le_logb_card_of_support_subset _ hsupp
    have hκpos : 0 < κ ^ zt.2.card := pow_pos (by linarith) _
    have h1 := Real.logb_le_logb_of_le one_lt_two (mul_pos hκpos hsT_pos) (hspread zt.2)
    rw [Real.logb_mul hκpos.ne' hsT_pos.ne', Real.logb_pow] at h1
    linarith
  calc PMF.conditionalEntropy (joint.map fun p => (fZT p, p.2))
      ≤ ∑ zt : Finset α × Finset α, ((joint.map fZT) zt).toReal *
          (Real.logb 2 (Fintype.card ι) - (zt.2.card : ℝ) * Real.logb 2 κ) :=
        conditionalEntropy_map_le_sum joint fZT Prod.snd _ hB
    _ = Real.logb 2 (Fintype.card ι) -
          (∑ zt : Finset α × Finset α, ((joint.map fZT) zt).toReal * (zt.2.card : ℝ)) *
            Real.logb 2 κ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun zt _ => by ring
    _ = Real.logb 2 (Fintype.card ι) -
          (∑ p : Finset α × ι, (joint p).toReal * ((fZT p).2.card : ℝ)) * Real.logb 2 κ := by
        congr 2
        exact PMF.sum_map_mul joint fZT (fun zt => (zt.2.card : ℝ))

private theorem expect_nextSet_le_inter (q : Set.Icc (0 : ℝ) 1) (A : ι → Finset α) :
    (∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((minSubMember A (W ∪ A i) \ W).card : ℝ))) ≤
      ∑ p : Finset α × ι,
        (bernoulliIdxJoint q p).toReal * ((A p.2 ∩ minSubMember A (p.1 ∪ A p.2)).card : ℝ) := by
  have hcardι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simp_rw [bernoulliIdxJoint_apply_toReal]
  refine Finset.sum_le_sum fun W _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsub_set : minSubMember A (W ∪ A i) \ W ⊆ A i ∩ minSubMember A (W ∪ A i) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_inter]
    have hmemZ : x ∈ W ∪ A i :=
      (minSubMember_subset_and_card_le A Finset.subset_union_right).1 hx.1
    rw [Finset.mem_union] at hmemZ
    exact ⟨hmemZ.resolve_left hx.2, hx.1⟩
  have hcard_le :
      ((minSubMember A (W ∪ A i) \ W).card : ℝ) ≤ ((A i ∩ minSubMember A (W ∪ A i)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub_set)
  have hfac : (bernoulliSubsetPMF q W).toReal *
      ((Fintype.card ι : ℝ)⁻¹ * ((minSubMember A (W ∪ A i) \ W).card : ℝ)) =
      (bernoulliSubsetPMF q W).toReal * (Fintype.card ι : ℝ)⁻¹ *
        ((minSubMember A (W ∪ A i) \ W).card : ℝ) := by ring
  rw [hfac]
  exact mul_le_mul_of_nonneg_left hcard_le
    (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hcardι.le))

/-- **One-round entropy contraction ([AlweissLovettWuZhang2021], [Rao2020]):**
Given an indexed family `A : ι → Finset α` satisfying `κ ^ #T * #{i | T ⊆ A i} ≤ |ι|` for all `T`,
and a `q`-random subset `W ~ bernoulliSubsetPMF q` (`0 < q < 1`), replacing `A i` with
`minSubMember A (W ∪ A i) \ W` contracts the average set size by `log₂(2 / q) / log₂ κ`. -/
private theorem one_round_entropy_shrink {κ : ℝ} (hκ : 1 < κ)
    {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (A : ι → Finset α)
    (hspread : ∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
      Fintype.card ι) :
    (∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
        ((Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ((minSubMember A (W ∪ A i) \ W).card : ℝ))) * Real.logb 2 κ ≤
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) * Real.logb 2 (2 / (q : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
  let joint : PMF (Finset α × ι) := bernoulliIdxJoint q
  let fZ (p : Finset α × ι) : Finset α := p.1 ∪ A p.2
  let fI (p : Finset α × ι) : ι := p.2
  let fT (p : Finset α × ι) : Finset α := A p.2 ∩ minSubMember A (fZ p)
  have hchain := PMF.entropy_chain_rule_deterministic joint fZ fI
  have hent_joint :
      PMF.entropy joint = PMF.entropy (bernoulliSubsetPMF (α := α) q) +
        Real.logb 2 (Fintype.card ι) := by
    change PMF.entropy ((bernoulliSubsetPMF q).bind fun W =>
      (PMF.uniformOfFintype ι).map fun i => (W, i)) = _
    rw [PMF.entropy_prod, PMF.entropy_uniform]
  have hgibbs := entropy_union_sub_le hq0 hq1 A
  have hcond_W := conditionalEntropy_union_self_le q A
  have hq_cancel :
      (1 - (q : ℝ)) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) +
        Real.binEntropy (q : ℝ) / Real.log 2 = Real.logb 2 (1 / (q : ℝ)) := by
    have h1q : 0 < 1 - (q : ℝ) := by linarith
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.logb_div h1q.ne' hq0.ne', Real.logb_div one_ne_zero hq0.ne', Real.logb_one, zero_sub,
      Real.logb, Real.logb]
    field_simp [hlog2.ne']
    ring
  have hlower_H :
      Real.logb 2 (Fintype.card ι) -
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) * Real.logb 2 (1 / (q : ℝ)) ≤
      PMF.conditionalEntropy (joint.map fun p => (fZ p, fI p)) := by
    have hsum := add_le_add hgibbs hcond_W
    have hrhs :
        (1 - (q : ℝ)) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
          Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) +
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
          (Real.binEntropy (q : ℝ) / Real.log 2) =
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) *
          ((1 - (q : ℝ)) * Real.logb 2 ((1 - (q : ℝ)) / (q : ℝ)) +
            Real.binEntropy (q : ℝ) / Real.log 2) := by ring
    rw [hrhs, hq_cancel] at hsum
    linarith
  have hsub := PMF.conditionalEntropy_le_add_conditionalEntropy joint fZ fT fI
  have hH_T := conditionalEntropy_minSubInter_le q A
  have hH_I := conditionalEntropy_idx_given_union_inter_le hκ q A hspread
  have hnext_le_T := expect_nextSet_le_inter q A
  have hlog_two_div : 1 + Real.logb 2 (1 / (q : ℝ)) = Real.logb 2 (2 / (q : ℝ)) := by
    rw [Real.logb_div one_ne_zero hq0.ne', Real.logb_one, zero_sub,
      Real.logb_div (by norm_num) hq0.ne', Real.logb_self_eq_one one_lt_two]
    ring
  have hcomb :
      (∑ p : Finset α × ι, (joint p).toReal * ((fT p).card : ℝ)) * Real.logb 2 κ ≤
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ)) * Real.logb 2 (2 / (q : ℝ)) := by
    rw [← hlog_two_div]
    linarith
  exact (mul_le_mul_of_nonneg_right hnext_le_T hlogκ.le).trans hcomb

end EntropyContraction

/-! ### Section 4: Multi-round iteration and the ALWZ / Rao spread lemma -/

section SpreadLemma

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem multi_round_shrink_support_step {ι : Type*} [Fintype ι]
    {A : ι → Finset α} {ν₀ : PMF (Finset α × (ι → Finset α))} {q : Set.Icc (0 : ℝ) 1}
    (hinv₀ : ∀ p ∈ ν₀.support, ∀ i : ι, p.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p.2 i ∪ p.1)
    {p' : Finset α × (ι → Finset α)}
    (hp' : p' ∈ (ν₀.bind fun p => (bernoulliSubsetPMF q).map
      fun W => (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)).support)
    (i : ι) :
    p'.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p'.2 i ∪ p'.1 := by
  rw [PMF.mem_support_bind_iff] at hp'
  obtain ⟨p, hp₀, hp_step⟩ := hp'
  rw [PMF.mem_support_map_iff] at hp_step
  obtain ⟨W, _, rfl⟩ := hp_step
  have hsub := minSubMember_subset_and_card_le p.2 (Z := W ∪ p.2 i) (i := i)
    Finset.subset_union_right
  have hsub_p : minSubMember p.2 (W ∪ p.2 i) \ W ⊆ p.2 i := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hmem := hsub.1 hx.1
    rw [Finset.mem_union] at hmem
    exact hmem.resolve_left hx.2
  obtain ⟨j, hj⟩ := hsub.2.2
  obtain ⟨_, k, hk⟩ := hinv₀ p hp₀ j
  refine ⟨hsub_p.trans (hinv₀ p hp₀ i).1, k, hk.trans ?_⟩
  intro x hx
  rw [Finset.mem_union] at hx ⊢
  rcases hx with hxj | hxp1
  · by_cases hxW : x ∈ W
    · exact Or.inr (Finset.mem_union_right _ hxW)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hj ▸ hxj, hxW⟩)
  · exact Or.inr (Finset.mem_union_left _ hxp1)

private theorem multi_round_shrink_expect_step {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ℝ} (hκ : 1 < κ) {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {A : ι → Finset α}
    (hspread : ∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
      Fintype.card ι)
    {ν₀ : PMF (Finset α × (ι → Finset α))}
    (hinv₀ : ∀ p ∈ ν₀.support, ∀ i : ι, p.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p.2 i ∪ p.1) :
    ∑ p' : Finset α × (ι → Finset α),
        ((ν₀.bind fun p => (bernoulliSubsetPMF q).map
          fun W => (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)) p').toReal *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p'.2 i).card : ℝ)) ≤
      (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
        ∑ p : Finset α × (ι → Finset α),
          (ν₀ p).toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ)) := by
  have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
  let step (p : Finset α × (ι → Finset α)) (W : Finset α) : Finset α × (ι → Finset α) :=
    (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)
  have hpush :
      ∑ p' : Finset α × (ι → Finset α),
          ((ν₀.bind fun p => (bernoulliSubsetPMF q).map (step p)) p').toReal *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p'.2 i).card : ℝ)) =
        ∑ p : Finset α × (ι → Finset α), (ν₀ p).toReal *
          ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (((step p W).2 i).card : ℝ)) := by
    rw [PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    exact PMF.sum_map_mul (bernoulliSubsetPMF q) (step p) _
  rw [hpush]
  have hper_p (p : Finset α × (ι → Finset α)) :
      (ν₀ p).toReal *
        ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (((step p W).2 i).card : ℝ)) ≤
      (ν₀ p).toReal *
        ((Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ))) := by
    by_cases hp : p ∈ ν₀.support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hsp_p : ∀ T : Finset α,
          κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ p.2 i).card ≤ Fintype.card ι := by
        intro T
        have hle_filt : (Finset.univ.filter fun i : ι => T ⊆ p.2 i).card ≤
            (Finset.univ.filter fun i : ι => T ⊆ A i).card :=
          Finset.card_le_card fun i hi => by
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨hi.1, hi.2.trans (hinv₀ p hp i).1⟩
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle_filt)
          (pow_nonneg (by linarith) _)).trans (hspread T)
      have h1 := one_round_entropy_shrink hκ hq0 hq1 p.2 hsp_p
      rw [div_mul_eq_mul_div, le_div_iff₀ hlogκ, mul_comm (Real.logb 2 (2 / (q : ℝ)))]
      exact h1
    · rw [PMF.mem_support_iff, not_not] at hp
      simp [hp]
  calc ∑ p : Finset α × (ι → Finset α), (ν₀ p).toReal *
          ∑ W : Finset α, (bernoulliSubsetPMF q W).toReal *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (((step p W).2 i).card : ℝ))
      ≤ ∑ p : Finset α × (ι → Finset α), (ν₀ p).toReal *
          ((Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ))) :=
        Finset.sum_le_sum fun p _ => hper_p p
    _ = (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
          ∑ p : Finset α × (ι → Finset α), (ν₀ p).toReal *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring

/-- Iterated `m`-round random-layer residual contraction for an indexed family `A : ι → Finset α`.
Produces a `PMF` over `(W, A')` where `W` has exact law `bernoulliSubsetPMF (1 - (1 - q) ^ m)`,
every `A' i ⊆ A i`, every `A' i ∪ W` contains some `A j`, and the expected average cardinality
of `A' i` is at most `(log₂(2 / q) / log₂ κ) ^ m * 𝔼_i[#(A i)]`. -/
private theorem multi_round_shrink_exists {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ℝ} (hκ : 1 < κ) {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∀ (m : ℕ) (A : ι → Finset α),
      (∀ T : Finset α, κ ^ T.card * (Finset.univ.filter fun i : ι => T ⊆ A i).card ≤
        Fintype.card ι) →
      ∃ (ν : PMF (Finset α × (ι → Finset α))),
        ν.map Prod.fst = bernoulliSubsetPMF ⟨1 - (1 - (q : ℝ)) ^ m,
          ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)),
           sub_le_self _ (pow_nonneg (by linarith) m)⟩⟩ ∧
        (∀ p ∈ ν.support, ∀ i : ι, p.2 i ⊆ A i ∧ ∃ j : ι, A j ⊆ p.2 i ∪ p.1) ∧
        ∑ p : Finset α × (ι → Finset α),
            (ν p).toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ)) ≤
          (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ m *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ))
  | 0, A, _ => by
    refine ⟨PMF.pure (∅, A), ?_, ?_, ?_⟩
    · ext Z
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      rw [PMF.pure_map, bernoulliSubsetPMF_apply]
      by_cases hZ : Z = ∅
      · subst hZ
        simp
      · have hpos : Z.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hZ)
        simp [hZ, zero_pow hpos]
    · intro p hp i
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact ⟨Finset.Subset.rfl, i, Finset.subset_union_left⟩
    · rw [pow_zero, one_mul, Finset.sum_eq_single (∅, A)]
      · simp
      · intro p _ hp
        simp [PMF.pure_apply, hp]
      · intro h
        exact absurd (Finset.mem_univ _) h
  | m + 1, A, hspread => by
    have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
    have hlog2q : 0 ≤ Real.logb 2 (2 / (q : ℝ)) :=
      Real.logb_nonneg one_lt_two (by rw [one_le_div hq0]; linarith)
    obtain ⟨ν₀, hfst₀, hinv₀, hexp₀⟩ := multi_round_shrink_exists hκ hq0 hq1 m A hspread
    let ν : PMF (Finset α × (ι → Finset α)) :=
      ν₀.bind fun p => (bernoulliSubsetPMF q).map
        fun W => (p.1 ∪ W, fun i => minSubMember p.2 (W ∪ p.2 i) \ W)
    refine ⟨ν, ?_, fun _ hp' i => multi_round_shrink_support_step hinv₀ hp' i, ?_⟩
    · have h1 : ν.map Prod.fst =
          (ν₀.map Prod.fst).bind fun W₁ => (bernoulliSubsetPMF q).map fun W₂ => W₁ ∪ W₂ := by
        simp only [ν, PMF.map_bind, PMF.map_comp, PMF.bind_map]
        rfl
      rw [h1, hfst₀, bernoulliSubsetPMF_bind_union]
      congr 1
      ext
      simp only [pow_succ]
      ring
    · calc ∑ p' : Finset α × (ι → Finset α),
              (ν p').toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p'.2 i).card : ℝ))
          ≤ (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
              ∑ p : Finset α × (ι → Finset α),
                (ν₀ p).toReal * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((p.2 i).card : ℝ)) :=
            multi_round_shrink_expect_step hκ hq0 hq1 hspread hinv₀
        _ ≤ (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) *
              ((Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ m *
                ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((A i).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp₀ (div_nonneg hlog2q hlogκ.le)
        _ = _ := by rw [pow_succ', mul_assoc]

private theorem miss_prob_le_expect_card {F : Finset (Finset α)} (hFne : F.Nonempty)
    {ν : PMF (Finset α × (F → Finset α))}
    (hinv : ∀ p ∈ ν.support, ∀ i : F, p.2 i ⊆ i.val ∧ ∃ j : F, j.val ⊆ p.2 i ∪ p.1) :
    ((ν.map Prod.fst).toOuterMeasure {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤
      ∑ p : Finset α × (F → Finset α),
        (ν p).toReal * ((Fintype.card F : ℝ)⁻¹ * ∑ i : F, ((p.2 i).card : ℝ)) := by
  have : Nonempty F := hFne.coe_sort
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite, PMF.sum_map_mul]
  simp only [Set.mem_ofPred_eq]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p ∈ ν.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hno : ∀ S ∈ F, ¬ S ⊆ p.1
    · rw [ite_eq_left hno]
      have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
      rw [le_inv_mul_iff₀ hpos, mul_one]
      calc (Fintype.card F : ℝ) = ∑ _i : F, (1 : ℝ) := by simp
        _ ≤ ∑ i : F, ((p.2 i).card : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hne : (p.2 i).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              obtain ⟨j, hj⟩ := (hinv p hp i).2
              rw [hempty, Finset.empty_union] at hj
              exact hno j.val j.property hj
            exact_mod_cast hne.card_pos
    · rw [ite_eq_right hno]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · rw [PMF.mem_support_iff, not_not] at hp
    rw [hp, ENNReal.toReal_zero, zero_mul, zero_mul]

omit [DecidableEq α] in
private theorem miss_prob_bernoulliSubsetPMF_one {F : Finset (Finset α)} (hFne : F.Nonempty) :
    ((bernoulliSubsetPMF (α := α) ⟨1, ⟨zero_le_one, le_rfl⟩⟩).toOuterMeasure
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal = 0 := by
  classical
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_eq_zero fun W _ => ?_
  by_cases hW : W = Finset.univ
  · obtain ⟨S, hSF⟩ := hFne
    have hnot : ¬ (∀ T ∈ F, ¬ T ⊆ W) := fun h => h S hSF (hW ▸ Finset.subset_univ S)
    simp [hnot]
  · have hlt : W.card < Fintype.card α := by
      refine lt_of_le_of_ne (Finset.card_le_univ W) fun h => hW ?_
      exact Finset.eq_univ_of_card W h
    have hzero : (bernoulliSubsetPMF (α := α) ⟨1, ⟨zero_le_one, le_rfl⟩⟩ W).toReal = 0 := by
      rw [bernoulliSubsetPMF_apply]
      simp [zero_pow (by omega : Fintype.card α - W.card ≠ 0)]
    rw [hzero, zero_mul]

omit [DecidableEq α] in
private theorem miss_prob_eq_zero_of_card_zero {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hF0 : ∀ S ∈ F, S.card ≤ 0) (p : Set.Icc (0 : ℝ) 1) :
    ((bernoulliSubsetPMF (α := α) p).toOuterMeasure {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal =
      0 := by
  obtain ⟨S, hSF⟩ := hFne
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hF0 S hSF))
  have hempty : {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact ⟨S, hSF, hS0 ▸ Finset.empty_subset W⟩
  rw [hempty]
  simp only [PMF.toOuterMeasure_apply_fintype, Set.indicator_empty,
    Finset.sum_const_zero, ENNReal.toReal_zero]

/-- **General `m`-round spread miss-probability bound:** for any nonempty `κ`-spread family `F`
of sets of size at most `w`, `1 < κ`, `0 < q ≤ 1`, and `m : ℕ`, a Bernoulli random subset of
density `1 - (1 - q) ^ m` misses every member of `F` with probability at most
`(log₂(2 / q) / log₂ κ) ^ m · w`. -/
theorem multi_round_spread_miss_prob_le {F : Finset (Finset α)} (hFne : F.Nonempty)
    {w m : ℕ} (hFw : ∀ S ∈ F, S.card ≤ w) {κ : ℝ} (hκ : 1 < κ) (hspread : IsSpread κ F)
    {q : Set.Icc (0 : ℝ) 1} (hq0 : 0 < (q : ℝ)) :
    ((bernoulliSubsetPMF ⟨1 - (1 - (q : ℝ)) ^ m,
        ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2)
           (sub_le_self _ q.property.1)),
         sub_le_self _ (pow_nonneg (sub_nonneg.mpr q.property.2) m)⟩⟩).toOuterMeasure
        {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤
      (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ m * (w : ℝ) := by
  have hlogκ : 0 < Real.logb 2 κ := Real.logb_pos one_lt_two hκ
  have hlog2q : 0 ≤ Real.logb 2 (2 / (q : ℝ)) :=
    Real.logb_nonneg one_lt_two (by rw [one_le_div hq0]; linarith [q.property.2])
  rcases eq_or_lt_of_le q.property.2 with hq1 | hq1
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hrhs : (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 κ) ^ 0 * (w : ℝ) = (w : ℝ) := by simp
      rw [hrhs]
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · rw [miss_prob_eq_zero_of_card_zero hFne hFw]
        simp
      · let p₀ : Set.Icc (0 : ℝ) 1 := ⟨1 - (1 - (q : ℝ)) ^ 0,
          ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2)
             (sub_le_self _ q.property.1)),
           sub_le_self _ (pow_nonneg (sub_nonneg.mpr q.property.2) 0)⟩⟩
        have hle1 : ((bernoulliSubsetPMF (α := α) p₀).toOuterMeasure
            {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal ≤ 1 := by
          have hadd := PMF.toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (α := α) p₀)
            {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}
          linarith [ENNReal.toReal_nonneg (a := (bernoulliSubsetPMF (α := α) p₀).toOuterMeasure
            {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}ᶜ)]
        exact hle1.trans (by exact_mod_cast hw)
    · have hp1 : (⟨1 - (1 - (q : ℝ)) ^ m,
          ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2)
             (sub_le_self _ q.property.1)),
           sub_le_self _ (pow_nonneg (sub_nonneg.mpr q.property.2) m)⟩⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
        ext
        simp [hq1, zero_pow hm.ne']
      rw [hp1, miss_prob_bernoulliSubsetPMF_one hFne]
      exact mul_nonneg (pow_nonneg (div_nonneg hlog2q hlogκ.le) m) (Nat.cast_nonneg w)
  have : Nonempty F := hFne.coe_sort
  let A : F → Finset α := Subtype.val
  have hspA : ∀ T : Finset α,
      κ ^ T.card * (Finset.univ.filter fun i : F => T ⊆ A i).card ≤ Fintype.card F := by
    intro T
    have hcard_eq : (Finset.univ.filter fun i : F => T ⊆ A i).card =
        (F.filter fun S => T ⊆ S).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨i.property, hi.2⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro S hS
        rw [Finset.mem_filter] at hS
        exact ⟨⟨S, hS.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩
    rw [hcard_eq, Fintype.card_coe]
    exact hspread T
  obtain ⟨ν, hfst, hinv, hexp⟩ := multi_round_shrink_exists hκ hq0 hq1 m A hspA
  have havg_le_w : (Fintype.card F : ℝ)⁻¹ * ∑ i : F, ((A i).card : ℝ) ≤ (w : ℝ) := by
    have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    rw [inv_mul_le_iff₀ hpos]
    calc ∑ i : F, ((A i).card : ℝ) ≤ ∑ _i : F, (w : ℝ) :=
          Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (hFw i.val i.property)
      _ = (Fintype.card F : ℝ) * w := by simp
  have hmiss := miss_prob_le_expect_card hFne hinv
  rw [← hfst]
  exact hmiss.trans (hexp.trans (mul_le_mul_of_nonneg_left havg_le_w
    (pow_nonneg (div_nonneg hlog2q hlogκ.le) m)))

/-- Elementary bound `2 k ≤ 2 ^ k` for all `k ≥ 2`. -/
private theorem two_mul_le_two_pow : ∀ {k : ℕ}, 2 ≤ k → 2 * k ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := two_mul_le_two_pow (k := k + 2) (by omega)
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
    omega

private theorem one_sub_inv_pos {r : ℕ} (hr : 2 ≤ r) : 0 < 1 - 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have : 1 / (r : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num)]
    cast_linarith [hr]
  linarith

private theorem one_sub_inv_nonneg {L : ℕ} (hL : 1 ≤ L) : 0 ≤ 1 - 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by positivity
  have : 1 / (L : ℝ) ≤ 1 := by
    rw [div_le_one hLpos]
    cast_linarith [hL]
  linarith

private theorem layerDensity_ge_inv_mul {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    1 / ((r : ℝ) * m) ≤ 1 - (1 - 1 / (r : ℝ)) ^ ((m : ℝ)⁻¹) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hrm_pos : (0 : ℝ) < (r : ℝ) * m := by positivity
  have h1r_pos : 0 < 1 - 1 / (r : ℝ) := one_sub_inv_pos hr
  have hinv_le1 : 1 / ((r : ℝ) * m) ≤ 1 := by
    rw [div_le_one hrm_pos]
    cast_nlinarith [hr, hm]
  have hbern : 1 - 1 / (r : ℝ) ≤ (1 - 1 / ((r : ℝ) * m)) ^ m := by
    have h1 : 1 + (m : ℝ) * (-(1 / ((r : ℝ) * m))) ≤ (1 + -(1 / ((r : ℝ) * m))) ^ m :=
      one_add_mul_le_pow (by linarith) m
    have hsimp : 1 + (m : ℝ) * (-(1 / ((r : ℝ) * m))) = 1 - 1 / (r : ℝ) := by
      field_simp [hr_pos.ne', (Nat.cast_ne_zero.mpr hm.ne')]
      ring
    have hsimp2 : 1 + -(1 / ((r : ℝ) * m)) = 1 - 1 / ((r : ℝ) * m) := by ring
    rwa [hsimp, hsimp2] at h1
  have hrp := Real.rpow_le_rpow h1r_pos.le hbern (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one] at hrp
  linarith

private theorem one_sub_inv_pow_le_half {L : ℕ} (hL : 1 ≤ L) :
    (1 - 1 / (L : ℝ)) ^ L ≤ 1 / 2 := by
  have hLpos : (0 : ℝ) < L := by positivity
  have h1 : 1 - 1 / (L : ℝ) ≤ Real.exp (-(1 / (L : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (L : ℝ)))]
  calc (1 - 1 / (L : ℝ)) ^ L
      ≤ (Real.exp (-(1 / (L : ℝ)))) ^ L := pow_le_pow_left₀ (one_sub_inv_nonneg hL) h1 L
    _ = Real.exp ((L : ℝ) * (-(1 / (L : ℝ)))) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp (-1) := by
        congr 1
        field_simp [hLpos.ne']
    _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith

private def spreadOuterRounds (r w : ℕ) : ℕ :=
  Nat.clog 2 (2 * r * max 1 w)

private def spreadInnerRounds (r w : ℕ) : ℕ :=
  2 * Nat.clog 2 (4 * r * max 1 (spreadOuterRounds r w))

private def spreadRounds (r w : ℕ) : ℕ :=
  spreadOuterRounds r w * spreadInnerRounds r w

private theorem spreadThreshold_params_ge {r w : ℕ} (hr : 2 ≤ r) :
    2 ≤ spreadOuterRounds r w ∧ 8 ≤ spreadInnerRounds r w ∧ 0 < spreadRounds r w ∧
      2 * r * spreadRounds r w ≤ 2 ^ spreadInnerRounds r w ∧
      (spreadThreshold r w : ℝ) = 8 * (2 * (r : ℝ) * spreadRounds r w) := by
  set s := spreadOuterRounds r w
  set k := Nat.clog 2 (4 * r * max 1 s)
  have hs_ge : 2 ≤ s :=
    le_trans (by decide : 2 ≤ Nat.clog 2 4)
      (Nat.clog_mono_right 2 (by have : 1 ≤ max 1 w := le_max_left 1 w; nlinarith))
  have hk_ge : 4 ≤ k :=
    le_trans (by decide : 4 ≤ Nat.clog 2 16)
      (Nat.clog_mono_right 2
        (by have : 2 ≤ max 1 s := le_trans hs_ge (le_max_right 1 s); nlinarith))
  have hL_ge : 8 ≤ spreadInnerRounds r w := by
    change 8 ≤ 2 * k
    omega
  have hm_pos : 0 < spreadRounds r w := Nat.mul_pos (by omega) (by omega)
  refine ⟨hs_ge, hL_ge, hm_pos, ?_, ?_⟩
  · have h1 : 4 * r * s ≤ 2 ^ k :=
      (Nat.mul_le_mul_left _ (le_max_right 1 s)).trans (Nat.le_pow_clog one_lt_two _)
    have h2 : 2 * k ≤ 2 ^ k := two_mul_le_two_pow (k := k) (by omega)
    calc 2 * r * spreadRounds r w = (2 * r * s) * (2 * k) := by
          simp only [spreadRounds, spreadInnerRounds, s, k]
          ring
      _ ≤ (4 * r * s) * (2 * k) := Nat.mul_le_mul_right (2 * k) (by nlinarith)
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 h2
      _ = 2 ^ spreadInnerRounds r w := by
          rw [← pow_add]
          change 2 ^ (k + k) = 2 ^ (2 * k)
          congr 1
          omega
  · simp only [spreadThreshold, spreadRounds, spreadOuterRounds, spreadInnerRounds,
      Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem one_lt_spreadThreshold_real {r w : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) < (spreadThreshold r w : ℝ) := by
  obtain ⟨_, _, hm_pos, _, hκ_eq⟩ := spreadThreshold_params_ge (w := w) hr
  rw [hκ_eq]
  cast_nlinarith [hr, hm_pos]

private theorem spreadThreshold_log_ratio_le {r w : ℕ} (hr : 2 ≤ r) {q_val : ℝ} (hq0 : 0 < q_val)
    (hq_ge : 1 / ((r : ℝ) * spreadRounds r w) ≤ q_val) :
    Real.logb 2 (2 / q_val) / Real.logb 2 (spreadThreshold r w : ℝ) ≤
      1 - 1 / (spreadInnerRounds r w : ℝ) := by
  obtain ⟨_, hL_ge, hm_pos, h2rm_le, hκ_eq⟩ := spreadThreshold_params_ge (w := w) hr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hLpos : (0 : ℝ) < spreadInnerRounds r w := by positivity
  have h2q_le : 2 / q_val ≤ 2 * (r : ℝ) * spreadRounds r w := by
    rw [div_le_iff₀ hq0]
    have hmul := mul_le_mul_of_nonneg_left hq_ge
      (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) * spreadRounds r w)
    have h1 : 2 * (r : ℝ) * spreadRounds r w * (1 / ((r : ℝ) * spreadRounds r w)) = 2 := by
      field_simp [hr_pos.ne', (Nat.cast_ne_zero.mpr hm_pos.ne')]
    linarith
  have hlog2q_le_L : Real.logb 2 (2 / q_val) ≤ (spreadInnerRounds r w : ℝ) := by
    have h1 : Real.logb 2 (2 / q_val) ≤ Real.logb 2 ((2 ^ spreadInnerRounds r w : ℕ) : ℝ) := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) (h2q_le.trans ?_)
      have hcast : 2 * (r : ℝ) * spreadRounds r w = ((2 * r * spreadRounds r w : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast]
      exact_mod_cast h2rm_le
    simpa [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] using h1
  have hlogκ_ge : Real.logb 2 (2 / q_val) + 3 ≤ Real.logb 2 (spreadThreshold r w : ℝ) := by
    have h8 : 8 * (2 / q_val) ≤ (spreadThreshold r w : ℝ) := by
      rw [hκ_eq]
      linarith
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h8
    rw [Real.logb_mul (by norm_num) (by positivity),
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at h1
    linarith
  rw [div_le_iff₀ (Real.logb_pos one_lt_two (one_lt_spreadThreshold_real hr))]
  have h1 : Real.logb 2 (2 / q_val) ≤
      (1 - 1 / (spreadInnerRounds r w : ℝ)) * (Real.logb 2 (2 / q_val) + 3) := by
    have hdiff :
        (1 - 1 / (spreadInnerRounds r w : ℝ)) * (Real.logb 2 (2 / q_val) + 3) -
          Real.logb 2 (2 / q_val) =
        (3 * (spreadInnerRounds r w : ℝ) - Real.logb 2 (2 / q_val) - 3) /
          (spreadInnerRounds r w : ℝ) := by
      field_simp [hLpos.ne']
      ring
    have hdiv_nn : 0 ≤ (3 * (spreadInnerRounds r w : ℝ) - Real.logb 2 (2 / q_val) - 3) /
        (spreadInnerRounds r w : ℝ) :=
      div_nonneg (by cast_linarith [hL_ge, hlog2q_le_L]) hLpos.le
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hlogκ_ge (one_sub_inv_nonneg (by omega)))

private theorem spreadThreshold_miss_bound_lt_inv {r w : ℕ} (hr : 2 ≤ r) {q : Set.Icc (0 : ℝ) 1}
    (hq0 : 0 < (q : ℝ)) (hq_ge : 1 / ((r : ℝ) * spreadRounds r w) ≤ (q : ℝ)) :
    (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 (spreadThreshold r w : ℝ)) ^ spreadRounds r w *
        (w : ℝ) <
      1 / (r : ℝ) := by
  obtain ⟨_, hL_ge, _, _, _⟩ := spreadThreshold_params_ge (w := w) hr
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlogκ_pos : 0 < Real.logb 2 (spreadThreshold r w : ℝ) :=
    Real.logb_pos one_lt_two (one_lt_spreadThreshold_real hr)
  have hlog2q_nn : 0 ≤ Real.logb 2 (2 / (q : ℝ)) :=
    Real.logb_nonneg one_lt_two (by rw [one_le_div hq0]; linarith [q.property.2])
  have hpow_m :
      (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 (spreadThreshold r w : ℝ)) ^ spreadRounds r w ≤
        (1 / 2 : ℝ) ^ spreadOuterRounds r w := by
    calc (Real.logb 2 (2 / (q : ℝ)) / Real.logb 2 (spreadThreshold r w : ℝ)) ^ spreadRounds r w
        ≤ (1 - 1 / (spreadInnerRounds r w : ℝ)) ^ spreadRounds r w :=
          pow_le_pow_left₀ (div_nonneg hlog2q_nn hlogκ_pos.le)
            (spreadThreshold_log_ratio_le hr hq0 hq_ge) _
      _ = ((1 - 1 / (spreadInnerRounds r w : ℝ)) ^ spreadInnerRounds r w) ^
            spreadOuterRounds r w := by
          rw [show spreadRounds r w = spreadInnerRounds r w * spreadOuterRounds r w by
            simp only [spreadRounds]
            ring, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ spreadOuterRounds r w :=
          pow_le_pow_left₀ (pow_nonneg (one_sub_inv_nonneg (by omega)) _)
            (one_sub_inv_pow_le_half (by omega)) _
  have h2s : 2 * r * w ≤ 2 ^ spreadOuterRounds r w :=
    (Nat.mul_le_mul_left _ (le_max_right 1 w)).trans (Nat.le_pow_clog one_lt_two _)
  have hfinal : (1 / 2 : ℝ) ^ spreadOuterRounds r w * (w : ℝ) ≤ 1 / (2 * (r : ℝ)) := by
    rw [one_div_pow, one_div, inv_mul_le_iff₀ (pow_pos (by norm_num) _),
      mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
    cast_linarith [h2s]
  have hstrict : 1 / (2 * (r : ℝ)) < 1 / (r : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hr_pos]
    linarith
  exact (mul_le_mul_of_nonneg_right hpow_m (Nat.cast_nonneg w)).trans_lt (hfinal.trans_lt hstrict)

/-- **The Alweiss–Lovett–Wu–Zhang Spread Lemma** ([AlweissLovettWuZhang2021], Section 1 /
arXiv:1908.08483 Definition 1.5; cf. [Rao2020], Lemma 4 for uniform fixed-size subsets): if `F` is
a nonempty `(spreadThreshold r w)`-spread family of sets of size at most `w` (`1 ≤ r`), then a
`1 / r`-random subset of the ground type `α` contains a member of `F` with probability strictly
greater than `1 - 1 / r`. -/
theorem spread_lemma {r w : ℕ} (hr : 1 ≤ r) {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    1 - 1 / (r : ℝ) <
      ((bernoulliSubsetPMF ⟨1 / (r : ℝ),
          ⟨by positivity,
            by rw [div_le_one (by positivity)]; exact_mod_cast hr⟩⟩).toOuterMeasure
        {W : Finset α | ∃ S ∈ F, S ⊆ W}).toReal := by
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ), ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hr⟩⟩
  have hcompl_set : ({W : Finset α | ∃ S ∈ F, S ⊆ W} : Set (Finset α))ᶜ =
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} := by
    ext W
    simp
  have hcompl :
      ((bernoulliSubsetPMF (α := α) p_r).toOuterMeasure {W : Finset α | ∃ S ∈ F, S ⊆ W}).toReal =
        1 - ((bernoulliSubsetPMF (α := α) p_r).toOuterMeasure
          {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal := by
    have hadd := PMF.toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (α := α) p_r)
      {W : Finset α | ∃ S ∈ F, S ⊆ W}
    rw [hcompl_set] at hadd
    linarith
  rw [hcompl]
  suffices hlt : ((bernoulliSubsetPMF (α := α) p_r).toOuterMeasure
      {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W}).toReal < 1 / (r : ℝ) by linarith
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hp1 : p_r = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
      ext
      simp [p_r]
    rw [hp1, miss_prob_bernoulliSubsetPMF_one hFne]
    norm_num
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [miss_prob_eq_zero_of_card_zero hFne hFw]
    positivity
  have hm_pos : 0 < spreadRounds r w := (spreadThreshold_params_ge (w := w) hr2).2.2.1
  have h1r_pos : 0 < 1 - 1 / (r : ℝ) := one_sub_inv_pos hr2
  have h1r_lt : 1 - 1 / (r : ℝ) < 1 := by linarith [div_pos one_pos (by positivity : (0 : ℝ) < r)]
  let q_val : ℝ := 1 - (1 - 1 / (r : ℝ)) ^ ((spreadRounds r w : ℝ)⁻¹)
  have hpow_lt := Real.rpow_lt_one h1r_pos.le h1r_lt (inv_pos.mpr (Nat.cast_pos.mpr hm_pos))
  have hpow_pos := Real.rpow_pos_of_pos h1r_pos ((spreadRounds r w : ℝ)⁻¹)
  let q : Set.Icc (0 : ℝ) 1 := ⟨q_val, ⟨by linarith, by linarith⟩⟩
  have hq0 : 0 < (q : ℝ) := by
    change 0 < q_val
    linarith
  have h1sub_pow : 1 - (1 - (q : ℝ)) ^ spreadRounds r w = 1 / (r : ℝ) := by
    have h1q : 1 - (q : ℝ) = (1 - 1 / (r : ℝ)) ^ ((spreadRounds r w : ℝ)⁻¹) := by simp [q, q_val]
    rw [h1q, ← Real.rpow_natCast, ← Real.rpow_mul h1r_pos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
    ring
  have hmain := multi_round_spread_miss_prob_le (q := q) hFne hFw
    (one_lt_spreadThreshold_real hr2) hspread hq0 (m := spreadRounds r w)
  have hp_eq : (⟨1 - (1 - (q : ℝ)) ^ spreadRounds r w,
      ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q.property.2) (sub_le_self _ q.property.1)),
       sub_le_self _ (pow_nonneg (sub_nonneg.mpr q.property.2) _)⟩⟩ : Set.Icc (0 : ℝ) 1) = p_r :=
    Subtype.ext h1sub_pow
  rw [hp_eq] at hmain
  exact hmain.trans_lt (spreadThreshold_miss_bound_lt_inv hr2 hq0
    (layerDensity_ge_inv_mul hr2 hm_pos))

private theorem uniform_coloring_marginal_eq_bernoulliSubsetPMF {r : ℕ} [Nonempty (Fin r)]
    (hr : 1 ≤ r) (j : Fin r) :
    (PMF.uniformOfFintype (α → Fin r)).map (fun c => Finset.univ.filter fun a => c a = j) =
      bernoulliSubsetPMF ⟨1 / (r : ℝ),
        ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hr⟩⟩ := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ), ⟨by positivity, by rw [div_le_one hr_pos]; exact_mod_cast hr⟩⟩
  have hcoord :
      (PMF.uniformOfFintype (Fin r)).map (fun k => decide (k = j)) = PMF.coin p_r := by
    ext b
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [PMF.map_apply, tsum_fintype]
    have hsum_congr :
        (∑ k : Fin r,
          @ite ℝ≥0∞ (b = decide (k = j)) (Classical.propDecidable _)
            (PMF.uniformOfFintype (Fin r) k) 0) =
        ∑ k : Fin r, if b = decide (k = j) then PMF.uniformOfFintype (Fin r) k else 0 :=
      Finset.sum_congr rfl fun k _ => by by_cases h : b = decide (k = j) <;> simp [h]
    rw [hsum_congr]
    have hnt (k : Fin r) (_ : k ∈ Finset.univ) :
        (if b = decide (k = j) then (PMF.uniformOfFintype (Fin r) k) else 0) ≠ ⊤ := by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · simp
    rw [ENNReal.toReal_sum hnt]
    cases b with
    | true =>
      rw [Finset.sum_eq_single j]
      · simp [PMF.uniformOfFintype_apply, PMF.coin_apply_toReal, p_r]
      · intro k _ hkj
        simp [hkj]
      · intro h
        exact absurd (Finset.mem_univ j) h
    | false =>
      have hterm (k : Fin r) :
          (if false = decide (k = j) then (PMF.uniformOfFintype (Fin r) k) else 0).toReal =
            if k = j then 0 else (r : ℝ)⁻¹ := by
        by_cases hk : k = j <;> simp [hk, PMF.uniformOfFintype_apply]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun k : Fin r => k ≠ j).card = r - 1 := by
        have := Finset.card_erase_of_mem (Finset.mem_univ j)
        rw [Finset.card_univ, Fintype.card_fin] at this
        rw [← this]
        congr 1
        ext k
        simp [ne_comm]
      rw [hcnt, Nat.cast_sub hr, Nat.cast_one, PMF.coin_apply_toReal]
      simp only [p_r, Bool.false_eq_true, ↓reduceIte]
      field_simp [hr_pos.ne']
  have h1 : (PMF.uniformOfFintype (α → Fin r)).map (fun c a => decide (c a = j)) =
      PMF.pi fun _ : α => PMF.coin p_r := by
    rw [← PMF.pi_uniformOfFintype,
      ← PMF.pi_map (fun _ : α => PMF.uniformOfFintype (Fin r))
        (fun (_ : α) (k : Fin r) => decide (k = j))]
    simp_rw [hcoord]
  have h2 : (fun c : α → Fin r => Finset.univ.filter fun a => c a = j) =
      (fun w : α → Bool => Finset.univ.filter fun a => w a = true) ∘
        (fun c a => decide (c a = j)) := by
    funext c
    ext a
    simp
  rw [h2, ← PMF.map_comp, h1]
  rfl

private theorem exists_coloring_hitting_all_classes {r w : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFw : ∀ S ∈ F, S.card ≤ w)
    (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    ∃ c : α → Fin r, ∀ j : Fin r, ∃ S ∈ F, S ⊆ Finset.univ.filter fun a => c a = j := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let p_r : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / (r : ℝ), ⟨by positivity, by rw [div_le_one hr_pos]; exact_mod_cast hr⟩⟩
  let colorClass (c : α → Fin r) (j : Fin r) : Finset α := Finset.univ.filter fun a => c a = j
  have hmiss_lt (j : Fin r) :
      ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
        {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal < 1 / (r : ℝ) := by
    have heq :
        (PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
          {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j} =
        (bernoulliSubsetPMF p_r).toOuterMeasure {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} := by
      rw [← uniform_coloring_marginal_eq_bernoulliSubsetPMF hr j,
        _root_.PMF.toOuterMeasure_map_apply]
      rfl
    rw [heq]
    have hsp := spread_lemma hr hFne hFw hspread
    have hcompl_set : ({W : Finset α | ∃ S ∈ F, S ⊆ W} : Set (Finset α))ᶜ =
        {W : Finset α | ∀ S ∈ F, ¬ S ⊆ W} := by
      ext W
      simp
    have hadd := PMF.toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (α := α) p_r)
      {W : Finset α | ∃ S ∈ F, S ⊆ W}
    rw [hcompl_set] at hadd
    linarith
  by_contra hall
  push Not at hall
  have huniv :
      (⋃ j ∈ (Finset.univ : Finset (Fin r)),
        {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}) = Set.univ := by
    ext c
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, exists_true_left, Set.mem_univ,
      iff_true]
    exact hall c
  have hbad_sum :
      (1 : ℝ) ≤ ∑ j : Fin r,
        ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
          {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal := by
    have hub := PMF.toOuterMeasure_toReal_biUnion_finset_le (PMF.uniformOfFintype (α → Fin r))
      (Finset.univ : Finset (Fin r)) (fun j => {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j})
    rw [huniv, PMF.toOuterMeasure_apply_toReal] at hub
    simpa only [Set.mem_univ, ite_true, PMF.sum_toReal] using hub
  have hlt_one :
      ∑ j : Fin r,
        ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
          {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal < 1 := by
    calc ∑ j : Fin r,
            ((PMF.uniformOfFintype (α → Fin r)).toOuterMeasure
              {c : α → Fin r | ∀ S ∈ F, ¬ S ⊆ colorClass c j}).toReal
        < ∑ _j : Fin r, (1 / (r : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hmiss_lt j
      _ = (r : ℝ) * (1 / (r : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hr_pos.ne'
  linarith

private theorem exists_pairwiseDisjoint_of_isSpread_finite {α : Type*} [Finite α] [DecidableEq α]
    {r w : ℕ} (hr : 1 ≤ r) {F : Finset (Finset α)} (hFne : F.Nonempty)
    (hFpos : ∀ S ∈ F, S.Nonempty) (hFw : ∀ S ∈ F, S.card ≤ w)
    (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  let := Fintype.ofFinite α
  obtain ⟨c, hc⟩ := exists_coloring_hitting_all_classes hr hFne hFw hspread
  choose S hSF hSsub using hc
  let colorClass (j : Fin r) : Finset α := Finset.univ.filter fun a => c a = j
  have hdisj_color {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) :
      Disjoint (colorClass j₁) (colorClass j₂) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [colorClass, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hS_inj : Function.Injective S := by
    intro j₁ j₂ heq
    by_contra hne
    obtain ⟨a, ha⟩ := hFpos (S j₁) (hSF j₁)
    exact Finset.disjoint_left.mp (hdisj_color hne) (hSsub j₁ ha) (hSsub j₂ (heq ▸ ha))
  refine ⟨Finset.univ.image S, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hX
    exact hSF j
  · rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
  · intro X hX Y hY hXY
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    have hne : j₁ ≠ j₂ := fun h => hXY (congrArg S h)
    exact (hdisj_color hne).mono (hSsub j₁) (hSsub j₂)

end SpreadLemma

/-! ### Section 5: The Alweiss–Lovett–Wu–Zhang improved sunflower lemma -/

section ImprovedSunflower

variable {α : Type*} [DecidableEq α]

private theorem isSpread_restrict_image {κ : ℝ} {F : Finset (Finset α)}
    (hspread : IsSpread κ F) :
    let U : Finset α := F.biUnion id
    IsSpread κ (F.image fun S => S.subtype (· ∈ U)) := by
  intro U R
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  let restrict (S : Finset α) : Finset {x // x ∈ U} := S.subtype (· ∈ U)
  have hsubU {S : Finset α} (hS : S ∈ F) : S ⊆ U := fun x hx =>
    Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  have hmap_restrict {S : Finset α} (hS : S ⊆ U) : (restrict S).map emb = S := by
    ext x
    simp only [restrict, emb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, hS hx⟩, hx, rfl⟩⟩
  have hrestrict_inj : Set.InjOn restrict F := fun S₁ h₁ S₂ h₂ hEq => by
    rw [← hmap_restrict (hsubU h₁), ← hmap_restrict (hsubU h₂), hEq]
  have hHcard : (F.image restrict).card = F.card := Finset.card_image_of_injOn hrestrict_inj
  let R' : Finset α := R.map emb
  have hfilt : (F.image restrict).filter (fun A => R ⊆ A) =
      (F.filter fun S => R' ⊆ S).image restrict := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨S, hSF, rfl⟩, hRA⟩
      refine ⟨S, ⟨hSF, ?_⟩, rfl⟩
      rw [← hmap_restrict (hsubU hSF)]
      exact Finset.map_subset_map.mpr hRA
    · rintro ⟨S, ⟨hSF, hR'S⟩, rfl⟩
      refine ⟨⟨S, hSF, rfl⟩, fun u hu => ?_⟩
      exact Finset.mem_subtype.mpr (hR'S (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
  have hcard : ((F.image restrict).filter fun A => R ⊆ A).card =
      (F.filter fun S => R' ⊆ S).card := by
    rw [hfilt]
    exact Finset.card_image_of_injOn (hrestrict_inj.mono (Finset.filter_subset _ _))
  rw [hcard, hHcard, ← Finset.card_map emb]
  exact hspread R'

/-- Lift a pairwise-disjoint extractor for `κ`-spread families on finite ground types
`{x // x ∈ U}` to an arbitrary ground type `α` by restricting `F` to its finite support
`U = F.biUnion id`. -/
theorem exists_pairwiseDisjoint_of_isSpread_fin_lift {κ : ℝ} {r w : ℕ}
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFpos : ∀ S ∈ F, S.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hspread : IsSpread κ F)
    (hfin : ∀ (U : Finset α) (H : Finset (Finset {x // x ∈ U})),
      H.Nonempty → (∀ A ∈ H, A.Nonempty) → (∀ A ∈ H, A.card ≤ w) → IsSpread κ H →
        ∃ D ⊆ H, D.card = r ∧ (D : Set (Finset {x // x ∈ U})).Pairwise Disjoint) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  set U : Finset α := F.biUnion id
  let emb : {x // x ∈ U} ↪ α := Function.Embedding.subtype (· ∈ U)
  let restrict (S : Finset α) : Finset {x // x ∈ U} := S.subtype (· ∈ U)
  let H : Finset (Finset {x // x ∈ U}) := F.image restrict
  have hsubU {S : Finset α} (hS : S ∈ F) : S ⊆ U := fun x hx =>
    Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  have hmap_restrict {S : Finset α} (hS : S ⊆ U) : (restrict S).map emb = S := by
    ext x
    simp only [restrict, emb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, hS hx⟩, hx, rfl⟩⟩
  have hrestrict_card {S : Finset α} (hS : S ∈ F) : (restrict S).card = S.card := by
    rw [← Finset.card_map emb, hmap_restrict (hsubU hS)]
  have hHpos : ∀ A ∈ H, A.Nonempty := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.card_pos.mp (by rw [hrestrict_card hS]; exact (hFpos S hS).card_pos)
  have hHw : ∀ A ∈ H, A.card ≤ w := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    rw [hrestrict_card hS]
    exact hFw S hS
  obtain ⟨D, hDH, hDcard, hDdisj⟩ :=
    hfin U H (hFne.image restrict) hHpos hHw (isSpread_restrict_image hspread)
  refine ⟨D.image (Finset.map emb), ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨A, hAD, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp (hDH hAD)
    rwa [hmap_restrict (hsubU hTF)]
  · rw [Finset.card_image_of_injective D (Finset.map_injective emb), hDcard]
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨A₁, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨A₂, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    have hdisj := hDdisj h₁ h₂ fun h => hne (congrArg (Finset.map emb) h)
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.map_inter,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.map_empty]

/-- Every `(spreadThreshold r w)`-spread family of nonempty sets of size at most `w` on any ground
type `α` contains `r` pairwise disjoint sets ([AlweissLovettWuZhang2021], Section 1 /
arXiv:1908.08483 Lemma 1.6; [Rao2020], Lemma 2). -/
theorem exists_pairwiseDisjoint_of_isSpread {r w : ℕ}
    {F : Finset (Finset α)} (hFne : F.Nonempty) (hFpos : ∀ S ∈ F, S.Nonempty)
    (hFw : ∀ S ∈ F, S.card ≤ w) (hspread : IsSpread (spreadThreshold r w : ℝ) F) :
    ∃ G ⊆ F, G.card = r ∧ (G : Set (Finset α)).Pairwise Disjoint := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, Finset.empty_subset F, rfl, by simp⟩
  · exact exists_pairwiseDisjoint_of_isSpread_fin_lift hFne hFpos hFw hspread
      fun _ _ hHne hHpos hHw hHsp =>
        exists_pairwiseDisjoint_of_isSpread_finite hr hHne hHpos hHw hHsp

private theorem one_le_clog_mul_max {c r n : ℕ} (hc : 2 ≤ c) (hr : 1 ≤ r) :
    1 ≤ Nat.clog 2 (c * r * max 1 n) := by
  have hcr : 2 ≤ c * r := by nlinarith
  have h2 : 2 ≤ c * r * max 1 n := by
    have : 1 ≤ max 1 n := le_max_left 1 n
    nlinarith
  exact le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 h2)

private theorem one_le_spreadThreshold {r w : ℕ} (hr : 1 ≤ r) : 1 ≤ spreadThreshold r w := by
  set s := Nat.clog 2 (2 * r * max 1 w)
  have hs : 1 ≤ s := one_le_clog_mul_max (by decide) hr
  have hL : 2 ≤ 2 * Nat.clog 2 (4 * r * max 1 s) := by
    have hc : 1 ≤ Nat.clog 2 (4 * r * max 1 s) := one_le_clog_mul_max (by decide) hr
    omega
  change 1 ≤ 16 * r * s * (2 * Nat.clog 2 (4 * r * max 1 s))
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hs) (by omega)

private theorem containsSunflower_of_lt_two {r : ℕ} (hr : r < 2) {F : Finset (Finset α)}
    (hcard : r ≤ F.card) : ContainsSunflower r F := by
  obtain ⟨S, hSF, hS⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨S, hSF, hS, ∅, fun _ _ => Finset.empty_subset _, fun s hs t ht hne => ?_⟩
  exact absurd (Finset.card_le_one.mp (by omega : S.card ≤ 1) s hs t ht) hne

private theorem card_link_eq_card_filter (F : Finset (Finset α)) (T : Finset α) :
    ((F.filter fun S => T ⊆ S).image (· \ T)).card = (F.filter fun S => T ⊆ S).card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ hEq => by
    rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).right,
      ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).right, hEq]

private theorem card_filter_link_eq_zero_of_not_good {F : Finset (Finset α)} {T R : Finset α}
    (hgood : ¬ (Disjoint R T ∧ R ⊆ F.biUnion id)) :
    (((F.filter fun S => T ⊆ S).image (· \ T)).filter fun A => R ⊆ A).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A hAlink hRA
  obtain ⟨S, hSFT, rfl⟩ := Finset.mem_image.mp hAlink
  have hSF : S ∈ F := (Finset.mem_filter.mp hSFT).left
  have hdisjRT : Disjoint R T :=
    Finset.disjoint_left.mpr fun x hxR hxT => (Finset.mem_sdiff.mp (hRA hxR)).right hxT
  have hRU : R ⊆ F.biUnion id := fun x hx =>
    Finset.mem_biUnion.mpr ⟨S, hSF, (Finset.mem_sdiff.mp (hRA hx)).left⟩
  exact hgood ⟨hdisjRT, hRU⟩

private theorem isSpread_link_of_maximal_heavy {w κ : ℕ} {F : Finset (Finset α)}
    (hFw : ∀ S ∈ F, S.card = w) {T : Finset α}
    (hTU : T ⊆ F.biUnion id) (hTgt : κ ^ (w - T.card) < (F.filter fun S => T ⊆ S).card)
    (hTmax : ∀ T' ∈ (F.biUnion id).powerset.filter
      (fun T' => κ ^ (w - T'.card) < (F.filter fun S => T' ⊆ S).card), T'.card ≤ T.card) :
    IsSpread (κ : ℝ) ((F.filter fun S => T ⊆ S).image (· \ T)) := by
  set U : Finset α := F.biUnion id
  set F_T : Finset (Finset α) := F.filter fun S => T ⊆ S
  let link : Finset (Finset α) := F_T.image (· \ T)
  have hlink_card : link.card = F_T.card := card_link_eq_card_filter F T
  intro R
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.empty_subset, Finset.filter_true,
      le_refl]
  by_cases hgood : Disjoint R T ∧ R ⊆ U
  · obtain ⟨hdisjRT, hRU⟩ := hgood
    have hfilt_sub :
        link.filter (fun A => R ⊆ A) ⊆ (F.filter fun S => T ∪ R ⊆ S).image (· \ T) := by
      intro A hA
      obtain ⟨hAlink, hRA⟩ := Finset.mem_filter.mp hA
      obtain ⟨S, hSFT, rfl⟩ := Finset.mem_image.mp hAlink
      obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hSFT
      exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
        ⟨hSF, Finset.union_subset hTS (hRA.trans Finset.sdiff_subset)⟩, rfl⟩
    have hfilt_le :
        (link.filter fun A => R ⊆ A).card ≤ (F.filter fun S => T ∪ R ⊆ S).card :=
      (Finset.card_le_card hfilt_sub).trans Finset.card_image_le
    have hTR_card : (T ∪ R).card = T.card + R.card := Finset.card_union_of_disjoint hdisjRT.symm
    have hTR_le : (F.filter fun S => T ∪ R ⊆ S).card ≤ κ ^ (w - (T ∪ R).card) := by
      by_contra hgt
      push Not at hgt
      have hmem : T ∪ R ∈ U.powerset.filter
          (fun T' => κ ^ (w - T'.card) < (F.filter fun S => T' ⊆ S).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hTU hRU), hgt⟩
      have hle := hTmax (T ∪ R) hmem
      have hRpos : 0 < R.card := hRne.card_pos
      omega
    have hnat : κ ^ R.card * (link.filter fun A => R ⊆ A).card ≤ link.card := by
      by_cases hle_w : T.card + R.card ≤ w
      · calc κ ^ R.card * (link.filter fun A => R ⊆ A).card
            ≤ κ ^ R.card * (F.filter fun S => T ∪ R ⊆ S).card := Nat.mul_le_mul_left _ hfilt_le
          _ ≤ κ ^ R.card * κ ^ (w - (T ∪ R).card) := Nat.mul_le_mul_left _ hTR_le
          _ = κ ^ (R.card + (w - (T.card + R.card))) := by rw [← pow_add, hTR_card]
          _ = κ ^ (w - T.card) := by
              congr 1
              omega
          _ ≤ F_T.card := hTgt.le
          _ = link.card := hlink_card.symm
      · have hzero : (F.filter fun S => T ∪ R ⊆ S).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S hSF hsub
          have := Finset.card_le_card hsub
          rw [hFw S hSF, hTR_card] at this
          omega
        have hlzero : (link.filter fun A => R ⊆ A).card = 0 :=
          Nat.eq_zero_of_le_zero (hzero ▸ hfilt_le)
        simp only [hlzero, mul_zero, Nat.zero_le]
    exact_mod_cast hnat
  · rw [card_filter_link_eq_zero_of_not_good hgood]
    simp only [Nat.cast_zero, mul_zero, Nat.cast_nonneg]

private theorem containsSunflower_of_link_disjoint {r : ℕ} {F : Finset (Finset α)} {T : Finset α}
    {D : Finset (Finset α)}
    (hDlink : D ⊆ (F.filter fun S => T ⊆ S).image (· \ T))
    (hDcard : D.card = r) (hDdisj : (D : Set (Finset α)).Pairwise Disjoint) :
    ContainsSunflower r F := by
  have hDdisjT {A : Finset α} (hA : A ∈ D) : Disjoint A T := by
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (hDlink hA)
    exact Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).right
  have hunion_inj : Set.InjOn (· ∪ T) D := by
    intro A₁ h₁ A₂ h₂ hEq
    dsimp only at hEq
    ext x
    by_cases hxT : x ∈ T
    · exact ⟨fun hx => absurd hxT (Finset.disjoint_left.mp (hDdisjT h₁) hx),
        fun hx => absurd hxT (Finset.disjoint_left.mp (hDdisjT h₂) hx)⟩
    · have hmem := Finset.ext_iff.mp hEq x
      simp only [Finset.mem_union, hxT, or_false] at hmem
      exact hmem
  refine ⟨D.image (· ∪ T), ?_, ?_, T, ?_, ?_⟩
  · intro S hS
    obtain ⟨A, hAD, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨S₀, hS₀FT, rfl⟩ := Finset.mem_image.mp (hDlink hAD)
    obtain ⟨hS₀F, hTS₀⟩ := Finset.mem_filter.mp hS₀FT
    rwa [Finset.sdiff_union_of_subset hTS₀]
  · rw [Finset.card_image_of_injOn hunion_inj, hDcard]
  · intro S hS
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.subset_union_right
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨A₁, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨A₂, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    have hAne : A₁ ≠ A₂ := fun h => hne (congrArg (· ∪ T) h)
    rw [← Finset.inter_union_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (hDdisj h₁ h₂ hAne), Finset.empty_union]

/-- Maximal heavy-link reduction: any `κ`-spread pairwise-disjoint extractor for families of
nonempty sets of size at most `w` yields an `r`-sunflower in every `w`-uniform family of size
strictly exceeding `κ ^ w` ([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1). -/
theorem containsSunflower_of_pow_lt_of_spread_disjoint {r w κ : ℕ}
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card = w) (hlarge : κ ^ w < F.card)
    (hdisj : ∀ (H : Finset (Finset α)), H.Nonempty → (∀ A ∈ H, A.Nonempty) →
      (∀ A ∈ H, A.card ≤ w) → IsSpread (κ : ℝ) H →
        ∃ D ⊆ H, D.card = r ∧ (D : Set (Finset α)).Pairwise Disjoint) :
    ContainsSunflower r F := by
  set U : Finset α := F.biUnion id
  let heavy : Finset (Finset α) :=
    U.powerset.filter fun T => κ ^ (w - T.card) < (F.filter fun S => T ⊆ S).card
  have hheavy_ne : heavy.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), ?_⟩⟩
    simpa only [Finset.card_empty, Nat.sub_zero, Finset.empty_subset, Finset.filter_true]
      using hlarge
  obtain ⟨T, hTheavy, hTmax⟩ := Finset.exists_max_image heavy Finset.card hheavy_ne
  obtain ⟨hTpow, hTgt⟩ := Finset.mem_filter.mp hTheavy
  have hTU : T ⊆ U := Finset.mem_powerset.mp hTpow
  have hTlt : T.card < w := by
    by_contra hge
    push Not at hge
    rw [Nat.sub_eq_zero_of_le hge, pow_zero] at hTgt
    have hle1 : (F.filter fun S => T ⊆ S).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ => ?_
      obtain ⟨hS₁F, hTS₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hS₂F, hTS₂⟩ := Finset.mem_filter.mp h₂
      have heq₁ : T = S₁ := Finset.eq_of_subset_of_card_le hTS₁ (by rw [hFw S₁ hS₁F]; exact hge)
      have heq₂ : T = S₂ := Finset.eq_of_subset_of_card_le hTS₂ (by rw [hFw S₂ hS₂F]; exact hge)
      exact heq₁.symm.trans heq₂
    omega
  set F_T : Finset (Finset α) := F.filter fun S => T ⊆ S
  let link : Finset (Finset α) := F_T.image (· \ T)
  have hlink_card : link.card = F_T.card := card_link_eq_card_filter F T
  have hlink_ne : link.Nonempty :=
    Finset.card_pos.mp (by rw [hlink_card]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hTgt)
  have hlink_size : ∀ A ∈ link, A.card = w - T.card := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hSF, hTS⟩ := Finset.mem_filter.mp hS
    rw [Finset.card_sdiff_of_subset hTS, hFw S hSF]
  have hlink_pos : ∀ A ∈ link, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [hlink_size A hA]; omega)
  have hlink_w : ∀ A ∈ link, A.card ≤ w := fun A hA => by
    rw [hlink_size A hA]
    exact Nat.sub_le w T.card
  obtain ⟨D, hDlink, hDcard, hDdisj⟩ := hdisj link hlink_ne hlink_pos hlink_w
    (isSpread_link_of_maximal_heavy hFw hTU hTgt hTmax)
  exact containsSunflower_of_link_disjoint hDlink hDcard hDdisj

/-- **Alweiss–Lovett–Wu–Zhang improved sunflower lemma (uniform families)**
([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1):
every `w`-uniform family of more than `improvedSunflowerBound r w = spreadThreshold r w ^ w` sets
contains a sunflower with `r` petals. -/
theorem containsSunflower_of_improvedSunflowerBound_lt {r w : ℕ}
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card = w)
    (hlarge : improvedSunflowerBound r w < F.card) :
    ContainsSunflower r F :=
  containsSunflower_of_pow_lt_of_spread_disjoint hFw hlarge
    fun _ hHne hHpos hHw hHsp => exists_pairwiseDisjoint_of_isSpread hHne hHpos hHw hHsp

/-- Non-uniform size-pigeonhole reduction: given any bound `B : ℕ → ℕ` monotone up to `w` such
that every `k`-uniform family (`k ≤ w`) of more than `B k` sets contains an `r`-sunflower, every
family of more than `(w + 1) * B w` sets of size at most `w` contains an `r`-sunflower. -/
theorem containsSunflower_of_forall_card_le_of_uniform {r w : ℕ} {B : ℕ → ℕ}
    (hB_mono : ∀ {k}, k ≤ w → B k ≤ B w)
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card ≤ w)
    (hlarge : (w + 1) * B w < F.card)
    (hunif : ∀ {k}, k ≤ w → ∀ (H : Finset (Finset α)),
      (∀ S ∈ H, S.card = k) → B k < H.card → ContainsSunflower r H) :
    ContainsSunflower r F := by
  have hsum : F.card = ∑ k ∈ Finset.range (w + 1), (F.filter fun S => S.card = k).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hS => ⟨S.card, Nat.lt_succ_of_le (hFw S hS), hS, rfl⟩,
        fun ⟨_, _, hS, _⟩ => hS⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint (F.filter fun S => S.card = k₁) (F.filter fun S => S.card = k₂)
      rw [Finset.disjoint_left]
      intro S h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hex : ∃ k ∈ Finset.range (w + 1), B w < (F.filter fun S => S.card = k).card := by
    by_contra hall
    push Not at hall
    have hle : F.card ≤ (w + 1) * B w := by
      rw [hsum]
      calc ∑ k ∈ Finset.range (w + 1), (F.filter fun S => S.card = k).card
          ≤ ∑ _k ∈ Finset.range (w + 1), B w := Finset.sum_le_sum hall
        _ = (w + 1) * B w := by simp
    omega
  obtain ⟨k, hk, hFk_gt⟩ := hex
  have hkw : k ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨S, hSFk, hScard, K, hSun⟩ :=
    hunif hkw (F.filter fun S => S.card = k)
      (fun X hX => (Finset.mem_filter.mp hX).2) (lt_of_le_of_lt (hB_mono hkw) hFk_gt)
  exact ⟨S, hSFk.trans (Finset.filter_subset _ F), hScard, K, hSun⟩

/-- **Alweiss–Lovett–Wu–Zhang improved sunflower lemma (non-uniform families of sets of size at
most `w`)** ([AlweissLovettWuZhang2021], Section 1; [Rao2020], Theorem 1): by pigeonhole over the
`w + 1` possible sizes `0, 1, …, w`, every family of more than
`(w + 1) * improvedSunflowerBound r w` sets of size at most `w` contains an `r`-sunflower. -/
theorem containsSunflower_of_forall_card_le_improved {r w : ℕ}
    {F : Finset (Finset α)} (hFw : ∀ S ∈ F, S.card ≤ w)
    (hlarge : (w + 1) * improvedSunflowerBound r w < F.card) :
    ContainsSunflower r F := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rcases Nat.eq_zero_or_pos r with rfl | hr1
    · exact containsSunflower_of_lt_two hr (Nat.zero_le _)
    · have h1 : 1 ≤ (w + 1) * improvedSunflowerBound r w :=
        Nat.mul_pos (Nat.succ_pos w) (Nat.pow_pos (one_le_spreadThreshold hr1))
      exact containsSunflower_of_lt_two hr (by omega)
  exact containsSunflower_of_forall_card_le_of_uniform (B := improvedSunflowerBound r)
    (fun {k} hkw => by
      have hs : Nat.clog 2 (2 * r * max 1 k) ≤ Nat.clog 2 (2 * r * max 1 w) :=
        Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (max_le_max_left 1 hkw))
      have hL :
          2 * Nat.clog 2 (4 * r * max 1 (Nat.clog 2 (2 * r * max 1 k))) ≤
            2 * Nat.clog 2 (4 * r * max 1 (Nat.clog 2 (2 * r * max 1 w))) :=
        Nat.mul_le_mul_left 2
          (Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (max_le_max_left 1 hs)))
      have hκ_mono : spreadThreshold r k ≤ spreadThreshold r w :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hL
      exact (Nat.pow_le_pow_left hκ_mono k).trans
        (Nat.pow_le_pow_right (one_le_spreadThreshold (by omega)) hkw))
    hFw hlarge fun _ _ hH hHlarge =>
      containsSunflower_of_improvedSunflowerBound_lt hH hHlarge

private theorem nat_pow_seven_le_two_pow : ∀ k : ℕ, k ^ 7 ≤ 2 ^ 24 * 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_pow_seven_le_two_pow k
    by_cases hk : k ≤ 35
    · interval_cases k <;> norm_num
    · have h1 : (k + 1) ^ 7 ≤ 2 * k ^ 7 := by
        have hk36 : 36 ≤ k := by omega
        have h2 : (k + 1) ^ 7 = k ^ 7 + 7 * k ^ 6 + 21 * k ^ 5 + 35 * k ^ 4 +
            35 * k ^ 3 + 21 * k ^ 2 + 7 * k + 1 := by ring
        have ha : 1 ≤ k := by omega
        have hb : 7 * k + 1 ≤ k ^ 2 := by nlinarith
        have hc : 22 * k ^ 2 ≤ k ^ 3 := by nlinarith
        have hd : 36 * k ^ 3 ≤ k ^ 4 := by nlinarith
        have he : 36 * k ^ 4 ≤ k ^ 5 := by nlinarith
        have hf : 22 * k ^ 5 ≤ k ^ 6 := by nlinarith
        have hg : 8 * k ^ 6 ≤ k ^ 7 := by nlinarith
        omega
      calc (k + 1) ^ 7 ≤ 2 * k ^ 7 := h1
        _ ≤ 2 * (2 ^ 24 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ 24 * 2 ^ (k + 1) := by ring

private theorem clog_pow_seven_le (n : ℕ) : (Nat.clog 2 n) ^ 7 ≤ 2 ^ 25 * n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · calc (Nat.clog 2 n) ^ 7 ≤ 2 ^ 24 * 2 ^ Nat.clog 2 n := nat_pow_seven_le_two_pow _
      _ ≤ 2 ^ 24 * (2 * n) := Nat.mul_le_mul_left _ (Nat.pow_clog_le_mul Nat.one_lt_two hn)
      _ = 2 ^ 25 * n := by ring

/-- **Asymptotic domination over Erdős–Rado (`Cslib.sunflowerBound`, [ErdosRado1960], Theorem)**:
for every `2 ≤ r`, there exists `w₀` such that for all `w ≥ w₀`,
`improvedSunflowerBound r w < sunflowerBound r w = (r - 1) ^ w * w!`. -/
theorem improvedSunflowerBound_lt_sunflowerBound_eventually {r : ℕ} (hr : 2 ≤ r) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → improvedSunflowerBound r w < sunflowerBound r w := by
  let C : ℕ := 2 ^ 101 * r ^ 16
  refine ⟨max 4 (2 * (3 ^ 6 * C ^ 3 + 1)), fun w hw => ?_⟩
  have hw4 : 4 ≤ w := le_trans (le_max_left _ _) hw
  have hwC : 2 * (3 ^ 6 * C ^ 3 + 1) ≤ w := le_trans (le_max_right _ _) hw
  set s := Nat.clog 2 (2 * r * max 1 w)
  set L := 2 * Nat.clog 2 (4 * r * max 1 s)
  have hs_le : s ^ 7 ≤ 2 ^ 26 * r * w := by
    have h1 := clog_pow_seven_le (2 * r * w)
    have hmax : max 1 w = w := max_eq_right (by omega)
    have h2 : 2 ^ 25 * (2 * r * w) = 2 ^ 26 * r * w := by ring
    change Nat.clog 2 (2 * r * max 1 w) ^ 7 ≤ 2 ^ 26 * r * w
    rw [hmax, ← h2]
    exact h1
  have hs_ge1 : 1 ≤ s := one_le_clog_mul_max (by decide) (by omega)
  have hL_le : L ≤ 8 * r * s := by
    have hmaxs : max 1 s = s := max_eq_right hs_ge1
    have hc : Nat.clog 2 (4 * r * s) ≤ 4 * r * s :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
    change 2 * Nat.clog 2 (4 * r * max 1 s) ≤ 8 * r * s
    rw [hmaxs]
    calc 2 * Nat.clog 2 (4 * r * s) ≤ 2 * (4 * r * s) := Nat.mul_le_mul_left 2 hc
      _ = 8 * r * s := by ring
  have hκ7 : spreadThreshold r w ^ 7 ≤ C * w ^ 2 := by
    have hκ_le : spreadThreshold r w ≤ 128 * r ^ 2 * s ^ 2 := by
      change 16 * r * s * L ≤ 128 * r ^ 2 * s ^ 2
      calc 16 * r * s * L ≤ 16 * r * s * (8 * r * s) := Nat.mul_le_mul_left _ hL_le
        _ = 128 * r ^ 2 * s ^ 2 := by ring
    calc spreadThreshold r w ^ 7
        ≤ (128 * r ^ 2 * s ^ 2) ^ 7 := Nat.pow_le_pow_left hκ_le 7
      _ = 128 ^ 7 * r ^ 14 * (s ^ 7) ^ 2 := by ring
      _ ≤ 128 ^ 7 * r ^ 14 * (2 ^ 26 * r * w) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le 2)
      _ = C * w ^ 2 := by
          simp only [C]
          ring
  have hκ3_lt : spreadThreshold r w ^ 3 < w / 2 := by
    have hw3 : w ≤ 3 * (w / 2) := by omega
    have hpow7 : (spreadThreshold r w ^ 3) ^ 7 < (w / 2) ^ 7 := by
      calc (spreadThreshold r w ^ 3) ^ 7 = (spreadThreshold r w ^ 7) ^ 3 := by ring
        _ ≤ (C * w ^ 2) ^ 3 := Nat.pow_le_pow_left hκ7 3
        _ = C ^ 3 * w ^ 6 := by ring
        _ ≤ C ^ 3 * (3 * (w / 2)) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw3 6)
        _ = (3 ^ 6 * C ^ 3) * (w / 2) ^ 6 := by ring
        _ < (w / 2) * (w / 2) ^ 6 :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        _ = (w / 2) ^ 7 := by ring
    exact lt_of_pow_lt_pow_left₀ 7 (Nat.zero_le _) hpow7
  have hpow_lt : spreadThreshold r w ^ w < (w / 2) ^ (w / 2) := by
    calc spreadThreshold r w ^ w
        ≤ spreadThreshold r w ^ (3 * (w / 2)) :=
          Nat.pow_le_pow_right (one_le_spreadThreshold (by omega)) (by omega)
      _ = (spreadThreshold r w ^ 3) ^ (w / 2) := by rw [pow_mul]
      _ < (w / 2) ^ (w / 2) := Nat.pow_lt_pow_left hκ3_lt (by omega)
  calc improvedSunflowerBound r w = spreadThreshold r w ^ w := rfl
    _ < (w / 2) ^ (w / 2) := hpow_lt
    _ ≤ w.factorial := Nat.half_pow_half_le_factorial w
    _ ≤ (r - 1) ^ w * w.factorial := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    _ = sunflowerBound r w := rfl

end ImprovedSunflower

end Cslib
