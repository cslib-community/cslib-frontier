/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.ProductHellinger
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Basic.Real.ENatENNReal
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal `Ω(n / t)` multiparty number-in-hand set disjointness lower bounds

This module proves the optimal `Ω(n / t)` randomized communication-complexity lower bound for
`t`-party number-in-hand (NIH) set disjointness (`DISJ_{n, t}`), even under the strict
unique-intersection promise (`UniqueDisjointDomain t n`), over the canonical `ViewProtocol` /
`NIH.view` layer in `CslibFrontier.Computability.Communication.NIH.Protocol` and
`CslibFrontier.Computability.Communication.NIH.ProductHellinger`. It combines the
information-statistics direct-sum framework of Bar-Yossef, Jayram, Kumar and Sivakumar
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 6,
Lemmas 6.2–6.5; Section 7, Theorem 7.1] with Jayram's *Hellinger Strikes Back* multiparty
Hellinger inequality [Jayram2009, Theorem 7, pp. 562–573], sharpening the `Ω(n / t²)` bound of
[BarYossefJayramKumarSivakumar2004, Section 7, Theorem 7.1] to the optimal `Ω(n / t)`:

1. **External information cost (`externalInfoCost_le_depth`, `condExternalInfoCost_le_depth`):**
   - For every deterministic NIH protocol `p : ViewProtocol X Z`,
     `I(X; p.leaf view X) ≤ p.depth`, and for any finite mixture of input slice distributions, the
     conditional external information cost of a public-coin NIH protocol `π` is at most `π.depth`.
2. **Multiparty Cut-and-Paste & Jayram's Hellinger theorem:**
   - Under any product input distribution `ν`, the leaf-transcript law `leafDist p ν` factors
     across players (`∏ i, ν i (p.leafSide l i)`), giving exact multiparty Hellinger Cut-and-Paste
     for disjoint player subsets `A, B` (`bhattacharyya_leafDist_cutAndPaste`,
     `hellingerSq_leafDist_cutAndPaste`).
   - Iterating the Hilbert-space variance bound over the `2 ^ m - 1` XOR-induced perfect matchings
     of `BitString m` and padding arbitrary `t` with empty subsets proves Jayram's optimal
     star-vs-diagonal Hellinger inequality (`hellingerSq_leafDist_le_four_mul_sum`):
     `h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j _))`
     for every `t : ℕ` [Jayram2009, Theorem 7, pp. 562–573], sharpening the quadratic bound in
     `CslibFrontier.Computability.Communication.NIH.ProductHellinger`.
3. **Collapsing direct sum & optimal `Ω(n / t)` unique-disjointness lower bounds:**
   - Using the `t`-party collapsing distribution (`collapsingBitDist`, `collapsingSlice`) and
     super-additivity of mutual information over independent coordinates
     [BarYossefJayramKumarSivakumar2004, Section 5, Theorem 5.6, Corollary 5.7], every public-coin
     NIH protocol solving `t`-party disjointness on `UniqueDisjointDomain t n` (`2 ≤ t`) with error
     `ε ≤ 1 / 2` satisfies:
     * conditional information bound
       `n * (√(1 - ε) - √ε)² / (4 * t) ≤ condExternalInfoCost π ...`
       (`uniqueDisjoint_condExternalInfoCost_ge`);
     * worst-case communication bound
       `n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexity view ...`
       (`uniqueDisjoint_ecomplexity_ge`, `le_depth_of_solves_uniqueDisjoint`);
     * explicit `1 / 3`-error natural-number bound `n ≤ 72 * t * c`
       (`le_depth_of_solves_uniqueDisjoint_one_third`);
     * and the corresponding total-domain lower bounds for `disjointness t n`
       (`disjointness_ecomplexityFun_ge`, `le_depth_of_solves_disjointness_one_third`).

## Main definitions

* `Cslib.Communication.NIH.condExternalInfoCost`: conditional external information cost of a
  public-coin NIH protocol over a mixture of input slice distributions.
* `Cslib.Communication.NIH.mixDist`: subset-indexed product distribution interpolating `μ₀` and
  `μ₁`.
* `Cslib.Communication.NIH.disjointness`, `Cslib.Communication.NIH.UniqueDisjointDomain`: `t`-party
  set disjointness on `BitString n` and its unique-intersection promise domain
  [BarYossefJayramKumarSivakumar2004, Section 7].
* `Cslib.Communication.NIH.collapsingBitDist`, `Cslib.Communication.NIH.collapsingSlice`,
  `Cslib.Communication.NIH.collapsingIndexDist`: the `t`-party collapsing coordinate,
  `n`-coordinate slice, and uniform index distributions.

## Main results

* `Cslib.Communication.NIH.externalInfoCost_le_depth`,
  `Cslib.Communication.NIH.condExternalInfoCost_le_depth`: external information cost is bounded by
  protocol depth.
* `Cslib.Communication.NIH.bhattacharyya_leafDist_cutAndPaste`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_cutAndPaste`: multiparty Hellinger Cut-and-Paste
  for disjoint player subsets.
* `Cslib.Communication.NIH.hellingerSq_leafDist_le_four_mul_sum`: Jayram's multiparty
  star-vs-diagonal squared Hellinger inequality
  (`h²(μ₀, μ₁) ≤ 4 * ∑ j, h²(μ₀, update μ₀ j (μ₁ j))`) [Jayram2009, Theorem 7, pp. 562–573].
* `Cslib.Communication.NIH.uniqueDisjoint_condExternalInfoCost_ge`,
  `Cslib.Communication.NIH.uniqueDisjoint_ecomplexity_ge`,
  `Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint`,
  `Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint_one_third`: optimal `Ω(n / t)`
  information and communication lower bounds for `t`-party unique set disjointness
  [BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
  Theorem 7.1], [Jayram2009, Theorem 7, pp. 562–573].
* `Cslib.Communication.NIH.disjointness_ecomplexityFun_ge`,
  `Cslib.Communication.NIH.le_depth_of_solves_disjointness_one_third`: total-domain `Ω(n / t)`
  lower bounds for `t`-party set disjointness.

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*, Section 5 (Theorem 5.6, Corollary 5.7); Section 6,
  Lemmas 6.2–6.5; Section 7, Theorem 7.1][BarYossefJayramKumarSivakumar2004].
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*, Theorem 7, pp. 562–573][Jayram2009].
-/

public section

namespace Cslib.Communication.NIH

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-! ### Section 1: External information cost bound by protocol depth -/

/-- The external information cost `I(X; p.leaf view X)` of a deterministic NIH protocol is at most
its depth `p.depth`. -/
theorem externalInfoCost_le_depth [Finite (∀ i, X i)]
    (p : ViewProtocol X Z) (μ : PMF (∀ i, X i)) :
    mutualInfo (μ.map fun x => (x, p.leaf view x)) ≤ p.depth := by
  have h1 : mutualInfo (μ.map fun x => (x, p.leaf view x)) ≤
      entropy ((μ.map fun x => (x, p.leaf view x)).map Prod.snd) :=
    mutualInfo_le_entropy_map_snd _
  have h2 : entropy ((μ.map fun x => (x, p.leaf view x)).map Prod.snd) ≤
      Real.logb 2 (Fintype.card (Fin p.leafCount)) :=
    entropy_le_log_card _
  have hcard : (Fintype.card (Fin p.leafCount) : ℝ) ≤ (2 : ℝ) ^ p.depth := by
    rw [Fintype.card_fin]
    exact_mod_cast p.leafCount_le_two_pow_depth
  have hpos : (0 : ℝ) < (Fintype.card (Fin p.leafCount) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast p.leafCount_pos
  have h3 : Real.logb 2 (Fintype.card (Fin p.leafCount)) ≤ p.depth := by
    calc Real.logb 2 (Fintype.card (Fin p.leafCount))
        ≤ Real.logb 2 ((2 : ℝ) ^ p.depth) := Real.logb_le_logb_of_le (by norm_num) hpos hcard
      _ = p.depth := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

/-- Conditional external information cost of a public-coin NIH protocol `π` over a finite mixture of
input slice distributions `slice : κ → PMF (∀ i, X i)` weighted by `ζ : PMF κ`:
`∑ d, ζ d * ∑' p, π p * I(X; p.leaf view X | D = d)`. -/
noncomputable def condExternalInfoCost {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) : ℝ≥0∞ :=
  ∑ d, ζ d * ∑' p, π p * ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))

/-- The conditional external information cost of a public-coin NIH protocol is at most its depth. -/
theorem condExternalInfoCost_le_depth {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) :
    condExternalInfoCost π ζ slice ≤ (π.depth : ℝ≥0∞) := by
  rw [condExternalInfoCost]
  calc ∑ d, ζ d * ∑' p, π p *
          ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))
      ≤ ∑ d, ζ d * ∑' p, π p * (π.depth : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ zero_le
        refine Summable.tsum_le_tsum (fun p => ?_) CompleteLattice.summable CompleteLattice.summable
        by_cases hp : p ∈ π.support
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hd : (p.depth : ℝ≥0∞) ≤ (π.depth : ℝ≥0∞) := by
            have := ViewProtocol.PublicCoin.depth_le_depth hp
            exact_mod_cast this
          have hle : ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x))) ≤
              (p.depth : ℝ≥0∞) := by
            calc ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))
                ≤ ENNReal.ofReal (p.depth : ℝ) :=
                  ENNReal.ofReal_le_ofReal (externalInfoCost_le_depth p (slice d))
              _ = (p.depth : ℝ≥0∞) := ENNReal.ofReal_natCast p.depth
          exact hle.trans hd
        · simp [(PMF.apply_eq_zero_iff π p).mpr hp]
    _ = ∑ d, ζ d * (π.depth : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [ENNReal.tsum_mul_right, π.tsum_coe, one_mul]
    _ = (π.depth : ℝ≥0∞) := by
        have hζ : ∑ d, ζ d = 1 := by simpa only [tsum_fintype] using ζ.tsum_coe
        rw [← Finset.sum_mul, hζ, one_mul]

/-! ### Section 2: Leaf laws, multiparty Cut-and-Paste, and Jayram's Hellinger theorem -/

private lemma leafDist_apply_eq_prod {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (ν : ∀ i, PMF (X i)) (l : Fin p.leafCount) :
    (leafDist p ν l).toReal = ∏ i, ((ν i).toOuterMeasure (p.leafSide l i)).toReal := by
  classical
  let := fun i => Fintype.ofFinite (X i)
  have henn : leafDist p ν l = ∏ i, (ν i).toOuterMeasure (p.leafSide l i) := by
    rw [leafDist_eq, PMF.map_apply, tsum_fintype]
    have hpt (x : ∀ i, X i) :
        (@ite ℝ≥0∞ (l = p.leaf view x) (Classical.propDecidable _) ((PMF.pi ν) x) 0) =
          ∏ i, (p.leafSide l i).indicator (ν i) (x i) := by
      by_cases hl : l = p.leaf view x
      · have hall : ∀ i, x i ∈ p.leafSide l i := by
          simpa only [view_apply] using p.leaf_eq_iff.mp hl.symm
        rw [ite_eq_left hl, pi_apply]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hall i) _).symm
      · have hnot : ¬ ∀ i, x i ∈ p.leafSide l i := fun h =>
          hl (p.leaf_eq_iff.mpr (by simpa only [view_apply] using h)).symm
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        rw [ite_eq_right hl]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
    refine (Finset.sum_congr rfl fun x _ => hpt x).trans ?_
    rw [← Fintype.prod_sum (fun i a => (p.leafSide l i).indicator (ν i) a)]
    exact Finset.prod_congr rfl fun i _ => (PMF.toOuterMeasure_apply_fintype _ _).symm
  rw [henn, ENNReal.toReal_prod]

/-- Subset-indexed product distribution assigning `μ₁ i` to players `i ∈ S` and `μ₀ i` to players
`i ∉ S`. -/
def mixDist {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) (S : Finset (Fin t)) :
    ∀ i, PMF (X i) :=
  fun i => if i ∈ S then μ₁ i else μ₀ i

@[simp] theorem mixDist_empty {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) :
    mixDist μ₀ μ₁ ∅ = μ₀ := by
  funext i; simp [mixDist]

@[simp] theorem mixDist_univ {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) :
    mixDist μ₀ μ₁ Finset.univ = μ₁ := by
  funext i; simp [mixDist]

/-- Mixing `μ₀` and `μ₁` on a singleton `{j}` updates only coordinate `j`. -/
theorem mixDist_singleton {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) (j : Fin t) :
    mixDist μ₀ μ₁ {j} = Function.update μ₀ j (μ₁ j) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [mixDist]
  · simp [mixDist, hi]

/-- **Multiparty Hellinger Cut-and-Paste (Bhattacharyya form):** for disjoint subsets `A, B` of
players, the Bhattacharyya coefficient between `mixDist μ₀ μ₁ A` and `mixDist μ₀ μ₁ B` equals that
between `μ₀` and `mixDist μ₀ μ₁ (A ∪ B)`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009, pp. 562–573]. -/
theorem bhattacharyya_leafDist_cutAndPaste {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) {A B : Finset (Fin t)} (hdisj : Disjoint A B) :
    bhattacharyya (leafDist p (mixDist μ₀ μ₁ A)) (leafDist p (mixDist μ₀ μ₁ B)) =
      bhattacharyya (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A ∪ B))) := by
  rw [bhattacharyya_eq_sum, bhattacharyya_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [leafDist_apply_eq_prod, leafDist_apply_eq_prod, leafDist_apply_eq_prod,
    leafDist_apply_eq_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
    simp only [mixDist, hiA, hiB, Finset.mem_union, true_or, ↓reduceIte, mul_comm]
  · by_cases hiB : i ∈ B
    · simp only [mixDist, hiA, hiB, Finset.mem_union, or_true, ↓reduceIte]
    · simp only [mixDist, hiA, hiB, Finset.mem_union, or_self, ↓reduceIte]

/-- **Multiparty Hellinger Cut-and-Paste:** for disjoint subsets `A, B` of players,
`h²(leafDist p (mixDist μ₀ μ₁ A), leafDist p (mixDist μ₀ μ₁ B)) =
 h²(leafDist p μ₀, leafDist p (mixDist μ₀ μ₁ (A ∪ B)))`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009, pp. 562–573]. -/
theorem hellingerSq_leafDist_cutAndPaste {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) {A B : Finset (Fin t)} (hdisj : Disjoint A B) :
    hellingerSq (leafDist p (mixDist μ₀ μ₁ A)) (leafDist p (mixDist μ₀ μ₁ B)) =
      hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A ∪ B))) := by
  simp only [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_leafDist_cutAndPaste p μ₀ μ₁ hdisj]

/-- Elementary variance inequality for squared Hellinger distance in `L²`: for any `κ`-indexed
family of distributions `P` and base distribution `P₀`,
`∑ x, ∑ y, h²(P x, P y) ≤ 2 * |κ| * ∑ x, h²(P₀, P x)`. -/
private lemma sum_sum_hellingerSq_le {κ α : Type*} [Fintype κ] [Finite α]
    (P₀ : PMF α) (P : κ → PMF α) :
    ∑ x : κ, ∑ y : κ, hellingerSq (P x) (P y) ≤
      2 * (Fintype.card κ : ℝ) * ∑ x : κ, hellingerSq P₀ (P x) := by
  let := Fintype.ofFinite α
  simp_rw [hellingerSq_eq_sum]
  rw [Finset.mul_sum]
  have hlhs : ∑ x : κ, ∑ y : κ,
        (∑ a : α, (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2) / 2 =
      ∑ a : α, (∑ x : κ, ∑ y : κ,
        (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2) / 2 := by
    simp_rw [← Finset.sum_div]
    refine congrArg (· / (2 : ℝ)) ?_
    calc ∑ x : κ, ∑ y : κ, ∑ a : α, (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2
        = ∑ x : κ, ∑ a : α, ∑ y : κ, (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : α, ∑ x : κ, ∑ y : κ, (Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal) ^ 2 :=
          Finset.sum_comm
  have hrhs : ∑ x : κ, 2 * (Fintype.card κ : ℝ) *
        ((∑ a : α, (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2) / 2) =
      ∑ a : α, (Fintype.card κ : ℝ) *
        ∑ x : κ, (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2 := by
    have hstep (x : κ) : 2 * (Fintype.card κ : ℝ) *
          ((∑ a : α, (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2) / 2) =
        ∑ a : α, (Fintype.card κ : ℝ) *
          (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2 := by
      rw [← Finset.mul_sum]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun a _ => ?_
  let w : κ → ℝ := fun x => Real.sqrt (P x a).toReal - Real.sqrt (P₀ a).toReal
  have hvar : ∑ x : κ, ∑ y : κ, (w x - w y) ^ 2 =
      2 * (Fintype.card κ : ℝ) * ∑ x : κ, w x ^ 2 - 2 * (∑ x : κ, w x) ^ 2 := by
    have hexp (x y : κ) : (w x - w y) ^ 2 = w x ^ 2 - 2 * (w x * w y) + w y ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsub (x y : κ) : Real.sqrt (P x a).toReal - Real.sqrt (P y a).toReal = w x - w y := by
    simp only [w]; ring
  have hsq (x : κ) : (Real.sqrt (P₀ a).toReal - Real.sqrt (P x a).toReal) ^ 2 = w x ^ 2 := by
    simp only [w]; ring
  simp_rw [hsub, hsq, hvar]
  nlinarith [sq_nonneg (∑ x : κ, w x)]

/-- One halving step of Jayram's matching argument on `BitString (m + 1)`: averaging over the
`2 ^ (m + 1) - 1` XOR-induced perfect matchings produces a pairwise-disjoint family `B` indexed by
`BitString m` with the same total union and `(2 ^ (m + 1) - 1) * ∑ B ≤ 2 ^ (m + 1) * ∑ A`
[Jayram2009, Theorem 7, pp. 562–573]. -/
private lemma exists_halved_family {t m : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i))
    (A : BitString (m + 1) → Finset (Fin t))
    (hdisj : Pairwise fun x y => Disjoint (A x) (A y)) :
    ∃ B : BitString m → Finset (Fin t),
      (Pairwise fun x y => Disjoint (B x) (B y)) ∧
      Finset.univ.biUnion B = Finset.univ.biUnion A ∧
      ((2 ^ (m + 1) : ℝ) - 1) *
          ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B x))) ≤
        (2 ^ (m + 1) : ℝ) *
          ∑ x : BitString (m + 1),
            hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))) := by
  let D : Finset (BitString (m + 1)) := Finset.univ.erase 0
  have hDcard : (D.card : ℝ) = (2 ^ (m + 1) : ℝ) - 1 := by
    have h1 : 1 ≤ Fintype.card (BitString (m + 1)) := by
      rw [BitString.card]; exact Nat.one_le_pow _ _ (by norm_num)
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.cast_sub h1,
      BitString.card]
    simp
  have hDne : D.Nonempty := by
    refine ⟨fun _ => true, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    exact Bool.noConfusion (congrFun h 0)
  let P : BitString (m + 1) → PMF (Fin p.leafCount) := fun x => leafDist p (mixDist μ₀ μ₁ (A x))
  have hvar := sum_sum_hellingerSq_le (leafDist p μ₀) P
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hvar
  have hreindex : ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), hellingerSq (P x) (P y) =
      ∑ d ∈ D, ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) := by
    have hfull : ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), hellingerSq (P x) (P y) =
        ∑ d : BitString (m + 1), ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) := by
      calc ∑ x : BitString (m + 1), ∑ y : BitString (m + 1), hellingerSq (P x) (P y)
          = ∑ x : BitString (m + 1), ∑ d : BitString (m + 1),
              hellingerSq (P x) (P (x + d)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact (Fintype.sum_equiv (Equiv.addLeft x)
              (fun d => hellingerSq (P x) (P (x + d)))
              (fun y => hellingerSq (P x) (P y)) fun _ => rfl).symm
        _ = ∑ d : BitString (m + 1), ∑ x : BitString (m + 1),
              hellingerSq (P x) (P (x + d)) := Finset.sum_comm
    rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have h0 : ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + 0)) = 0 := by simp
    rw [h0, zero_add]
  have hsum_le : ∑ d ∈ D, ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) ≤
      2 * (2 ^ (m + 1) : ℝ) * ∑ x : BitString (m + 1), hellingerSq (leafDist p μ₀) (P x) := by
    linarith [hreindex, hvar]
  have hex : ∃ d ∈ D, (D.card : ℝ) *
      ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) ≤
      2 * (2 ^ (m + 1) : ℝ) * ∑ x : BitString (m + 1), hellingerSq (leafDist p μ₀) (P x) := by
    by_contra h
    push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty hDne fun d hd => h d hd
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hlt
    have hpos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hDne.card_pos
    have : (D.card : ℝ) * (2 * (2 ^ (m + 1) : ℝ) *
          ∑ x : BitString (m + 1), hellingerSq (leafDist p μ₀) (P x)) <
        (D.card : ℝ) * ∑ d ∈ D,
          ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) := hlt
    nlinarith
  obtain ⟨d, hdD, hd_le⟩ := hex
  have hd_ne : d ≠ 0 := (Finset.mem_erase.mp hdD).1
  have hk_ex : ∃ k : Fin (m + 1), d k = true := by
    by_contra hall
    push Not at hall
    apply hd_ne
    funext k
    exact Bool.eq_false_iff.mpr (hall k)
  obtain ⟨k, hk⟩ := hk_ex
  let emb : BitString m → BitString (m + 1) := fun u => Fin.insertNth k false u
  have hemb_k (u : BitString m) : emb u k = false := by simp [emb]
  have hemb_inj : Function.Injective emb := fun u v h => by
    have := congrArg (Fin.removeNth k) h
    simpa [emb] using this
  have hxor_k (u : BitString m) : (emb u + d) k = true := by
    change (emb u k ^^ d k) = true
    simp [hemb_k u, hk]
  have hdisj_emb_xor (u v : BitString m) : emb u ≠ emb v + d := fun h => by
    have := congrFun h k
    rw [hemb_k u, hxor_k v] at this
    exact Bool.false_ne_true this
  let B : BitString m → Finset (Fin t) := fun u => A (emb u) ∪ A (emb u + d)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u v huv
    simp only [B, Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨hdisj (hemb_inj.ne huv), hdisj (hdisj_emb_xor v u).symm⟩,
      ⟨hdisj (hdisj_emb_xor u v), hdisj ?_⟩⟩
    intro h
    exact huv (hemb_inj ((Equiv.addRight d).injective h))
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_union]
    constructor
    · rintro ⟨u, h | h⟩
      · exact ⟨emb u, h⟩
      · exact ⟨emb u + d, h⟩
    · rintro ⟨x, hx⟩
      cases hxk : x k
      · refine ⟨Fin.removeNth k x, Or.inl ?_⟩
        have hx_eq : emb (Fin.removeNth k x) = x := by simp [emb, ← hxk]
        rwa [hx_eq]
      · let y := x + d
        have hyk : y k = false := by
          change (x k ^^ d k) = false
          simp [hxk, hk]
        refine ⟨Fin.removeNth k y, Or.inr ?_⟩
        have hy_eq : emb (Fin.removeNth k y) = y := by simp [emb, ← hyk]
        rw [hy_eq]
        simpa [y, BitString.add_cancel_right] using hx
  · let ePair : BitString m × Bool ≃ BitString (m + 1) :=
      { toFun := fun ub => if ub.2 then emb ub.1 + d else emb ub.1
        invFun := fun x =>
          if x k then (Fin.removeNth k (x + d), true) else (Fin.removeNth k x, false)
        left_inv := fun ⟨u, b⟩ => by
          cases b
          · simp [emb]
          · simp [hxor_k u, BitString.add_cancel_right, emb]
        right_inv := fun x => by
          cases hxk : x k
          · simp only [hxk, Bool.false_eq_true, ↓reduceIte]
            simp [emb, ← hxk]
          · simp only [hxk, ↓reduceIte]
            have hyk : (x + d) k = false := by
              change (x k ^^ d k) = false
              simp [hxk, hk]
            have hy : emb (Fin.removeNth k (x + d)) = x + d := by simp [emb, ← hyk]
            rw [hy]
            exact BitString.add_cancel_right x d }
    have hsplit : ∑ x : BitString (m + 1), hellingerSq (P x) (P (x + d)) =
        2 * ∑ u : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B u))) := by
      rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_bool]
      have hne : emb u ≠ emb u + d := by
        intro h
        have h0 := congrArg (emb u + ·) h
        rw [BitString.add_self, BitString.add_cancel_left] at h0
        exact hd_ne h0.symm
      have hcp1 : hellingerSq (P (emb u)) (P (emb u + d)) =
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B u))) :=
        hellingerSq_leafDist_cutAndPaste p μ₀ μ₁ (hdisj hne)
      have hcp2 : hellingerSq (P (emb u + d)) (P (emb u + d + d)) =
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B u))) := by
        rw [BitString.add_cancel_right, hellingerSq_comm, hcp1]
      simp only [ePair, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
      rw [hcp1, hcp2]
      ring
    rw [hDcard, hsplit] at hd_le
    linarith

private lemma prod_one_sub_inv_two_pow_ge (m : ℕ) :
    (1 : ℝ) / 4 ≤ ∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1)) := by
  cases m with
  | zero => norm_num
  | succ m =>
    have htail : ∀ r : ℕ, (1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1) ≤
        ∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2)) := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih =>
        rw [Finset.prod_range_succ]
        have hpos : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (r + 2) := by
          have : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        have h1 : ((1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1)) * (1 - ((2 : ℝ)⁻¹) ^ (r + 2)) ≤
            (∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2))) *
              (1 - ((2 : ℝ)⁻¹) ^ (r + 2)) :=
          mul_le_mul_of_nonneg_right ih hpos
        have hpow : ((2 : ℝ)⁻¹) ^ (r + 1) = 2 * ((2 : ℝ)⁻¹) ^ (r + 2) := by
          rw [pow_succ]; ring
        have hsq : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ 1 / 4 := by
          have : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ ((2 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith [show ((2 : ℝ)⁻¹) ^ 2 = (1 : ℝ) / 4 by norm_num]
        have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (r + 2) := by positivity
        nlinarith
    rw [Finset.prod_range_succ']
    have h0 : 1 - ((2 : ℝ)⁻¹) ^ (0 + 1) = 1 / 2 := by norm_num
    rw [h0]
    have ht := htail m
    have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (m + 1) := by positivity
    nlinarith

private lemma prod_mul_hellingerSq_biUnion_le {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    ∀ m (A : BitString m → Finset (Fin t)),
      (Pairwise fun x y => Disjoint (A x) (A y)) →
      (∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (Finset.univ.biUnion A))) ≤
        ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x)))
  | 0, A, _ => by
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    have hbi : Finset.univ.biUnion A = A Fin.elim0 := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ => by rwa [Subsingleton.elim x Fin.elim0] at hx, fun h => ⟨Fin.elim0, h⟩⟩
    rw [hbi, Fintype.sum_eq_single Fin.elim0 fun x hx => absurd (Subsingleton.elim x Fin.elim0) hx]
  | m + 1, A, hdisj => by
    obtain ⟨B, hBdisj, hBunion, hBstep⟩ := exists_halved_family p μ₀ μ₁ A hdisj
    have hih := prod_mul_hellingerSq_biUnion_le p μ₀ μ₁ m B hBdisj
    rw [hBunion] at hih
    rw [Finset.prod_range_succ]
    have hfac : 1 - ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 ^ (m + 1) : ℝ) - 1) / (2 ^ (m + 1) : ℝ) := by
      have hpos : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      rw [inv_pow]
      field_simp
    have hfac_nn : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (m + 1) := by
      have : ((2 : ℝ)⁻¹) ^ (m + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hpos : (0 : ℝ) < (2 ^ (m + 1) : ℝ) := by positivity
    calc (∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) * (1 - ((2 : ℝ)⁻¹) ^ (m + 1)) *
          hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (Finset.univ.biUnion A)))
        = (1 - ((2 : ℝ)⁻¹) ^ (m + 1)) *
            ((∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
              hellingerSq (leafDist p μ₀)
                (leafDist p (mixDist μ₀ μ₁ (Finset.univ.biUnion A)))) := by
          ring
      _ ≤ (1 - ((2 : ℝ)⁻¹) ^ (m + 1)) *
            ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (B x))) :=
          mul_le_mul_of_nonneg_left hih hfac_nn
      _ ≤ ∑ x : BitString (m + 1),
            hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))) := by
          rw [hfac, div_mul_eq_mul_div, div_le_iff₀ hpos]
          linarith

/-- **Jayram's multiparty Hellinger inequality (*Hellinger Strikes Back*):** for every `t : ℕ`,
every deterministic `t`-party NIH protocol `p`, and all product input distributions `μ₀, μ₁`,
`h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))`
[Jayram2009, Theorem 7, pp. 562–573]. -/
theorem hellingerSq_leafDist_le_four_mul_sum
    {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      4 * ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  let m : ℕ := Nat.clog 2 t
  have htm : t ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) t
  let e : BitString m ≃ Fin (2 ^ m) := BitString.equivFin m
  let A : BitString m → Finset (Fin t) := fun x =>
    if h : (e x).val < t then {⟨(e x).val, h⟩} else ∅
  have hdisj : Pairwise fun x y => Disjoint (A x) (A y) := by
    intro x y hxy
    simp only [A]
    split_ifs with hx hy
    · refine Finset.disjoint_singleton.mpr ?_
      intro heq
      exact hxy (e.injective (Fin.ext (congrArg (Fin.val (n := t)) heq)))
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_right _
  have hunion : Finset.univ.biUnion A = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A]
    let x := e.symm ⟨j.val, j.isLt.trans_le htm⟩
    refine ⟨x, ?_⟩
    have hex : (e x).val = j.val := by simp [x]
    simp [hex, j.isLt]
  have hmain := prod_mul_hellingerSq_biUnion_le p μ₀ μ₁ m A hdisj
  rw [hunion, mixDist_univ] at hmain
  have hprod := prod_one_sub_inv_two_pow_ge m
  have hsum_eq :
      ∑ x : BitString m, hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))) =
        ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
    have h1 := Fintype.sum_equiv e
      (fun x => hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A x))))
      (fun k : Fin (2 ^ m) => if h : k.val < t then
        hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ ⟨k.val, h⟩ (μ₁ ⟨k.val, h⟩)))
        else 0)
      (fun x => by
        by_cases h : (e x).val < t
        · simp only [A, h, ↓reduceDIte, mixDist_singleton]
        · simp only [A, h, ↓reduceDIte, mixDist_empty, hellingerSq_self])
    rw [h1]
    refine (Fintype.sum_of_injective (Fin.castLE htm) (Fin.castLE_injective htm) _ _
      (fun k hk => ?_) (fun j => ?_)).symm
    · have hnot : ¬ k.val < t := fun hlt => hk ⟨⟨k.val, hlt⟩, rfl⟩
      simp [hnot]
    · simp [j.isLt]
  rw [hsum_eq] at hmain
  have hnn : 0 ≤ hellingerSq (leafDist p μ₀) (leafDist p μ₁) := hellingerSq_nonneg _ _
  have h4 := mul_le_mul_of_nonneg_right hprod hnn
  linarith

/-! ### Section 3: Multiparty set disjointness and `Ω(n / t)` lower bounds -/

/-- `t`-party set disjointness on `n`-bit strings: returns `true` iff no coordinate `i : Fin n`
is `true` for all `t` players simultaneously. -/
@[expose] def disjointness (t n : ℕ) (x : Fin t → BitString n) : Bool :=
  decide (∀ i : Fin n, ∃ j : Fin t, x j i = false)

/-- The **unique-intersection promise domain** for `t`-party set disjointness on `n`-bit strings:
every coordinate has either at most one `true` bit across the `t` players or all `t` bits `true`,
and at most one coordinate has all `t` bits `true`
[BarYossefJayramKumarSivakumar2004, Section 7]. -/
@[expose] def UniqueDisjointDomain (t n : ℕ) : Set (Fin t → BitString n) :=
  {x | (∀ i : Fin n,
          (∀ j₁ j₂ : Fin t, x j₁ i = true → x j₂ i = true → j₁ = j₂) ∨
            (∀ j : Fin t, x j i = true)) ∧
       (∀ i₁ i₂ : Fin n,
          (∀ j : Fin t, x j i₁ = true) → (∀ j : Fin t, x j i₂ = true) → i₁ = i₂)}

/-- Single-coordinate `t`-party collapsing distribution: player `d` receives a uniform random bit
while every other player `j ≠ d` deterministically receives `false`. -/
noncomputable def collapsingBitDist (t : ℕ) (d : Fin t) : PMF (Fin t → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b j => if j = d then b else false

/-- `n`-coordinate `t`-party collapsing slice distribution for player-assignment vector
`d : Fin n → Fin t`. -/
noncomputable def collapsingSlice (t n : ℕ) (d : Fin n → Fin t) : PMF (Fin t → BitString n) :=
  (PMF.pi fun i => collapsingBitDist t (d i)).map fun w j i => w i j

/-- Uniform distribution over collapsing player-assignment vectors `Fin n → Fin t` for `0 < t`. -/
noncomputable def collapsingIndexDist {t : ℕ} (ht : 0 < t) (n : ℕ) : PMF (Fin n → Fin t) :=
  @PMF.uniformOfFintype (Fin n → Fin t) _ ⟨fun _ => ⟨0, ht⟩⟩

private lemma collapsingBitDist_eq_pi (t : ℕ) (d : Fin t) :
    collapsingBitDist t d =
      PMF.pi fun j => if j = d then PMF.uniformOfFintype Bool else PMF.pure false := by
  ext v
  rw [pi_apply, collapsingBitDist, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hall : ∀ j ≠ d, v j = false
  · have hprod :
        (∏ j : Fin t, (if j = d then PMF.uniformOfFintype Bool else PMF.pure false) (v j)) =
        PMF.uniformOfFintype Bool (v d) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase d,
            (if j = d then PMF.uniformOfFintype Bool else PMF.pure false) (v j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hne : j ≠ d := Finset.ne_of_mem_erase hj
        simp [hne, hall j hne]
      rw [hrest, mul_one]
    rw [hprod]
    cases hvd : v d
    · have h1 : v = fun j => if j = d then false else false := by
        funext j; by_cases h : j = d <;> simp [h, hvd, hall]
      have h2 : v ≠ fun j => if j = d then true else false := fun heq => by
        have := congrFun heq d; simp [hvd] at this
      rw [ite_eq_right h2, ite_eq_left h1, zero_add]
    · have h1 : v ≠ fun j => if j = d then false else false := fun heq => by
        have := congrFun heq d; simp [hvd] at this
      have h2 : v = fun j => if j = d then true else false := by
        funext j; by_cases h : j = d <;> simp [h, hvd, hall]
      rw [ite_eq_right h1, ite_eq_left h2, add_zero]
  · push Not at hall
    obtain ⟨j₀, hj₀ne, hj₀⟩ := hall
    have hprod :
        ∏ j : Fin t, (if j = d then PMF.uniformOfFintype Bool else PMF.pure false) (v j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj₀ne, hj₀]
    rw [hprod]
    have hne (b : Bool) : v ≠ fun j => if j = d then b else false := fun heq => by
      have := congrFun heq j₀
      simp [hj₀ne, hj₀] at this
    rw [ite_eq_right (hne true), ite_eq_right (hne false), add_zero]

private lemma collapsingSlice_eq_pi (t n : ℕ) (d : Fin n → Fin t) :
    collapsingSlice t n d =
      PMF.pi fun j : Fin t =>
        PMF.pi fun i : Fin n =>
          if j = d i then PMF.uniformOfFintype Bool else PMF.pure false := by
  ext x
  let e : (Fin n → Fin t → Bool) ≃ (Fin t → BitString n) :=
    { toFun := fun w j i => w i j
      invFun := fun x i j => x j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (PMF.pi fun i => collapsingBitDist t (d i)).map e x = _
  rw [map_equiv_apply, pi_apply, pi_apply]
  simp_rw [collapsingBitDist_eq_pi, pi_apply]
  exact Finset.prod_comm

private lemma mutualInfo_bitVec_le {t : ℕ} {β : Type*} [Finite β]
    (ν : PMF ((Fin t → Bool) × β)) : mutualInfo ν ≤ t := by
  refine (mutualInfo_le_entropy_map_fst ν).trans ((entropy_le_log_card _).trans ?_)
  have hcard : (Fintype.card (Fin t → Bool) : ℝ) = (2 : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private noncomputable def coordBitDist {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (b : Bool) :
    ∀ _ : Fin t, PMF (BitString n) :=
  fun k => PMF.pi fun i =>
    if i = j then PMF.pure b
    else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false

private lemma mem_support_coordBitDist {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (b : Bool)
    {x : Fin t → BitString n} (hx : x ∈ (PMF.pi (coordBitDist j dRest b)).support) :
    (∀ k, x k j = b) ∧ (∀ i ≠ j, ∀ k, k ≠ dRest i → x k i = false) := by
  rw [mem_support_pi_iff] at hx
  refine ⟨fun k => ?_, fun i hij k hkd => ?_⟩
  · have hk := hx k
    simp only [coordBitDist, mem_support_pi_iff] at hk
    simpa using hk j
  · have hk := hx k
    simp only [coordBitDist, mem_support_pi_iff] at hk
    simpa [hij, hkd] using hk i

private lemma coord_err_le {t n : ℕ}
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (ν : ∀ _ : Fin t, PMF (BitString n)) (target : Bool)
    (htarg : ∀ x ∈ (PMF.pi ν).support,
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = target) :
    ((π.bind fun p => (leafDist p ν).map p.leafOutput) (!target)).toReal ≤ ε := by
  let outOf (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : PMF Bool :=
    (leafDist p ν).map p.leafOutput
  have hout_eq (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
      outOf p = (PMF.pi ν).map (p.run view) := by
    dsimp only [outOf]
    rw [leafDist_eq, PMF.map_comp]
    congr 1
    funext x
    exact (p.run_eq_leafOutput_leaf view x).symm
  have hswap : (π.bind outOf) (!target) =
      ∑ x : Fin t → BitString n,
        (PMF.pi ν x) * π.toOuterMeasure {p | p.run view x ≠ target} := by
    rw [PMF.bind_apply]
    have h1 (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
        outOf p (!target) =
          ∑ x : Fin t → BitString n, (PMF.pi ν x) * if p.run view x = !target then 1 else 0 := by
      rw [hout_eq, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hr : p.run view x = !target
      · rw [ite_eq_left hr, ite_eq_left hr.symm, mul_one]
      · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), mul_zero]
    simp_rw [h1, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hne_iff : p.run view x ≠ target ↔ p.run view x = !target := by
      cases p.run view x <;> cases target <;> decide
    by_cases hr : p.run view x = !target
    · have hmem : p ∈ {q : ViewProtocol (fun _ : Fin t => BitString n) Bool |
          q.run view x ≠ target} :=
        hne_iff.mpr hr
      rw [ite_eq_left hr, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_one]
      ring
    · have hnot : p ∉ {q : ViewProtocol (fun _ : Fin t => BitString n) Bool |
          q.run view x ≠ target} :=
        fun h => hr (hne_iff.mp h)
      rw [ite_eq_right hr, Set.indicator_of_notMem hnot, mul_zero, mul_zero, mul_zero]
  change ((π.bind outOf) (!target)).toReal ≤ ε
  rw [hswap, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _))]
  calc ∑ x, ((PMF.pi ν x) * π.toOuterMeasure {p | p.run view x ≠ target}).toReal
      = ∑ x, (PMF.pi ν x).toReal * (π.toOuterMeasure {p | p.run view x ≠ target}).toReal :=
        Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul
    _ ≤ ∑ x, (PMF.pi ν x).toReal * ε := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ (PMF.pi ν).support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨hdom, hval⟩ := htarg x hx
          have hs := (ViewProtocol.PublicCoin.solves_iff.mp hsolves) x hdom
          have hset : {p : ViewProtocol (fun _ : Fin t => BitString n) Bool |
              p.run view x ≠ target} = {p | ¬target = p.run view x} := by ext p; simp [eq_comm]
          rw [hset]
          simpa only [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb, hval] using hs
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
    _ = ε := by rw [← Finset.sum_mul, sum_toReal, one_mul]

private lemma coord_jensenShannon_eq {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (a : Fin t)
    (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
    jensenShannon (leafDist p (coordBitDist j dRest false))
        (leafDist p
          (Function.update (coordBitDist j dRest false) a (coordBitDist j dRest true a))) =
      mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x)) := by
  let μ0 := coordBitDist j dRest false
  let μ1 := coordBitDist j dRest true
  let law := (PMF.uniformOfFintype Bool).bind fun b =>
    (leafDist p (if b then Function.update μ0 a (μ1 a) else μ0)).map (b, ·)
  have hslice : collapsingSlice t n (Function.update dRest j a) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        PMF.pi (if b then Function.update μ0 a (μ1 a) else μ0) := by
    ext x
    rw [collapsingSlice_eq_pi, pi_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hsplit_q (q : PMF Bool) :
        (∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if i = j then (if k = a then q else PMF.pure false)
            else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x k)) =
          q (x a j) *
            (∏ i ∈ Finset.univ.erase j,
              (if a = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x a i)) *
            ∏ k ∈ Finset.univ.erase a,
              ∏ i : Fin n,
                (if i = j then PMF.pure false
                 else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false)
                  (x k i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      · refine Finset.prod_congr rfl fun k hk => ?_
        rw [pi_apply]
        exact Finset.prod_congr rfl fun i _ => by simp [Finset.ne_of_mem_erase hk]
    have hlhs_eq :
        (∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if k = Function.update dRest j a i then PMF.uniformOfFintype Bool else PMF.pure false)
              (x k)) =
          ∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if i = j then (if k = a then PMF.uniformOfFintype Bool else PMF.pure false)
            else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x k) :=
      Finset.prod_congr rfl fun k _ => congrArg (fun ν => PMF.pi ν (x k)) (funext fun i => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij])
    have hrhs_eq (b : Bool) :
        (PMF.pi (if b then Function.update μ0 a (μ1 a) else μ0)) x =
          ∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if i = j then (if k = a then PMF.pure b else PMF.pure false)
            else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x k) := by
      rw [pi_apply]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      cases b <;> by_cases hka : k = a <;>
        simp [hka, μ0, μ1, coordBitDist, Function.update_of_ne]
    rw [hlhs_eq, hsplit_q, hrhs_eq true, hsplit_q, hrhs_eq false, hsplit_q]
    cases hxaj : x a j <;> simp [PMF.pure_apply, PMF.uniformOfFintype_apply] <;> ring
  have hlaw_eq :
      ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x)) =
      law.map fun bt => ((fun k => if k = a then bt.1 else false), bt.2) := by
    rw [hslice]
    simp only [law, leafDist_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    refine PMF.map_congr_on_support _ _ _ fun x hx => ?_
    congr 1
    ext k
    rw [mem_support_pi_iff] at hx
    have hk := hx k
    by_cases hka : k = a
    · subst hka
      cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, μ0, μ1, coordBitDist,
          mem_support_pi_iff] at hk
        have hkj := hk j
        simpa using hkj
    · cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hka, μ0, coordBitDist,
          mem_support_pi_iff] at hk
        have hkj := hk j
        simpa [hka] using hkj
  have hlaw_if :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (cond b (leafDist p (Function.update μ0 a (μ1 a))) (leafDist p μ0)).map (b, ·)) = law :=
    PMF.bind_congr_on_support _ _ _ fun b _ => by cases b <;> rfl
  have hinj : Function.Injective (fun b : Bool => fun k : Fin t => if k = a then b else false) :=
    fun b₁ b₂ h => by simpa using congrFun h a
  rw [jensenShannon_eq_mutualInfo, hlaw_if, hlaw_eq]
  symm
  rw [← mutualInfo_map_swap, PMF.map_comp]
  exact (mutualInfo_map_congr law Prod.snd hinj fun _ _ => rfl).trans (mutualInfo_map_swap law)

/-- Single-coordinate embedding lower bound: fixing coordinate `j` and the other players'
collapsing assignments `dRest`, averaging the coordinate-`j` mutual information over the `t` choices
of active player at coordinate `j` is at least `(√(1 - ε) - √ε)² / (4 * t)`. -/
private lemma coord_info_avg_ge {t n : ℕ} (ht : 2 ≤ t) (j : Fin n)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (dRest : Fin n → Fin t) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t) ≤
      ∑' p, (π p).toReal *
        ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let μ0 := coordBitDist j dRest false
  let μ1 := coordBitDist j dRest true
  have hex_ne (i : Fin n) : ∃ k : Fin t, k ≠ dRest i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin t) = dRest i
    · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
      have := congrArg Fin.val (heq.trans h0.symm)
      simp at this
    · exact ⟨⟨0, by omega⟩, h0⟩
  have huniq_of_rest (x : Fin t → BitString n)
      (hrest : ∀ i ≠ j, ∀ k, k ≠ dRest i → x k i = false) {i : Fin n} (hij : i ≠ j) :
      ∀ k₁ k₂ : Fin t, x k₁ i = true → x k₂ i = true → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    have h1d : k₁ = dRest i := by
      by_contra hne
      rw [hrest i hij k₁ hne] at h1
      exact Bool.false_ne_true h1
    have h2d : k₂ = dRest i := by
      by_contra hne
      rw [hrest i hij k₂ hne] at h2
      exact Bool.false_ne_true h2
    exact h1d.trans h2d.symm
  have hdom0 (x : Fin t → BitString n) (hx : x ∈ (PMF.pi μ0).support) :
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = true := by
    obtain ⟨hj0, hrest⟩ := mem_support_coordBitDist j dRest false hx
    have hne_all (i : Fin n) : ∃ k : Fin t, x k i = false := by
      by_cases hij : i = j
      · subst hij
        exact ⟨⟨0, by omega⟩, hj0 ⟨0, by omega⟩⟩
      · obtain ⟨k, hkne⟩ := hex_ne i
        exact ⟨k, hrest i hij k hkne⟩
    refine ⟨⟨fun i => Or.inl fun k₁ k₂ h1 h2 => ?_, fun i₁ _ hall => ?_⟩, ?_⟩
    · by_cases hij : i = j
      · subst hij
        rw [hj0 k₁] at h1
        exact (Bool.false_ne_true h1).elim
      · exact huniq_of_rest x hrest hij k₁ k₂ h1 h2
    · obtain ⟨k, hk⟩ := hne_all i₁
      rw [hall k] at hk
      exact (Bool.false_ne_true hk.symm).elim
    · simp only [disjointness, decide_eq_true_eq]
      exact hne_all
  have hdom1 (x : Fin t → BitString n) (hx : x ∈ (PMF.pi μ1).support) :
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = false := by
    obtain ⟨hj1, hrest⟩ := mem_support_coordBitDist j dRest true hx
    have hall_iff (i : Fin n) : (∀ k : Fin t, x k i = true) ↔ i = j := by
      refine ⟨fun hall => ?_, fun h => h ▸ hj1⟩
      by_contra hij
      obtain ⟨k, hkne⟩ := hex_ne i
      have h1 := hall k
      rw [hrest i hij k hkne] at h1
      exact Bool.false_ne_true h1
    refine ⟨⟨fun i => ?_,
        fun i₁ i₂ h1 h2 => ((hall_iff i₁).mp h1).trans ((hall_iff i₂).mp h2).symm⟩, ?_⟩
    · by_cases hij : i = j
      · exact Or.inr (hij ▸ hj1)
      · exact Or.inl (huniq_of_rest x hrest hij)
    · simp only [disjointness, decide_eq_false_iff_not, not_forall]
      exact ⟨j, fun ⟨k, hk⟩ => Bool.false_ne_true (hk.symm.trans (hj1 k))⟩
  let outOf (ν : ∀ _ : Fin t, PMF (BitString n))
      (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : PMF Bool :=
    (leafDist p ν).map p.leafOutput
  have herr0 : ((π.bind (outOf μ0)) false).toReal ≤ ε := coord_err_le π hsolves μ0 true hdom0
  have herr1 : ((π.bind (outOf μ1)) true).toReal ≤ ε := coord_err_le π hsolves μ1 false hdom1
  have h1 : (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 ≤
      hellingerSq (π.bind (outOf μ0)) (π.bind (outOf μ1)) :=
    sq_sqrt_sub_le_hellingerSq_bool hε0 hε herr0 herr1
  have h2 : hellingerSq (π.bind (outOf μ0)) (π.bind (outOf μ1)) ≤
      ∑' p, (π p).toReal * hellingerSq (outOf μ0 p) (outOf μ1 p) :=
    hellingerSq_bind_le_sum π (outOf μ0) (outOf μ1)
  have hpt (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
      hellingerSq (outOf μ0 p) (outOf μ1 p) ≤
        4 * t * ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) := by
    have hdp : hellingerSq (outOf μ0 p) (outOf μ1 p) ≤
        hellingerSq (leafDist p μ0) (leafDist p μ1) :=
      hellingerSq_map_le _ _ p.leafOutput
    have hjay := hellingerSq_leafDist_le_four_mul_sum p μ0 μ1
    have hsum_js : ∑ a : Fin t, hellingerSq (leafDist p μ0)
          (leafDist p (Function.update μ0 a (μ1 a))) ≤
        ∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x)) :=
      Finset.sum_le_sum fun a _ => by
        rw [← coord_jensenShannon_eq j dRest a p]
        exact hellingerSq_le_jensenShannon _ _
    have hmul :
        4 * t * ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) =
        4 * ∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x)) := by
      field_simp
    linarith
  have hs_lhs : Summable fun p => (π p).toReal * hellingerSq (outOf μ0 p) (outOf μ1 p) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (hellingerSq_nonneg _ _))
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hellingerSq_le_one _ _))
      (summable_toReal π)
  have hs_rhs : Summable fun p => (π p).toReal *
      ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x))) / t) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => mutualInfo_nonneg _) htpos.le))
      (fun p => by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsum_le :
            ∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
              fun x => ((fun k => x k j), p.leaf view x)) ≤ ∑ _a : Fin t, (t : ℝ) :=
          Finset.sum_le_sum fun _ _ => mutualInfo_bitVec_le _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        rw [div_le_iff₀ htpos]
        exact hsum_le)
      ((summable_toReal π).mul_right (t : ℝ))
  have h3 : ∑' p, (π p).toReal * hellingerSq (outOf μ0 p) (outOf μ1 p) ≤
      (4 * t : ℝ) * ∑' p, (π p).toReal *
        ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) := by
    rw [← tsum_mul_left]
    refine hs_lhs.tsum_le_tsum (fun p => ?_) (hs_rhs.mul_left (4 * t : ℝ))
    have := mul_le_mul_of_nonneg_left (hpt p) (ENNReal.toReal_nonneg (a := π p))
    linarith
  have h4t : (0 : ℝ) < 4 * t := by positivity
  rw [div_le_iff₀ h4t]
  linarith

private lemma sum_update_fin_avg {t n : ℕ} (ht : 0 < t) (j : Fin n)
    (f : (Fin n → Fin t) → ℝ) :
    ∑ d : Fin n → Fin t, (collapsingIndexDist ht n d).toReal *
        ((∑ a : Fin t, f (Function.update d j a)) / t) =
      ∑ d : Fin n → Fin t, (collapsingIndexDist ht n d).toReal * f d := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hconst (d : Fin n → Fin t) : (collapsingIndexDist ht n d).toReal = ((t : ℝ) ^ n)⁻¹ := by
    simp [collapsingIndexDist, PMF.uniformOfFintype_apply, Fintype.card_fin]
  simp_rw [hconst]
  let swapAt : (Fin n → Fin t) × Fin t ≃ (Fin n → Fin t) × Fin t :=
    { toFun := fun da => (Function.update da.1 j da.2, da.1 j)
      invFun := fun da => (Function.update da.1 j da.2, da.1 j)
      left_inv := fun ⟨d, a⟩ => by
        ext i
        · by_cases hi : i = j <;> simp [hi]
        · simp
      right_inv := fun ⟨d, a⟩ => by
        ext i
        · by_cases hi : i = j <;> simp [hi]
        · simp }
  have hsum_eq : ∑ d : Fin n → Fin t, ∑ a : Fin t, f (Function.update d j a) =
      (t : ℝ) * ∑ d : Fin n → Fin t, f d := by
    have h1 := Fintype.sum_equiv swapAt
      (fun da : (Fin n → Fin t) × Fin t => f (Function.update da.1 j da.2))
      (fun da : (Fin n → Fin t) × Fin t => f da.1)
      (fun _ => rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    rw [h1]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.sum_div, hsum_eq, mul_div_cancel_left₀ _ htpos.ne',
    Finset.mul_sum]

/-- **Optimal `Ω(n / t)` conditional external information lower bound for `t`-party unique set
disjointness:** for every `2 ≤ t`, `n : ℕ`, `ε ≤ 1 / 2`, and every public-coin NIH protocol `π`
solving `disjointness t n` on `UniqueDisjointDomain t n` with error at most `ε`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ condExternalInfoCost π (collapsingIndexDist _ n)
 (collapsingSlice t n)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
Theorem 7.1], [Jayram2009, Theorem 7, pp. 562–573]. -/
theorem uniqueDisjoint_condExternalInfoCost_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      condExternalInfoCost π (collapsingIndexDist (by omega : 0 < t) n) (collapsingSlice t n) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hzero_dom : (fun (_ : Fin t) (_ : Fin n) => false) ∈ UniqueDisjointDomain t n :=
    ⟨fun _ => Or.inl fun _ _ h => (Bool.false_ne_true h).elim,
      fun _ _ h => (Bool.false_ne_true (h ⟨0, by omega⟩)).elim⟩
  have hε0 : 0 ≤ ε :=
    ViewProtocol.PublicCoin.errorProb_nonneg.trans
      ((ViewProtocol.PublicCoin.solves_iff.mp hsolves) _ hzero_dom)
  let ζ := collapsingIndexDist (by omega : 0 < t) n
  let coordMI (j : Fin n) (d : Fin n → Fin t)
      (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : ℝ :=
    mutualInfo ((collapsingSlice t n d).map fun x => ((fun k => x k j), p.leaf view x))
  have hsup (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) (d : Fin n → Fin t) :
      ∑ j : Fin n, coordMI j d p ≤
        mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x)) := by
    let e : (Fin n → Fin t → Bool) ≃ (Fin t → BitString n) :=
      { toFun := fun w k i => w i k
        invFun := fun x i k => x k i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ν : PMF ((Fin n → Fin t → Bool) × Fin p.leafCount) :=
      (PMF.pi fun i => collapsingBitDist t (d i)).map fun w => (w, p.leaf view (e w))
    have hfst : ν.map Prod.fst = PMF.pi fun i => collapsingBitDist t (d i) := by
      simp only [ν, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
    have hle : ∑ j : Fin n, mutualInfo (ν.map fun q => (q.1 j, q.2)) ≤ mutualInfo ν := by
      have hid : (ν.map fun ω => (ω.1, ω.2)) = ν := PMF.map_id ν
      simpa only [hid] using MutualInformation.mutualInfo_pi_ge_sum ν Prod.fst Prod.snd
        (fun i => collapsingBitDist t (d i)) hfst
    have hcoord (j : Fin n) : mutualInfo (ν.map fun q => (q.1 j, q.2)) = coordMI j d p := by
      simp only [coordMI, collapsingSlice, ν, PMF.map_comp]
      rfl
    have htot : mutualInfo ν =
        mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x)) := by
      have hmap : ((collapsingSlice t n d).map fun x => (x, p.leaf view x)) =
          ν.map fun ab => (e ab.1, ab.2) := by
        simp only [collapsingSlice, ν, PMF.map_comp]
        rfl
      rw [hmap]
      symm
      rw [← mutualInfo_map_swap, PMF.map_comp]
      exact (mutualInfo_map_congr ν Prod.snd e.injective fun _ _ => rfl).trans
        (mutualInfo_map_swap ν)
    simp_rw [hcoord] at hle
    exact hle.trans_eq htot
  have hs_avg (j : Fin n) (d : Fin n → Fin t) :
      Summable fun p => (π p).toReal *
        ((∑ a : Fin t, coordMI j (Function.update d j a) p) / t) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ => mutualInfo_nonneg _) htpos.le))
      (fun p => by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 : ∑ a : Fin t, coordMI j (Function.update d j a) p ≤ ∑ _a : Fin t, (t : ℝ) :=
          Finset.sum_le_sum fun _ _ => mutualInfo_bitVec_le _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        rw [div_le_iff₀ htpos]
        exact h1)
      ((summable_toReal π).mul_right (t : ℝ))
  have hlow_real (j : Fin n) :
      (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t) ≤
        ∑' p, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p := by
    have havg : (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t) =
        ∑ d : Fin n → Fin t, (ζ d).toReal * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)) := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    rw [havg]
    calc ∑ d : Fin n → Fin t, (ζ d).toReal * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))
        ≤ ∑ d : Fin n → Fin t, (ζ d).toReal * ∑' p, (π p).toReal *
            ((∑ a : Fin t, coordMI j (Function.update d j a) p) / t) :=
          Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (coord_info_avg_ge ht j π hε0 hε hsolves d)
              ENNReal.toReal_nonneg
      _ = ∑' p, ∑ d : Fin n → Fin t, (ζ d).toReal * ((π p).toReal *
            ((∑ a : Fin t, coordMI j (Function.update d j a) p) / t)) := by
          simp_rw [← tsum_mul_left]
          exact (Summable.tsum_finsetSum fun d _ => (hs_avg j d).mul_left _).symm
      _ = ∑' p, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p := by
          refine tsum_congr fun p => ?_
          have hpull : ∑ d : Fin n → Fin t, (ζ d).toReal * ((π p).toReal *
                ((∑ a : Fin t, coordMI j (Function.update d j a) p) / t)) =
              (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal *
                ((∑ a : Fin t, coordMI j (Function.update d j a) p) / t) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
          rw [hpull, sum_update_fin_avg (by omega : 0 < t) j (fun d => coordMI j d p)]
  have hs_j (j : Fin n) : Summable fun p =>
      (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mutualInfo_nonneg _)))
      (fun p => by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h1 : ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p ≤
            ∑ d : Fin n → Fin t, (ζ d).toReal * (t : ℝ) :=
          Finset.sum_le_sum fun _ _ =>
            mul_le_mul_of_nonneg_left (mutualInfo_bitVec_le _) ENNReal.toReal_nonneg
        rw [← Finset.sum_mul, sum_toReal, one_mul] at h1
        exact h1)
      ((summable_toReal π).mul_right (t : ℝ))
  have hsum_real :
      (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)) ≤
        ∑' p, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * ∑ j : Fin n, coordMI j d p := by
    calc (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))
        = ∑ _j : Fin n, ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)) := by simp
      _ ≤ ∑ j : Fin n, ∑' p, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p :=
          Finset.sum_le_sum fun j _ => hlow_real j
      _ = ∑' p, ∑ j : Fin n, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p :=
          (Summable.tsum_finsetSum fun j _ => hs_j j).symm
      _ = ∑' p, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * ∑ j : Fin n, coordMI j d p := by
          refine tsum_congr fun p => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  have hs_tot : Summable fun p =>
      (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * ∑ j : Fin n, coordMI j d p := by
    have heq : (fun p =>
          (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * ∑ j : Fin n, coordMI j d p) =
        fun p => ∑ j : Fin n, (π p).toReal * ∑ d : Fin n → Fin t, (ζ d).toReal * coordMI j d p := by
      funext p
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    rw [heq]
    exact summable_sum fun j _ => hs_j j
  have hcond_eq : condExternalInfoCost π ζ (collapsingSlice t n) =
      ∑' p, π p * ∑ d : Fin n → Fin t, ζ d *
        ENNReal.ofReal (mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x))) := by
    rw [condExternalInfoCost]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_congr fun p => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hcond_eq]
  calc ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)))
      ≤ ENNReal.ofReal (∑' p, (π p).toReal *
          ∑ d : Fin n → Fin t, (ζ d).toReal * ∑ j : Fin n, coordMI j d p) :=
        ENNReal.ofReal_le_ofReal hsum_real
    _ = ∑' p, ENNReal.ofReal ((π p).toReal *
          ∑ d : Fin n → Fin t, (ζ d).toReal * ∑ j : Fin n, coordMI j d p) :=
        ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun d _ => mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun j _ => mutualInfo_nonneg _))) hs_tot
    _ ≤ ∑' p, π p * ∑ d : Fin n → Fin t, ζ d *
          ENNReal.ofReal
            (mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x))) := by
        refine Summable.tsum_le_tsum (fun p => ?_) CompleteLattice.summable CompleteLattice.summable
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun j _ => mutualInfo_nonneg _))]
        refine Finset.sum_le_sum fun d _ => ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hsup p d)) zero_le

/-- **Optimal `Ω(n / t)` public-coin NIH communication complexity lower bound for unique set
disjointness:** for every `2 ≤ t`, `n : ℕ`, and `ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexity view ε
 (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
Theorem 7.1], [Jayram2009, Theorem 7, pp. 562–573]. -/
theorem uniqueDisjoint_ecomplexity_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      (ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
        (UniqueDisjointDomain t n) : ℝ≥0∞) := by
  cases hc : ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
      (UniqueDisjointDomain t n) with
  | top => exact le_top
  | coe c =>
    obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp (le_of_eq hc)
    have h1 := (uniqueDisjoint_condExternalInfoCost_ge ht n π hε hπ).trans
      (condExternalInfoCost_le_depth π _ _)
    have h2 : (π.depth : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by exact_mod_cast hdepth
    exact h1.trans h2

/-- Real-valued depth lower bound for any public-coin NIH protocol solving `t`-party unique set
disjointness with error `ε ≤ 1 / 2` and worst-case depth at most `c`. -/
theorem le_depth_of_solves_uniqueDisjoint {t n c : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (hdepth : π.depth ≤ c) :
    (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)) ≤ c := by
  have h1 := uniqueDisjoint_ecomplexity_ge ht n hε
  have h2 : (ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
        (UniqueDisjointDomain t n) : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
    have := (ViewProtocol.PublicCoin.ecomplexity_le_depth hsolves).trans hdepth
    exact_mod_cast this
  have h3 : ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      ENNReal.ofReal (c : ℝ) := by
    rw [ENNReal.ofReal_natCast]; exact h1.trans h2
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg c)).mp h3

private lemma one_div_eighteen_le_sq_sqrt_one_third :
    (1 : ℝ) / 18 ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 := by
  have hlt : 2 * Real.sqrt 2 < 17 / 6 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hexp : (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 = (3 - 2 * Real.sqrt 2) / 3 := by
    rw [sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc 2,
      ← Real.sqrt_mul (by norm_num)]
    have h9 : Real.sqrt ((1 - 1 / 3 : ℝ) * (1 / 3)) = Real.sqrt 2 / 3 := by
      rw [show (1 - 1 / 3 : ℝ) * (1 / 3) = 2 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h9]
    ring
  linarith

/-- **Explicit `1 / 3`-error `Ω(n / t)` lower bound for `t`-party unique set disjointness:**
every public-coin NIH protocol solving `disjointness t n` on `UniqueDisjointDomain t n` (`2 ≤ t`)
with error at most `1 / 3` and depth at most `c` satisfies `n ≤ 72 * t * c`
[Jayram2009, Theorem 7, pp. 562–573]. -/
theorem le_depth_of_solves_uniqueDisjoint_one_third {t n c : ℕ} (ht : 2 ≤ t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view (1 / 3) (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (hdepth : π.depth ≤ c) :
    n ≤ 72 * t * c := by
  have hreal := le_depth_of_solves_uniqueDisjoint ht (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2)
    π hsolves hdepth
  have h18 := one_div_eighteen_le_sq_sqrt_one_third
  have htpos : (0 : ℝ) < 4 * t := by positivity
  have hdiv : (1 : ℝ) / (72 * t) ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / (4 * t) := by
    rw [show (72 * t : ℝ) = 18 * (4 * t) by ring, div_le_div_iff₀ (by positivity) htpos]
    nlinarith
  have hmul : (n : ℝ) / (72 * t) ≤ c := by
    have := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)
    linarith [show (n : ℝ) * ((1 : ℝ) / (72 * t)) = (n : ℝ) / (72 * t) by ring]
  have h72 : (n : ℝ) ≤ (72 * t * c : ℕ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 72 * t)] at hmul
    push_cast
    linarith
  exact_mod_cast h72

/-- **Optimal `Ω(n / t)` public-coin NIH communication complexity lower bound for total `t`-party
set disjointness:** for every `2 ≤ t`, `n : ℕ`, and `ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n)`
[BarYossefJayramKumarSivakumar2004, Section 7, Theorem 7.1],
[Jayram2009, Theorem 7, pp. 562–573]. -/
theorem disjointness_ecomplexityFun_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      (ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n) : ℝ≥0∞) := by
  refine (uniqueDisjoint_ecomplexity_ge ht n hε).trans ?_
  have hmono : ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
      (UniqueDisjointDomain t n) ≤
      ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n) :=
    ViewProtocol.PublicCoin.ecomplexity_mono (Set.subset_univ _)
  exact_mod_cast hmono

/-- Explicit `1 / 3`-error `Ω(n / t)` lower bound for total `t`-party set disjointness:
`n ≤ 72 * t * c` whenever `π` computes `disjointness t n` with error at most `1 / 3` and depth
at most `c`. -/
theorem le_depth_of_solves_disjointness_one_third {t n c : ℕ} (ht : 2 ≤ t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view (1 / 3) (fun x b => disjointness t n x = b) Set.univ)
    (hdepth : π.depth ≤ c) :
    n ≤ 72 * t * c :=
  le_depth_of_solves_uniqueDisjoint_one_third ht π (hsolves.mono le_rfl (Set.subset_univ _)) hdepth

end Cslib.Communication.NIH
