/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import CslibFrontier.MachineLearning.OnlineLearning.RelativeSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Compact

/-!
# Shmyrev's program and proportional response dynamics as KL mirror descent

Formalizes Shmyrev's bid-polytope convex program ([Shmyrev2009]) and the Birnbaum–Devanur–Xiao
([BirnbaumDevanurXiao2011]) mirror-descent interpretation and `O(1/T)` convergence analysis of
**proportional response dynamics** ([Zhang2011]) in linear Fisher markets:

1. **Shmyrev's bid-polytope convex program (`Shmyrev`):**
   Buyer bids `b : I → G → ℝ` lie in `bidPolytope M`, requiring `b i g ≥ 0`,
   `∑ g, b i g = M.budget i`, and `b i g = 0` whenever `M.utility i g = 0`, with induced good prices
   `shmyrevPrice b g = ∑ i, b i g` and convex objective
   `shmyrevObjective M b = ∑ g, p g * log (p g) - ∑ i, ∑ g, b i g * log (M.utility i g)`
   (`convexOn_shmyrevObjective`, `isCompact_bidPolytope`, `exists_isMinOn_shmyrevObjective`).
2. **Equilibrium bridge (`ShmyrevEquivalence`):**
   Under unit supplies `∀ g, M.supply g = 1` and `M.IsNonDegenerate`, Shmyrev KKT points
   (`IsShmyrevKKT`), global minimizers of `shmyrevObjective M` on `bidPolytope M`, and
   `LinearFisherMarket.IsEquilibrium` from `CslibFrontier/GameTheory/Market/EisenbergGale.lean`
   are equivalent (`isMinOn_shmyrevObjective_iff_isShmyrevKKT`,
   `isMinOn_shmyrevObjective_iff_isEquilibrium`, `isEquilibrium_iff_isMinOn_shmyrevObjective`),
   with a general-supply rescaling corollary
   (`isEquilibrium_of_isMinOn_shmyrevObjective_mul_supply`).
3. **Proportional response as KL mirror descent (`ProportionalResponse`):**
   The proportional response update `proportionalResponseStep M b` (with zero-denominator boundary
   fallback keeping `bidPolytope M` invariant) preserves `bidPolytope M` and exact bid support,
   fixes every Shmyrev KKT point (`IsShmyrevKKT.proportionalResponseStep_eq`), solves the
   KL-regularized mirror step (`proportionalResponseStep_isMinOn_kl`), and satisfies the unit-step
   OMD optimality condition `IsOMDStep` from
   `CslibFrontier/MachineLearning/OnlineLearning/OnlineMirrorDescent.lean` for negative-entropy
   Bregman divergence (`isOMDStep_proportionalResponseStep`,
   `isOMDStep_proportionalResponseStep_of_pos`).
4. **1-relative smoothness and `O(1/T)` convergence (`Convergence`):**
   By the log-sum inequality, `shmyrevObjective M` is `1`-smooth relative to negative entropy
   (`shmyrevObjective_relativeSmooth`), yielding per-step objective monotonicity
   (`shmyrevObjective_proportionalResponseStep_le`) and the Birnbaum–Devanur–Xiao convergence bound
   `shmyrevObjective M (proportionalResponse M b₀ T) - shmyrevObjective M bStar ≤`
   `bidKL bStar b₀ / T` (`shmyrevObjective_proportionalResponse_le_div`, and
   `totalBudget * log |G| / T` from uniform bids `uniformBids M` via
   `shmyrevObjective_proportionalResponse_uniformBids_le`).

## Main definitions

* `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevPrice`,
  `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevObjective`,
  `Cslib.GameTheory.Market.LinearFisherMarket.bidPolytope`,
  `Cslib.GameTheory.Market.LinearFisherMarket.IsShmyrevKKT`: Shmyrev's bid-polytope convex
  program and its KKT conditions.
* `Cslib.GameTheory.Market.LinearFisherMarket.proportionalResponseStep`,
  `Cslib.GameTheory.Market.LinearFisherMarket.proportionalResponse`,
  `Cslib.GameTheory.Market.LinearFisherMarket.uniformBids`: proportional response dynamics and
  canonical uniform positive initialization.
* `Cslib.GameTheory.Market.LinearFisherMarket.bidKL`,
  `Cslib.GameTheory.Market.LinearFisherMarket.toBidSpace`,
  `Cslib.GameTheory.Market.LinearFisherMarket.ofBidSpace`,
  `Cslib.GameTheory.Market.LinearFisherMarket.bidNegEntropy`,
  `Cslib.GameTheory.Market.LinearFisherMarket.bidNegEntropyGrad`,
  `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevGradEuc`: generalized KL divergence and
  `EuclideanSpace` mirror-descent adapters.

## Main results

* `Cslib.GameTheory.Market.LinearFisherMarket.convexOn_shmyrevObjective`,
  `Cslib.GameTheory.Market.LinearFisherMarket.exists_isMinOn_shmyrevObjective`: convexity and
  attainment of Shmyrev's program.
* `Cslib.GameTheory.Market.LinearFisherMarket.isMinOn_shmyrevObjective_iff_isShmyrevKKT`,
  `Cslib.GameTheory.Market.LinearFisherMarket.isMinOn_shmyrevObjective_iff_isEquilibrium`,
  `Cslib.GameTheory.Market.LinearFisherMarket.isEquilibrium_iff_isMinOn_shmyrevObjective`:
  exact equivalence between Shmyrev minimizers/KKT and `LinearFisherMarket.IsEquilibrium`.
* `Cslib.GameTheory.Market.LinearFisherMarket.isOMDStep_proportionalResponseStep`,
  `Cslib.GameTheory.Market.LinearFisherMarket.proportionalResponseStep_isMinOn_kl`: exact
  identification of proportional response with KL mirror descent (`IsOMDStep` at `η = 1`).
* `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevObjective_relativeSmooth`,
  `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevObjective_proportionalResponseStep_le`,
  `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevObjective_proportionalResponse_le_div`,
  `Cslib.GameTheory.Market.LinearFisherMarket.shmyrevObjective_proportionalResponse_uniformBids_le`:
  `1`-relative smoothness, monotonicity, and `O(1/T)` objective convergence.

## References

* [BirnbaumDevanurXiao2011]
* [Shmyrev2009]
* [Zhang2011]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Finset
open Cslib.MachineLearning.OnlineLearning.OCO
open scoped RealInnerProductSpace

/-! ### Shmyrev's bid-polytope convex program -/

section Shmyrev

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Induced good prices `p g = ∑ i, b i g` from a buyer-good bid matrix `b`. -/
def shmyrevPrice (b : I → G → ℝ) (g : G) : ℝ :=
  ∑ i : I, b i g

omit [Fintype G] in
theorem shmyrevPrice_eq_sum (b : I → G → ℝ) (g : G) :
    shmyrevPrice b g = ∑ i : I, b i g := by rfl

omit [Fintype G] in
theorem shmyrevPrice_nonneg {b : I → G → ℝ} (hb : ∀ i g, 0 ≤ b i g) (g : G) :
    0 ≤ shmyrevPrice b g :=
  Finset.sum_nonneg fun i _ => hb i g

/-- Sum of Shmyrev prices across all goods equals total buyer bids. -/
theorem sum_shmyrevPrice (b : I → G → ℝ) :
    ∑ g : G, shmyrevPrice b g = ∑ i : I, ∑ g : G, b i g := by
  simp only [shmyrevPrice]
  exact Finset.sum_comm

/-- **Shmyrev's convex objective** ([Shmyrev2009]; [BirnbaumDevanurXiao2011]):
`Φ(b) = ∑ g, p g * log (p g) - ∑ i, ∑ g, b i g * log (M.utility i g)` where `p g = ∑ i, b i g`. -/
noncomputable def shmyrevObjective (M : LinearFisherMarket I G) (b : I → G → ℝ) : ℝ :=
  ∑ g : G, shmyrevPrice b g * Real.log (shmyrevPrice b g) -
    ∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g)

theorem shmyrevObjective_eq (M : LinearFisherMarket I G) (b : I → G → ℝ) :
    shmyrevObjective M b =
      ∑ g : G, shmyrevPrice b g * Real.log (shmyrevPrice b g) -
        ∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g) := by rfl

/-- **Shmyrev's bid polytope**: nonnegative bid matrices `b i g ≥ 0` exhausting each buyer's
budget (`∑ g, b i g = M.budget i`) and placing zero bid on zero-utility goods
(`M.utility i g = 0 → b i g = 0`). -/
@[expose] def bidPolytope (M : LinearFisherMarket I G) : Set (I → G → ℝ) :=
  {b | (∀ i g, 0 ≤ b i g) ∧ (∀ i, ∑ g : G, b i g = M.budget i) ∧
    (∀ i g, M.utility i g = 0 → b i g = 0)}

theorem sum_shmyrevPrice_of_mem_bidPolytope {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hb : b ∈ bidPolytope M) :
    ∑ g : G, shmyrevPrice b g = M.toFisherMarket.totalBudget := by
  rw [sum_shmyrevPrice, FisherMarket.totalBudget_eq_sum, toFisherMarket_budget]
  exact Finset.sum_congr rfl fun i _ => hb.2.1 i

omit [Fintype I] in
/-- Shmyrev's bid polytope is convex. -/
theorem convex_bidPolytope (M : LinearFisherMarket I G) : Convex ℝ (bidPolytope M) := by
  intro b₁ hb₁ b₂ hb₂ a c ha hc hac
  refine ⟨fun i g => add_nonneg (mul_nonneg ha (hb₁.1 i g)) (mul_nonneg hc (hb₂.1 i g)),
    fun i => ?_, fun i g hu => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hb₁.2.1 i, hb₂.2.1 i, ← add_mul, hac, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb₁.2.2 i g hu, hb₂.2.2 i g hu,
      mul_zero, add_zero]

omit [Fintype I] in
/-- Shmyrev's bid polytope is compact. -/
theorem isCompact_bidPolytope (M : LinearFisherMarket I G) : IsCompact (bidPolytope M) := by
  have hset : bidPolytope M =
      (⋂ i : I, ⋂ g : G, {b : I → G → ℝ | 0 ≤ b i g}) ∩
      ((⋂ i : I, {b : I → G → ℝ | ∑ g : G, b i g = M.budget i}) ∩
       (⋂ i : I, ⋂ g : G, ⋂ (_ : M.utility i g = 0), {b : I → G → ℝ | b i g = 0})) := by
    ext b
    simp only [bidPolytope, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hcoord : ∀ (i : I) (g : G), Continuous fun b : I → G → ℝ => b i g := fun i g =>
    (continuous_apply g).comp (continuous_apply i)
  have hsum_cont : ∀ i : I, Continuous fun b : I → G → ℝ => ∑ g : G, b i g := fun i =>
    continuous_finsetSum Finset.univ fun g _ => hcoord i g
  have hclosed : IsClosed (bidPolytope M) := by
    rw [hset]
    refine (isClosed_iInter fun i => isClosed_iInter fun g =>
        isClosed_le continuous_const (hcoord i g)).inter
      ((isClosed_iInter fun i => isClosed_eq (hsum_cont i) continuous_const).inter
        (isClosed_iInter fun i => isClosed_iInter fun g => isClosed_iInter fun _ =>
          isClosed_eq (hcoord i g) continuous_const))
  have hbox : IsCompact
      (Set.pi (Set.univ : Set I) fun i =>
        Set.pi (Set.univ : Set G) fun _ => Set.Icc (0 : ℝ) (M.budget i)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun b hb i _ g _ =>
    ⟨hb.1 i g, (Finset.single_le_sum (fun h _ => hb.1 i h) (Finset.mem_univ g)).trans_eq
      (hb.2.1 i)⟩

/-- Shmyrev's objective is globally continuous on `I → G → ℝ`. -/
theorem continuous_shmyrevObjective (M : LinearFisherMarket I G) :
    Continuous (shmyrevObjective M) := by
  have hp : ∀ g : G, Continuous fun b : I → G → ℝ => shmyrevPrice b g := fun g =>
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply g).comp (continuous_apply i)
  have hneg : Continuous fun x : ℝ => x * Real.log x := by
    have heq : (fun x : ℝ => x * Real.log x) = fun x => -Real.negMulLog x := by
      ext x
      simp [Real.negMulLog]
    rw [heq]
    exact Real.continuous_negMulLog.neg
  have h1 : Continuous fun b : I → G → ℝ =>
      ∑ g : G, shmyrevPrice b g * Real.log (shmyrevPrice b g) :=
    continuous_finsetSum Finset.univ fun g _ => hneg.comp (hp g)
  have h2 : Continuous fun b : I → G → ℝ =>
      ∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g) := by
    fun_prop
  exact h1.sub h2

/-- **Convexity of Shmyrev's program** ([Shmyrev2009]; [BirnbaumDevanurXiao2011]):
`shmyrevObjective M` is convex on `bidPolytope M`. -/
theorem convexOn_shmyrevObjective (M : LinearFisherMarket I G) :
    ConvexOn ℝ (bidPolytope M) (shmyrevObjective M) := by
  refine ⟨convex_bidPolytope M, fun b₁ hb₁ b₂ hb₂ a c ha hc hac => ?_⟩
  have hp₁ : ∀ g, 0 ≤ shmyrevPrice b₁ g := fun g => shmyrevPrice_nonneg hb₁.1 g
  have hp₂ : ∀ g, 0 ≤ shmyrevPrice b₂ g := fun g => shmyrevPrice_nonneg hb₂.1 g
  have hp_combo : ∀ g, shmyrevPrice (a • b₁ + c • b₂) g =
      a * shmyrevPrice b₁ g + c * shmyrevPrice b₂ g := by
    intro g
    sum_ring [shmyrevPrice, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ g : G,
      shmyrevPrice (a • b₁ + c • b₂) g * Real.log (shmyrevPrice (a • b₁ + c • b₂) g) ≤
        a * (shmyrevPrice b₁ g * Real.log (shmyrevPrice b₁ g)) +
          c * (shmyrevPrice b₂ g * Real.log (shmyrevPrice b₂ g)) := by
    intro g
    have hconv := Real.concaveOn_negMulLog.neg.2
      (Set.mem_Ici.mpr (hp₁ g)) (Set.mem_Ici.mpr (hp₂ g)) ha hc hac
    simp only [Pi.neg_apply, Real.negMulLog, neg_mul, neg_neg, smul_eq_mul] at hconv
    simpa only [hp_combo g] using hconv
  have hsum_log :
      ∑ g : G, shmyrevPrice (a • b₁ + c • b₂) g *
          Real.log (shmyrevPrice (a • b₁ + c • b₂) g) ≤
        a * ∑ g : G, shmyrevPrice b₁ g * Real.log (shmyrevPrice b₁ g) +
          c * ∑ g : G, shmyrevPrice b₂ g * Real.log (shmyrevPrice b₂ g) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ => hterm g
  have hlin :
      ∑ i : I, ∑ g : G, (a • b₁ + c • b₂) i g * Real.log (M.utility i g) =
        a * ∑ i : I, ∑ g : G, b₁ i g * Real.log (M.utility i g) +
          c * ∑ i : I, ∑ g : G, b₂ i g * Real.log (M.utility i g) := by
    sum_ring [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [shmyrevObjective, smul_eq_mul]
  linarith

/-- Uniform positive initialization on desired goods: buyer `i` splits `M.budget i` equally
among all goods `g` with `0 < M.utility i g`. -/
noncomputable def uniformBids (M : LinearFisherMarket I G) (i : I) (g : G) : ℝ :=
  open Classical in
  if 0 < M.utility i g then
    M.budget i / ((Finset.univ.filter fun h : G => 0 < M.utility i h).card : ℝ)
  else 0

omit [Fintype I] in
theorem uniformBids_apply_of_pos {M : LinearFisherMarket I G} {i : I} {g : G}
    (hu : 0 < M.utility i g) :
    uniformBids M i g =
      M.budget i / ((Finset.univ.filter fun h : G => 0 < M.utility i h).card : ℝ) := by
  dsimp only [uniformBids]
  exact ite_eq_left hu

omit [Fintype I] in
theorem uniformBids_apply_of_nonpos {M : LinearFisherMarket I G} {i : I} {g : G}
    (hu : M.utility i g ≤ 0) :
    uniformBids M i g = 0 := by
  dsimp only [uniformBids]
  exact ite_eq_right (not_lt.mpr hu)

omit [Fintype I] in
theorem uniformBids_mem_bidPolytope {M : LinearFisherMarket I G}
    (hbuyer : ∀ i : I, ∃ g : G, 0 < M.utility i g) :
    uniformBids M ∈ bidPolytope M := by
  classical
  refine ⟨fun i g => ?_, fun i => ?_, fun i g hu => ?_⟩
  · dsimp only [uniformBids]
    split_ifs
    · exact div_nonneg (M.budget_nonneg i) (Nat.cast_nonneg _)
    · exact le_rfl
  · obtain ⟨g₀, hg₀⟩ := hbuyer i
    let S : Finset G := Finset.univ.filter fun h : G => 0 < M.utility i h
    have hS_pos : 0 < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩⟩)
    have hterm : ∀ g : G, uniformBids M i g =
        if g ∈ S then M.budget i / (S.card : ℝ) else 0 := by
      intro g
      simp only [uniformBids, S, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ (M.budget i) hS_pos.ne'
  · dsimp only [uniformBids]
    rw [ite_eq_right (by linarith)]

omit [Fintype I] in
theorem uniformBids_pos_of_utility_pos {M : LinearFisherMarket I G} {i : I} {g : G}
    (hm : 0 < M.budget i) (hu : 0 < M.utility i g) :
    0 < uniformBids M i g := by
  classical
  dsimp only [uniformBids]
  rw [ite_eq_left hu]
  have hS_pos : 0 < ((Finset.univ.filter fun h : G => 0 < M.utility i h).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hu⟩⟩)
  exact div_pos hm hS_pos

/-- Whenever every buyer desires at least one good, `shmyrevObjective M` attains its minimum on
`bidPolytope M`. -/
theorem exists_isMinOn_shmyrevObjective {M : LinearFisherMarket I G}
    (hbuyer : ∀ i : I, ∃ g : G, 0 < M.utility i g) :
    ∃ b ∈ bidPolytope M, IsMinOn (shmyrevObjective M) (bidPolytope M) b :=
  (isCompact_bidPolytope M).exists_isMinOn ⟨uniformBids M, uniformBids_mem_bidPolytope hbuyer⟩
    (continuous_shmyrevObjective M).continuousOn

end Shmyrev

/-! ### Shmyrev KKT conditions and Fisher equilibrium bridge -/

section ShmyrevEquivalence

variable {I G : Type*} [Fintype I] [Fintype G]

/-- **Karush–Kuhn–Tucker optimality conditions for Shmyrev's program** ([Shmyrev2009];
[BirnbaumDevanurXiao2011]): `b ∈ bidPolytope M`, all induced prices `p g = ∑ i, b i g`
are strictly positive, and every positive bid `b i g > 0` attains buyer `i`'s maximum
bang-per-buck `M.utility i g / p g`. -/
structure IsShmyrevKKT (M : LinearFisherMarket I G) (b : I → G → ℝ) : Prop where
  /-- Bid matrix lies in Shmyrev's bid polytope. -/
  mem : b ∈ bidPolytope M
  /-- Every good receives positive total bid (positive price). -/
  price_pos : ∀ g : G, 0 < shmyrevPrice b g
  /-- Buyers bid positively only on maximum bang-per-buck goods. -/
  bangPerBuck_le : ∀ (i : I) (g : G), 0 < b i g →
    ∀ g' : G, M.utility i g' / shmyrevPrice b g' ≤ M.utility i g / shmyrevPrice b g

private theorem sum_price_mul_log_sub_eq_kl {b b' : I → G → ℝ}
    (hb' : ∀ i g, 0 ≤ b' i g) (hpos : ∀ g : G, 0 < shmyrevPrice b' g → 0 < shmyrevPrice b g) :
    (∑ g : G, shmyrevPrice b' g * Real.log (shmyrevPrice b' g)) -
        (∑ g : G, shmyrevPrice b g * Real.log (shmyrevPrice b g)) -
        (∑ g : G, (shmyrevPrice b' g - shmyrevPrice b g) * Real.log (shmyrevPrice b g)) =
      ∑ g : G, shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rcases (shmyrevPrice_nonneg hb' g).eq_or_lt with hp'0 | hp'pos
  · rw [← hp'0]
    simp only [zero_mul, zero_sub]
    ring
  · rw [Real.log_div hp'pos.ne' (hpos g hp'pos).ne']
    ring

private theorem sum_price_sub_le_kl {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M)
    (hpos : ∀ g : G, 0 < shmyrevPrice b' g → 0 < shmyrevPrice b g) :
    0 ≤ ∑ g : G, shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) := by
  have hterm : ∀ g : G,
      shmyrevPrice b' g - shmyrevPrice b g ≤
        shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) := by
    intro g
    rcases (shmyrevPrice_nonneg hb'.1 g).eq_or_lt with hp'0 | hp'pos
    · rw [← hp'0]
      simp only [zero_sub, zero_mul, Left.neg_nonpos_iff]
      exact shmyrevPrice_nonneg hb.1 g
    · have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp'pos (hpos g hp'pos))
      rw [inv_div] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp'pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp'pos.ne'] at hmul
      exact hmul
  have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm g
  rw [Finset.sum_sub_distrib, sum_shmyrevPrice_of_mem_bidPolytope hb',
    sum_shmyrevPrice_of_mem_bidPolytope hb, sub_self] at hsum
  exact hsum

private theorem isShmyrevKKT_buyer_diff_nonneg {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hkkt : M.IsShmyrevKKT b) (hb' : b' ∈ bidPolytope M) (i : I) :
    0 ≤ ∑ g : G,
      (b' i g - b i g) * (Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) := by
  by_cases hex : ∃ g₀ : G, 0 < b i g₀
  · obtain ⟨g₀, hg₀⟩ := hex
    set p := shmyrevPrice b
    set R := M.utility i g₀ / p g₀
    have hterm : ∀ g : G,
        (b' i g - b i g) * (-Real.log R) ≤
          (b' i g - b i g) * (Real.log (p g) - Real.log (M.utility i g)) := by
      intro g
      rcases (M.utility_nonneg i g).eq_or_lt with hu0 | hu_pos
      · have hb'0 : b' i g = 0 := hb'.2.2 i g hu0.symm
        have hb0 : b i g = 0 := hkkt.mem.2.2 i g hu0.symm
        simp [hb'0, hb0]
      · have hlog_le : -Real.log R ≤ Real.log (p g) - Real.log (M.utility i g) := by
          have hlog := Real.log_le_log (div_pos hu_pos (hkkt.price_pos g))
            (hkkt.bangPerBuck_le i g₀ hg₀ g)
          rw [Real.log_div hu_pos.ne' (hkkt.price_pos g).ne'] at hlog
          linarith
        have h1 : b' i g * (-Real.log R) ≤
            b' i g * (Real.log (p g) - Real.log (M.utility i g)) :=
          mul_le_mul_of_nonneg_left hlog_le (hb'.1 i g)
        have h2 : b i g * (Real.log (p g) - Real.log (M.utility i g)) =
            b i g * (-Real.log R) := by
          rcases (hkkt.mem.1 i g).eq_or_lt with hb0 | hbg
          · simp [← hb0]
          · have hrat_eq : M.utility i g / p g = R :=
              le_antisymm (hkkt.bangPerBuck_le i g₀ hg₀ g) (hkkt.bangPerBuck_le i g hbg g₀)
            have hlog := congrArg Real.log hrat_eq
            rw [Real.log_div hu_pos.ne' (hkkt.price_pos g).ne'] at hlog
            have hmul := congrArg (b i g * ·) hlog
            rw [mul_sub] at hmul
            linarith
        linarith
    have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm g
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hb'.2.1 i, hkkt.mem.2.1 i, sub_self,
      zero_mul] at hsum
    exact hsum
  · push Not at hex
    have hb0 : ∀ g, b i g = 0 := fun g => le_antisymm (hex g) (hkkt.mem.1 i g)
    have hmi : M.budget i = 0 := by
      simpa only [hb0, Finset.sum_const_zero] using (hkkt.mem.2.1 i).symm
    have hb'0 : ∀ g, b' i g = 0 := fun g =>
      le_antisymm ((Finset.single_le_sum (fun h _ => hb'.1 i h) (Finset.mem_univ g)).trans
        (by linarith [hb'.2.1 i])) (hb'.1 i g)
    simp [hb0, hb'0]

private theorem shmyrevObjective_sub_eq_priceKL_add {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : M.IsShmyrevKKT b) (hb' : b' ∈ bidPolytope M) :
    shmyrevObjective M b' - shmyrevObjective M b =
      ∑ g : G, shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) +
        ∑ i : I, ∑ g : G,
          (b' i g - b i g) * (Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) := by
  have hprice := sum_price_mul_log_sub_eq_kl hb'.1 fun g _ => hb.price_pos g
  have hswap :
      ∑ g : G, (shmyrevPrice b' g - shmyrevPrice b g) * Real.log (shmyrevPrice b g) =
        ∑ i : I, ∑ g : G, (b' i g - b i g) * Real.log (shmyrevPrice b g) := by
    sum_ring [shmyrevPrice]
  have hdiff_u :
      (∑ i : I, ∑ g : G, b' i g * Real.log (M.utility i g)) -
          (∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g)) =
        ∑ i : I, ∑ g : G, (b' i g - b i g) * Real.log (M.utility i g) := by
    sum_ring
  have hsplit :
      ∑ i : I, ∑ g : G,
          (b' i g - b i g) * (Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) =
        (∑ i : I, ∑ g : G, (b' i g - b i g) * Real.log (shmyrevPrice b g)) -
          ∑ i : I, ∑ g : G, (b' i g - b i g) * Real.log (M.utility i g) := by
    sum_ring
  simp only [shmyrevObjective]
  linarith

/-- Every Shmyrev KKT point globally minimizes `shmyrevObjective M` on `bidPolytope M`. -/
theorem IsShmyrevKKT.isMinOn {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hkkt : M.IsShmyrevKKT b) :
    IsMinOn (shmyrevObjective M) (bidPolytope M) b := by
  intro b' hb'
  have hp_kl := sum_price_sub_le_kl hkkt.mem hb' fun g _ => hkkt.price_pos g
  have hsum_buyer : 0 ≤ ∑ i : I, ∑ g : G,
      (b' i g - b i g) * (Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) :=
    Finset.sum_nonneg fun i _ => isShmyrevKKT_buyer_diff_nonneg hkkt hb' i
  have hobj_sub := shmyrevObjective_sub_eq_priceKL_add hkkt hb'
  change shmyrevObjective M b ≤ shmyrevObjective M b'
  linarith

private theorem sum_sub_eq_of_eq_outside {G : Type*} [Fintype G]
    {g₀ h₀ : G} (hgh : g₀ ≠ h₀) (f f' : G → ℝ)
    (hout : ∀ g : G, g ≠ g₀ → g ≠ h₀ → f' g = f g) :
    ∑ g : G, f' g - ∑ g : G, f g = (f' g₀ - f g₀) + (f' h₀ - f h₀) := by
  classical
  have hmem : h₀ ∈ (Finset.univ : Finset G).erase g₀ :=
    Finset.mem_erase.mpr ⟨hgh.symm, Finset.mem_univ h₀⟩
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ g₀)
  have hf2 := Finset.add_sum_erase (Finset.univ.erase g₀) f hmem
  have hf' := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ g₀)
  have hf'2 := Finset.add_sum_erase (Finset.univ.erase g₀) f' hmem
  have hrest :
      ∑ g ∈ (Finset.univ.erase g₀).erase h₀, f' g =
        ∑ g ∈ (Finset.univ.erase g₀).erase h₀, f g := by
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 := Finset.mem_erase.mp hg
    have hg2 := Finset.mem_erase.mp hg1.2
    exact hout g hg2.1 hg1.1
  linarith

private def bidTransfer [DecidableEq I] [DecidableEq G]
    (b : I → G → ℝ) (i₀ : I) (g₀ h₀ : G) (ε : ℝ) (i : I) (g : G) : ℝ :=
  if i = i₀ then
    if g = g₀ then b i₀ g₀ + ε else if g = h₀ then b i₀ h₀ - ε else b i₀ g
  else b i g

omit [Fintype I] in
private theorem bidTransfer_mem_bidPolytope [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {b : I → G → ℝ} (hb : b ∈ bidPolytope M)
    {i₀ : I} {g₀ h₀ : G} (hgh : g₀ ≠ h₀) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ b i₀ h₀) (hu : M.utility i₀ g₀ ≠ 0) :
    bidTransfer b i₀ g₀ h₀ ε ∈ bidPolytope M := by
  refine ⟨fun i g => ?_, fun i => ?_, fun i g hug => ?_⟩
  · dsimp only [bidTransfer]
    split_ifs
    · linarith [hb.1 i₀ g₀]
    · linarith
    · exact hb.1 i₀ g
    · exact hb.1 i g
  · by_cases hi : i = i₀
    · subst hi
      have hdiff := sum_sub_eq_of_eq_outside hgh (b i) (bidTransfer b i g₀ h₀ ε i) fun g hg₀ hh₀ =>
        by simp [bidTransfer, hg₀, hh₀]
      have hg₀ : bidTransfer b i g₀ h₀ ε i g₀ = b i g₀ + ε := by simp [bidTransfer]
      have hh₀ : bidTransfer b i g₀ h₀ ε i h₀ = b i h₀ - ε := by simp [bidTransfer, hgh.symm]
      rw [hg₀, hh₀] at hdiff
      linarith [hb.2.1 i]
    · have hcongr : ∑ g : G, bidTransfer b i₀ g₀ h₀ ε i g = ∑ g : G, b i g :=
        Finset.sum_congr rfl fun g _ => by simp [bidTransfer, hi]
      rw [hcongr, hb.2.1 i]
  · dsimp only [bidTransfer]
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl]
      by_cases hg0 : g = g₀
      · subst hg0
        exact (hu hug).elim
      · rw [ite_eq_right hg0]
        by_cases hg1 : g = h₀
        · subst hg1
          rw [ite_eq_left rfl]
          linarith [hb.2.2 i g hug]
        · rw [ite_eq_right hg1]
          exact hb.2.2 i g hug
    · rw [ite_eq_right hi]
      exact hb.2.2 i g hug

private theorem shmyrevObjective_bidTransfer_sub [DecidableEq I] [DecidableEq G]
    (M : LinearFisherMarket I G) (b : I → G → ℝ) (i₀ : I) {g₀ h₀ : G} (hgh : g₀ ≠ h₀)
    (ε : ℝ) :
    shmyrevObjective M (bidTransfer b i₀ g₀ h₀ ε) - shmyrevObjective M b =
      ((shmyrevPrice b g₀ + ε) * Real.log (shmyrevPrice b g₀ + ε) -
        shmyrevPrice b g₀ * Real.log (shmyrevPrice b g₀)) +
      ((shmyrevPrice b h₀ - ε) * Real.log (shmyrevPrice b h₀ - ε) -
        shmyrevPrice b h₀ * Real.log (shmyrevPrice b h₀)) -
      ε * Real.log (M.utility i₀ g₀) + ε * Real.log (M.utility i₀ h₀) := by
  let b' := bidTransfer b i₀ g₀ h₀ ε
  have hp_eq : ∀ g : G, shmyrevPrice b' g = shmyrevPrice b g + (b' i₀ g - b i₀ g) := fun g => by
    simp only [shmyrevPrice]
    rw [← Finset.add_sum_erase Finset.univ (fun i => b' i g) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i => b i g) (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, b' i g = ∑ i ∈ Finset.univ.erase i₀, b i g :=
      Finset.sum_congr rfl fun i hi => by
        simp only [b', bidTransfer, (Finset.mem_erase.mp hi).1, ↓reduceIte]
    rw [hrest]
    ring
  have hsum_p := sum_sub_eq_of_eq_outside hgh
    (fun g => shmyrevPrice b g * Real.log (shmyrevPrice b g))
    (fun g => shmyrevPrice b' g * Real.log (shmyrevPrice b' g))
    fun g hg0 hh0 => by rw [hp_eq]; simp [b', bidTransfer, hg0, hh0]
  have hp_g₀ : shmyrevPrice b' g₀ = shmyrevPrice b g₀ + ε := by
    rw [hp_eq]
    simp [b', bidTransfer]
  have hp_h₀ : shmyrevPrice b' h₀ = shmyrevPrice b h₀ - ε := by
    rw [hp_eq]
    simp [b', bidTransfer, hgh.symm]
    ring
  rw [hp_g₀, hp_h₀] at hsum_p
  have hsum_u_i₀ := sum_sub_eq_of_eq_outside hgh
    (fun g => b i₀ g * Real.log (M.utility i₀ g))
    (fun g => b' i₀ g * Real.log (M.utility i₀ g))
    fun g hg0 hh0 => by simp [b', bidTransfer, hg0, hh0]
  have hb'g₀ : b' i₀ g₀ = b i₀ g₀ + ε := by simp [b', bidTransfer]
  have hb'h₀ : b' i₀ h₀ = b i₀ h₀ - ε := by simp [b', bidTransfer, hgh.symm]
  rw [hb'g₀, hb'h₀] at hsum_u_i₀
  have hsum_u :
      (∑ i : I, ∑ g : G, b' i g * Real.log (M.utility i g)) -
          (∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g)) =
        ε * Real.log (M.utility i₀ g₀) - ε * Real.log (M.utility i₀ h₀) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => ∑ g : G, b' i g * Real.log (M.utility i g))
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i => ∑ g : G, b i g * Real.log (M.utility i g))
        (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, ∑ g : G, b' i g * Real.log (M.utility i g) =
          ∑ i ∈ Finset.univ.erase i₀, ∑ g : G, b i g * Real.log (M.utility i g) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g _ => by
        simp [b', bidTransfer, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    linarith
  simp only [shmyrevObjective]
  change (∑ g : G, shmyrevPrice b' g * Real.log (shmyrevPrice b' g) -
      ∑ i : I, ∑ g : G, b' i g * Real.log (M.utility i g)) -
    (∑ g : G, shmyrevPrice b g * Real.log (shmyrevPrice b g) -
      ∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g)) = _
  linarith

omit [Fintype I] [Fintype G] in
private theorem mul_log_sub_mul_log_le {x δ : ℝ} (hx : 0 < x) (hxd : 0 < x + δ) :
    (x + δ) * Real.log (x + δ) - x * Real.log x ≤ δ + δ ^ 2 / x + δ * Real.log x := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hxd hx)
  rw [Real.log_div hxd.ne' hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hxd.le
  have hid : (x + δ) * ((x + δ) / x - 1) = δ + δ ^ 2 / x := by
    field_simp [hx.ne']
    ring
  linarith

/-- Every good has a strictly positive price at any minimizer of `shmyrevObjective M` when
budgets are positive and every good is desired by some buyer. -/
theorem isMinOn_shmyrevObjective_price_pos {M : LinearFisherMarket I G}
    (hbudget : ∀ i : I, 0 < M.budget i) (hgood : ∀ g : G, ∃ i : I, 0 < M.utility i g)
    {b : I → G → ℝ} (hb : b ∈ bidPolytope M)
    (hmin : IsMinOn (shmyrevObjective M) (bidPolytope M) b) (g₀ : G) :
    0 < shmyrevPrice b g₀ := by
  classical
  refine lt_of_le_of_ne (shmyrevPrice_nonneg hb.1 g₀) fun hg0 => ?_
  have hb_g0 : ∀ i : I, b i g₀ = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hb.1 k g₀).mp hg0.symm i (Finset.mem_univ i)
  obtain ⟨i₀, hi₀⟩ := hgood g₀
  obtain ⟨h₀, -, hh₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (f := fun g => b i₀ g)
    (by rw [hb.2.1 i₀]; exact hbudget i₀)
  have hgh : g₀ ≠ h₀ := fun h => by
    subst h
    linarith [hb_g0 i₀]
  have hph₀ : 0 < shmyrevPrice b h₀ :=
    hh₀.trans_le (Finset.single_le_sum (fun i _ => hb.1 i h₀) (Finset.mem_univ i₀))
  let C : ℝ := -Real.log (shmyrevPrice b h₀) -
    Real.log (M.utility i₀ g₀) + Real.log (M.utility i₀ h₀)
  let ε : ℝ := min (b i₀ h₀ / 2) (Real.exp (-(|C| + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hh₀) (Real.exp_pos _)
  have hε_lt : ε < b i₀ h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀)
  have hph₀_sub_pos : 0 < shmyrevPrice b h₀ - ε :=
    sub_pos.mpr (hε_lt.trans_le (Finset.single_le_sum (fun i _ => hb.1 i h₀) (Finset.mem_univ i₀)))
  have hlog_sub : Real.log (shmyrevPrice b h₀ - ε) ≤ Real.log (shmyrevPrice b h₀) :=
    Real.log_le_log hph₀_sub_pos (by linarith)
  have hterm_h₀ :
      (shmyrevPrice b h₀ - ε) * Real.log (shmyrevPrice b h₀ - ε) -
          shmyrevPrice b h₀ * Real.log (shmyrevPrice b h₀) ≤
        -ε * Real.log (shmyrevPrice b h₀) := by
    have hid :
        (shmyrevPrice b h₀ - ε) * Real.log (shmyrevPrice b h₀ - ε) -
            shmyrevPrice b h₀ * Real.log (shmyrevPrice b h₀) =
          (shmyrevPrice b h₀ - ε) * (Real.log (shmyrevPrice b h₀ - ε) -
            Real.log (shmyrevPrice b h₀)) - ε * Real.log (shmyrevPrice b h₀) := by ring
    rw [hid]
    nlinarith [hph₀_sub_pos]
  have hlog_ε : Real.log ε ≤ -(|C| + 1) :=
    (Real.log_le_log hε_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
  have hlog_neg : Real.log ε + C < 0 := by linarith [le_abs_self C, neg_le_abs C]
  have hsub := shmyrevObjective_bidTransfer_sub M b i₀ hgh ε
  rw [← hg0, zero_add, zero_mul, sub_zero] at hsub
  have hge : 0 ≤ shmyrevObjective M (bidTransfer b i₀ g₀ h₀ ε) - shmyrevObjective M b :=
    sub_nonneg.mpr
      (isMinOn_iff.mp hmin _ (bidTransfer_mem_bidPolytope hb hgh hε_pos.le hε_lt.le hi₀.ne'))
  have hC_eq :
      ε * Real.log ε - ε * Real.log (shmyrevPrice b h₀) -
          ε * Real.log (M.utility i₀ g₀) + ε * Real.log (M.utility i₀ h₀) =
        ε * (Real.log ε + C) := by
    dsimp only [C]
    ring
  have hlt : shmyrevObjective M (bidTransfer b i₀ g₀ h₀ ε) - shmyrevObjective M b < 0 := by
    have hmul : ε * (Real.log ε + C) < 0 := mul_neg_of_pos_of_neg hε_pos hlog_neg
    linarith
  linarith

/-- At any minimizer `b ∈ bidPolytope M` with positive prices, every positive bid `b i g₁ > 0`
attains buyer `i`'s maximum bang-per-buck. -/
theorem isMinOn_shmyrevObjective_bangPerBuck_le {M : LinearFisherMarket I G}
    {b : I → G → ℝ} (hb : b ∈ bidPolytope M) (hp_pos : ∀ g : G, 0 < shmyrevPrice b g)
    (hmin : IsMinOn (shmyrevObjective M) (bidPolytope M) b)
    (i : I) (g₁ : G) (hg₁ : 0 < b i g₁) (g₂ : G) :
    M.utility i g₂ / shmyrevPrice b g₂ ≤ M.utility i g₁ / shmyrevPrice b g₁ := by
  classical
  by_contra! hlt
  have hu₁ : 0 < M.utility i g₁ := lt_of_le_of_ne (M.utility_nonneg i g₁) fun h0 => by
    linarith [hb.2.2 i g₁ h0.symm]
  have hu₂ : 0 < M.utility i g₂ := by
    have hpos : 0 < M.utility i g₂ / shmyrevPrice b g₂ :=
      lt_trans (div_pos hu₁ (hp_pos g₁)) hlt
    by_contra! hle
    have hu0 : M.utility i g₂ = 0 := le_antisymm hle (M.utility_nonneg i g₂)
    rw [hu0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hgh : g₂ ≠ g₁ := fun h => by
    subst h
    exact lt_irrefl _ hlt
  set p := shmyrevPrice b
  let Δ := Real.log (M.utility i g₂ / p g₂) - Real.log (M.utility i g₁ / p g₁)
  have hΔ : 0 < Δ := sub_pos.mpr (Real.log_lt_log (div_pos hu₁ (hp_pos g₁)) hlt)
  set K : ℝ := 1 / p g₁ + 1 / p g₂
  have hK : 0 < K := add_pos (one_div_pos.mpr (hp_pos g₁)) (one_div_pos.mpr (hp_pos g₂))
  let ε : ℝ := min (b i g₁ / 2) (Δ / (2 * K))
  have hε_pos : 0 < ε := lt_min (half_pos hg₁) (div_pos hΔ (mul_pos two_pos hK))
  have hε_lt : ε < b i g₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hg₁)
  have hε_le_p₁ : ε < p g₁ :=
    hε_lt.trans_le (Finset.single_le_sum (fun k _ => hb.1 k g₁) (Finset.mem_univ i))
  have hterm₁ : (p g₁ - ε) * Real.log (p g₁ - ε) - p g₁ * Real.log (p g₁) ≤
      -ε + ε ^ 2 / p g₁ - ε * Real.log (p g₁) := by
    have h1 := mul_log_sub_mul_log_le (hp_pos g₁) (by linarith : 0 < p g₁ + -ε)
    rw [show p g₁ + -ε = p g₁ - ε by ring, neg_sq] at h1
    linarith
  have hterm₂ := mul_log_sub_mul_log_le (hp_pos g₂) (add_pos (hp_pos g₂) hε_pos)
  have hlog_diff : -Real.log (p g₁) + Real.log (p g₂) + Real.log (M.utility i g₁) -
      Real.log (M.utility i g₂) = -Δ := by
    dsimp only [Δ]
    rw [Real.log_div hu₂.ne' (hp_pos g₂).ne', Real.log_div hu₁.ne' (hp_pos g₁).ne']
    ring
  have hεK : ε * K ≤ Δ / 2 := (le_div_iff₀ two_pos).mpr (by
    have hle : ε ≤ Δ / (2 * K) := min_le_right _ _
    rw [le_div_iff₀ (mul_pos two_pos hK)] at hle
    linarith)
  have hquad : -ε * Δ + ε ^ 2 * K < 0 := by
    have h2 : ε * (ε * K) ≤ ε * (Δ / 2) := mul_le_mul_of_nonneg_left hεK hε_pos.le
    nlinarith [show ε ^ 2 * K = ε * (ε * K) by ring]
  have hsub := shmyrevObjective_bidTransfer_sub M b i hgh ε
  dsimp only [p] at hterm₁ hterm₂ hlog_diff
  have hquad_eq' : ε ^ 2 / shmyrevPrice b g₁ + ε ^ 2 / shmyrevPrice b g₂ = ε ^ 2 * K := by
    dsimp only [K, p]
    ring
  have hlin_eq' : -ε * Real.log (shmyrevPrice b g₁) + ε * Real.log (shmyrevPrice b g₂) -
      ε * Real.log (M.utility i g₂) + ε * Real.log (M.utility i g₁) = -ε * Δ := by
    linear_combination ε * hlog_diff
  have hge : 0 ≤ shmyrevObjective M (bidTransfer b i g₂ g₁ ε) - shmyrevObjective M b :=
    sub_nonneg.mpr
      (isMinOn_iff.mp hmin _ (bidTransfer_mem_bidPolytope hb hgh hε_pos.le hε_lt.le hu₂.ne'))
  linarith

/-- **Minimizers of Shmyrev's program satisfy Shmyrev KKT** ([Shmyrev2009];
[BirnbaumDevanurXiao2011]): when budgets are positive and every good is desired by
some buyer, every minimizer `b ∈ bidPolytope M` of `shmyrevObjective M` satisfies
`M.IsShmyrevKKT b`. -/
theorem IsMinOn.isShmyrevKKT {M : LinearFisherMarket I G}
    (hbudget : ∀ i : I, 0 < M.budget i) (hgood : ∀ g : G, ∃ i : I, 0 < M.utility i g)
    {b : I → G → ℝ} (hb : b ∈ bidPolytope M)
    (hmin : IsMinOn (shmyrevObjective M) (bidPolytope M) b) :
    M.IsShmyrevKKT b :=
  have hp_pos := isMinOn_shmyrevObjective_price_pos hbudget hgood hb hmin
  ⟨hb, hp_pos, isMinOn_shmyrevObjective_bangPerBuck_le hb hp_pos hmin⟩

/-- **Shmyrev optimality equivalence**: when budgets are positive and every good is desired by
some buyer, `b ∈ bidPolytope M` minimizes `shmyrevObjective M` on `bidPolytope M` iff
`M.IsShmyrevKKT b`. -/
theorem isMinOn_shmyrevObjective_iff_isShmyrevKKT {M : LinearFisherMarket I G}
    (hbudget : ∀ i : I, 0 < M.budget i) (hgood : ∀ g : G, ∃ i : I, 0 < M.utility i g)
    {b : I → G → ℝ} :
    (b ∈ bidPolytope M ∧ IsMinOn (shmyrevObjective M) (bidPolytope M) b) ↔
      M.IsShmyrevKKT b :=
  ⟨fun ⟨hb, hmin⟩ => IsMinOn.isShmyrevKKT hbudget hgood hb hmin,
    fun hkkt => ⟨hkkt.mem, hkkt.isMinOn⟩⟩

/-- **Shmyrev KKT implies Fisher market equilibrium** (for unit-supply markets):
if `M.IsShmyrevKKT b` and `∀ g, M.supply g = 1`, then `(fun i g => b i g / shmyrevPrice b g,
shmyrevPrice b)` is a `LinearFisherMarket.IsEquilibrium` of `M`. -/
theorem IsShmyrevKKT.isEquilibrium {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hkkt : M.IsShmyrevKKT b) (hsup : ∀ g : G, M.supply g = 1) :
    M.IsEquilibrium (fun i g => b i g / shmyrevPrice b g) (shmyrevPrice b) := by
  have hclear : ∀ g : G, ∑ i : I, b i g / shmyrevPrice b g = M.supply g := fun g => by
    rw [← Finset.sum_div, ← shmyrevPrice_eq_sum, div_self (hkkt.price_pos g).ne', hsup g]
  have hnn : ∀ i g, 0 ≤ b i g / shmyrevPrice b g := fun i g =>
    div_nonneg (hkkt.mem.1 i g) (hkkt.price_pos g).le
  have hexp : ∀ i : I,
      expenditure (shmyrevPrice b) (fun g => b i g / shmyrevPrice b g) = M.budget i := fun i => by
    simp only [expenditure_eq_sum]
    have hterm : ∀ g : G, shmyrevPrice b g * (b i g / shmyrevPrice b g) = b i g := fun g =>
      mul_div_cancel₀ _ (hkkt.price_pos g).ne'
    rw [Finset.sum_congr rfl fun g _ => hterm g, hkkt.mem.2.1 i]
  refine ⟨fun g => (hkkt.price_pos g).le, fun i => ?_, fun g => (hclear g).le,
    fun g => by simp [hclear g]⟩
  rw [FisherMarket.mem_demandSet, toFisherMarket_utility, toFisherMarket_budget]
  by_cases hns : ∃ g : G, 0 < M.utility i g
  · refine (mem_demandSet_linearUtility_iff (M.utility_nonneg i) (M.budget_nonneg i)
        hkkt.price_pos hns).mpr ⟨hnn i, hexp i, fun g hpos g' => ?_⟩
    have hb_pos : 0 < b i g := by
      by_contra! hle
      have hb0 : b i g = 0 := le_antisymm hle (hkkt.mem.1 i g)
      rw [hb0, zero_div] at hpos
      exact lt_irrefl 0 hpos
    exact hkkt.bangPerBuck_le i g hb_pos g'
  · have hu0 : ∀ g : G, M.utility i g = 0 := fun g =>
      le_antisymm (not_lt.mp fun h => hns ⟨g, h⟩) (M.utility_nonneg i g)
    rw [Market.mem_demandSet]
    refine ⟨⟨hnn i, (hexp i).le⟩, fun b' _ => ?_⟩
    simp [linearUtility_eq_sum, hu0]

/-- **Fisher market equilibrium implies Shmyrev KKT** (for unit-supply markets):
if `M.IsEquilibrium x p` and `∀ g, M.supply g = 1`, then `b i g = p g * x i g` satisfies
`M.IsShmyrevKKT b` and `shmyrevPrice b = p`. -/
theorem IsEquilibrium.isShmyrevKKT {M : LinearFisherMarket I G} {x : I → G → ℝ} {p : G → ℝ}
    (heq : M.IsEquilibrium x p) (hsup : ∀ g : G, M.supply g = 1)
    (hbuyer : ∀ i : I, ∃ g : G, 0 < M.utility i g)
    (hgood : ∀ g : G, ∃ i : I, 0 < M.utility i g) :
    M.IsShmyrevKKT (fun i g => p g * x i g) ∧ shmyrevPrice (fun i g => p g * x i g) = p := by
  obtain ⟨hp_pos, hx_nn, hclear, hexp, hmax⟩ := (isEquilibrium_iff_bangPerBuck hbuyer hgood).mp heq
  have hp_eq : shmyrevPrice (fun i g => p g * x i g) = p := by
    ext g
    simp only [shmyrevPrice, ← Finset.mul_sum, hclear g, hsup g, mul_one]
  refine ⟨⟨⟨fun i g => mul_nonneg (hp_pos g).le (hx_nn i g), fun i => ?_, fun i g hu0 => ?_⟩,
      fun g => by rw [hp_eq]; exact hp_pos g, fun i g hpos g' => ?_⟩, hp_eq⟩
  · simpa only [expenditure_eq_sum] using hexp i
  · by_contra hne
    have hpos : 0 < p g * x i g :=
      lt_of_le_of_ne (mul_nonneg (hp_pos g).le (hx_nn i g)) (Ne.symm hne)
    have hx_pos : 0 < x i g := pos_of_mul_pos_right hpos (hp_pos g).le
    obtain ⟨g', hg'⟩ := hbuyer i
    have hrat := hmax i g hx_pos g'
    simp only [bangPerBuck_eq, hu0, zero_div] at hrat
    have hpos' : 0 < M.utility i g' / p g' := div_pos hg' (hp_pos g')
    linarith
  · rw [hp_eq]
    have hx_pos : 0 < x i g := pos_of_mul_pos_right hpos (hp_pos g).le
    have h := hmax i g hx_pos g'
    rw [bangPerBuck_eq, bangPerBuck_eq] at h
    exact h

/-- **Exact bridge between Shmyrev minimizers and Fisher market equilibria** (unit-supply):
under `M.IsNonDegenerate` and `∀ g, M.supply g = 1`, `b ∈ bidPolytope M` minimizes
`shmyrevObjective M` iff `(fun i g => b i g / shmyrevPrice b g, shmyrevPrice b)` is a
`LinearFisherMarket.IsEquilibrium`. -/
theorem isMinOn_shmyrevObjective_iff_isEquilibrium {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g : G, M.supply g = 1) (b : I → G → ℝ) :
    (b ∈ bidPolytope M ∧ IsMinOn (shmyrevObjective M) (bidPolytope M) b) ↔
      M.IsEquilibrium (fun i g => b i g / shmyrevPrice b g) (shmyrevPrice b) := by
  refine ⟨fun h => ((isMinOn_shmyrevObjective_iff_isShmyrevKKT hnd.budget_pos
      hnd.good_desired).mp h).isEquilibrium hsup,
    fun heq => ?_⟩
  have hkkt := heq.isShmyrevKKT hsup hnd.buyer_nonsatiated hnd.good_desired
  have hb_eq : (fun i g => shmyrevPrice b g * (b i g / shmyrevPrice b g)) = b := by
    ext i g
    exact mul_div_cancel₀ _ (heq.price_pos hnd.good_desired g).ne'
  rw [hb_eq] at hkkt
  exact (isMinOn_shmyrevObjective_iff_isShmyrevKKT hnd.budget_pos hnd.good_desired).mpr hkkt.1

/-- **Inverse equilibrium-to-Shmyrev bridge** (unit-supply): under `M.IsNonDegenerate` and
`∀ g, M.supply g = 1`, `(x, p)` is a `LinearFisherMarket.IsEquilibrium` iff
`b i g = p g * x i g` belongs to `bidPolytope M`, induces `shmyrevPrice b = p`, and minimizes
`shmyrevObjective M` on `bidPolytope M`. -/
theorem isEquilibrium_iff_isMinOn_shmyrevObjective {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g : G, M.supply g = 1)
    (x : I → G → ℝ) (p : G → ℝ) :
    M.IsEquilibrium x p ↔
      shmyrevPrice (fun i g => p g * x i g) = p ∧
        (fun i g => p g * x i g) ∈ bidPolytope M ∧
        IsMinOn (shmyrevObjective M) (bidPolytope M) (fun i g => p g * x i g) := by
  refine ⟨fun heq => ?_, fun ⟨hp_eq, hb, hmin⟩ => ?_⟩
  · have h := heq.isShmyrevKKT hsup hnd.buyer_nonsatiated hnd.good_desired
    exact ⟨h.2, h.1.mem, h.1.isMinOn⟩
  · have heq' := (isMinOn_shmyrevObjective_iff_isEquilibrium hnd hsup
      (fun i g => p g * x i g)).mp ⟨hb, hmin⟩
    have hp_pos : ∀ g, 0 < p g := fun g => hp_eq ▸ (heq'.price_pos hnd.good_desired g)
    rw [hp_eq] at heq'
    have hx_eq : (fun i g => p g * x i g / p g) = x := by
      ext i g
      exact mul_div_cancel_left₀ (x i g) (hp_pos g).ne'
    rw [hx_eq] at heq'
    exact heq'

/-- **General-supply Fisher equilibrium via supply-rescaled Shmyrev minimization**:
for arbitrary positive supplies `M.supply g > 0`, a Shmyrev minimizer `b` of the unit-supply market
with rescaled utilities `M.utility i g * M.supply g` induces an exact equilibrium
`x i g = M.supply g * b i g / shmyrevPrice b g` and `p g = shmyrevPrice b g / M.supply g` of `M`. -/
theorem isEquilibrium_of_isMinOn_shmyrevObjective_mul_supply {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) {b : I → G → ℝ}
    (hb : b ∈ bidPolytope (unitSupply M.budget (fun i g => M.utility i g * M.supply g)
      M.budget_nonneg fun i g => mul_nonneg (M.utility_nonneg i g) (M.supply_nonneg g)))
    (hmin : IsMinOn (shmyrevObjective (unitSupply M.budget (fun i g => M.utility i g * M.supply g)
        M.budget_nonneg fun i g => mul_nonneg (M.utility_nonneg i g) (M.supply_nonneg g)))
      (bidPolytope (unitSupply M.budget (fun i g => M.utility i g * M.supply g)
        M.budget_nonneg fun i g => mul_nonneg (M.utility_nonneg i g) (M.supply_nonneg g))) b) :
    M.IsEquilibrium
      (fun i g => M.supply g * b i g / shmyrevPrice b g)
      (fun g => shmyrevPrice b g / M.supply g) := by
  let M' : LinearFisherMarket I G := unitSupply M.budget (fun i g => M.utility i g * M.supply g)
    M.budget_nonneg fun i g => mul_nonneg (M.utility_nonneg i g) (M.supply_nonneg g)
  have hnd' : M'.IsNonDegenerate :=
    ⟨fun i => by rw [unitSupply_budget]; exact hnd.budget_pos i,
     fun g => by rw [unitSupply_supply]; exact one_pos,
     fun i => let ⟨g, hg⟩ := hnd.buyer_nonsatiated i
       ⟨g, by rw [unitSupply_utility]; exact mul_pos hg (hnd.supply_pos g)⟩,
     fun g => let ⟨i, hi⟩ := hnd.good_desired g
       ⟨i, by rw [unitSupply_utility]; exact mul_pos hi (hnd.supply_pos g)⟩⟩
  have heq' := (isMinOn_shmyrevObjective_iff_isEquilibrium hnd'
    (fun g => unitSupply_supply _ _ _ _ g) b).mp ⟨hb, hmin⟩
  obtain ⟨hp'_pos, hx'_nn, hx'_clear, hx'_exp, hx'_max⟩ :=
    (isEquilibrium_iff_bangPerBuck hnd'.buyer_nonsatiated hnd'.good_desired).mp heq'
  refine (isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).mpr
    ⟨fun g => div_pos (hp'_pos g) (hnd.supply_pos g),
      fun i g => div_nonneg (mul_nonneg (hnd.supply_pos g).le (hb.1 i g)) (hp'_pos g).le,
      fun g => ?_, fun i => ?_, fun i g hpos g' => ?_⟩
  · have h := hx'_clear g
    simp only [M', unitSupply_supply] at h
    calc ∑ i : I, M.supply g * b i g / shmyrevPrice b g
        = M.supply g * ∑ i : I, b i g / shmyrevPrice b g := by
          simp only [mul_div_assoc, ← Finset.mul_sum]
      _ = M.supply g * 1 := by rw [h]
      _ = M.supply g := mul_one _
  · have h := hx'_exp i
    simp only [M', unitSupply_budget, expenditure_eq_sum] at h ⊢
    refine (Finset.sum_congr rfl fun g _ => ?_).trans h
    have hs := (hnd.supply_pos g).ne'
    have hp := (hp'_pos g).ne'
    field_simp
  · have hb_pos : 0 < b i g := by
      by_contra! hle
      have hb0 : b i g = 0 := le_antisymm hle (hb.1 i g)
      rw [hb0, mul_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hpos' : 0 < b i g / shmyrevPrice b g := div_pos hb_pos (hp'_pos g)
    have hmax' := hx'_max i g hpos' g'
    simp only [bangPerBuck_eq, M', unitSupply_utility] at hmax' ⊢
    have hs := (hnd.supply_pos g).ne'
    have hs' := (hnd.supply_pos g').ne'
    have hp := (hp'_pos g).ne'
    have hp' := (hp'_pos g').ne'
    have hlhs : M.utility i g' / (shmyrevPrice b g' / M.supply g') =
        M.utility i g' * M.supply g' / shmyrevPrice b g' := by
      field_simp [hs', hp']
    have hrhs : M.utility i g / (shmyrevPrice b g / M.supply g) =
        M.utility i g * M.supply g / shmyrevPrice b g := by
      field_simp [hs, hp]
    rw [hlhs, hrhs]
    exact hmax'

end ShmyrevEquivalence

/-! ### Proportional response dynamics and KL mirror descent equivalence -/

section ProportionalResponse

variable {I G : Type*} [Fintype I] [Fintype G]

/-- **Proportional response update** ([Zhang2011]; [BirnbaumDevanurXiao2011]):
`b' i g = M.budget i * (M.utility i g * b i g / p g) / ∑ h, M.utility i h * b i h / p h`
where `p g = ∑ k, b k g`, falling back to `b i g` on the zero-response boundary
`∑ h, M.utility i h * b i h / p h = 0` so `bidPolytope M` remains invariant everywhere. -/
noncomputable def proportionalResponseStep (M : LinearFisherMarket I G)
    (b : I → G → ℝ) (i : I) (g : G) : ℝ :=
  open Classical in
  let p := shmyrevPrice b
  let w : G → ℝ := fun h => M.utility i h * b i h / p h
  if ∑ h : G, w h = 0 then b i g else M.budget i * w g / ∑ h : G, w h

/-- Iterates of proportional response dynamics starting from `b₀`. -/
noncomputable def proportionalResponse (M : LinearFisherMarket I G)
    (b₀ : I → G → ℝ) : ℕ → I → G → ℝ
  | 0 => b₀
  | t + 1 => proportionalResponseStep M (proportionalResponse M b₀ t)

@[simp] theorem proportionalResponse_zero (M : LinearFisherMarket I G) (b₀ : I → G → ℝ) :
    proportionalResponse M b₀ 0 = b₀ := by
  rw [proportionalResponse]

@[simp] theorem proportionalResponse_succ (M : LinearFisherMarket I G) (b₀ : I → G → ℝ) (t : ℕ) :
    proportionalResponse M b₀ (t + 1) =
      proportionalResponseStep M (proportionalResponse M b₀ t) := by
  rw [proportionalResponse]

/-- Explicit closed form of `proportionalResponseStep` when buyer `i`'s total utility-weighted
bang-per-buck is strictly positive. -/
theorem proportionalResponseStep_apply_of_pos {M : LinearFisherMarket I G} {b : I → G → ℝ}
    {i : I} (g : G)
    (hZ : 0 < ∑ h : G, M.utility i h * b i h / shmyrevPrice b h) :
    proportionalResponseStep M b i g =
      M.budget i * (M.utility i g * b i g / shmyrevPrice b g) /
        ∑ h : G, M.utility i h * b i h / shmyrevPrice b h := by
  classical
  dsimp only [proportionalResponseStep]
  rw [ite_eq_right hZ.ne']

/-- Zero-response boundary fallback of `proportionalResponseStep`: when buyer `i`'s total
utility-weighted bang-per-buck vanishes, `proportionalResponseStep M b i` stays at `b i`. -/
theorem proportionalResponseStep_apply_of_sum_eq_zero {M : LinearFisherMarket I G}
    {b : I → G → ℝ} {i : I} (g : G)
    (hZ : ∑ h : G, M.utility i h * b i h / shmyrevPrice b h = 0) :
    proportionalResponseStep M b i g = b i g := by
  classical
  dsimp only [proportionalResponseStep]
  exact ite_eq_left hZ

/-- `proportionalResponseStep M` maps `bidPolytope M` into `bidPolytope M`. -/
theorem proportionalResponseStep_mem_bidPolytope {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hb : b ∈ bidPolytope M) :
    proportionalResponseStep M b ∈ bidPolytope M := by
  classical
  refine ⟨fun i g => ?_, fun i => ?_, fun i g hu => ?_⟩
  · dsimp only [proportionalResponseStep]
    split_ifs
    · exact hb.1 i g
    · have hp : ∀ h, 0 ≤ shmyrevPrice b h := fun h => shmyrevPrice_nonneg hb.1 h
      have hw : ∀ h, 0 ≤ M.utility i h * b i h / shmyrevPrice b h := fun h =>
        div_nonneg (mul_nonneg (M.utility_nonneg i h) (hb.1 i h)) (hp h)
      exact div_nonneg (mul_nonneg (M.budget_nonneg i) (hw g)) (Finset.sum_nonneg fun h _ => hw h)
  · dsimp only [proportionalResponseStep]
    split_ifs with hZ
    · exact hb.2.1 i
    · simp only [← Finset.sum_div, ← Finset.mul_sum]
      rw [mul_div_assoc, div_self hZ, mul_one]
  · dsimp only [proportionalResponseStep]
    split_ifs
    · exact hb.2.2 i g hu
    · simp [hu]

/-- On `bidPolytope M`, `proportionalResponseStep` preserves exact coordinate positivity
(`0 < b' i g ↔ 0 < b i g`), hence preserves exact bid support. -/
theorem proportionalResponseStep_pos_iff {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (i : I) (g : G) :
    0 < proportionalResponseStep M b i g ↔ 0 < b i g := by
  classical
  dsimp only [proportionalResponseStep]
  split_ifs with hZ
  · exact Iff.rfl
  · have hp_nn : ∀ h, 0 ≤ shmyrevPrice b h := fun h => shmyrevPrice_nonneg hb.1 h
    have hw_nn : ∀ h, 0 ≤ M.utility i h * b i h / shmyrevPrice b h := fun h =>
      div_nonneg (mul_nonneg (M.utility_nonneg i h) (hb.1 i h)) (hp_nn h)
    have hZ_pos : 0 < ∑ h : G, M.utility i h * b i h / shmyrevPrice b h :=
      lt_of_le_of_ne (Finset.sum_nonneg fun h _ => hw_nn h) (Ne.symm hZ)
    refine ⟨fun hpos => ?_, fun hbg => ?_⟩
    · by_contra! hle
      have hb0 : b i g = 0 := le_antisymm hle (hb.1 i g)
      simp only [hb0, mul_zero, zero_div, zero_div] at hpos
      exact lt_irrefl 0 hpos
    · have hu_pos : 0 < M.utility i g := lt_of_le_of_ne (M.utility_nonneg i g) fun h0 => by
        linarith [hb.2.2 i g h0.symm]
      have hp_pos : 0 < shmyrevPrice b g :=
        hbg.trans_le (Finset.single_le_sum (fun k _ => hb.1 k g) (Finset.mem_univ i))
      have hm_pos : 0 < M.budget i :=
        hbg.trans_le ((Finset.single_le_sum (fun h _ => hb.1 i h) (Finset.mem_univ g)).trans_eq
          (hb.2.1 i))
      exact div_pos (mul_pos hm_pos (div_pos (mul_pos hu_pos hbg) hp_pos)) hZ_pos

theorem proportionalResponse_mem_bidPolytope {M : LinearFisherMarket I G} {b₀ : I → G → ℝ}
    (hb₀ : b₀ ∈ bidPolytope M) : ∀ t : ℕ, proportionalResponse M b₀ t ∈ bidPolytope M
  | 0 => hb₀
  | t + 1 => proportionalResponseStep_mem_bidPolytope
      (proportionalResponse_mem_bidPolytope hb₀ t)

theorem proportionalResponse_pos_iff {M : LinearFisherMarket I G} {b₀ : I → G → ℝ}
    (hb₀ : b₀ ∈ bidPolytope M) (t : ℕ) (i : I) (g : G) :
    0 < proportionalResponse M b₀ t i g ↔ 0 < b₀ i g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [proportionalResponse_succ,
      proportionalResponseStep_pos_iff (proportionalResponse_mem_bidPolytope hb₀ t), ih]

/-- Every Shmyrev KKT bid profile (and hence every Fisher equilibrium bid profile under positive
budgets) is a fixed point of proportional response dynamics. -/
theorem IsShmyrevKKT.proportionalResponseStep_eq {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hkkt : M.IsShmyrevKKT b) (hbudget : ∀ i : I, 0 < M.budget i) :
    proportionalResponseStep M b = b := by
  ext i g
  obtain ⟨g₀, -, hg₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (f := fun h => b i h)
    (by rw [hkkt.mem.2.1 i]; exact hbudget i)
  have hu₀ : 0 < M.utility i g₀ := lt_of_le_of_ne (M.utility_nonneg i g₀) fun h0 => by
    linarith [hkkt.mem.2.2 i g₀ h0.symm]
  set p := shmyrevPrice b
  set R := M.utility i g₀ / p g₀
  have hR : 0 < R := div_pos hu₀ (hkkt.price_pos g₀)
  have hw_eq : ∀ h : G, M.utility i h * b i h / p h = R * b i h := fun h => by
    rcases (hkkt.mem.1 i h).eq_or_lt with hb0 | hbh
    · simp [← hb0]
    · have hrat := le_antisymm (hkkt.bangPerBuck_le i g₀ hg₀ h) (hkkt.bangPerBuck_le i h hbh g₀)
      calc M.utility i h * b i h / p h = (M.utility i h / p h) * b i h := by ring
        _ = R * b i h := by rw [hrat]
  have hZ : ∑ h : G, M.utility i h * b i h / p h = R * M.budget i := by
    rw [Finset.sum_congr rfl fun h _ => hw_eq h, ← Finset.mul_sum, hkkt.mem.2.1 i]
  have hZ_pos : 0 < ∑ h : G, M.utility i h * b i h / p h := by
    rw [hZ]
    exact mul_pos hR (hbudget i)
  rw [proportionalResponseStep_apply_of_pos g hZ_pos, hw_eq g, hZ]
  field_simp [hR.ne', (hbudget i).ne']

/-- Generalized (unnormalized) Kullback–Leibler divergence on buyer-good bid matrices:
`∑ i, ∑ g, (b' i g * log (b' i g / b i g) - b' i g + b i g)`. When `b'` and `b` have matching
row sums (as on `bidPolytope M`), this equals `∑ i, ∑ g, b' i g * log (b' i g / b i g)`. -/
noncomputable def bidKL (b' b : I → G → ℝ) : ℝ :=
  ∑ i : I, ∑ g : G, (b' i g * Real.log (b' i g / b i g) - b' i g + b i g)

theorem bidKL_eq (b' b : I → G → ℝ) :
    bidKL b' b = ∑ i : I, ∑ g : G, (b' i g * Real.log (b' i g / b i g) - b' i g + b i g) := by
  unfold bidKL
  rfl

theorem bidKL_eq_sum_mul_log_div {b' b : I → G → ℝ}
    (hsum : ∀ i : I, ∑ g : G, b' i g = ∑ g : G, b i g) :
    bidKL b' b = ∑ i : I, ∑ g : G, b' i g * Real.log (b' i g / b i g) := by
  simp only [bidKL]
  have hsub : ∀ i : I,
      ∑ g : G, (b' i g * Real.log (b' i g / b i g) - (b' i g - b i g)) =
        ∑ g : G, b' i g * Real.log (b' i g / b i g) := fun i => by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum i, sub_self, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hre : ∀ g : G, b' i g * Real.log (b' i g / b i g) - b' i g + b i g =
      b' i g * Real.log (b' i g / b i g) - (b' i g - b i g) := fun g => by ring
  rw [Finset.sum_congr rfl fun g _ => hre g, hsub i]

theorem bidKL_nonneg {b' b : I → G → ℝ}
    (hb' : ∀ i g, 0 ≤ b' i g) (hb : ∀ i g, 0 ≤ b i g)
    (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) :
    0 ≤ bidKL b' b := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => ?_
  rcases (hb' i g).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, sub_zero, zero_add]
    exact hb i g
  · have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos (hsupp i g hpos))
    rw [inv_div] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at hmul
    linarith

/-- Embed a bid matrix `b : I → G → ℝ` into `EuclideanSpace ℝ (I × G)`. -/
noncomputable def toBidSpace (b : I → G → ℝ) : EuclideanSpace ℝ (I × G) :=
  WithLp.toLp 2 fun p : I × G => b p.1 p.2

omit [Fintype I] [Fintype G] in
theorem toBidSpace_apply (b : I → G → ℝ) (p : I × G) :
    toBidSpace b p = b p.1 p.2 := by
  dsimp only [toBidSpace]
  simp only [WithLp.ofLp_toLp]

/-- Project a vector in `EuclideanSpace ℝ (I × G)` back to a bid matrix `I → G → ℝ`. -/
def ofBidSpace (v : EuclideanSpace ℝ (I × G)) (i : I) (g : G) : ℝ :=
  v.ofLp (i, g)

omit [Fintype I] [Fintype G] in
theorem ofBidSpace_apply (v : EuclideanSpace ℝ (I × G)) (i : I) (g : G) :
    ofBidSpace v i g = v (i, g) := by
  unfold ofBidSpace
  rfl

omit [Fintype I] [Fintype G] in
@[simp] theorem ofBidSpace_toBidSpace (b : I → G → ℝ) :
    ofBidSpace (toBidSpace b) = b := by
  ext i g
  simp only [ofBidSpace, toBidSpace, WithLp.ofLp_toLp]

omit [Fintype I] [Fintype G] in
@[simp] theorem toBidSpace_ofBidSpace (v : EuclideanSpace ℝ (I × G)) :
    toBidSpace (ofBidSpace v) = v := by
  ext p
  simp only [toBidSpace, ofBidSpace, WithLp.ofLp_toLp]

private theorem inner_toBidSpace (u v : I → G → ℝ) :
    ⟪toBidSpace u, toBidSpace v⟫ = ∑ i : I, ∑ g : G, u i g * v i g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, toBidSpace, WithLp.ofLp_toLp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
  ring

omit [Fintype I] [Fintype G] in
private theorem toBidSpace_sub (u v : I → G → ℝ) :
    toBidSpace (fun i g => u i g - v i g) = toBidSpace u - toBidSpace v := by
  ext p
  simp only [toBidSpace, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp]

/-- Negative entropy generator `ψ(v) = ∑ p, v p * log (v p)` on `EuclideanSpace ℝ (I × G)`. -/
noncomputable def bidNegEntropy (v : EuclideanSpace ℝ (I × G)) : ℝ :=
  ∑ p : I × G, v p * Real.log (v p)

theorem bidNegEntropy_eq (v : EuclideanSpace ℝ (I × G)) :
    bidNegEntropy v = ∑ p : I × G, v p * Real.log (v p) := by
  unfold bidNegEntropy
  rfl

/-- Gradient map `∇ψ(v)_p = log (v p) + 1` of `bidNegEntropy` on `EuclideanSpace ℝ (I × G)`. -/
noncomputable def bidNegEntropyGrad (v : EuclideanSpace ℝ (I × G)) :
    EuclideanSpace ℝ (I × G) :=
  WithLp.toLp 2 fun p : I × G => Real.log (v p) + 1

omit [Fintype I] [Fintype G] in
theorem bidNegEntropyGrad_apply (v : EuclideanSpace ℝ (I × G)) (p : I × G) :
    bidNegEntropyGrad v p = Real.log (v p) + 1 := by
  dsimp only [bidNegEntropyGrad]
  simp only [WithLp.ofLp_toLp]

private noncomputable def shmyrevObjectiveEuc (M : LinearFisherMarket I G)
    (v : EuclideanSpace ℝ (I × G)) : ℝ :=
  shmyrevObjective M (ofBidSpace v)

/-- Formal gradient `1 + log (p g) - log (M.utility i g)` of Shmyrev's objective on
`EuclideanSpace ℝ (I × G)`. -/
noncomputable def shmyrevGradEuc (M : LinearFisherMarket I G)
    (v : EuclideanSpace ℝ (I × G)) : EuclideanSpace ℝ (I × G) :=
  WithLp.toLp 2 fun p : I × G =>
    1 + Real.log (shmyrevPrice (ofBidSpace v) p.2) - Real.log (M.utility p.1 p.2)

omit [Fintype G] in
theorem shmyrevGradEuc_apply (M : LinearFisherMarket I G)
    (v : EuclideanSpace ℝ (I × G)) (p : I × G) :
    shmyrevGradEuc M v p =
      1 + Real.log (shmyrevPrice (ofBidSpace v) p.2) - Real.log (M.utility p.1 p.2) := by
  dsimp only [shmyrevGradEuc]
  simp only [WithLp.ofLp_toLp]

/-- The Bregman divergence of `(bidNegEntropy, bidNegEntropyGrad)` agrees identically with
`bidKL` whenever `supp(b') ⊆ supp(b)`. -/
theorem bregmanDiv_bidNegEntropy_eq_bidKL {b' b : I → G → ℝ}
    (hb' : ∀ i g, 0 ≤ b' i g) (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) :
    bregmanDiv bidNegEntropy bidNegEntropyGrad (toBidSpace b') (toBidSpace b) = bidKL b' b := by
  have hgrad : bidNegEntropyGrad (toBidSpace b) =
      toBidSpace fun i g => Real.log (b i g) + 1 := by
    ext p
    simp only [bidNegEntropyGrad, toBidSpace, WithLp.ofLp_toLp]
  rw [bregmanDiv, hgrad, ← toBidSpace_sub, inner_toBidSpace]
  simp only [bidNegEntropy, toBidSpace, WithLp.ofLp_toLp, Fintype.sum_prod_type]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rcases (hb' i g).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, zero_sub, sub_zero, zero_add]
    ring
  · rw [Real.log_div hpos.ne' (hsupp i g hpos).ne']
    ring

private theorem isOMDStep_buyer_sum_eq_zero {M : LinearFisherMarket I G} {b u_b : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hu : u_b ∈ bidPolytope M)
    (hsupp_u : ∀ i g, b i g = 0 → u_b i g = 0) (i : I) :
    ∑ g : G, ((1 + Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) +
        ((Real.log (proportionalResponseStep M b i g) + 1) - (Real.log (b i g) + 1))) *
      (u_b i g - proportionalResponseStep M b i g) = 0 := by
  set b' := proportionalResponseStep M b
  have hb' : b' ∈ bidPolytope M := proportionalResponseStep_mem_bidPolytope hb
  set p := shmyrevPrice b
  set Z := ∑ h : G, M.utility i h * b i h / p h
  have hp_nn : ∀ h, 0 ≤ p h := fun h => shmyrevPrice_nonneg hb.1 h
  have hw_nn : ∀ h, 0 ≤ M.utility i h * b i h / p h := fun h =>
    div_nonneg (mul_nonneg (M.utility_nonneg i h) (hb.1 i h)) (hp_nn h)
  have hb'0_of : ∀ g, b i g = 0 → b' i g = 0 := fun g hb0 => by
    by_contra hne
    linarith [(proportionalResponseStep_pos_iff hb i g).mp
      (lt_of_le_of_ne (hb'.1 i g) (Ne.symm hne))]
  by_cases hZ0 : Z = 0
  · refine Finset.sum_eq_zero fun g _ => ?_
    have hb0 : b i g = 0 := by
      by_contra hne
      have hbg : 0 < b i g := lt_of_le_of_ne (hb.1 i g) (Ne.symm hne)
      have hug : 0 < M.utility i g := lt_of_le_of_ne (M.utility_nonneg i g) fun h0 => by
        linarith [hb.2.2 i g h0.symm]
      have hpg : 0 < p g :=
        hbg.trans_le (Finset.single_le_sum (fun k _ => hb.1 k g) (Finset.mem_univ i))
      have hw_pos : 0 < M.utility i g * b i g / p g := div_pos (mul_pos hug hbg) hpg
      linarith [hw_pos.trans_le (Finset.single_le_sum (fun h _ => hw_nn h) (Finset.mem_univ g))]
    simp [hsupp_u i g hb0, hb'0_of g hb0]
  · have hZ_pos : 0 < Z := lt_of_le_of_ne (Finset.sum_nonneg fun h _ => hw_nn h) (Ne.symm hZ0)
    by_cases hm0 : M.budget i = 0
    · refine Finset.sum_eq_zero fun g _ => ?_
      have hb0 : b i g = 0 := le_antisymm
        ((Finset.single_le_sum (fun h _ => hb.1 i h) (Finset.mem_univ g)).trans
          (by linarith [hb.2.1 i])) (hb.1 i g)
      simp [hsupp_u i g hb0, hb'0_of g hb0]
    · have hm_pos : 0 < M.budget i := lt_of_le_of_ne (M.budget_nonneg i) (Ne.symm hm0)
      have hconst : ∀ g : G,
          ((1 + Real.log (p g) - Real.log (M.utility i g)) +
            ((Real.log (b' i g) + 1) - (Real.log (b i g) + 1))) * (u_b i g - b' i g) =
          (1 + Real.log (M.budget i / Z)) * (u_b i g - b' i g) := by
        intro g
        rcases (hb.1 i g).eq_or_lt with hb0 | hbg
        · simp [hsupp_u i g hb0.symm, hb'0_of g hb0.symm]
        · have hug : 0 < M.utility i g := lt_of_le_of_ne (M.utility_nonneg i g) fun h0 => by
            linarith [hb.2.2 i g h0.symm]
          have hpg : 0 < p g :=
            hbg.trans_le (Finset.single_le_sum (fun k _ => hb.1 k g) (Finset.mem_univ i))
          have hb'eq : b' i g = M.budget i * (M.utility i g * b i g / p g) / Z :=
            proportionalResponseStep_apply_of_pos g hZ_pos
          have hlog_eq : Real.log (b' i g) =
              Real.log (M.budget i / Z) + Real.log (M.utility i g) + Real.log (b i g) -
                Real.log (p g) := by
            rw [hb'eq]
            have hdiv : M.budget i * (M.utility i g * b i g / p g) / Z =
                (M.budget i / Z) * M.utility i g * b i g / p g := by ring
            rw [hdiv, Real.log_div (by positivity) hpg.ne', Real.log_mul (by positivity) hbg.ne',
              Real.log_mul (div_pos hm_pos hZ_pos).ne' hug.ne']
          rw [hlog_eq]
          ring
      rw [Finset.sum_congr rfl fun g _ => hconst g, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hu.2.1 i, hb'.2.1 i, sub_self, mul_zero]

/-- **Proportional response is a unit-step KL mirror descent update** ([BirnbaumDevanurXiao2011]):
on the support-compatible face `{v | ofBidSpace v ∈ bidPolytope M ∧ ∀ i g, b i g = 0 →
ofBidSpace v i g = 0}`, `proportionalResponseStep M b` satisfies `IsOMDStep` with step size
`η = 1` and mirror gradient `bidNegEntropyGrad`. -/
theorem isOMDStep_proportionalResponseStep {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hb : b ∈ bidPolytope M) :
    IsOMDStep
      {v : EuclideanSpace ℝ (I × G) |
        ofBidSpace v ∈ bidPolytope M ∧ ∀ i g, b i g = 0 → ofBidSpace v i g = 0}
      bidNegEntropyGrad 1 (shmyrevGradEuc M (toBidSpace b))
      (toBidSpace b) (toBidSpace (proportionalResponseStep M b)) := by
  classical
  set b' := proportionalResponseStep M b
  have hb' : b' ∈ bidPolytope M := proportionalResponseStep_mem_bidPolytope hb
  refine ⟨⟨by simpa only [ofBidSpace_toBidSpace] using hb', fun i g h0 => ?_⟩, fun u hu => ?_⟩
  · simp only [ofBidSpace_toBidSpace]
    by_contra hne
    have hpos : 0 < b' i g := lt_of_le_of_ne (hb'.1 i g) (Ne.symm hne)
    linarith [(proportionalResponseStep_pos_iff hb i g).mp hpos]
  · set u_b := ofBidSpace u
    have hu_eq : u = toBidSpace u_b := (toBidSpace_ofBidSpace u).symm
    have hgradΦ : shmyrevGradEuc M (toBidSpace b) =
        toBidSpace fun i g => 1 + Real.log (shmyrevPrice b g) - Real.log (M.utility i g) := by
      ext p
      simp only [shmyrevGradEuc, ofBidSpace_toBidSpace]
      simp only [toBidSpace, WithLp.ofLp_toLp]
    have hgradψ : bidNegEntropyGrad (toBidSpace b') - bidNegEntropyGrad (toBidSpace b) =
        toBidSpace fun i g =>
          (Real.log (b' i g) + 1) - (Real.log (b i g) + 1) := by
      ext p
      simp only [bidNegEntropyGrad, toBidSpace, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp]
    rw [one_smul, hgradΦ, hgradψ, hu_eq, ← toBidSpace_sub]
    have hadd :
        toBidSpace (fun i g => 1 + Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) +
            toBidSpace (fun i g => (Real.log (b' i g) + 1) - (Real.log (b i g) + 1)) =
          toBidSpace fun i g =>
            (1 + Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) +
              ((Real.log (b' i g) + 1) - (Real.log (b i g) + 1)) := by
      ext p
      simp only [toBidSpace, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp]
    rw [hadd, inner_toBidSpace]
    exact le_of_eq (Eq.symm (Finset.sum_eq_zero fun i _ =>
      isOMDStep_buyer_sum_eq_zero hb hu.1 hu.2 i))

/-- On the full bid polytope `{v | ofBidSpace v ∈ bidPolytope M}`, every positive-support iterate
satisfies `IsOMDStep` at unit step size. -/
theorem isOMDStep_proportionalResponseStep_of_pos {M : LinearFisherMarket I G} {b : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hpos : ∀ i g, 0 < M.utility i g → 0 < b i g) :
    IsOMDStep {v : EuclideanSpace ℝ (I × G) | ofBidSpace v ∈ bidPolytope M}
      bidNegEntropyGrad 1 (shmyrevGradEuc M (toBidSpace b))
      (toBidSpace b) (toBidSpace (proportionalResponseStep M b)) := by
  have hbase := isOMDStep_proportionalResponseStep hb
  refine ⟨hbase.1.1, fun u hu => hbase.2 u ⟨hu, fun i g hb0 => ?_⟩⟩
  have hu0 : M.utility i g = 0 := by
    by_contra hne
    have hupos : 0 < M.utility i g := lt_of_le_of_ne (M.utility_nonneg i g) (Ne.symm hne)
    linarith [hpos i g hupos]
  exact hu.2.2 i g hu0

/-- **Variational characterization of proportional response**: among all support-compatible bids
`b' ∈ bidPolytope M` (`supp(b') ⊆ supp(b)`), `proportionalResponseStep M b` minimizes the
KL-regularized linearized objective `⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b'⟫ +
bidKL b' b`. -/
theorem proportionalResponseStep_isMinOn_kl {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M)
    (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) :
    ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace (proportionalResponseStep M b)⟫ +
        bidKL (proportionalResponseStep M b) b ≤
      ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b'⟫ + bidKL b' b := by
  set bPR := proportionalResponseStep M b
  have hbPR : bPR ∈ bidPolytope M := proportionalResponseStep_mem_bidPolytope hb
  have hsupp_PR : ∀ i g, 0 < bPR i g → 0 < b i g := fun i g h =>
    (proportionalResponseStep_pos_iff hb i g).mp h
  have hOMD := isOMDStep_proportionalResponseStep hb
  have hu_mem : toBidSpace b' ∈
      {v : EuclideanSpace ℝ (I × G) |
        ofBidSpace v ∈ bidPolytope M ∧ ∀ i g, b i g = 0 → ofBidSpace v i g = 0} := by
    refine ⟨by simpa only [ofBidSpace_toBidSpace] using hb', fun i g h0 => ?_⟩
    simp only [ofBidSpace_toBidSpace]
    by_contra hne
    linarith [hsupp i g (lt_of_le_of_ne (hb'.1 i g) (Ne.symm hne))]
  have hopt := hOMD.2 (toBidSpace b') hu_mem
  rw [one_smul, inner_add_left, inner_sub_left] at hopt
  have h3 := bregmanDiv_three_point bidNegEntropy bidNegEntropyGrad
    (toBidSpace b') (toBidSpace bPR) (toBidSpace b)
  rw [inner_sub_left] at h3
  rw [bregmanDiv_bidNegEntropy_eq_bidKL hb'.1
    (fun i g h => (proportionalResponseStep_pos_iff hb i g).mpr (hsupp i g h)),
    bregmanDiv_bidNegEntropy_eq_bidKL hbPR.1 hsupp_PR,
    bregmanDiv_bidNegEntropy_eq_bidKL hb'.1 hsupp] at h3
  have hKL_nn : 0 ≤ bidKL b' bPR :=
    bidKL_nonneg hb'.1 hbPR.1
      fun i g h => (proportionalResponseStep_pos_iff hb i g).mpr (hsupp i g h)
  have hsub : ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b' - toBidSpace bPR⟫ =
      ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b'⟫ -
        ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace bPR⟫ := inner_sub_right ..
  linarith

end ProportionalResponse

/-! ### Relative smoothness and Birnbaum–Devanur–Xiao O(1/T) convergence -/

section Convergence

variable {I G : Type*} [Fintype I] [Fintype G]

private theorem shmyrevGradEuc_inner_eq {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M) :
    ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b' - toBidSpace b⟫ =
      ∑ g : G, (shmyrevPrice b' g - shmyrevPrice b g) * Real.log (shmyrevPrice b g) -
        (∑ i : I, ∑ g : G, b' i g * Real.log (M.utility i g) -
          ∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g)) := by
  have hgrad : shmyrevGradEuc M (toBidSpace b) =
      toBidSpace fun i g => 1 + Real.log (shmyrevPrice b g) - Real.log (M.utility i g) := by
    ext p
    simp only [shmyrevGradEuc, ofBidSpace_toBidSpace]
    simp only [toBidSpace, WithLp.ofLp_toLp]
  rw [hgrad, ← toBidSpace_sub, inner_toBidSpace]
  have hbudget_diff : ∑ i : I, ∑ g : G, (b' i g - b i g) = 0 := by
    simp only [Finset.sum_sub_distrib, hb'.2.1, hb.2.1, sub_self, Finset.sum_const_zero]
  have hlogp_swap :
      ∑ i : I, ∑ g : G, Real.log (shmyrevPrice b g) * (b' i g - b i g) =
        ∑ g : G, (shmyrevPrice b' g - shmyrevPrice b g) * Real.log (shmyrevPrice b g) := by
    sum_ring [shmyrevPrice]
  have hexpand :
      ∑ i : I, ∑ g : G,
          (1 + Real.log (shmyrevPrice b g) - Real.log (M.utility i g)) * (b' i g - b i g) =
        (∑ i : I, ∑ g : G, (b' i g - b i g)) +
          (∑ i : I, ∑ g : G, Real.log (shmyrevPrice b g) * (b' i g - b i g)) -
          (∑ i : I, ∑ g : G, b' i g * Real.log (M.utility i g) -
            ∑ i : I, ∑ g : G, b i g * Real.log (M.utility i g)) := by
    sum_ring
  rw [hexpand, hbudget_diff, zero_add, hlogp_swap]

/-- **Exact Bregman residual of Shmyrev's objective**: for `b, b' ∈ bidPolytope M` with
`supp(b') ⊆ supp(b)`, the first-order Taylor remainder of `shmyrevObjective M` equals the
price-level KL divergence `∑ g, shmyrevPrice b' g * log (shmyrevPrice b' g / shmyrevPrice b g)`. -/
theorem shmyrevObjective_bregmanDiv_eq {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M)
    (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) :
    shmyrevObjective M b' -
        (shmyrevObjective M b +
          ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b' - toBidSpace b⟫) =
      ∑ g : G, shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) := by
  rw [shmyrevGradEuc_inner_eq hb hb']
  have hprice := sum_price_mul_log_sub_eq_kl hb'.1 fun g hp'pos => by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ)
      (f := fun i => b' i g) hp'pos
    exact (hsupp i₀ g hi₀).trans_le
      (Finset.single_le_sum (fun i _ => hb.1 i g) (Finset.mem_univ i₀))
  simp only [shmyrevObjective]
  linarith

/-- **First-order convexity of Shmyrev's objective**:
`Φ(b) + ⟪∇Φ(b), b' - b⟫ ≤ Φ(b')` for `b, b' ∈ bidPolytope M` with `supp(b') ⊆ supp(b)`. -/
theorem shmyrevObjective_convex_firstOrder {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M)
    (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) :
    shmyrevObjective M b + ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b' - toBidSpace b⟫ ≤
      shmyrevObjective M b' := by
  have heq := shmyrevObjective_bregmanDiv_eq hb hb' hsupp
  have hkl := sum_price_sub_le_kl hb hb' fun g hp'pos => by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ)
      (f := fun i => b' i g) hp'pos
    exact (hsupp i₀ g hi₀).trans_le
      (Finset.single_le_sum (fun i _ => hb.1 i g) (Finset.mem_univ i₀))
  linarith

private theorem logSum_shmyrevPrice_le {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M)
    (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) (g : G) :
    shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) ≤
      ∑ i : I, b' i g * Real.log (b' i g / b i g) := by
  rcases (shmyrevPrice_nonneg hb'.1 g).eq_or_lt with hp'0 | hp'pos
  · have hb'0 : ∀ i : I, b' i g = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hb'.1 k g).mp hp'0.symm i (Finset.mem_univ i)
    simp [← hp'0, hb'0]
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ)
      (f := fun i => b' i g) hp'pos
    have hp_pos : 0 < shmyrevPrice b g :=
      (hsupp i₀ g hi₀).trans_le
        (Finset.single_le_sum (fun i _ => hb.1 i g) (Finset.mem_univ i₀))
    have hterm : ∀ i : I,
        b' i g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) +
            (b' i g - shmyrevPrice b' g * (b i g / shmyrevPrice b g)) ≤
          b' i g * Real.log (b' i g / b i g) := by
      intro i
      rcases (hb'.1 i g).eq_or_lt with hb'0 | hb'pos
      · rw [← hb'0, zero_mul, zero_mul, zero_add, zero_sub]
        have hnn : 0 ≤ shmyrevPrice b' g * (b i g / shmyrevPrice b g) :=
          mul_nonneg hp'pos.le (div_nonneg (hb.1 i g) hp_pos.le)
        linarith
      · have hbi_pos : 0 < b i g := hsupp i g hb'pos
        have hratio_pos : 0 < (b' i g / shmyrevPrice b' g) / (b i g / shmyrevPrice b g) :=
          div_pos (div_pos hb'pos hp'pos) (div_pos hbi_pos hp_pos)
        have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
        rw [inv_div] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hb'pos.le
        have hid1 :
            b' i g * (1 - (b i g / shmyrevPrice b g) / (b' i g / shmyrevPrice b' g)) =
              b' i g - shmyrevPrice b' g * (b i g / shmyrevPrice b g) := by
          field_simp [hb'pos.ne', hp'pos.ne', hp_pos.ne']
        have hid2 :
            b' i g * Real.log ((b' i g / shmyrevPrice b' g) / (b i g / shmyrevPrice b g)) =
              b' i g * Real.log (b' i g / b i g) -
                b' i g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) := by
          have hfrac : (b' i g / shmyrevPrice b' g) / (b i g / shmyrevPrice b g) =
              (b' i g / b i g) / (shmyrevPrice b' g / shmyrevPrice b g) := by
            field_simp [hp'pos.ne', hp_pos.ne', hbi_pos.ne']
          rw [hfrac, Real.log_div (div_pos hb'pos hbi_pos).ne' (div_pos hp'pos hp_pos).ne']
          ring
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hlhs :
        ∑ i : I, (b' i g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) +
            (b' i g - shmyrevPrice b' g * (b i g / shmyrevPrice b g))) =
          shmyrevPrice b' g * Real.log (shmyrevPrice b' g / shmyrevPrice b g) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← shmyrevPrice_eq_sum,
        Finset.sum_sub_distrib, ← shmyrevPrice_eq_sum, ← Finset.mul_sum, ← Finset.sum_div,
        ← shmyrevPrice_eq_sum, div_self hp_pos.ne', mul_one, sub_self, add_zero]
    rwa [hlhs] at hsum

/-- **1-relative smoothness of Shmyrev's objective w.r.t. KL divergence**
([BirnbaumDevanurXiao2011]): by the log-sum inequality,
`Φ(b') ≤ Φ(b) + ⟪∇Φ(b), b' - b⟫ + KL(b', b)` for `b, b' ∈ bidPolytope M` with
`supp(b') ⊆ supp(b)`. -/
theorem shmyrevObjective_relativeSmooth {M : LinearFisherMarket I G} {b b' : I → G → ℝ}
    (hb : b ∈ bidPolytope M) (hb' : b' ∈ bidPolytope M)
    (hsupp : ∀ i g, 0 < b' i g → 0 < b i g) :
    shmyrevObjective M b' ≤
      shmyrevObjective M b +
        ⟪shmyrevGradEuc M (toBidSpace b), toBidSpace b' - toBidSpace b⟫ +
        1 * bregmanDiv bidNegEntropy bidNegEntropyGrad (toBidSpace b') (toBidSpace b) := by
  have heq := shmyrevObjective_bregmanDiv_eq hb hb' hsupp
  rw [one_mul, bregmanDiv_bidNegEntropy_eq_bidKL hb'.1 hsupp,
    bidKL_eq_sum_mul_log_div fun i => by rw [hb'.2.1 i, hb.2.1 i]]
  have hsum_all := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    logSum_shmyrevPrice_le hb hb' hsupp g
  rw [Finset.sum_comm] at hsum_all
  linarith

/-- **Descent monotonicity of proportional response**: for any `b ∈ bidPolytope M`,
`shmyrevObjective M (proportionalResponseStep M b) ≤ shmyrevObjective M b`. -/
theorem shmyrevObjective_proportionalResponseStep_le {M : LinearFisherMarket I G}
    {b : I → G → ℝ} (hb : b ∈ bidPolytope M) :
    shmyrevObjective M (proportionalResponseStep M b) ≤ shmyrevObjective M b := by
  set b' := proportionalResponseStep M b
  have hb' : b' ∈ bidPolytope M := proportionalResponseStep_mem_bidPolytope hb
  have hsupp_fwd : ∀ i g, 0 < b' i g → 0 < b i g := fun i g h =>
    (proportionalResponseStep_pos_iff hb i g).mp h
  have hsupp_rev : ∀ i g, 0 < b i g → 0 < b' i g := fun i g h =>
    (proportionalResponseStep_pos_iff hb i g).mpr h
  let K : Set (EuclideanSpace ℝ (I × G)) :=
    {v | ofBidSpace v ∈ bidPolytope M ∧ ∀ i g, b i g = 0 → ofBidSpace v i g = 0}
  have hxK : toBidSpace b ∈ K :=
    ⟨by simpa only [ofBidSpace_toBidSpace] using hb, fun i g h => by
      simpa only [ofBidSpace_toBidSpace] using h⟩
  have hmono := bregman_relative_smooth_mono_step (K := K) (ψ := bidNegEntropy)
    (gradψ := bidNegEntropyGrad) (f := shmyrevObjectiveEuc M)
    (gradf := fun v => shmyrevGradEuc M v) (L := 1) (η := 1)
    hxK one_pos (by norm_num)
    (by
      simpa only [shmyrevObjectiveEuc, ofBidSpace_toBidSpace] using
        shmyrevObjective_relativeSmooth hb hb' hsupp_fwd)
    (by
      rw [bregmanDiv_bidNegEntropy_eq_bidKL hb'.1 hsupp_fwd]
      exact bidKL_nonneg hb'.1 hb.1 hsupp_fwd)
    (by
      rw [bregmanDiv_bidNegEntropy_eq_bidKL hb.1 hsupp_rev]
      exact bidKL_nonneg hb.1 hb'.1 hsupp_rev)
    (isOMDStep_proportionalResponseStep hb)
  simpa only [shmyrevObjectiveEuc, ofBidSpace_toBidSpace] using hmono

private theorem supportFace_eq_of_proportionalResponse {M : LinearFisherMarket I G}
    {b₀ : I → G → ℝ} (hb₀ : b₀ ∈ bidPolytope M) (t : ℕ) :
    {v : EuclideanSpace ℝ (I × G) |
      ofBidSpace v ∈ bidPolytope M ∧
        ∀ i g, proportionalResponse M b₀ t i g = 0 → ofBidSpace v i g = 0} =
      {v : EuclideanSpace ℝ (I × G) |
        ofBidSpace v ∈ bidPolytope M ∧ ∀ i g, b₀ i g = 0 → ofBidSpace v i g = 0} := by
  ext v
  have hpos_iff := proportionalResponse_pos_iff hb₀
  have hmem := proportionalResponse_mem_bidPolytope hb₀ t
  have hzero_iff : ∀ i g, proportionalResponse M b₀ t i g = 0 ↔ b₀ i g = 0 := fun i g => by
    constructor
    · intro hbt0
      by_contra hne
      linarith [(hpos_iff t i g).mpr (lt_of_le_of_ne (hb₀.1 i g) (Ne.symm hne))]
    · intro hb0
      by_contra hne
      linarith [(hpos_iff t i g).mp (lt_of_le_of_ne (hmem.1 i g) (Ne.symm hne))]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv1, hv2⟩
    exact ⟨hv1, fun i g h0 => hv2 i g ((hzero_iff i g).mpr h0)⟩
  · rintro ⟨hv1, hv2⟩
    exact ⟨hv1, fun i g h0 => hv2 i g ((hzero_iff i g).mp h0)⟩

/-- **Birnbaum–Devanur–Xiao `O(1/T)` objective convergence** ([BirnbaumDevanurXiao2011]):
for any initial bid `b₀ ∈ bidPolytope M` and comparator `bStar ∈ bidPolytope M` with
`supp(bStar) ⊆ supp(b₀)`, and any horizon `T > 0`,
`shmyrevObjective M (proportionalResponse M b₀ T) - shmyrevObjective M bStar ≤`
`bidKL bStar b₀ / T`. -/
theorem shmyrevObjective_proportionalResponse_le_div {M : LinearFisherMarket I G}
    {b₀ bStar : I → G → ℝ} (hb₀ : b₀ ∈ bidPolytope M) (hbStar : bStar ∈ bidPolytope M)
    (hsupp : ∀ i g, 0 < bStar i g → 0 < b₀ i g) {T : ℕ} (hT : 0 < T) :
    shmyrevObjective M (proportionalResponse M b₀ T) - shmyrevObjective M bStar ≤
      bidKL bStar b₀ / (T : ℝ) := by
  let b := proportionalResponse M b₀
  let x : ℕ → EuclideanSpace ℝ (I × G) := fun t => toBidSpace (b t)
  let u : EuclideanSpace ℝ (I × G) := toBidSpace bStar
  let K : Set (EuclideanSpace ℝ (I × G)) :=
    {v | ofBidSpace v ∈ bidPolytope M ∧ ∀ i g, b₀ i g = 0 → ofBidSpace v i g = 0}
  have hb_mem : ∀ t, b t ∈ bidPolytope M := proportionalResponse_mem_bidPolytope hb₀
  have hpos_iff : ∀ t i g, 0 < b t i g ↔ 0 < b₀ i g := proportionalResponse_pos_iff hb₀
  have hsupp_step : ∀ t i g, 0 < b (t + 1) i g → 0 < b t i g := fun t i g h =>
    (hpos_iff t i g).mpr ((hpos_iff (t + 1) i g).mp h)
  have hsupp_rev : ∀ t i g, 0 < b t i g → 0 < b (t + 1) i g := fun t i g h =>
    (hpos_iff (t + 1) i g).mpr ((hpos_iff t i g).mp h)
  have hsupp_star : ∀ t i g, 0 < bStar i g → 0 < b t i g := fun t i g h =>
    (hpos_iff t i g).mpr (hsupp i g h)
  have hx0 : x 0 ∈ K :=
    ⟨by simpa only [x, b, proportionalResponse_zero, ofBidSpace_toBidSpace] using hb₀,
      fun i g h => by simpa only [x, b, proportionalResponse_zero, ofBidSpace_toBidSpace] using h⟩
  have hu : u ∈ K := by
    refine ⟨by simpa only [u, ofBidSpace_toBidSpace] using hbStar, fun i g h0 => ?_⟩
    simp only [u, ofBidSpace_toBidSpace]
    by_contra hne
    linarith [hsupp i g (lt_of_le_of_ne (hbStar.1 i g) (Ne.symm hne))]
  have hstep : ∀ t < T,
      IsOMDStep K bidNegEntropyGrad 1 (shmyrevGradEuc M (x t)) (x t) (x (t + 1)) := fun t _ => by
    have hbase := isOMDStep_proportionalResponseStep (hb_mem t)
    dsimp only [b] at hbase
    rw [supportFace_eq_of_proportionalResponse hb₀ t] at hbase
    exact hbase
  have hconv := bregman_relative_smooth_convergence_le (K := K) (ψ := bidNegEntropy)
    (gradψ := bidNegEntropyGrad) (f := shmyrevObjectiveEuc M)
    (gradf := fun v => shmyrevGradEuc M v) (L := 1) (η := 1) (x := x) (u := u) (T := T)
    hT hx0 hu one_pos (by norm_num)
    (fun t _ => by
      simpa only [x, shmyrevObjectiveEuc, ofBidSpace_toBidSpace] using
        shmyrevObjective_relativeSmooth (hb_mem t) (hb_mem (t + 1)) (hsupp_step t))
    (fun t _ => by
      simpa only [x, u, shmyrevObjectiveEuc, ofBidSpace_toBidSpace] using
        shmyrevObjective_convex_firstOrder (hb_mem t) hbStar (hsupp_star t))
    (fun t _ => by
      rw [show x (t + 1) = toBidSpace (b (t + 1)) from rfl,
        show x t = toBidSpace (b t) from rfl,
        bregmanDiv_bidNegEntropy_eq_bidKL (hb_mem (t + 1)).1 (hsupp_step t)]
      exact bidKL_nonneg (hb_mem (t + 1)).1 (hb_mem t).1 (hsupp_step t))
    (fun t _ => by
      rw [show x t = toBidSpace (b t) from rfl,
        show x (t + 1) = toBidSpace (b (t + 1)) from rfl,
        bregmanDiv_bidNegEntropy_eq_bidKL (hb_mem t).1 (hsupp_rev t)]
      exact bidKL_nonneg (hb_mem t).1 (hb_mem (t + 1)).1 (hsupp_rev t))
    (by
      rw [show u = toBidSpace bStar from rfl, show x T = toBidSpace (b T) from rfl,
        bregmanDiv_bidNegEntropy_eq_bidKL hbStar.1 (hsupp_star T)]
      exact bidKL_nonneg hbStar.1 (hb_mem T).1 (hsupp_star T))
    hstep
  simp only [x, u, b, proportionalResponse_zero, shmyrevObjectiveEuc,
    ofBidSpace_toBidSpace] at hconv
  rw [bregmanDiv_bidNegEntropy_eq_bidKL hbStar.1 hsupp, mul_one] at hconv
  exact hconv

/-- KL divergence from any bid profile `bStar ∈ bidPolytope M` to `uniformBids M` is at most
`M.toFisherMarket.totalBudget * Real.log (Fintype.card G)`. -/
theorem bidKL_uniformBids_le {M : LinearFisherMarket I G}
    (hbuyer : ∀ i : I, ∃ g : G, 0 < M.utility i g)
    {bStar : I → G → ℝ} (hbStar : bStar ∈ bidPolytope M) :
    bidKL bStar (uniformBids M) ≤ M.toFisherMarket.totalBudget * Real.log (Fintype.card G) := by
  classical
  have hu₀ := uniformBids_mem_bidPolytope hbuyer
  rw [bidKL_eq_sum_mul_log_div fun i => by rw [hbStar.2.1 i, hu₀.2.1 i],
    FisherMarket.totalBudget_eq_sum, toFisherMarket_budget, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hm0 : M.budget i = 0
  · have hb0 : ∀ g : G, bStar i g = 0 := fun g =>
      le_antisymm ((Finset.single_le_sum (fun h _ => hbStar.1 i h) (Finset.mem_univ g)).trans
        (by linarith [hbStar.2.1 i])) (hbStar.1 i g)
    simp [hb0, hm0]
  · have hm_pos : 0 < M.budget i := lt_of_le_of_ne (M.budget_nonneg i) (Ne.symm hm0)
    let S : Finset G := Finset.univ.filter fun h : G => 0 < M.utility i h
    obtain ⟨g₀, hg₀⟩ := hbuyer i
    have hS_pos : 0 < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ g₀, hg₀⟩⟩)
    have hS_le : (S.card : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ fun h : G => 0 < M.utility i h)
    have hterm : ∀ g : G,
        bStar i g * Real.log (bStar i g / uniformBids M i g) ≤
          bStar i g * Real.log (Fintype.card G) := by
      intro g
      rcases (hbStar.1 i g).eq_or_lt with hb0 | hb_pos
      · simp [← hb0]
      · have hug : 0 < M.utility i g := lt_of_le_of_ne (M.utility_nonneg i g) fun h0 => by
          linarith [hbStar.2.2 i g h0.symm]
        have hu_eq : uniformBids M i g = M.budget i / (S.card : ℝ) := by
          simp only [uniformBids, S, ite_eq_left hug]
        have hfrac : bStar i g / uniformBids M i g = (bStar i g / M.budget i) * (S.card : ℝ) := by
          rw [hu_eq]
          field_simp [hm_pos.ne', hS_pos.ne']
        have hle1 : bStar i g / M.budget i ≤ 1 := (div_le_one hm_pos).mpr
          ((Finset.single_le_sum (fun h _ => hbStar.1 i h) (Finset.mem_univ g)).trans_eq
            (hbStar.2.1 i))
        have hlog1 : Real.log (bStar i g / M.budget i) ≤ 0 :=
          Real.log_nonpos (div_nonneg (hbStar.1 i g) hm_pos.le) hle1
        have hlogS : Real.log (S.card : ℝ) ≤ Real.log (Fintype.card G) :=
          Real.log_le_log hS_pos hS_le
        rw [hfrac, Real.log_mul (div_pos hb_pos hm_pos).ne' hS_pos.ne']
        have h1 : bStar i g * Real.log (bStar i g / M.budget i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb_pos.le hlog1
        have h2 : bStar i g * Real.log (S.card : ℝ) ≤ bStar i g * Real.log (Fintype.card G) :=
          mul_le_mul_of_nonneg_left hlogS hb_pos.le
        linarith
    have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm g
    rw [← Finset.sum_mul, hbStar.2.1 i] at hsum
    exact hsum

/-- **Explicit `O(B log |G| / T)` convergence from uniform bids**: starting from `uniformBids M`,
proportional response converges in objective at rate
`M.toFisherMarket.totalBudget * Real.log (Fintype.card G) / T` against every
`bStar ∈ bidPolytope M`. -/
theorem shmyrevObjective_proportionalResponse_uniformBids_le {M : LinearFisherMarket I G}
    (hbuyer : ∀ i : I, ∃ g : G, 0 < M.utility i g)
    {bStar : I → G → ℝ} (hbStar : bStar ∈ bidPolytope M) {T : ℕ} (hT : 0 < T) :
    shmyrevObjective M (proportionalResponse M (uniformBids M) T) - shmyrevObjective M bStar ≤
      M.toFisherMarket.totalBudget * Real.log (Fintype.card G) / (T : ℝ) := by
  have hsupp : ∀ i g, 0 < bStar i g → 0 < uniformBids M i g := fun i g hb_pos => by
    have hug : 0 < M.utility i g := lt_of_le_of_ne (M.utility_nonneg i g) fun h0 => by
      linarith [hbStar.2.2 i g h0.symm]
    have hm_pos : 0 < M.budget i :=
      hb_pos.trans_le
        ((Finset.single_le_sum (fun h _ => hbStar.1 i h) (Finset.mem_univ g)).trans_eq
          (hbStar.2.1 i))
    exact uniformBids_pos_of_utility_pos hm_pos hug
  have hbase := shmyrevObjective_proportionalResponse_le_div
    (uniformBids_mem_bidPolytope hbuyer) hbStar hsupp hT
  have hKL := div_le_div_of_nonneg_right (bidKL_uniformBids_le hbuyer hbStar)
    (Nat.cast_nonneg T)
  exact hbase.trans hKL

end Convergence

end Cslib.GameTheory.Market.LinearFisherMarket
