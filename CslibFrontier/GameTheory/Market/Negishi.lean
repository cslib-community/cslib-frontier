/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.HomogeneousFisher
import CslibFrontier.GameTheory.Market.Welfare
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.Berge
import CslibFrontier.Foundations.Analysis.Kakutani
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Negishi's theorem, log-homogeneous KKT weights, and Eisenberg's aggregation theorem

This module formalizes three closely connected optimization characterizations of competitive market
equilibria from [CodenottiVaradarajan2007]:

1. **Negishi's Theorem (`Theorem 6.3`, Section 6.1.6, pp. 139–140; Negishi 1960):**
   in an `ExchangeMarket I G` where every trader holds a strictly positive initial endowment of
   every good (`∀ i g, 0 < E.endowment i g`) and has a continuous, concave, locally nonsatiated
   utility function on `ℝ_+^G` (note `ConcaveOn.isLocallyNonsatiated_of_nonsatiable` derives local
   nonsatiation from concavity and global nonsatiation as stated in Section 6.1.1, p. 136), there
   exist strictly positive welfare weights `α : I → ℝ` (`∑ i, α i = 1`), a feasible allocation `x`
   maximizing the weighted welfare objective `E.weightedWelfare α y = ∑ i, α i * E.utility i (y i)`
   (`E.IsNegishiOptimal α x`), and nonnegative prices `π` such that `(x, π)` is a competitive
   equilibrium of `E` (`ExchangeMarket.exists_negishi_equilibrium`). When every trader's utility is
   strictly concave on `ℝ_+^G`, the Negishi maximizer is unique, so every optimal solution of the
   Negishi convex program for `α` is an equilibrium allocation
   (`ExchangeMarket.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn`).
   The existence proof uses Kakutani's fixed-point theorem
   (`Cslib.Kakutani.exists_mem_of_isClosed_graph`) on the product of welfare weights, truncated
   allocations, and bounded Lagrange multipliers, yielding competitive equilibrium existence without
   requiring differentiability.
2. **Log-homogeneous utilities and Negishi KKT characterization (`Section 6.1.5`, p. 139;
   `Section 6.1.6`, p. 140):**
   a utility function `u` is log-homogeneous on `S` (`IsLogHomogeneousOn`) if
   `u (c • b) = Real.log c + u b` for all `b ∈ S` and `c > 0` (for example, `Real.log ∘ u₀` for any
   degree-`1` homogeneous `u₀` on `{b ≥ 0 | 0 < u₀ b}`). Differentiating along the ray yields the
   log-homogeneous Euler identity `L x = 1` (`IsLogHomogeneousOn.fderivWithin_self_eq`). For any
   differentiable Negishi maximizer, Farkas' lemma unconditionally yields KKT multipliers `(π, lam)`
   (`ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal`). Under log-homogeneity, KKT forces
   `expenditure π (x i) = α i` (`ExchangeMarket.IsNegishiKKT.expenditure_eq_weight`), so at
   equilibrium `α i = E.income π i` (p. 140).
3. **Eisenberg's representative-consumer aggregation theorem (`Section 6.7`, p. 155; Eisenberg
   1961):**
   for a `FisherMarket I G` with positive buyer budgets summing to `1` and continuous, concave,
   nonnegative, degree-`1` homogeneous utilities, the social utility function
   `M.socialUtility s = max {∏ i, (M.utility i (x i)) ^ (M.budget i) | x ≥ 0, ∑ i, x i ≤ s}` is
   attained, positively homogeneous of degree `1`, and concave on `ℝ_+^G`, and at every strictly
   positive price vector `p > 0` (when each buyer has some positive-utility bundle) its single-agent
   demand set at income `1` coincides exactly with the aggregate market demand
   `{∑ i, x i | ∀ i, x i ∈ M.demandSet p i}` (`FisherMarket.mem_demandSet_socialUtility_iff`).

## Main definitions

* `Cslib.GameTheory.Market.IsLogHomogeneousOn`: log-homogeneity `u (c • b) = log c + u b`
  ([CodenottiVaradarajan2007], Section 6.1.5, p. 139).
* `Cslib.GameTheory.Market.ExchangeMarket.weightedWelfare`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsNegishiOptimal`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsNegishiKKT`: Negishi weighted welfare objective,
  optimality predicate, and KKT conditions ([CodenottiVaradarajan2007], Section 6.1.6, pp. 139–140).
* `Cslib.GameTheory.Market.FisherMarket.socialUtility`: Eisenberg's representative-consumer social
  utility function ([CodenottiVaradarajan2007], Section 6.7, p. 155).

## Main results

* `Cslib.GameTheory.Market.ConcaveOn.isLocallyNonsatiated_of_nonsatiable`: concavity plus global
  nonsatiation on `ℝ_+^G` implies local nonsatiation.
* `Cslib.GameTheory.Market.ExchangeMarket.exists_negishi_equilibrium`,
  `ExchangeMarket.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn`:
  **Theorem 6.3 (Negishi's Theorem)** ([CodenottiVaradarajan2007], Section 6.1.6, pp. 139–140).
* `Cslib.GameTheory.Market.IsLogHomogeneousOn.fderivWithin_self_eq`,
  `Cslib.GameTheory.Market.ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsNegishiKKT.expenditure_eq_weight`,
  `ExchangeMarket.IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income`:
  Negishi KKT existence via Farkas' lemma and the log-homogeneous weight identity `α_i = π · x_i =
  π · w_i` ([CodenottiVaradarajan2007], Section 6.1.6, p. 140).
* `Cslib.GameTheory.Market.FisherMarket.isHomogeneousDegOne_socialUtility`,
  `Cslib.GameTheory.Market.FisherMarket.concaveOn_socialUtility`,
  `Cslib.GameTheory.Market.FisherMarket.mem_demandSet_socialUtility_iff`: **Eisenberg's
  representative-consumer aggregation theorem** ([CodenottiVaradarajan2007], Section 6.7, p. 155).

## References

* [CodenottiVaradarajan2007], Section 6.1.1, p. 136; Section 6.1.5, p. 139; Section 6.1.6,
  Theorem 6.3, pp. 139–140; Section 6.7, p. 155
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter Matrix Set
open scoped BigOperators Topology

/-! ### Concavity + global nonsatiation implies local nonsatiation -/

section Nonsatiation

/-- Concavity plus global nonsatiation on `ℝ_+^G` (the standing assumptions of
[CodenottiVaradarajan2007], Section 6.1.1, p. 136) implies `IsLocallyNonsatiated`. -/
theorem ConcaveOn.isLocallyNonsatiated_of_nonsatiable {G : Type*} [Finite G]
    {u : (G → ℝ) → ℝ} (hconc : ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u)
    (hns : ∀ b : G → ℝ, (∀ g, 0 ≤ b g) → ∃ y : G → ℝ, (∀ g, 0 ≤ y g) ∧ u b < u y) :
    IsLocallyNonsatiated u := by
  have : Fintype G := Fintype.ofFinite G
  intro b hb ε hε
  obtain ⟨y, hy, huy⟩ := hns b hb
  set M : ℝ := ∑ g : G, |y g - b g|
  have hM_nn : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  set t : ℝ := min (1 / 2) (ε / (2 * (1 + M)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ht_le1
  refine ⟨(1 - t) • b + t • y,
    fun g => add_nonneg (mul_nonneg h1t_nn (hb g)) (mul_nonneg ht_pos.le (hy g)),
    fun g => ?_, ?_⟩
  · have hdiff : ((1 - t) • b + t • y) g - b g = t * (y g - b g) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, abs_mul, abs_of_pos ht_pos]
    have hg_le : |y g - b g| ≤ M :=
      single_le_sum (f := fun k => |y k - b k|) (fun _ _ => abs_nonneg _) (mem_univ g)
    have ht_le : t ≤ ε / (2 * (1 + M)) := min_le_right _ _
    have hmul : t * |y g - b g| ≤ (ε / (2 * (1 + M))) * M :=
      mul_le_mul ht_le hg_le (abs_nonneg _) (by positivity)
    have hfrac : (ε / (2 * (1 + M))) * M < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact hmul.trans_lt hfrac
  · have hcomb := hconc.2 hb hy h1t_nn ht_pos.le (by ring)
    simp only [smul_eq_mul] at hcomb
    nlinarith

end Nonsatiation

/-! ### Negishi's Theorem (`Theorem 6.3`) -/

namespace ExchangeMarket

section Negishi

variable {I G : Type*} [Fintype I] (E : ExchangeMarket I G)

/-- **Negishi weighted social welfare** `∑ i, α i * E.utility i (x i)`
([CodenottiVaradarajan2007], Section 6.1.6, Theorem 6.3, p. 140). -/
def weightedWelfare (α : I → ℝ) (x : I → G → ℝ) : ℝ :=
  ∑ i : I, α i * E.utility i (x i)

theorem weightedWelfare_eq_sum (α : I → ℝ) (x : I → G → ℝ) :
    E.weightedWelfare α x = ∑ i : I, α i * E.utility i (x i) := by rfl

/-- Allocation `x` is **Negishi-optimal** for welfare weights `α` if it maximizes
`E.weightedWelfare α` over all feasible allocations of `E` ([CodenottiVaradarajan2007],
Section 6.1.6, Theorem 6.3, p. 140). -/
@[expose] def IsNegishiOptimal (α : I → ℝ) (x : I → G → ℝ) : Prop :=
  E.IsFeasibleAllocation x ∧
    ∀ y : I → G → ℝ, E.IsFeasibleAllocation y → E.weightedWelfare α y ≤ E.weightedWelfare α x

/-- Under strictly concave utilities and strictly positive weights `α > 0`, any two Negishi-optimal
allocations coincide. -/
theorem IsNegishiOptimal.eq_of_strictConcaveOn {E : ExchangeMarket I G}
    {α : I → ℝ} {x y : I → G → ℝ}
    (hα : ∀ i, 0 < α i)
    (hsc : ∀ i, StrictConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hx : E.IsNegishiOptimal α x) (hy : E.IsNegishiOptimal α y) :
    x = y := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
  let m : I → G → ℝ := fun i => (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • y i
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm_feas : E.IsFeasibleAllocation m :=
    ⟨fun i g => add_nonneg (mul_nonneg hhalf_pos.le (hx.1.1 i g))
        (mul_nonneg hhalf_pos.le (hy.1.1 i g)),
      fun g => by
        simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        linarith [hx.1.2 g, hy.1.2 g]⟩
  have hterm_le : ∀ i ∈ (univ : Finset I),
      (1 / 2 : ℝ) * (α i * E.utility i (x i)) + (1 / 2 : ℝ) * (α i * E.utility i (y i)) ≤
        α i * E.utility i (m i) := fun i _ => by
    have h1 := (hsc i).concaveOn.2 (hx.1.1 i) (hy.1.1 i) hhalf_pos.le hhalf_pos.le hhalf_sum
    simp only [smul_eq_mul] at h1
    nlinarith [hα i]
  have hterm_lt :
      (1 / 2 : ℝ) * (α i₀ * E.utility i₀ (x i₀)) + (1 / 2 : ℝ) * (α i₀ * E.utility i₀ (y i₀)) <
        α i₀ * E.utility i₀ (m i₀) := by
    have h1 := (hsc i₀).2 (hx.1.1 i₀) (hy.1.1 i₀) hi₀ hhalf_pos hhalf_pos hhalf_sum
    simp only [smul_eq_mul] at h1
    nlinarith [hα i₀]
  have hsum_lt := sum_lt_sum hterm_le ⟨i₀, mem_univ i₀, hterm_lt⟩
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum_lt
  have hmx := hx.2 m hm_feas
  have hmy := hy.2 m hm_feas
  simp only [weightedWelfare_eq_sum] at hmx hmy
  linarith

/-- The box `∏ g, [0, 2 · E.totalSupply g]` of bundles over which the Negishi fixed-point argument
maximizes: it contains every bundle of a feasible allocation, with room to perturb it. -/
private def bbox : Set (G → ℝ) :=
  Set.pi Set.univ fun g => Icc 0 (2 * E.totalSupply g)

private theorem isCompact_bbox : IsCompact E.bbox :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem bbox_subset : E.bbox ⊆ {b : G → ℝ | ∀ g, 0 ≤ b g} :=
  fun _ hb g => (hb g (mem_univ g)).1

private theorem zero_mem_bbox : (0 : G → ℝ) ∈ E.bbox :=
  fun g _ => ⟨le_rfl, mul_nonneg zero_le_two (E.totalSupply_nonneg g)⟩

/-- A nonnegative bundle exceeding trader `i`'s bundle in a feasible allocation by at most the total
supply lies in the box. -/
private theorem IsFeasibleAllocation.mem_bbox_of_le {E : ExchangeMarket I G}
    {x : I → G → ℝ} (hx : E.IsFeasibleAllocation x) {i : I} {b : G → ℝ} (hb : ∀ g, 0 ≤ b g)
    (hle : ∀ g, b g ≤ x i g + E.totalSupply g) : b ∈ E.bbox := fun g _ =>
  ⟨hb g, by linarith [hle g, (single_le_sum (fun k _ => hx.1 k g) (mem_univ i)).trans (hx.2 g)]⟩

private theorem IsFeasibleAllocation.mem_bbox {E : ExchangeMarket I G}
    {x : I → G → ℝ} (hx : E.IsFeasibleAllocation x) (i : I) : x i ∈ E.bbox :=
  hx.mem_bbox_of_le (hx.1 i) fun g => le_add_of_nonneg_right (E.totalSupply_nonneg g)

/-- The welfare Lagrangian `∑ i, (α i * u_i (x i) - lam · x i)`, maximized over the box in the
Negishi fixed-point argument. -/
private def negishiLagrangian [Fintype G] (α : I → ℝ) (lam : G → ℝ) (x : I → G → ℝ) : ℝ :=
  ∑ i : I, (α i * E.utility i (x i) - expenditure lam (x i))

/-- A maximizer of the welfare Lagrangian over the box maximizes each trader's term over the box:
compare with the allocation that changes only trader `i`'s bundle. -/
private theorem negishiLagrangian_term_le [Fintype G] {α : I → ℝ} {lam : G → ℝ}
    {x : I → G → ℝ} (hx : ∀ i, x i ∈ E.bbox)
    (hmax : ∀ z : I → G → ℝ, (∀ i, z i ∈ E.bbox) →
      E.negishiLagrangian α lam z ≤ E.negishiLagrangian α lam x)
    (i : I) {b : G → ℝ} (hb : b ∈ E.bbox) :
    α i * E.utility i b - expenditure lam b ≤ α i * E.utility i (x i) - expenditure lam (x i) := by
  classical
  have h := hmax (Function.update x i b)
    ((Function.forall_update_iff x fun _ v => v ∈ E.bbox).2 ⟨hb, fun k _ => hx k⟩)
  rw [negishiLagrangian, negishiLagrangian, sum_apply_update_of_mem (mem_univ i)
    (fun j v => α j * E.utility j v - expenditure lam v), ← add_sum_erase _ _ (mem_univ i)] at h
  linarith

/-- The nonnegative vectors with coordinate sum at most `c` form a compact set. -/
private theorem isCompact_nonneg_sum_le {ι : Type*} [Fintype ι] (c : ℝ) :
    IsCompact {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ c} :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_Ici.inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
    fun _ hv i _ => ⟨hv.1 i, (single_le_sum (fun k _ => hv.1 k) (mem_univ i)).trans hv.2⟩

/-- States `(α, x, lam)` of the Negishi fixed-point argument: welfare weights, an allocation and
multipliers on goods. -/
private abbrev NegishiState (I G : Type*) := (I → ℝ) × (I → G → ℝ) × (G → ℝ)

open Cslib.Berge in
/-- Kakutani fixed-point step for Negishi's theorem: produces a triple `(α, x, lam)` on
`Δ_I × box^I × {lam ≥ 0 | ∑ lam ≤ B}` that simultaneously maximizes the welfare Lagrangian
over `box^I`, maximizes excess-demand value over bounded multipliers, and fixes the
surplus-adjusted welfare weights `α`. -/
private theorem exists_negishi_fixedPt [Nonempty I] [Fintype G]
    (E : ExchangeMarket I G)
    (hconc : ∀ i : I, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hcont : ∀ i : I, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {B : ℝ} (hB_pos : 0 < B) :
    let Λ : Set (G → ℝ) := {lam | (∀ g, 0 ≤ lam g) ∧ ∑ g : G, lam g ≤ B}
    ∃ (α : I → ℝ) (x : I → G → ℝ) (lam : G → ℝ),
      ((∀ i, 0 ≤ α i) ∧ ∑ i : I, α i = 1) ∧ (∀ i, x i ∈ E.bbox) ∧ lam ∈ Λ ∧
      (∀ i : I, α i = (α i + max 0 (E.income lam i - expenditure lam (x i))) /
        (1 + ∑ k : I, max 0 (E.income lam k - expenditure lam (x k)))) ∧
      (∀ z : I → G → ℝ, (∀ i, z i ∈ E.bbox) →
        E.negishiLagrangian α lam z ≤ E.negishiLagrangian α lam x) ∧
      (∀ l ∈ Λ, expenditure l (E.excessDemand x) ≤ expenditure lam (E.excessDemand x)) := by
  intro Λ
  let X₂ : Set (I → G → ℝ) := {x | ∀ i, x i ∈ E.bbox}
  let ΔI : Set (I → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i : I, α i = 1}
  have hΔI_ne : ΔI.Nonempty := by
    have hm : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
    exact ⟨fun _ => 1 / (Fintype.card I : ℝ), fun _ => by positivity, by simp [hm.ne']⟩
  have hΔI_conv : Convex ℝ ΔI := fun α₁ h₁ α₂ h₂ a b ha hb hab =>
    ⟨fun i => add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h₁.2, h₂.2,
        mul_one, hab]⟩
  have hΔI_comp : IsCompact ΔI := (isCompact_nonneg_sum_le 1).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)) fun _ h => ⟨h.1, h.2.le⟩
  have hX₂_ne : X₂.Nonempty := ⟨0, fun _ => E.zero_mem_bbox⟩
  have hX₂_conv : Convex ℝ X₂ := fun x₁ h₁ x₂ h₂ a b ha hb hab i g _ =>
    convex_Icc (0 : ℝ) (2 * E.totalSupply g) (h₁ i g (mem_univ g)) (h₂ i g (mem_univ g)) ha hb hab
  have hX₂_comp : IsCompact X₂ := by
    convert isCompact_univ_pi fun _ : I => E.isCompact_bbox using 1
    ext; simp [X₂]
  have hΛ_ne : Λ.Nonempty := ⟨0, fun _ => le_rfl, by simp [hB_pos.le]⟩
  have hΛ_conv : Convex ℝ Λ := fun l₁ h₁ l₂ h₂ a b ha hb hab => by
    refine ⟨fun g => add_nonneg (mul_nonneg ha (h₁.1 g)) (mul_nonneg hb (h₂.1 g)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    nlinarith [h₁.2, h₂.2]
  have hΛ_comp : IsCompact Λ := isCompact_nonneg_sum_le B
  let K : Set (NegishiState I G) := ΔI ×ˢ (X₂ ×ˢ Λ)
  have hK_comp : IsCompact K := hΔI_comp.prod (hX₂_comp.prod hΛ_comp)
  let gα : NegishiState I G → I → ℝ := fun q i =>
    (q.1 i + max 0 (E.income q.2.2 i - expenditure q.2.2 (q.2.1 i))) /
      (1 + ∑ k : I, max 0 (E.income q.2.2 k - expenditure q.2.2 (q.2.1 k)))
  let uX : NegishiState I G → (I → G → ℝ) → ℝ := fun q z =>
    E.negishiLagrangian q.1 q.2.2 z
  let uΛ : NegishiState I G → (G → ℝ) → ℝ := fun q l =>
    expenditure l (E.excessDemand q.2.1)
  let F : NegishiState I G → Set (NegishiState I G) := fun q =>
    {gα q} ×ˢ (argmaxSet (fun _ => X₂) uX q ×ˢ argmaxSet (fun _ => Λ) uΛ q)
  have huX_cont : ContinuousOn (fun p : NegishiState I G × (I → G → ℝ) => uX p.1 p.2)
      (K ×ˢ X₂) := by
    simp only [uX, negishiLagrangian, expenditure_eq_sum]
    refine continuousOn_finsetSum univ fun i _ => ContinuousOn.sub ?_ (by fun_prop)
    exact (Continuous.continuousOn (by fun_prop)).mul ((hcont i).comp
      (Continuous.continuousOn (by fun_prop)) fun p hp => E.bbox_subset (hp.2 i))
  have huΛ_cont : Continuous fun p : NegishiState I G × (G → ℝ) => uΛ p.1 p.2 := by
    simp only [uΛ, expenditure_eq_sum, excessDemand_eq]
    fun_prop
  have hgα_cont : Continuous gα := by
    simp only [gα, income_eq, expenditure_eq_sum]
    fun_prop (disch := intro; positivity)
  have hF_ne : ∀ q ∈ K, (F q).Nonempty := fun q hq =>
    (Set.singleton_nonempty _).prod
      ((argmaxSet_nonempty (Γ := fun _ => X₂) (u := uX) hX₂_ne hX₂_comp
        (huX_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hz => ⟨hq, hz⟩)).prod
      (argmaxSet_nonempty (Γ := fun _ => Λ) (u := uΛ) hΛ_ne hΛ_comp
        (huΛ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn))
  have hF_sub : ∀ q ∈ K, F q ⊆ K := fun q hq q' hq' =>
    ⟨(mem_singleton_iff.1 hq'.1).symm ▸ ⟨fun i => div_nonneg (add_nonneg (hq.1.1 i)
      (le_max_left 0 _)) (by positivity), by
        rw [← sum_div, sum_add_distrib, hq.1.2, div_self (by positivity)]⟩,
      hq'.2.1.1, hq'.2.2.1⟩
  have huX_conc : ∀ q ∈ K, ConcaveOn ℝ X₂ (uX q) := fun q hq =>
    ⟨hX₂_conv, fun z₁ h₁ z₂ h₂ a b ha hb hab => by
      simp only [uX, negishiLagrangian, smul_eq_mul, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hu := (hconc i).2 (E.bbox_subset (h₁ i)) (E.bbox_subset (h₂ i)) ha hb hab
      simp only [Pi.add_apply, Pi.smul_apply, expenditure_add, expenditure_smul_right,
        smul_eq_mul] at hu ⊢
      nlinarith [mul_le_mul_of_nonneg_left hu (hq.1.1 i)]⟩
  have huΛ_conc : ∀ q, ConcaveOn ℝ Λ (uΛ q) := fun q =>
    ⟨hΛ_conv, fun l₁ _ l₂ _ a b _ _ _ => le_of_eq <| by
      simp only [uΛ, expenditure_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        sum_add_distrib, mul_assoc, ← mul_sum]⟩
  have hF_conv : ∀ q ∈ K, Convex ℝ (F q) := fun q hq =>
    (convex_singleton _).prod
      ((convex_argmaxSet (Γ := fun _ => X₂) hX₂_conv (huX_conc q hq).quasiconcaveOn).prod
        (convex_argmaxSet (Γ := fun _ => Λ) hΛ_conv (huΛ_conc q).quasiconcaveOn))
  have hF_graph : IsClosed {p : NegishiState I G × NegishiState I G | p.1 ∈ K ∧ p.2 ∈ F p.1} := by
    have hX := isClosed_graph_argmaxSet_const hK_comp.isClosed hX₂_comp.isClosed huX_cont
    have hΛ := isClosed_graph_argmaxSet_const hK_comp.isClosed hΛ_comp.isClosed
      huΛ_cont.continuousOn
    have hα : IsClosed {p : NegishiState I G × NegishiState I G | p.2.1 = gα p.1} :=
      isClosed_eq (by fun_prop) (hgα_cont.comp continuous_fst)
    convert hα.inter ((hX.preimage (by fun_prop : Continuous fun p :
      NegishiState I G × NegishiState I G => (p.1, p.2.2.1))).inter (hΛ.preimage (by fun_prop :
        Continuous fun p : NegishiState I G × NegishiState I G => (p.1, p.2.2.2)))) using 1
    ext p
    simp only [F, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, mem_prod, mem_singleton_iff]
    tauto
  obtain ⟨⟨α, x, lam⟩, hmem, hfix⟩ := Cslib.Kakutani.exists_mem_of_isClosed_graph
    (hΔI_ne.prod (hX₂_ne.prod hΛ_ne)) hK_comp (hΔI_conv.prod (hX₂_conv.prod hΛ_conv))
    hF_ne hF_sub hF_conv hF_graph
  exact ⟨α, x, lam, hmem.1, hmem.2.1, hmem.2.2, fun i => congrFun (mem_singleton_iff.1 hfix.1) i,
    hfix.2.1.2, hfix.2.2.2⟩

/-- **Negishi's Theorem (Theorem 6.3)** (Negishi 1960; [CodenottiVaradarajan2007], Section 6.1.6,
pp. 139–140): in a finite Arrow–Debreu exchange economy where every trader holds a strictly
positive initial endowment of every good (`∀ i g, 0 < E.endowment i g`) and every trader's utility
function is concave, continuous on `ℝ_+^G`, and locally nonsatiated, there exist strictly positive
welfare weights `α : I → ℝ` (`∑ i, α i = 1`), a Negishi-optimal allocation `x` maximizing
`∑ i, α i * E.utility i (x i)` over all feasible allocations, and nonnegative prices `π` such that
`(x, π)` is a competitive equilibrium of `E`. -/
theorem exists_negishi_equilibrium [Nonempty I] [Fintype G]
    (hw : ∀ (i : I) (g : G), 0 < E.endowment i g)
    (hconc : ∀ i : I, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hcont : ∀ i : I, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hlns : ∀ i : I, IsLocallyNonsatiated (E.utility i)) :
    ∃ (α : I → ℝ) (x : I → G → ℝ) (π : G → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : I, α i = 1) ∧
      E.IsNegishiOptimal α x ∧ E.IsCompetitiveEquilibrium x π := by
  classical
  have hG_ne : Nonempty G := by
    by_contra hG
    have := not_nonempty_iff.1 hG
    obtain ⟨b', -, -, hlt⟩ := hlns (Classical.arbitrary I) 0 isEmptyElim 1 one_pos
    exact hlt.ne (congrArg _ (Subsingleton.elim _ _))
  have hW_pos : ∀ g : G, 0 < E.totalSupply g := fun g =>
    E.totalSupply_eq_sum g ▸ sum_pos (fun i _ => hw i g) univ_nonempty
  obtain ⟨gMin, hgMin⟩ := Finite.exists_min E.totalSupply
  set Wmin : ℝ := E.totalSupply gMin
  have hWmin_pos : 0 < Wmin := hW_pos gMin
  -- A bound `Umax` on every trader's utility gain over `0` within the box.
  choose M hM using fun i => (E.isCompact_bbox.image_of_continuousOn
    (((hcont i).mono E.bbox_subset).sub continuousOn_const)).bddAbove
  obtain ⟨Umax, hUmax⟩ := Finite.exists_le M
  have hUmax_le : ∀ i, ∀ b ∈ E.bbox, E.utility i b - E.utility i 0 ≤ Umax :=
    fun i b hb => (hM i ⟨b, hb, rfl⟩).trans (hUmax i)
  have hUmax_nn : 0 ≤ Umax := by
    simpa using hUmax_le (Classical.arbitrary I) 0 E.zero_mem_bbox
  set B : ℝ := (Umax + 1) / Wmin
  have hB_pos : 0 < B := div_pos (by linarith) hWmin_pos
  obtain ⟨α, x, lam, hα_mem, hx_mem, hlam_mem, hα_fix, hx_max, hlam_max⟩ :=
    exists_negishi_fixedPt E hconc hcont hB_pos
  have hterm := E.negishiLagrangian_term_le hx_mem hx_max
  have hsum_exp : ∑ i : I, expenditure lam (x i) =
      expenditure lam E.totalSupply + expenditure lam (E.excessDemand x) := by
    rw [E.expenditure_excessDemand, sum_sub_distrib, E.sum_income]
    ring
  -- Step 1: Total expenditure bound `∑ i, expenditure lam (x i) ≤ Umax` via `z = 0`.
  have hsum_exp_le : ∑ i : I, expenditure lam (x i) ≤ Umax := by
    have h0 := hx_max 0 fun _ => E.zero_mem_bbox
    have hgain : ∑ i : I, α i * (E.utility i (x i) - E.utility i 0) ≤ ∑ i : I, α i * Umax :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hUmax_le i _ (hx_mem i)) (hα_mem.1 i)
    simp only [negishiLagrangian, Pi.zero_apply, expenditure_zero_right, sub_zero, mul_sub,
      sum_sub_distrib, ← sum_mul, hα_mem.2, one_mul] at h0 hgain
    linarith
  -- Step 2: Market clearing `∀ g, E.excessDemand x g ≤ 0` and complementary slackness.
  have hclear : ∀ g : G, E.excessDemand x g ≤ 0 := by
    by_contra! hnot
    obtain ⟨g₀, hg₀⟩ := hnot
    obtain ⟨gMax, hgMax⟩ := Finite.exists_max (E.excessDemand x)
    have hMex_pos : 0 < E.excessDemand x gMax := hg₀.trans_le (hgMax g₀)
    -- Testing `lam` against `B` on the most over-demanded good shows that `lam` spends all of `B`.
    have hge : B * E.excessDemand x gMax ≤ expenditure lam (E.excessDemand x) := by
      simpa [expenditure_eq_sum, Pi.single_apply] using
        hlam_max (Pi.single gMax B) ⟨(Pi.single_nonneg.2 hB_pos.le : (0 : G → ℝ) ≤ _), by simp⟩
    have hle : expenditure lam (E.excessDemand x) ≤ (∑ g : G, lam g) * E.excessDemand x gMax := by
      rw [expenditure_eq_sum, sum_mul]
      exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hgMax g) (hlam_mem.1 g)
    have hsum_lam : ∑ g : G, lam g = B :=
      le_antisymm hlam_mem.2 (le_of_mul_le_mul_right (hge.trans hle) hMex_pos)
    have hsup_ge : B * Wmin ≤ expenditure lam E.totalSupply := by
      rw [← hsum_lam, sum_mul, expenditure_eq_sum]
      exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hgMin g) (hlam_mem.1 g)
    have hBW : B * Wmin = Umax + 1 := div_mul_cancel₀ _ hWmin_pos.ne'
    linarith [mul_pos hB_pos hMex_pos]
  have hx_feas : E.IsFeasibleAllocation x :=
    ⟨fun i => E.bbox_subset (hx_mem i), fun g => sub_nonpos.1 (E.excessDemand_eq x g ▸ hclear g)⟩
  have hexp_ex0 : expenditure lam (E.excessDemand x) = 0 := by
    refine le_antisymm ?_ (by simpa using hlam_max 0 ⟨fun _ => le_rfl, by simp [hB_pos.le]⟩)
    rw [expenditure_eq_sum]
    exact sum_nonpos fun g _ => mul_nonpos_of_nonneg_of_nonpos (hlam_mem.1 g) (hclear g)
  -- Step 3: `lam` is nonzero (`∃ g, 0 < lam g`), so every trader has positive income.
  have hlam_pos : ∃ g : G, 0 < lam g := by
    by_contra! hzero
    have hlam0 : lam = 0 := funext fun g => le_antisymm (hzero g) (hlam_mem.1 g)
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := α)
      (by simp [hα_mem.2])
    obtain ⟨b', hb'_nn, hb'_dist, hb'_gt⟩ := hlns i₀ (x i₀) (hx_feas.1 i₀) Wmin hWmin_pos
    have h := hterm i₀ (hx_feas.mem_bbox_of_le hb'_nn fun g => by
      linarith [le_abs_self (b' g - x i₀ g), hb'_dist g, hgMin g])
    simp only [hlam0, expenditure_zero_left, sub_zero] at h
    exact (mul_lt_mul_of_pos_left hb'_gt hi₀).not_ge h
  have hinc_pos : ∀ i : I, 0 < E.income lam i := fun i => by
    obtain ⟨g₀, hg₀⟩ := hlam_pos
    rw [income_eq, expenditure_eq_sum]
    exact sum_pos' (fun g _ => mul_nonneg (hlam_mem.1 g) (hw i g).le)
      ⟨g₀, mem_univ _, mul_pos hg₀ (hw i g₀)⟩
  -- Step 4: Budget balance `∀ i, expenditure lam (x i) = E.income lam i` and `∀ i, 0 < α i`.
  let surplus : I → ℝ := fun i => E.income lam i - expenditure lam (x i)
  have hsum_surp0 : ∑ i : I, surplus i = 0 := by
    simp only [surplus, sum_sub_distrib, E.sum_income]
    linarith
  have hα0_exp0 : ∀ i : I, α i = 0 → expenditure lam (x i) = 0 := fun i hα0 => by
    have h := hterm i E.zero_mem_bbox
    simp only [hα0, zero_mul, expenditure_zero_right, sub_zero, zero_sub] at h
    exact le_antisymm (by linarith) (expenditure_nonneg hlam_mem.1 (hx_feas.1 i))
  set S : ℝ := ∑ k : I, max 0 (surplus k)
  have hS_nn : 0 ≤ S := sum_nonneg fun _ _ => le_max_left 0 _
  have hα_mul_S : ∀ i : I, α i * S = max 0 (surplus i) := fun i => by
    have hmul := (eq_div_iff (by linarith : 1 + S ≠ 0)).1 (hα_fix i)
    linarith
  have hS0 : S = 0 := by
    by_contra hne
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hne)
    have hall_pos : ∀ i : I, 0 < surplus i := fun i => by
      by_contra! hle
      have hαi0 : α i = 0 :=
        (mul_eq_zero.1 ((hα_mul_S i).trans (max_eq_left hle))).resolve_right hS_pos.ne'
      dsimp only [surplus] at hle
      linarith [hα0_exp0 i hαi0, hinc_pos i]
    linarith [sum_pos (fun i _ => hall_pos i) univ_nonempty]
  have hexp_eq_inc : ∀ i : I, expenditure lam (x i) = E.income lam i := fun i => by
    have hle0 : ∀ k : I, surplus k ≤ 0 := fun k =>
      max_eq_left_iff.1 (by rw [← hα_mul_S k, hS0, mul_zero])
    have := (sum_eq_zero_iff_of_nonpos fun k _ => hle0 k).1 hsum_surp0 i (mem_univ i)
    dsimp only [surplus] at this
    linarith
  have hα_pos : ∀ i : I, 0 < α i := fun i =>
    (hα_mem.1 i).lt_of_ne fun h0 =>
      (hinc_pos i).ne' ((hexp_eq_inc i).symm.trans (hα0_exp0 i h0.symm))
  -- Step 5: Negishi optimality of `x` for `α` and competitive equilibrium `(x, lam)`.
  have hneg_opt : E.IsNegishiOptimal α x := by
    refine ⟨hx_feas, fun y hy => ?_⟩
    have hL_le := hx_max y hy.mem_bbox
    have hy_sum := hy.sum_expenditure_le_totalSupply hlam_mem.1
    simp only [negishiLagrangian, sum_sub_distrib] at hL_le
    simp only [weightedWelfare_eq_sum]
    linarith
  have hdem : ∀ i : I, x i ∈ E.demandSet lam i := by
    intro i
    rw [E.mem_demandSet, Market.mem_demandSet]
    refine ⟨⟨hx_feas.1 i, (hexp_eq_inc i).le⟩, fun b hb => ?_⟩
    -- Move from `x i` towards `b` by a step `t` small enough to stay in the box.
    set Mb : ℝ := ∑ g : G, b g
    have hMb_nn : 0 ≤ Mb := sum_nonneg fun g _ => hb.1 g
    set t : ℝ := min 1 (Wmin / (1 + Mb))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hWmin_pos (by positivity))
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 (min_le_left _ _)
    have htb_le : ∀ g, t * b g ≤ Wmin := fun g => calc
      t * b g ≤ Wmin / (1 + Mb) * (1 + Mb) := mul_le_mul (min_le_right _ _)
          (by linarith [single_le_sum (fun k _ => hb.1 k) (mem_univ g)]) (hb.1 g) (by positivity)
      _ = Wmin := div_mul_cancel₀ _ (by positivity)
    have hy := hterm i (b := (1 - t) • x i + t • b) (hx_feas.mem_bbox_of_le
      (fun g => add_nonneg (mul_nonneg h1t_nn (hx_feas.1 i g)) (mul_nonneg ht_pos.le (hb.1 g)))
      fun g => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [htb_le g, hgMin g, mul_nonneg ht_pos.le (hx_feas.1 i g)])
    have hexp_y_le : expenditure lam ((1 - t) • x i + t • b) ≤ expenditure lam (x i) := by
      simp only [expenditure_add, expenditure_smul_right]
      nlinarith [hb.2, hexp_eq_inc i]
    have hu := (hconc i).2 (hx_feas.1 i) hb.1 h1t_nn ht_pos.le (by ring)
    simp only [smul_eq_mul] at hu
    have hmul : α i * t * (E.utility i b - E.utility i (x i)) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hu (hα_pos i).le]
    exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hmul (mul_pos (hα_pos i) ht_pos))
  exact ⟨α, x, lam, hα_pos, hα_mem.2, hneg_opt, hlam_mem.1, hdem, hclear,
    hx_feas.price_mul_excessDemand_eq_zero hlam_mem.1 hexp_ex0⟩

/-- **Strictly concave Negishi's Theorem (Theorem 6.3, universal form)**
([CodenottiVaradarajan2007], Section 6.1.6, pp. 139–140): when every trader's utility function is
strictly concave, continuous on `ℝ_+^G`, and locally nonsatiated, and every trader holds a positive
initial endowment of every good, there exist strictly positive welfare weights `α` (`∑ i, α i = 1`)
and prices `π` such that **every** optimal solution `x` of the Negishi convex program for `α` forms
a competitive equilibrium `(x, π)` of `E`. -/
theorem exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn [Nonempty I] [Fintype G]
    (hw : ∀ (i : I) (g : G), 0 < E.endowment i g)
    (hsc : ∀ i : I, StrictConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hcont : ∀ i : I, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hlns : ∀ i : I, IsLocallyNonsatiated (E.utility i)) :
    ∃ (α : I → ℝ) (π : G → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : I, α i = 1) ∧
      (∃ x, E.IsNegishiOptimal α x) ∧
      ∀ x : I → G → ℝ, E.IsNegishiOptimal α x → E.IsCompetitiveEquilibrium x π := by
  obtain ⟨α, x₀, π, hα_pos, hα_sum, hopt₀, heq₀⟩ :=
    E.exists_negishi_equilibrium hw (fun i => (hsc i).concaveOn) hcont hlns
  exact ⟨α, π, hα_pos, hα_sum, ⟨x₀, hopt₀⟩, fun x hx =>
    (hx.eq_of_strictConcaveOn hα_pos hsc hopt₀).symm ▸ heq₀⟩

end Negishi

end ExchangeMarket

/-! ### Log-homogeneous utilities and Negishi KKT characterization (`§6.1.5`, `§6.1.6`) -/

section LogHomogeneous

variable {G : Type*}

/-- A utility function `u : (G → ℝ) → ℝ` is **log-homogeneous on `S`**
([CodenottiVaradarajan2007], Section 6.1.5, p. 139) if `u (c • b) = Real.log c + u b` for every
`b ∈ S` and every positive scalar `c > 0`. -/
@[expose] def IsLogHomogeneousOn (S : Set (G → ℝ)) (u : (G → ℝ) → ℝ) : Prop :=
  ∀ ⦃b : G → ℝ⦄, b ∈ S → ∀ ⦃c : ℝ⦄, 0 < c → u (c • b) = Real.log c + u b

/-- Composing a positively homogeneous degree-`1` utility `u` with `Real.log` yields a
log-homogeneous function on `{b | (∀ g, 0 ≤ b g) ∧ 0 < u b}`. -/
theorem IsHomogeneousDegOne.isLogHomogeneousOn_log {u : (G → ℝ) → ℝ}
    (hhom : IsHomogeneousDegOne u) :
    IsLogHomogeneousOn {b : G → ℝ | (∀ g, 0 ≤ b g) ∧ 0 < u b} (fun b => Real.log (u b)) := by
  intro b hb c hc
  dsimp only
  rw [hhom hb.1 hc, Real.log_mul hc.ne' hb.2.ne']

/-- **Euler's identity for log-homogeneous functions**: if `u` is log-homogeneous on `S`, `x ∈ S` is
nonnegative, and `u` has Fréchet derivative `L` within `ℝ_+^G` at `x`, then `L x = 1`. -/
theorem IsLogHomogeneousOn.fderivWithin_self_eq [Finite G] {S : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hlog : IsLogHomogeneousOn S u) {x : G → ℝ} (hxS : x ∈ S) (hx : ∀ g, 0 ≤ x g)
    {L : (G → ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    L x = 1 := by
  have hcomp := hasDerivAt_smul_one_of_hasFDerivWithinAt_nonneg hx hL
  have hrhs : HasDerivAt (fun t : ℝ => Real.log t + u x) 1 1 := by
    simpa only [inv_one] using (Real.hasDerivAt_log one_ne_zero).add_const (u x)
  have heq : (fun t : ℝ => u (t • x)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ => Real.log t + u x) :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht => hlog hxS (mem_Ioi.1 ht)
  exact hcomp.unique (hrhs.congr_of_eventuallyEq heq)

/-- Partial-derivative coordinate form of Euler's identity for log-homogeneous functions:
`∑ g, L (Pi.single g 1) * x g = 1`. -/
theorem IsLogHomogeneousOn.sum_partial_mul_eq [Fintype G] [DecidableEq G] {S : Set (G → ℝ)}
    {u : (G → ℝ) → ℝ} (hlog : IsLogHomogeneousOn S u) {x : G → ℝ} (hxS : x ∈ S)
    (hx : ∀ g, 0 ≤ x g) {L : (G → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    ∑ g : G, L (Pi.single g 1) * x g = 1 := by
  rw [← continuousLinearMap_apply_eq_sum L x]
  exact hlog.fderivWithin_self_eq hxS hx hL

end LogHomogeneous

namespace ExchangeMarket

section NegishiKKT

variable {I G : Type*} [Fintype I] (E : ExchangeMarket I G)

/-- **Karush–Kuhn–Tucker optimality conditions for Negishi's convex program**
([CodenottiVaradarajan2007], Section 6.1.6, p. 140): dual prices `π ≥ 0` and nonnegativity
multipliers `lam ≥ 0` satisfying complementary slackness and
`α i * ∂u_i/∂x_{ig}(x i) = π g - lam i g`. -/
structure IsNegishiKKT [DecidableEq G] (α : I → ℝ) (x : I → G → ℝ)
    (L : I → (G → ℝ) →L[ℝ] ℝ) (π : G → ℝ) (lam : I → G → ℝ) : Prop where
  /-- Primal allocation is feasible (`x ≥ 0`, `∑_i x_{ig} ≤ W_g`). -/
  feas : E.IsFeasibleAllocation x
  /-- Each trader's utility is differentiable within `ℝ_+^G` at `x i` with derivative `L i`. -/
  hasFDeriv : ∀ i : I, HasFDerivWithinAt (E.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  /-- Prices are nonnegative (`π_g ≥ 0`). -/
  price_nonneg : ∀ g : G, 0 ≤ π g
  /-- Nonnegativity multipliers are nonnegative (`λ_{ig} ≥ 0`). -/
  lam_nonneg : ∀ (i : I) (g : G), 0 ≤ lam i g
  /-- Supply complementary slackness `π_g * E.excessDemand x g = 0`. -/
  supply_slackness : ∀ g : G, π g * E.excessDemand x g = 0
  /-- Nonnegativity complementary slackness `λ_{ig} * x_{ig} = 0`. -/
  nonneg_slackness : ∀ (i : I) (g : G), lam i g * x i g = 0
  /-- Stationarity `α_i * ∂u_i/∂x_{ig}(x_i) = π_g - λ_{ig}`. -/
  stationarity : ∀ (i : I) (g : G), α i * L i (Pi.single g 1) = π g - lam i g

/-- **Log-homogeneous Negishi KKT identity** ([CodenottiVaradarajan2007], Section 6.1.6, p. 140):
whenever trader `i`'s utility is log-homogeneous at `x i`, the Negishi KKT conditions force
`expenditure π (x i) = α i`. -/
theorem IsNegishiKKT.expenditure_eq_weight [Fintype G] [DecidableEq G] {E : ExchangeMarket I G}
    {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : E.IsNegishiKKT α x L π lam) {S : Set (G → ℝ)} {i : I}
    (hlog : IsLogHomogeneousOn S (E.utility i)) (hxS : x i ∈ S) :
    expenditure π (x i) = α i := by
  have heuler := hlog.sum_partial_mul_eq hxS (hkkt.feas.1 i) (hkkt.hasFDeriv i)
  have hsum : α i * ∑ g : G, L i (Pi.single g 1) * x i g =
      ∑ g : G, (π g - lam i g) * x i g := by
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_assoc, hkkt.stationarity i g]
  rw [heuler, mul_one] at hsum
  have hrhs : ∑ g : G, (π g - lam i g) * x i g = expenditure π (x i) := by
    simp only [sub_mul, hkkt.nonneg_slackness i, sub_zero, expenditure_eq_sum]
  exact hrhs.symm.trans hsum.symm

/-- **KKT sufficiency for competitive equilibrium**: if `(x, L, π, lam)` satisfies Negishi KKT
conditions for strictly positive weights `α > 0` and concave utilities, and every trader's bundle
costs `E.income π i` (vanishing budget transfers), then `(x, π)` is a competitive equilibrium. -/
theorem IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income [Fintype G] [DecidableEq G]
    {E : ExchangeMarket I G} {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : E.IsNegishiKKT α x L π lam)
    (hα : ∀ i, 0 < α i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    (hbal : ∀ i, expenditure π (x i) = E.income π i) :
    E.IsCompetitiveEquilibrium x π := by
  refine ⟨hkkt.price_nonneg, fun i => ?_,
    fun g => E.excessDemand_eq x g ▸ sub_nonpos.2 (hkkt.feas.2 g), hkkt.supply_slackness⟩
  rw [E.mem_demandSet, Market.mem_demandSet]
  refine ⟨⟨hkkt.feas.1 i, (hbal i).le⟩, fun b hb => ?_⟩
  have htan := (hconc i).neg.add_le_of_hasFDerivWithinAt
    (hkkt.feas.1 i) hb.1 (hkkt.hasFDeriv i).neg
  simp only [Pi.neg_apply, neg_apply] at htan
  have hL_sum : L i (b - x i) = ∑ g : G, L i (Pi.single g 1) * (b g - x i g) := by
    simpa only [Pi.sub_apply] using continuousLinearMap_apply_eq_sum (L i) (b - x i)
  have hαL : α i * L i (b - x i) =
      (expenditure π b - expenditure π (x i)) - ∑ g : G, lam i g * b g := by
    rw [hL_sum, mul_sum]
    have hterm : ∀ g : G, α i * (L i (Pi.single g 1) * (b g - x i g)) =
        (π g * b g - π g * x i g) - lam i g * b g := fun g => by
      have hs := hkkt.stationarity i g
      have hns := hkkt.nonneg_slackness i g
      calc α i * (L i (Pi.single g 1) * (b g - x i g))
          = (α i * L i (Pi.single g 1)) * (b g - x i g) := by ring
        _ = (π g - lam i g) * (b g - x i g) := by rw [hs]
        _ = (π g * b g - π g * x i g) - lam i g * b g + lam i g * x i g := by ring
        _ = (π g * b g - π g * x i g) - lam i g * b g := by rw [hns, add_zero]
    simp_rw [hterm, sum_sub_distrib, ← expenditure_eq_sum]
  have hlam_b : 0 ≤ ∑ g : G, lam i g * b g :=
    sum_nonneg fun g _ => mul_nonneg (hkkt.lam_nonneg i g) (hb.1 g)
  have hαL_nonpos : α i * L i (b - x i) ≤ 0 := by linarith [hb.2, hbal i]
  have hL_nonpos : L i (b - x i) ≤ 0 := nonpos_of_mul_nonpos_right hαL_nonpos (hα i)
  linarith

/-- **Unconditional KKT existence for Negishi's convex program via Farkas' lemma**
([CodenottiVaradarajan2007], Section 6.1.6, p. 140): every differentiable maximizer `x` of
`E.weightedWelfare α` over feasible allocations admits nonnegative KKT multipliers `(π, lam)`. -/
theorem exists_isNegishiKKT_of_isNegishiOptimal [Finite G] [DecidableEq G] {E : ExchangeMarket I G}
    {α : I → ℝ} {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    (hopt : E.IsNegishiOptimal α x)
    (hL : ∀ i : I, HasFDerivWithinAt (E.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ), E.IsNegishiKKT α x L π lam := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨π, lam, hπ, hlam, hsup_cs, hnn_cs, hstat⟩ :=
    FisherMarket.exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt
      hopt.1.1 hopt.1.2 (fun i => (hL i).const_mul (α i))
      (S := fun _ => Set.univ) (fun _ => Filter.Eventually.of_forall fun _ => trivial)
      (fun y h1 h2 _ => hopt.2 y ⟨h1, h2⟩)
  exact ⟨π, lam, hopt.1, hL, hπ, hlam,
    fun g => by rw [ExchangeMarket.excessDemand_eq]; exact hsup_cs g, hnn_cs,
    fun i g => by simpa only [smul_apply, smul_eq_mul] using hstat i g⟩

end NegishiKKT

end ExchangeMarket

/-! ### Eisenberg's representative-consumer aggregation (`§6.7`, p. 155) -/

namespace FisherMarket

section EisenbergAggregation

variable {I G : Type*} [Fintype I] (M : FisherMarket I G)

/-- **Eisenberg's social utility function** (Eisenberg 1961; [CodenottiVaradarajan2007],
Section 6.7, p. 155): for a Fisher market with normalized budgets `∑ i, M.budget i = 1`,
`M.socialUtility s = max {∏ i, (M.utility i (x i)) ^ (M.budget i) | x ≥ 0, ∑ i, x i ≤ s}`. -/
noncomputable def socialUtility (s : G → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : I → G → ℝ, (∀ i g, 0 ≤ x i g) ∧ (∀ g, ∑ i : I, x i g ≤ s g) ∧
    r = ∏ i : I, (M.utility i (x i)) ^ (M.budget i)}

/-- Attainment of `M.socialUtility s` on `ℝ_+^G` under continuity and positive budgets. -/
theorem exists_socialUtility_eq [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {s : G → ℝ} (hs : ∀ g, 0 ≤ s g) :
    ∃ x : I → G → ℝ, (∀ i g, 0 ≤ x i g) ∧ (∀ g, ∑ i : I, x i g ≤ s g) ∧
      M.socialUtility s = ∏ i : I, (M.utility i (x i)) ^ (M.budget i) ∧
      ∀ y : I → G → ℝ, (∀ i g, 0 ≤ y i g) → (∀ g, ∑ i : I, y i g ≤ s g) →
        ∏ i : I, (M.utility i (y i)) ^ (M.budget i) ≤
          ∏ i : I, (M.utility i (x i)) ^ (M.budget i) := by
  have : Fintype G := Fintype.ofFinite G
  let S : Set (I → G → ℝ) := {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i : I, x i g ≤ s g}
  have hS_ne : S.Nonempty := ⟨0, fun _ _ => le_rfl, fun g => by simp [hs g]⟩
  have hS_comp : IsCompact S := by
    have heq : S = (Set.pi Set.univ fun _ : I => Set.pi Set.univ fun g : G => Icc 0 (s g)) ∩
        ⋂ g : G, {x : I → G → ℝ | ∑ i : I, x i g ≤ s g} := by
      ext x; constructor
      · rintro ⟨hnn, hsum⟩
        refine ⟨fun i _ g _ => ⟨hnn i g, (single_le_sum (fun k _ => hnn k g) (mem_univ i)).trans
          (hsum g)⟩, mem_iInter.2 hsum⟩
      · rintro ⟨hpi, hsum⟩
        exact ⟨fun i g => (hpi i (mem_univ i) g (mem_univ g)).1, mem_iInter.1 hsum⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_iInter fun g => isClosed_le
        (continuous_finsetSum univ fun i _ => (continuous_apply g).comp (continuous_apply i))
        continuous_const)
  let φ : (I → G → ℝ) → ℝ := fun x => ∏ i : I, (M.utility i (x i)) ^ (M.budget i)
  have hφ_cont : ContinuousOn φ S :=
    continuousOn_finsetProd univ fun i _ =>
      ContinuousOn.rpow_const
        ((hcont i).comp (f := fun x : I → G → ℝ => x i)
          ((continuous_apply i).continuousOn (s := S)) fun x hx => hx.1 i)
        fun _ _ => Or.inr (hbudget i).le
  obtain ⟨x, hxS, hxmax⟩ := hS_comp.exists_isMaxOn hS_ne hφ_cont
  have hsSup : M.socialUtility s = φ x := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨φ x, x, hxS.1, hxS.2, rfl⟩ ?_
      rintro _ ⟨y, hy1, hy2, rfl⟩
      exact hxmax ⟨hy1, hy2⟩
    · refine le_csSup ⟨φ x, ?_⟩ ⟨x, hxS.1, hxS.2, rfl⟩
      rintro _ ⟨y, hy1, hy2, rfl⟩
      exact hxmax ⟨hy1, hy2⟩
  exact ⟨x, hxS.1, hxS.2, hsSup, fun y hy1 hy2 => hxmax ⟨hy1, hy2⟩⟩

theorem prod_rpow_le_socialUtility [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {s : G → ℝ} (hs : ∀ g, 0 ≤ s g) {x : I → G → ℝ}
    (hx_nn : ∀ i g, 0 ≤ x i g) (hx_sum : ∀ g, ∑ i : I, x i g ≤ s g) :
    ∏ i : I, (M.utility i (x i)) ^ (M.budget i) ≤ M.socialUtility s := by
  obtain ⟨xStar, -, -, hEq, hmax⟩ := exists_socialUtility_eq hbudget hcont hs
  exact hEq ▸ hmax x hx_nn hx_sum

/-- **Homogeneity of Eisenberg's social utility** ([CodenottiVaradarajan2007], Section 6.7,
p. 155): when `∑ i, M.budget i = 1` and each `M.utility i` is nonnegative and homogeneous of
degree `1`, `M.socialUtility` is positively homogeneous of degree `1` on `ℝ_+^G`. -/
theorem isHomogeneousDegOne_socialUtility [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i) (hsum_e : ∑ i : I, M.budget i = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ M.utility i b)
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g}) :
    IsHomogeneousDegOne M.socialUtility := by
  intro s hs c hc
  obtain ⟨x, hx1, hx2, hxEq, _⟩ := exists_socialUtility_eq hbudget hcont hs
  have hcs_nn : ∀ g, 0 ≤ (c • s) g := fun g => mul_nonneg hc.le (hs g)
  obtain ⟨y, hy1, hy2, hyEq, _⟩ := exists_socialUtility_eq hbudget hcont hcs_nn
  have hscale : ∀ (z : I → G → ℝ) (k : ℝ), 0 < k → (∀ i g, 0 ≤ z i g) →
      ∏ i : I, (M.utility i (k • z i)) ^ (M.budget i) =
        k * ∏ i : I, (M.utility i (z i)) ^ (M.budget i) := fun z k hk hz => by
    simp_rw [fun i => hhom i (hz i) hk,
      fun i => Real.mul_rpow hk.le (hu_nn i (z i) (hz i)), prod_mul_distrib,
      ← Real.rpow_sum_of_pos hk, hsum_e, Real.rpow_one]
  refine le_antisymm ?_ ?_
  · have hinv_le := prod_rpow_le_socialUtility hbudget hcont hs (x := fun i => c⁻¹ • y i)
      (fun i g => mul_nonneg (inv_pos.2 hc).le (hy1 i g))
      (fun g => by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact (inv_mul_le_iff₀ hc).2 (hy2 g))
    rw [hscale y c⁻¹ (inv_pos.2 hc) hy1] at hinv_le
    rw [hyEq]
    exact (inv_mul_le_iff₀ hc).1 hinv_le
  · have hmul_le := prod_rpow_le_socialUtility hbudget hcont hcs_nn (x := fun i => c • x i)
      (fun i g => mul_nonneg hc.le (hx1 i g))
      (fun g => by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (hx2 g) hc.le)
    rw [hscale x c hc hx1] at hmul_le
    rwa [hxEq]

/-- **Concavity of Eisenberg's social utility** ([CodenottiVaradarajan2007], Section 6.7, p. 155):
when `∑ i, M.budget i = 1`, `M.budget > 0`, and each `M.utility i` is nonnegative, concave, and
continuous on `ℝ_+^G`, `M.socialUtility` is concave on `ℝ_+^G`. -/
theorem concaveOn_socialUtility [Finite G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i) (hsum_e : ∑ i : I, M.budget i = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ M.utility i b)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g}) :
    ConcaveOn ℝ {s : G → ℝ | ∀ g, 0 ≤ s g} M.socialUtility := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ a b ha hb _ g =>
      add_nonneg (mul_nonneg ha (hs₁ g)) (mul_nonneg hb (hs₂ g)),
    fun s₁ hs₁ s₂ hs₂ a b ha hb hab => ?_⟩
  obtain ⟨x₁, hx₁1, hx₁2, hx₁Eq, _⟩ := exists_socialUtility_eq hbudget hcont hs₁
  obtain ⟨x₂, hx₂1, hx₂2, hx₂Eq, _⟩ := exists_socialUtility_eq hbudget hcont hs₂
  let s : G → ℝ := a • s₁ + b • s₂
  have hs : ∀ g, 0 ≤ s g := fun g => add_nonneg (mul_nonneg ha (hs₁ g)) (mul_nonneg hb (hs₂ g))
  let x : I → G → ℝ := fun i => a • x₁ i + b • x₂ i
  have hx_nn : ∀ i g, 0 ≤ x i g := fun i g =>
    add_nonneg (mul_nonneg ha (hx₁1 i g)) (mul_nonneg hb (hx₂1 i g))
  have hx_sum : ∀ g, ∑ i : I, x i g ≤ s g := fun g => by
    simp only [x, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx₁2 g) ha) (mul_le_mul_of_nonneg_left (hx₂2 g) hb)
  let A : I → ℝ := fun i => a * M.utility i (x₁ i)
  let B : I → ℝ := fun i => b * M.utility i (x₂ i)
  have hA_nn : ∀ i, 0 ≤ A i := fun i => mul_nonneg ha (hu_nn i (x₁ i) (hx₁1 i))
  have hB_nn : ∀ i, 0 ≤ B i := fun i => mul_nonneg hb (hu_nn i (x₂ i) (hx₂1 i))
  have hI_ne : (univ : Finset I).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    simp [hEmp] at hsum_e
  have hA_prod : a * ∏ i : I, (M.utility i (x₁ i)) ^ (M.budget i) =
      ∏ i : I, (A i) ^ (M.budget i) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · obtain ⟨i₀, hi₀⟩ := hI_ne
      simp only [A, zero_mul]
      rw [prod_eq_zero hi₀ (Real.zero_rpow (hbudget i₀).ne')]
    · simp only [A]
      simp_rw [fun i => Real.mul_rpow ha (hu_nn i (x₁ i) (hx₁1 i)), prod_mul_distrib,
        ← Real.rpow_sum_of_pos ha_pos, hsum_e, Real.rpow_one]
  have hB_prod : b * ∏ i : I, (M.utility i (x₂ i)) ^ (M.budget i) =
      ∏ i : I, (B i) ^ (M.budget i) := by
    rcases hb.eq_or_lt with rfl | hb_pos
    · obtain ⟨i₀, hi₀⟩ := hI_ne
      simp only [B, zero_mul]
      rw [prod_eq_zero hi₀ (Real.zero_rpow (hbudget i₀).ne')]
    · simp only [B]
      simp_rw [fun i => Real.mul_rpow hb (hu_nn i (x₂ i) (hx₂1 i)), prod_mul_distrib,
        ← Real.rpow_sum_of_pos hb_pos, hsum_e, Real.rpow_one]
  have hAB_le : (∏ i : I, (A i) ^ (M.budget i)) + (∏ i : I, (B i) ^ (M.budget i)) ≤
      ∏ i : I, (A i + B i) ^ (M.budget i) := by
    by_cases hzero : ∃ i : I, A i + B i = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hA0 : A i₀ = 0 := by linarith [hA_nn i₀, hB_nn i₀]
      have hB0 : B i₀ = 0 := by linarith [hA_nn i₀, hB_nn i₀]
      rw [prod_eq_zero (mem_univ i₀) (hA0 ▸ Real.zero_rpow (hbudget i₀).ne'),
        prod_eq_zero (mem_univ i₀) (hB0 ▸ Real.zero_rpow (hbudget i₀).ne'), add_zero]
      exact prod_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hA_nn i) (hB_nn i)) _
    · push Not at hzero
      have hC_pos : ∀ i, 0 < A i + B i := fun i =>
        lt_of_le_of_ne (add_nonneg (hA_nn i) (hB_nn i)) (Ne.symm (hzero i))
      have hC_prod_pos : 0 < ∏ i : I, (A i + B i) ^ (M.budget i) :=
        prod_pos fun i _ => Real.rpow_pos_of_pos (hC_pos i) _
      have hgmA := Real.geom_mean_le_arith_mean_weighted univ M.budget
        (fun i => A i / (A i + B i)) (fun i _ => (hbudget i).le) hsum_e
        (fun i _ => div_nonneg (hA_nn i) (hC_pos i).le)
      have hgmB := Real.geom_mean_le_arith_mean_weighted univ M.budget
        (fun i => B i / (A i + B i)) (fun i _ => (hbudget i).le) hsum_e
        (fun i _ => div_nonneg (hB_nn i) (hC_pos i).le)
      have hsum_AB : (∑ i : I, M.budget i * (A i / (A i + B i))) +
          (∑ i : I, M.budget i * (B i / (A i + B i))) = 1 := by
        rw [← sum_add_distrib]
        calc ∑ i : I, (M.budget i * (A i / (A i + B i)) + M.budget i * (B i / (A i + B i)))
            = ∑ i : I, M.budget i := sum_congr rfl fun i _ => by
                have hc := (hC_pos i).ne'; field_simp [hc]
          _ = 1 := hsum_e
      have hprodA : ∏ i : I, (A i / (A i + B i)) ^ (M.budget i) =
          (∏ i : I, (A i) ^ (M.budget i)) / ∏ i : I, (A i + B i) ^ (M.budget i) := by
        rw [← prod_div_distrib]
        exact prod_congr rfl fun i _ => Real.div_rpow (hA_nn i) (hC_pos i).le _
      have hprodB : ∏ i : I, (B i / (A i + B i)) ^ (M.budget i) =
          (∏ i : I, (B i) ^ (M.budget i)) / ∏ i : I, (A i + B i) ^ (M.budget i) := by
        rw [← prod_div_distrib]
        exact prod_congr rfl fun i _ => Real.div_rpow (hB_nn i) (hC_pos i).le _
      rw [hprodA] at hgmA; rw [hprodB] at hgmB
      have hdiv_le : ((∏ i : I, (A i) ^ (M.budget i)) + (∏ i : I, (B i) ^ (M.budget i))) /
          ∏ i : I, (A i + B i) ^ (M.budget i) ≤ 1 := by
        rw [add_div]; linarith
      exact (div_le_one hC_prod_pos).1 hdiv_le
  have hconc_prod : ∏ i : I, (A i + B i) ^ (M.budget i) ≤
      ∏ i : I, (M.utility i (x i)) ^ (M.budget i) := by
    gcongr with i _
    · intro i _; exact Real.rpow_nonneg (add_nonneg (hA_nn i) (hB_nn i)) _
    · exact add_nonneg (hA_nn i) (hB_nn i)
    · exact (hbudget i).le
    · have hc := (hconc i).2 (hx₁1 i) (hx₂1 i) ha hb hab
      simpa only [smul_eq_mul] using hc
  simp only [smul_eq_mul]
  rw [hx₁Eq, hx₂Eq, hA_prod, hB_prod]
  exact (hAB_le.trans hconc_prod).trans (prod_rpow_le_socialUtility hbudget hcont hs hx_nn hx_sum)

/-- **Eisenberg's Representative-Consumer Aggregation Theorem** (Eisenberg 1961;
[CodenottiVaradarajan2007], Section 6.7, p. 155): in a Fisher market with positive buyer budgets
summing to `1` and continuous, nonnegative, positively homogeneous-of-degree-`1` utilities where
each buyer has some positive-utility bundle, at any strictly positive price vector `p > 0` a bundle
`s` belongs to the representative consumer's demand set `Market.demandSet M.socialUtility p 1` if
and only if `s` is the aggregate bundle `∑ i, x i` of an individual demand profile
`∀ i, x i ∈ M.demandSet p i`. -/
theorem mem_demandSet_socialUtility_iff [Fintype G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i) (hsum_e : ∑ i : I, M.budget i = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ M.utility i b)
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (hcont : ∀ i, ContinuousOn (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hpos : ∀ i, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {p : G → ℝ} (hp : ∀ g, 0 < p g) (s : G → ℝ) :
    s ∈ Market.demandSet M.socialUtility p 1 ↔
      ∃ x : I → G → ℝ, (∀ i, x i ∈ M.demandSet p i) ∧ ∀ g, ∑ i : I, x i g = s g := by
  have hu0 : ∀ i : I, M.utility i 0 = 0 := fun i => by
    have h2 := hhom i (b := 0) (fun _ => le_rfl) two_pos
    rw [smul_zero] at h2
    linarith
  have hfeas_pos : ∀ i : I, ∃ b : G → ℝ, IsBudgetFeasible p (M.budget i) b ∧ 0 < M.utility i b := by
    intro i
    obtain ⟨b, hb_nn, hub⟩ := hpos i
    have hexp_nn : 0 ≤ expenditure p b := expenditure_nonneg (fun g => (hp g).le) hb_nn
    set c : ℝ := M.budget i / (1 + expenditure p b)
    have hc : 0 < c := div_pos (hbudget i) (by linarith)
    refine ⟨c • b, ⟨fun g => mul_nonneg hc.le (hb_nn g), ?_⟩, ?_⟩
    · rw [expenditure_smul_right]
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [hbudget i]
    · rw [hhom i hb_nn hc]; exact mul_pos hc hub
  constructor
  · intro hs
    rw [Market.mem_demandSet] at hs
    choose b0 hb0_feas hb0_pos using hfeas_pos
    let s0 : G → ℝ := fun g => ∑ i : I, b0 i g
    have hs0_feas : IsBudgetFeasible p 1 s0 := by
      refine ⟨fun g => sum_nonneg fun i _ => (hb0_feas i).1 g, ?_⟩
      calc expenditure p s0 = ∑ i : I, expenditure p (b0 i) := by
              simp only [expenditure_eq_sum, s0, mul_sum]; exact sum_comm
        _ ≤ ∑ i : I, M.budget i := sum_le_sum fun i _ => (hb0_feas i).2
        _ = 1 := hsum_e
    have hs_u_pos : 0 < M.socialUtility s := by
      have hprod_pos : 0 < ∏ i : I, (M.utility i (b0 i)) ^ (M.budget i) :=
        prod_pos fun i _ => Real.rpow_pos_of_pos (hb0_pos i) _
      exact hprod_pos.trans_le
        ((prod_rpow_le_socialUtility hbudget hcont hs0_feas.1 (fun i => (hb0_feas i).1)
          (fun _ => le_rfl)).trans (hs.2 s0 hs0_feas))
    obtain ⟨x, hx_nn, hx_sum, hx_eq, _⟩ := exists_socialUtility_eq hbudget hcont hs.1.1
    have hux_pos : ∀ i : I, 0 < M.utility i (x i) := fun i => by
      refine lt_of_le_of_ne (hu_nn i (x i) (hx_nn i)) fun h0 => ?_
      have hprod0 : ∏ k : I, (M.utility k (x k)) ^ (M.budget k) = 0 :=
        prod_eq_zero (mem_univ i) (h0 ▸ Real.zero_rpow (hbudget i).ne')
      linarith
    have hm_pos : ∀ i : I, 0 < expenditure p (x i) := fun i => by
      refine lt_of_le_of_ne (expenditure_nonneg (fun g => (hp g).le) (hx_nn i)) fun h0 => ?_
      have hx0 : x i = 0 := IsBudgetFeasible.eq_zero_of_zero hp ⟨hx_nn i, h0.symm.le⟩
      linarith [hux_pos i, hx0 ▸ hu0 i]
    have hsum_m_le1 : ∑ i : I, expenditure p (x i) ≤ 1 := by
      calc ∑ i : I, expenditure p (x i) = ∑ g : G, p g * ∑ i : I, x i g := by
              simp only [expenditure_eq_sum, mul_sum]; exact sum_comm
        _ ≤ expenditure p s := by
              rw [expenditure_eq_sum]
              exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hx_sum g) (hp g).le
        _ ≤ 1 := hs.1.2
    let y : I → G → ℝ := fun i => (M.budget i / expenditure p (x i)) • x i
    let sy : G → ℝ := fun g => ∑ i : I, y i g
    have hy_nn : ∀ i g, 0 ≤ y i g := fun i g =>
      mul_nonneg (div_nonneg (hbudget i).le (hm_pos i).le) (hx_nn i g)
    have hsy_feas : IsBudgetFeasible p 1 sy := by
      refine ⟨fun g => sum_nonneg fun i _ => hy_nn i g, le_of_eq ?_⟩
      calc expenditure p sy = ∑ i : I, expenditure p (y i) := by
              simp only [expenditure_eq_sum, sy, mul_sum]; exact sum_comm
        _ = ∑ i : I, M.budget i := sum_congr rfl fun i _ => by
              simp only [y, expenditure_smul_right, div_mul_cancel₀ _ (hm_pos i).ne']
        _ = 1 := hsum_e
    have hprod_y_le : ∏ i : I, (M.utility i (y i)) ^ (M.budget i) ≤
        ∏ i : I, (M.utility i (x i)) ^ (M.budget i) :=
      hx_eq ▸ (prod_rpow_le_socialUtility hbudget hcont hsy_feas.1 hy_nn (fun _ => le_rfl)).trans
        (hs.2 sy hsy_feas)
    have hprod_y_eq : ∏ i : I, (M.utility i (y i)) ^ (M.budget i) =
        (∏ i : I, (M.budget i / expenditure p (x i)) ^ (M.budget i)) *
          ∏ i : I, (M.utility i (x i)) ^ (M.budget i) := by
      simp_rw [y, fun i => hhom i (hx_nn i) (div_pos (hbudget i) (hm_pos i)),
        fun i => Real.mul_rpow (div_pos (hbudget i) (hm_pos i)).le (hux_pos i).le, prod_mul_distrib]
    have hratio_le1 : ∏ i : I, (M.budget i / expenditure p (x i)) ^ (M.budget i) ≤ 1 :=
      le_of_mul_le_mul_right (by simpa only [one_mul, ← hprod_y_eq] using hprod_y_le)
        (hx_eq ▸ hs_u_pos)
    have hinv_ge1 : 1 ≤ ∏ i : I, (expenditure p (x i) / M.budget i) ^ (M.budget i) := by
      have hprod_one : (∏ i : I, (M.budget i / expenditure p (x i)) ^ (M.budget i)) *
          (∏ i : I, (expenditure p (x i) / M.budget i) ^ (M.budget i)) = 1 := by
        rw [← prod_mul_distrib]
        exact prod_eq_one fun i _ => by
          rw [← Real.mul_rpow (div_pos (hbudget i) (hm_pos i)).le
            (div_pos (hm_pos i) (hbudget i)).le]
          have : M.budget i / expenditure p (x i) * (expenditure p (x i) / M.budget i) = 1 := by
            field_simp [(hbudget i).ne', (hm_pos i).ne']
          rw [this, Real.one_rpow]
      have hpos_r : 0 < ∏ i : I, (expenditure p (x i) / M.budget i) ^ (M.budget i) :=
        prod_pos fun i _ => Real.rpow_pos_of_pos (div_pos (hm_pos i) (hbudget i)) _
      nlinarith
    have ham_eq : ∑ i : I, M.budget i * (expenditure p (x i) / M.budget i) =
        ∑ i : I, expenditure p (x i) :=
      sum_congr rfl fun i _ => mul_div_cancel₀ _ (hbudget i).ne'
    have hgm_le := Real.geom_mean_le_arith_mean_weighted univ M.budget
      (fun i => expenditure p (x i) / M.budget i) (fun i _ => (hbudget i).le) hsum_e
      (fun i _ => (div_pos (hm_pos i) (hbudget i)).le)
    have hsum_m_eq1 : ∑ i : I, expenditure p (x i) = 1 := le_antisymm hsum_m_le1 (by linarith)
    have hgm_eq_am : ∏ i : I, (expenditure p (x i) / M.budget i) ^ (M.budget i) =
        ∑ i : I, M.budget i * (expenditure p (x i) / M.budget i) :=
      le_antisymm hgm_le (by linarith)
    have hratio_const : ∀ i : I, expenditure p (x i) / M.budget i = 1 := fun i => by
      by_contra hne
      have hnotconst : ∃ i ∈ (univ : Finset I),
          expenditure p (x i) / M.budget i ≠
            ∑ k : I, M.budget k * (expenditure p (x k) / M.budget k) :=
        ⟨i, mem_univ i, by rwa [ham_eq, hsum_m_eq1]⟩
      have hlt := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos' univ M.budget
        (fun k => expenditure p (x k) / M.budget k) (fun k _ => hbudget k) hsum_e
        (fun k _ => (div_pos (hm_pos k) (hbudget k)).le)).2 hnotconst
      linarith
    have hexp_eq_e : ∀ i : I, expenditure p (x i) = M.budget i := fun i =>
      (div_eq_one_iff_eq (hbudget i).ne').1 (hratio_const i)
    have hsum_x_eq_s : ∀ g : G, ∑ i : I, x i g = s g := by
      have hdiff0 : ∑ g : G, p g * (s g - ∑ i : I, x i g) = 0 := by
        have h1 : ∑ g : G, p g * (s g - ∑ i : I, x i g) =
            expenditure p s - ∑ i : I, expenditure p (x i) := by
          simp only [mul_sub, sum_sub_distrib, ← expenditure_eq_sum]
          congr 1
          simp only [expenditure_eq_sum, mul_sum]; exact sum_comm.symm
        have hge0 : 0 ≤ ∑ g : G, p g * (s g - ∑ i : I, x i g) :=
          sum_nonneg fun g _ => mul_nonneg (hp g).le (sub_nonneg.2 (hx_sum g))
        linarith [hs.1.2]
      intro g
      have hg0 := (sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hp k).le (sub_nonneg.2 (hx_sum k))).1 hdiff0 g (mem_univ g)
      exact (sub_eq_zero.1 ((mul_eq_zero.1 hg0).resolve_left (hp g).ne')).symm
    refine ⟨x, fun i => ?_, hsum_x_eq_s⟩
    rw [FisherMarket.mem_demandSet, Market.mem_demandSet]
    refine ⟨⟨hx_nn i, (hexp_eq_e i).le⟩, fun b hb => ?_⟩
    classical
    let z : I → G → ℝ := Function.update x i b
    let sz : G → ℝ := fun g => ∑ k : I, z k g
    have hz_nn : ∀ k g, 0 ≤ z k g := fun k g => by
      by_cases hk : k = i
      · subst hk; simp [z, hb.1 g]
      · simp [z, hk, hx_nn k g]
    have hsz_feas : IsBudgetFeasible p 1 sz := by
      refine ⟨fun g => sum_nonneg fun k _ => hz_nn k g, ?_⟩
      have hexp_z : expenditure p sz = ∑ k : I, expenditure p (z k) := by
        simp only [expenditure_eq_sum, sz, mul_sum]; exact sum_comm
      rw [hexp_z]
      have hsum_upd : ∑ k : I, expenditure p (z k) =
          expenditure p b + ∑ k ∈ univ.erase i, expenditure p (x k) := by
        rw [← add_sum_erase univ (fun k => expenditure p (z k)) (mem_univ i)]
        simp only [z, Function.update_self]
        congr 1
        exact sum_congr rfl fun k hk => by simp [(mem_erase.1 hk).1]
      have hsum_x_split : expenditure p (x i) + ∑ k ∈ univ.erase i, expenditure p (x k) = 1 :=
        (add_sum_erase univ (fun k => expenditure p (x k)) (mem_univ i)).trans hsum_m_eq1
      linarith [hb.2, hexp_eq_e i]
    have hprod_le : ∏ k : I, (M.utility k (z k)) ^ (M.budget k) ≤
        ∏ k : I, (M.utility k (x k)) ^ (M.budget k) :=
      hx_eq ▸ (prod_rpow_le_socialUtility hbudget hcont hsz_feas.1 hz_nn (fun _ => le_rfl)).trans
        (hs.2 sz hsz_feas)
    rw [← mul_prod_erase univ (fun k => (M.utility k (z k)) ^ (M.budget k)) (mem_univ i),
      ← mul_prod_erase univ (fun k => (M.utility k (x k)) ^ (M.budget k)) (mem_univ i)] at hprod_le
    have herase_eq : ∏ k ∈ univ.erase i, (M.utility k (z k)) ^ (M.budget k) =
        ∏ k ∈ univ.erase i, (M.utility k (x k)) ^ (M.budget k) :=
      prod_congr rfl fun k hk => by simp only [z, Function.update_of_ne (mem_erase.1 hk).1]
    have herase_pos : 0 < ∏ k ∈ univ.erase i, (M.utility k (x k)) ^ (M.budget k) :=
      prod_pos fun k _ => Real.rpow_pos_of_pos (hux_pos k) _
    rw [herase_eq] at hprod_le
    have hrpow_le : (M.utility i b) ^ (M.budget i) ≤ (M.utility i (x i)) ^ (M.budget i) := by
      simpa only [z, Function.update_self] using le_of_mul_le_mul_right hprod_le herase_pos
    exact (Real.rpow_le_rpow_iff (hu_nn i b hb.1) (hux_pos i).le (hbudget i)).1 hrpow_le
  · rintro ⟨x, hdem, hsum_x⟩
    have hx_nn : ∀ i g, 0 ≤ x i g := fun i g =>
      (Market.mem_demandSet.1 (M.mem_demandSet.1 (hdem i))).1.1 g
    have hs_nn : ∀ g, 0 ≤ s g := fun g => hsum_x g ▸ sum_nonneg fun i _ => hx_nn i g
    have hs_exp : expenditure p s ≤ 1 := by
      calc expenditure p s = ∑ i : I, expenditure p (x i) := by
              simp only [expenditure_eq_sum, ← hsum_x, mul_sum]; exact sum_comm
        _ ≤ ∑ i : I, M.budget i :=
              sum_le_sum fun i _ => (Market.mem_demandSet.1 (M.mem_demandSet.1 (hdem i))).1.2
        _ = 1 := hsum_e
    have hux_pos : ∀ i : I, 0 < M.utility i (x i) := fun i => by
      obtain ⟨b, hb_feas, hub⟩ := hfeas_pos i
      exact hub.trans_le ((Market.mem_demandSet.1 (M.mem_demandSet.1 (hdem i))).2 b hb_feas)
    rw [Market.mem_demandSet]
    refine ⟨⟨hs_nn, hs_exp⟩, fun s' hs' => ?_⟩
    obtain ⟨y, hy_nn, hy_sum, hy_eq, _⟩ := exists_socialUtility_eq hbudget hcont hs'.1
    have hratio : ∀ i : I, M.utility i (y i) / M.utility i (x i) ≤
        expenditure p (y i) / M.budget i := fun i => by
      rcases (expenditure_nonneg (fun g => (hp g).le) (hy_nn i)).eq_or_lt with h0 | hpy_pos
      · have hy0 : y i = 0 := IsBudgetFeasible.eq_zero_of_zero hp ⟨hy_nn i, h0.symm.le⟩
        rw [hy0, hu0 i, zero_div, expenditure_zero_right, zero_div]
      · set c : ℝ := M.budget i / expenditure p (y i)
        have hc : 0 < c := div_pos (hbudget i) hpy_pos
        have hle := (Market.mem_demandSet.1 (M.mem_demandSet.1 (hdem i))).2 (c • y i)
          ⟨fun g => mul_nonneg hc.le (hy_nn i g),
            by rw [expenditure_smul_right, div_mul_cancel₀ _ hpy_pos.ne']⟩
        rw [hhom i (hy_nn i) hc] at hle
        have hmul : M.budget i * M.utility i (y i) ≤ M.utility i (x i) * expenditure p (y i) := by
          have h1 : M.budget i * M.utility i (y i) / expenditure p (y i) ≤ M.utility i (x i) := by
            simpa only [c, div_mul_eq_mul_div] using hle
          exact (div_le_iff₀ hpy_pos).1 h1
        exact (div_le_div_iff₀ (hux_pos i) (hbudget i)).2 (by linarith)
    have hgm := Real.geom_mean_le_arith_mean_weighted univ M.budget
      (fun i => M.utility i (y i) / M.utility i (x i)) (fun i _ => (hbudget i).le) hsum_e
      (fun i _ => div_nonneg (hu_nn i (y i) (hy_nn i)) (hux_pos i).le)
    have ham_le1 : ∑ i : I, M.budget i * (M.utility i (y i) / M.utility i (x i)) ≤ 1 := by
      calc ∑ i : I, M.budget i * (M.utility i (y i) / M.utility i (x i))
          ≤ ∑ i : I, M.budget i * (expenditure p (y i) / M.budget i) :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hratio i) (hbudget i).le
        _ = ∑ i : I, expenditure p (y i) :=
              sum_congr rfl fun i _ => mul_div_cancel₀ _ (hbudget i).ne'
        _ = ∑ g : G, p g * ∑ i : I, y i g := by
              simp only [expenditure_eq_sum, mul_sum]; exact sum_comm
        _ ≤ expenditure p s' := by
              rw [expenditure_eq_sum]
              exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hy_sum g) (hp g).le
        _ ≤ 1 := hs'.2
    have hprod_div : ∏ i : I, (M.utility i (y i) / M.utility i (x i)) ^ (M.budget i) =
        (∏ i : I, (M.utility i (y i)) ^ (M.budget i)) /
          ∏ i : I, (M.utility i (x i)) ^ (M.budget i) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl fun i _ => Real.div_rpow (hu_nn i (y i) (hy_nn i)) (hux_pos i).le _
    rw [hprod_div] at hgm
    have hden_pos : 0 < ∏ i : I, (M.utility i (x i)) ^ (M.budget i) :=
      prod_pos fun i _ => Real.rpow_pos_of_pos (hux_pos i) _
    have hprod_y_le_x : ∏ i : I, (M.utility i (y i)) ^ (M.budget i) ≤
        ∏ i : I, (M.utility i (x i)) ^ (M.budget i) :=
      (div_le_one hden_pos).1 (hgm.trans ham_le1)
    rw [hy_eq]
    exact hprod_y_le_x.trans
      (prod_rpow_le_socialUtility hbudget hcont hs_nn hx_nn fun g => (hsum_x g).le)

end EisenbergAggregation

end FisherMarket

end Cslib.GameTheory.Market
