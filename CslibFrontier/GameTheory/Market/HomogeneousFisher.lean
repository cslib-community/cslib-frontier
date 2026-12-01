/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.ConvexExchange
public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fisher markets with homogeneous consumers and Eisenberg's convex program

Following Eisenberg (1961) as presented in [CodenottiVaradarajan2007], Section 6.2,
pp. 141–142, when every buyer `i : I` in a `FisherMarket I G` has a concave, positively
homogeneous-of-degree-`1` utility function `u_i : ℝ_+^G → ℝ` and positive money budget `e_i > 0`,
market equilibria are characterized by **Eisenberg's convex program**:

`max ∑ i, e_i * log (u_i (x_i))` subject to `x ≥ 0` and `∑ i, x_{ij} ≤ q_j` for each good `j`.

This module formalizes the complete Section 6.2 development without assuming KKT multipliers as a
hypothesis:

1. **Euler's identity (`IsHomogeneousDegOne.fderivWithin_self_eq`, `sum_partial_mul_eq`):**
   for any positively homogeneous-of-degree-`1` function `u` differentiable within `ℝ_+^G` at
   `x ∈ ℝ_+^G` with Fréchet derivative `L`, `L x = ∑_g L (Pi.single g 1) * x_g = u x` (valid on
   both interior and boundary points of `ℝ_+^G`).
2. **KKT optimality → Fisher market equilibrium (`FisherMarket.IsEisenbergKKT`, pp. 141–142,
   Equations `(6.2)`–`(6.4)`):** any primal-dual triple `(x, π, λ)` satisfying `(6.2)`–`(6.4)`
   exhausts every buyer's budget (`expenditure π (x i) = M.budget i`), places every buyer's bundle
   in `M.demandSet π i`, and yields a free-disposal equilibrium `M.IsEquilibrium x π`; under
   monotonicity of a designated buyer's utility, allocating any zero-price surplus
   `q_g - ∑_i x_{ig}` to that buyer yields an exact-clearing equilibrium (`∑_i x'_{ig} = q_g`,
   p. 142).
3. **Unconditional KKT existence via Farkas' lemma (`FisherMarket.exists_isEisenbergKKT_of_isMaxOn`)
   and full characterization (`FisherMarket.exists_isEquilibrium_iff_isMaxOn_eisenbergObjective`):**
   because the constraints `x ≥ 0`, `∑_i x_{ij} ≤ q_j` are polyhedral, any maximizer `x̄` of
   `M.eisenbergObjective` over positive-utility feasible allocations at which each `u_i` is
   differentiable within `ℝ_+^G` admits nonnegative KKT multipliers `(π, λ)` satisfying
   `(6.2)`–`(6.4)` via `Matrix.exists_nonneg_mulVec_eq_iff`. Conversely, every positive-utility
   Fisher equilibrium for homogeneous utilities maximizes `M.eisenbergObjective`.
4. **Concrete instances:** `LinearFisherMarket` (recovering the Eisenberg–Gale program) and CES
   Fisher markets (`cesUtility (α i) (ρ i)` with `α > 0`, `ρ < 1`, `ρ ≠ 0`), where every Eisenberg
   maximizer under positive budgets and supplies is automatically strictly positive
   (`cesFisherMarket_pos_of_isMaxOn`), hence smooth and exact-clearing without extra hypotheses
   (`cesFisherMarket_exists_isEquilibrium_of_isMaxOn`).

## Main definitions

* `Cslib.GameTheory.Market.IsHomogeneousDegOne`: positive homogeneity of degree `1` on `ℝ_+^G`
  ([CodenottiVaradarajan2007], Section 6.1.5, p. 139).
* `Cslib.GameTheory.Market.FisherMarket.eisenbergObjective`,
  `Cslib.GameTheory.Market.FisherMarket.IsPositiveUtilityAllocation`,
  `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT`: Eisenberg's logarithmic objective, its
  positive-utility feasible domain, and KKT conditions `(6.2)`–`(6.4)`
  ([CodenottiVaradarajan2007], Section 6.2, p. 141).

## Main results

* `Cslib.GameTheory.Market.IsHomogeneousDegOne.fderivWithin_self_eq`,
  `Cslib.GameTheory.Market.IsHomogeneousDegOne.sum_partial_mul_eq`: Euler's homogeneous function
  identity on `ℝ_+^G`.
* `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT.expenditure_eq_budget`,
  `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT.isEquilibrium`,
  `Cslib.GameTheory.Market.FisherMarket.IsEisenbergKKT.exists_isEquilibrium_exactClearing`: KKT
  sufficiency for Fisher market equilibrium (free-disposal and exact-clearing).
* `Cslib.GameTheory.Market.FisherMarket.exists_isEisenbergKKT_of_isMaxOn`: unconditional KKT
  existence from Eisenberg optimality via Farkas' lemma.
* `Cslib.GameTheory.Market.FisherMarket.exists_isEquilibrium_of_isMaxOn_eisenbergObjective`,
  `FisherMarket.exists_isEquilibrium_exactClearing_of_isMaxOn_eisenbergObjective`,
  `Cslib.GameTheory.Market.FisherMarket.IsEquilibrium.isMaxOn_eisenbergObjective`,
  `Cslib.GameTheory.Market.FisherMarket.exists_isEquilibrium_iff_isMaxOn_eisenbergObjective`:
  unconditional equilibrium theorems for Eisenberg's convex program ([CodenottiVaradarajan2007],
  Section 6.2, pp. 141–142).
* `Cslib.GameTheory.Market.hasFDerivAt_cesUtility`,
  `Cslib.GameTheory.Market.cesFisherMarket_pos_of_isMaxOn`,
  `Cslib.GameTheory.Market.cesFisherMarket_exists_isEquilibrium_of_isMaxOn`: Fréchet derivative of
  CES utilities, automatic interiority of CES Eisenberg maximizers, and unconditional CES Fisher
  equilibrium theorem.

## References

* [CodenottiVaradarajan2007], Section 6.1.5, p. 139 and Section 6.2, pp. 141–142
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter Matrix Set
open scoped BigOperators Topology

/-! ### Positive homogeneity of degree `1` and Euler's identity -/

section Euler

variable {G : Type*}

/-- A utility function `u : (G → ℝ) → ℝ` is **positively homogeneous of degree `1`** on `ℝ_+^G`
([CodenottiVaradarajan2007], Section 6.1.5, p. 139) if `u (c • b) = c * u b` for every nonnegative
bundle `b` and scalar `c > 0`. -/
@[expose] def IsHomogeneousDegOne (u : (G → ℝ) → ℝ) : Prop :=
  ∀ ⦃b : G → ℝ⦄, (∀ g, 0 ≤ b g) → ∀ ⦃c : ℝ⦄, 0 < c → u (c • b) = c * u b

/-- Expand a continuous linear functional `L : (G → ℝ) →L[ℝ] ℝ` in the standard coordinate basis
`Pi.single g 1`. -/
theorem continuousLinearMap_apply_eq_sum [Fintype G] [DecidableEq G]
    (L : (G → ℝ) →L[ℝ] ℝ) (v : G → ℝ) :
    L v = ∑ g : G, L (Pi.single g 1) * v g := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Differentiating `t ↦ u (t • x)` at `t = 1` along the nonnegative ray through `x ∈ ℝ_+^G`
gives `HasDerivAt (fun t => u (t • x)) (L x) 1`. -/
theorem hasDerivAt_smul_one_of_hasFDerivWithinAt_nonneg [Finite G] {u : (G → ℝ) → ℝ}
    {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) {L : (G → ℝ) →L[ℝ] ℝ}
    (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    HasDerivAt (fun t : ℝ => u (t • x)) (L x) 1 := by
  have : Fintype G := Fintype.ofFinite G
  have hray : HasDerivWithinAt (fun t : ℝ => t • x) x (Ioi (0 : ℝ)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ => t • x) ((1 : ℝ) • x) 1 :=
      (hasDerivAt_id' (1 : ℝ)).smul_const x
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => t • x) (Ioi (0 : ℝ)) {b : G → ℝ | ∀ g, 0 ≤ b g} :=
    fun t ht g => mul_nonneg (mem_Ioi.1 ht).le (hx g)
  have hL1 : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} ((1 : ℝ) • x) := by
    simpa only [one_smul] using hL
  exact (hL1.comp_hasDerivWithinAt (1 : ℝ) hray hmaps).hasDerivAt (Ioi_mem_nhds zero_lt_one)

/-- **Euler's identity for positively homogeneous degree-`1` functions**
([CodenottiVaradarajan2007], Section 6.2, p. 142): if `u` is positively homogeneous of degree `1` on
`ℝ_+^G` and has Fréchet derivative `L` within `ℝ_+^G` at `x ∈ ℝ_+^G`, then `L x = u x`. -/
theorem IsHomogeneousDegOne.fderivWithin_self_eq [Finite G] {u : (G → ℝ) → ℝ}
    (hhom : IsHomogeneousDegOne u) {x : G → ℝ} (hx : ∀ g, 0 ≤ x g)
    {L : (G → ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    L x = u x := by
  have hcomp := hasDerivAt_smul_one_of_hasFDerivWithinAt_nonneg hx hL
  have hlin : HasDerivAt (fun t : ℝ => t * u x) (u x) 1 := by
    simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (u x)
  have heq : (fun t : ℝ => u (t • x)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ => t * u x) :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht => hhom hx (mem_Ioi.1 ht)
  exact hcomp.unique (hlin.congr_of_eventuallyEq heq)

/-- Partial-derivative coordinate form of **Euler's identity** ([CodenottiVaradarajan2007],
Section 6.2, p. 142): `∑ g, L (Pi.single g 1) * x g = u x`. -/
theorem IsHomogeneousDegOne.sum_partial_mul_eq [Fintype G] [DecidableEq G] {u : (G → ℝ) → ℝ}
    (hhom : IsHomogeneousDegOne u) {x : G → ℝ} (hx : ∀ g, 0 ≤ x g)
    {L : (G → ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt u L {b : G → ℝ | ∀ g, 0 ≤ b g} x) :
    ∑ g : G, L (Pi.single g 1) * x g = u x := by
  rw [← continuousLinearMap_apply_eq_sum L x]
  exact hhom.fderivWithin_self_eq hx hL

end Euler

/-! ### §6.2 Eisenberg's convex program for homogeneous Fisher markets -/

namespace FisherMarket

section EisenbergProgram

variable {I G : Type*} [Fintype I] (M : FisherMarket I G)

/-- **Eisenberg's convex program objective** `∑ i, M.budget i * Real.log (M.utility i (x i))`
(Eisenberg 1961; [CodenottiVaradarajan2007], Section 6.2, p. 141). -/
noncomputable def eisenbergObjective (x : I → G → ℝ) : ℝ :=
  ∑ i : I, M.budget i * Real.log (M.utility i (x i))

theorem eisenbergObjective_eq (x : I → G → ℝ) :
    M.eisenbergObjective x = ∑ i : I, M.budget i * Real.log (M.utility i (x i)) := by rfl

/-- Feasible allocations of `M` giving every buyer strictly positive utility, forming the effective
domain of `M.eisenbergObjective`. -/
@[expose] def IsPositiveUtilityAllocation (x : I → G → ℝ) : Prop :=
  M.IsFeasibleAllocation x ∧ ∀ i : I, 0 < M.utility i (x i)

/-- Replacing buyer `i`'s bundle by `b` changes `M.eisenbergObjective` only in buyer `i`'s term. -/
private theorem eisenbergObjective_update [DecidableEq I] (x : I → G → ℝ) (i : I) (b : G → ℝ) :
    M.eisenbergObjective (Function.update x i b) = M.eisenbergObjective x +
      (M.budget i * Real.log (M.utility i b) - M.budget i * Real.log (M.utility i (x i))) := by
  rw [eisenbergObjective_eq, eisenbergObjective_eq,
    sum_apply_update_of_mem (mem_univ i) (fun j v => M.budget j * Real.log (M.utility j v)),
    ← add_sum_erase _ _ (mem_univ i)]
  ring

variable {M} in
/-- Replacing buyer `i`'s bundle in a positive-utility allocation by a nonnegative bundle of
positive utility gives a positive-utility allocation, as long as the supplies still suffice. -/
private theorem IsPositiveUtilityAllocation.update [DecidableEq I] {x : I → G → ℝ}
    (hx : M.IsPositiveUtilityAllocation x) {i : I} {b : G → ℝ} (hb : ∀ g, 0 ≤ b g)
    (hu : 0 < M.utility i b) (hs : ∀ g, ∑ j, Function.update x i b j g ≤ M.supply g) :
    M.IsPositiveUtilityAllocation (Function.update x i b) := by
  refine ⟨⟨fun j g => ?_, hs⟩, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
  · simpa using hb g
  · simpa [hj] using hx.1.1 j g
  · simpa using hu
  · simpa [hj] using hx.2 j

/-- **Karush–Kuhn–Tucker optimality conditions `(6.2)`–`(6.4)`** for Eisenberg's convex program
([CodenottiVaradarajan2007], Section 6.2, p. 141), with Fréchet derivatives `L i` of `M.utility i`
within `ℝ_+^G` at `x i`, supply multipliers (prices) `π ≥ 0`, and nonnegativity multipliers
`lam ≥ 0`. -/
structure IsEisenbergKKT [DecidableEq G] (x : I → G → ℝ) (L : I → (G → ℝ) →L[ℝ] ℝ)
    (π : G → ℝ) (lam : I → G → ℝ) : Prop where
  /-- Primal allocation is feasible and gives every buyer positive utility. -/
  pos_alloc : M.IsPositiveUtilityAllocation x
  /-- Each buyer's utility is differentiable within `ℝ_+^G` at `x i` with derivative `L i`. -/
  hasFDeriv : ∀ i : I, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  /-- Prices are nonnegative (`π_j ≥ 0`). -/
  price_nonneg : ∀ g : G, 0 ≤ π g
  /-- Nonnegativity multipliers are nonnegative (`λ_{ij} ≥ 0`). -/
  lam_nonneg : ∀ (i : I) (g : G), 0 ≤ lam i g
  /-- Equation `(6.2)`: supply complementary slackness `π_j * (∑_i x_{ij} - q_j) = 0`. -/
  supply_slackness : ∀ g : G, π g * ((∑ i : I, x i g) - M.supply g) = 0
  /-- Equation `(6.3)`: nonnegativity complementary slackness `λ_{ij} * x_{ij} = 0`. -/
  nonneg_slackness : ∀ (i : I) (g : G), lam i g * x i g = 0
  /-- Equation `(6.4)`: stationarity `(e_i / u_i(x_i)) * ∂u_i/∂x_{ij}(x_i) = π_j - λ_{ij}`. -/
  stationarity : ∀ (i : I) (g : G),
    (M.budget i / M.utility i (x i)) * L i (Pi.single g 1) = π g - lam i g

/-- **Budget exhaustion from Eisenberg KKT `(6.3)`–`(6.4)` and Euler's identity**
([CodenottiVaradarajan2007], Section 6.2, p. 142): `expenditure π (x i) = M.budget i`. -/
theorem IsEisenbergKKT.expenditure_eq_budget [Fintype G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam) (hhom : ∀ i, IsHomogeneousDegOne (M.utility i)) (i : I) :
    expenditure π (x i) = M.budget i := by
  have heuler := (hhom i).sum_partial_mul_eq (hkkt.pos_alloc.1.1 i) (hkkt.hasFDeriv i)
  have hUi : 0 < M.utility i (x i) := hkkt.pos_alloc.2 i
  have hsum : (M.budget i / M.utility i (x i)) * ∑ g : G, L i (Pi.single g 1) * x i g =
      ∑ g : G, (π g - lam i g) * x i g := by
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_assoc, hkkt.stationarity i g]
  rw [heuler, div_mul_cancel₀ _ hUi.ne'] at hsum
  have hrhs : ∑ g : G, (π g - lam i g) * x i g = expenditure π (x i) := by
    simp only [sub_mul, hkkt.nonneg_slackness i, sub_zero, expenditure_eq_sum]
  exact hrhs.symm.trans hsum.symm

/-- **Individual demand optimality from Eisenberg KKT** ([CodenottiVaradarajan2007], Section 6.2,
p. 142): for concave homogeneous utilities and positive budgets, `x i ∈ M.demandSet π i`. -/
theorem IsEisenbergKKT.mem_demandSet [Fintype G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam)
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i)) (i : I) :
    x i ∈ M.demandSet π i := by
  have hexp : expenditure π (x i) = M.budget i := hkkt.expenditure_eq_budget hhom i
  have hUi : 0 < M.utility i (x i) := hkkt.pos_alloc.2 i
  have hei : 0 < M.budget i := hbudget i
  rw [FisherMarket.mem_demandSet, Market.mem_demandSet]
  refine ⟨⟨hkkt.pos_alloc.1.1 i, hexp.le⟩, fun y hy => ?_⟩
  have htan := (hconc i).neg.add_le_of_hasFDerivWithinAt
    (hkkt.pos_alloc.1.1 i) hy.1 (hkkt.hasFDeriv i).neg
  simp only [Pi.neg_apply, neg_apply] at htan
  have hdiff_le : M.utility i y - M.utility i (x i) ≤ L i (y - x i) := by linarith
  have hgrad : ∀ g : G, L i (Pi.single g 1) =
      (M.utility i (x i) / M.budget i) * (π g - lam i g) := fun g => by
    have hs := hkkt.stationarity i g
    field_simp [hUi.ne', hei.ne'] at hs ⊢
    linarith
  have hL_eq : L i (y - x i) =
      (M.utility i (x i) / M.budget i) *
        ((expenditure π y - ∑ g : G, lam i g * y g) - M.budget i) := by
    rw [continuousLinearMap_apply_eq_sum]
    simp_rw [hgrad, mul_assoc, ← mul_sum]
    congr 1
    simp only [Pi.sub_apply]
    have h1 : ∑ g : G, (π g - lam i g) * (y g - x i g) =
        (expenditure π y - ∑ g : G, lam i g * y g) -
          (expenditure π (x i) - ∑ g : G, lam i g * x i g) := by
      simp only [expenditure_eq_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun g _ => by ring
    have hlam0 : ∑ g : G, lam i g * x i g = 0 := sum_eq_zero fun g _ => hkkt.nonneg_slackness i g
    rw [h1, hexp, hlam0, sub_zero]
  have hlamy_nn : 0 ≤ ∑ g : G, lam i g * y g :=
    sum_nonneg fun g _ => mul_nonneg (hkkt.lam_nonneg i g) (hy.1 g)
  have hbracket_nonpos : (expenditure π y - ∑ g : G, lam i g * y g) - M.budget i ≤ 0 := by
    linarith [hy.2]
  have hL_nonpos : L i (y - x i) ≤ 0 := by
    rw [hL_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hUi.le hei.le) hbracket_nonpos
  linarith

/-- **KKT sufficiency for free-disposal Fisher market equilibrium** ([CodenottiVaradarajan2007],
Section 6.2, pp. 141–142): any Eisenberg KKT solution `(x, L, π, λ)` for concave homogeneous
utilities with positive budgets forms a Fisher market equilibrium `(x, π)`. -/
theorem IsEisenbergKKT.isEquilibrium [Fintype G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam)
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i)) :
    M.IsEquilibrium x π := by
  refine ⟨hkkt.price_nonneg, fun i => hkkt.mem_demandSet hbudget hconc hhom i,
    hkkt.pos_alloc.1.2, fun g => ?_⟩
  linarith [hkkt.supply_slackness g]

/-- **Exact-clearing Fisher equilibrium via zero-price surplus reassignment**
([CodenottiVaradarajan2007], Section 6.2, p. 142): given a designated buyer `i₀` whose utility is
monotone on `ℝ_+^G`, reassigning any unsold zero-price surplus `M.supply g - ∑ k, x k g` to `i₀`
preserves `M.IsEquilibrium` and achieves exact market clearing `∑ i, x' i g = M.supply g` for every
good `g`. -/
theorem IsEisenbergKKT.exists_isEquilibrium_exactClearing [Fintype G] [DecidableEq G]
    {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ} {π : G → ℝ} {lam : I → G → ℝ}
    (hkkt : M.IsEisenbergKKT x L π lam)
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (i₀ : I)
    (hmono : ∀ ⦃b₁ b₂ : G → ℝ⦄, (∀ g, 0 ≤ b₁ g) → (∀ g, b₁ g ≤ b₂ g) →
      M.utility i₀ b₁ ≤ M.utility i₀ b₂) :
    ∃ x' : I → G → ℝ, M.IsEquilibrium x' π ∧ ∀ g : G, ∑ i : I, x' i g = M.supply g := by
  classical
  have heq := hkkt.isEquilibrium hbudget hconc hhom
  let surplus : G → ℝ := fun g => M.supply g - ∑ k : I, x k g
  have hsurp_nn : ∀ g, 0 ≤ surplus g := fun g => sub_nonneg.2 (hkkt.pos_alloc.1.2 g)
  let x' : I → G → ℝ := fun i g => if i = i₀ then x i₀ g + surplus g else x i g
  have hclear : ∀ g : G, ∑ i : I, x' i g = M.supply g := fun g => by
    have hsplit : ∑ i : I, x' i g = (∑ i : I, x i g) + surplus g := by
      have hsub : ∀ i : I, x' i g = x i g + if i = i₀ then surplus g else 0 := fun i => by
        dsimp only [x']; split_ifs with h <;> simp [h]
      simp_rw [hsub, sum_add_distrib, sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsplit]
    dsimp only [surplus]; ring
  refine ⟨x', ⟨hkkt.price_nonneg, fun i => ?_, fun g => (hclear g).le,
    fun g => by rw [hclear g, sub_self, mul_zero]⟩, hclear⟩
  by_cases hi : i = i₀
  · subst i
    have hdem₀ := Market.mem_demandSet.1 (M.mem_demandSet.1 (heq.2.1 i₀))
    rw [FisherMarket.mem_demandSet, Market.mem_demandSet]
    have hx'i₀_nn : ∀ g, 0 ≤ x' i₀ g := fun g => by
      simp only [x', ↓reduceIte]
      exact add_nonneg (hkkt.pos_alloc.1.1 i₀ g) (hsurp_nn g)
    have hexp_eq : expenditure π (x' i₀) = expenditure π (x i₀) := by
      simp only [expenditure_eq_sum, x', ↓reduceIte, mul_add, sum_add_distrib]
      have hzero : ∑ g : G, π g * surplus g = 0 := sum_eq_zero fun g _ => by
        dsimp only [surplus]; linarith [hkkt.supply_slackness g]
      rw [hzero, add_zero]
    have hu_ge : M.utility i₀ (x i₀) ≤ M.utility i₀ (x' i₀) :=
      hmono (hkkt.pos_alloc.1.1 i₀) fun g => by simp only [x', ↓reduceIte]; linarith [hsurp_nn g]
    exact ⟨⟨hx'i₀_nn, hexp_eq.le.trans hdem₀.1.2⟩, fun y hy => (hdem₀.2 y hy).trans hu_ge⟩
  · have hxeq : x' i = x i := funext fun g => by simp [x', hi]
    rw [hxeq]
    exact heq.2.1 i

/-- **Polyhedral allocation Farkas KKT extraction**: given a gradient table `c : I → G → ℝ` whose
directional derivative `∑ i, ∑ g, c i g * d i g` is nonpositive along every feasible direction `d`
of `{y ≥ 0 | ∑ i, y i g ≤ supply g}` at `x`, Farkas' lemma produces nonnegative multipliers
`(π, lam)` satisfying supply/nonnegativity complementary slackness and `c i g = π g - lam i g`. -/
theorem exists_polyhedralAllocation_kkt_multipliers [Fintype G] {x : I → G → ℝ}
    {supply : G → ℝ} {c : I → G → ℝ}
    (hno : ∀ d : I → G → ℝ,
      (∀ i g, x i g = 0 → 0 ≤ d i g) →
      (∀ g, ∑ i : I, x i g = supply g → ∑ i : I, d i g ≤ 0) →
      ∑ i : I, ∑ g : G, c i g * d i g ≤ 0) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ),
      (∀ g : G, 0 ≤ π g) ∧
      (∀ (i : I) (g : G), 0 ≤ lam i g) ∧
      (∀ g : G, π g * ((∑ i : I, x i g) - supply g) = 0) ∧
      (∀ (i : I) (g : G), lam i g * x i g = 0) ∧
      ∀ (i : I) (g : G), c i g = π g - lam i g := by
  classical
  let cVec : I × G → ℝ := fun ig => c ig.1 ig.2
  let A : Matrix (I × G) (G ⊕ (I × G)) ℝ := Matrix.of fun ig col =>
    match col with
    | Sum.inl g => if ig.2 = g ∧ ∑ i : I, x i g = supply g then 1 else 0
    | Sum.inr ig' => if ig' = ig ∧ x ig.1 ig.2 = 0 then -1 else 0
  have hfarkas : ∀ y : I × G → ℝ, 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ cVec := by
    intro y hy
    have hd_nn : ∀ i g, x i g = 0 → 0 ≤ -y (i, g) := fun i g hx0 => by
      have h1 : 0 ≤ (y ᵥ* A) (Sum.inr (i, g)) := hy (Sum.inr (i, g))
      have hcalc : (y ᵥ* A) (Sum.inr (i, g)) = -y (i, g) := by
        simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply]
        rw [Finset.sum_eq_single (i, g) (fun ig' _ hne => by simp [hne.symm])
          (fun h => (h (mem_univ (i, g))).elim)]
        simp [hx0]
      linarith
    have hd_sup : ∀ g, ∑ i : I, x i g = supply g → ∑ i : I, (-y (i, g)) ≤ 0 := fun g hsup => by
      have h1 : 0 ≤ (y ᵥ* A) (Sum.inl g) := hy (Sum.inl g)
      have hcalc : (y ᵥ* A) (Sum.inl g) = ∑ i : I, y (i, g) := by
        simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, hsup, and_true]
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single g (fun g' _ hne => by simp [hne]) (fun h => (h (mem_univ g)).elim)]
        simp
      rw [hcalc] at h1
      rw [sum_neg_distrib]
      linarith
    have hdir := hno (fun i g => -y (i, g)) hd_nn hd_sup
    have hdot : y ⬝ᵥ cVec = -(∑ i : I, ∑ g : G, c i g * (-y (i, g))) := by
      simp only [dotProduct, cVec, Fintype.sum_prod_type, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring
    linarith
  obtain ⟨u, hu0, hAu⟩ := (Matrix.exists_nonneg_mulVec_eq_iff A cVec).2 hfarkas
  let π : G → ℝ := fun g => if ∑ i : I, x i g = supply g then u (Sum.inl g) else 0
  let lam : I → G → ℝ := fun i g => if x i g = 0 then u (Sum.inr (i, g)) else 0
  refine ⟨π, lam,
    fun g => by dsimp only [π]; split_ifs; exacts [hu0 (Sum.inl g), le_rfl],
    fun i g => by dsimp only [lam]; split_ifs; exacts [hu0 (Sum.inr (i, g)), le_rfl],
    fun g => by
      dsimp only [π]; split_ifs with h; exacts [by rw [h, sub_self, mul_zero], zero_mul _],
    fun i g => by
      dsimp only [lam]; split_ifs with h; exacts [by rw [h, mul_zero], zero_mul _],
    fun i g => ?_⟩
  have h1 := congrFun hAu (i, g)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, cVec] at h1
  have hLsum : (∑ g' : G, (if g = g' ∧ ∑ k : I, x k g' = supply g' then (1 : ℝ) else 0) *
      u (Sum.inl g')) = π g := by
    rw [Finset.sum_eq_single g (fun g' _ hne => by simp [hne.symm])
      (fun h => (h (mem_univ g)).elim)]
    dsimp only [π]; by_cases h : ∑ k : I, x k g = supply g <;> simp [h]
  have hRsum : (∑ ig' : I × G, (if ig' = (i, g) ∧ x i g = 0 then (-1 : ℝ) else 0) *
      u (Sum.inr ig')) = -lam i g := by
    rw [Finset.sum_eq_single (i, g) (fun ig' _ hne => by simp [hne])
      (fun h => (h (mem_univ (i, g))).elim)]
    dsimp only [lam]; by_cases h : x i g = 0 <;> simp [h]
  rw [hLsum, hRsum] at h1
  linarith

/-- **Polyhedral allocation Farkas KKT extraction from Fréchet derivatives**: given a feasible
allocation `x` (`0 ≤ x`, `∑ i, x i g ≤ supply g`) maximizing `∑ i, φ i (y i)` over feasible `y`
satisfying an auxiliary condition `∀ i, y i ∈ S i` that holds eventually around `x i` within
`ℝ_+^G`, if each `φ i` has Fréchet derivative `D i` within `ℝ_+^G` at `x i`, then Farkas' lemma
produces nonnegative multipliers `(π, lam)` satisfying complementary slackness and
`D i (Pi.single g 1) = π g - lam i g`. -/
theorem exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt [Finite G] [DecidableEq G]
    {x : I → G → ℝ} {supply : G → ℝ}
    {φ : I → (G → ℝ) → ℝ} {D : I → (G → ℝ) →L[ℝ] ℝ} {S : I → Set (G → ℝ)}
    (hx_nn : ∀ i g, 0 ≤ x i g)
    (hx_sup : ∀ g, ∑ i : I, x i g ≤ supply g)
    (hD : ∀ i : I, HasFDerivWithinAt (φ i) (D i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i))
    (hS : ∀ i : I, ∀ᶠ b in 𝓝[{b : G → ℝ | ∀ g, 0 ≤ b g}] (x i), b ∈ S i)
    (hmax : ∀ y : I → G → ℝ, (∀ i g, 0 ≤ y i g) → (∀ g, ∑ i : I, y i g ≤ supply g) →
      (∀ i, y i ∈ S i) → ∑ i : I, φ i (y i) ≤ ∑ i : I, φ i (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ),
      (∀ g : G, 0 ≤ π g) ∧
      (∀ (i : I) (g : G), 0 ≤ lam i g) ∧
      (∀ g : G, π g * ((∑ i : I, x i g) - supply g) = 0) ∧
      (∀ (i : I) (g : G), lam i g * x i g = 0) ∧
      ∀ (i : I) (g : G), D i (Pi.single g 1) = π g - lam i g := by
  have : Fintype G := Fintype.ofFinite G
  refine exists_polyhedralAllocation_kkt_multipliers (c := fun i g => D i (Pi.single g 1)) ?_
  intro d hd_nn hd_sup
  have hnn_ev : ∀ i : I, ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ g : G, 0 ≤ (x i + t • d i) g := fun i =>
    eventually_all.2 fun g => (eventually_add_mul_nonneg_nhdsGE (hx_nn i g) (hd_nn i g)).mono
      fun t ht => by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht
  have hsup_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ g : G, ∑ i : I, (x i + t • d i) g ≤ supply g :=
    eventually_all.2 fun g =>
      (eventually_add_mul_le_nhdsGE (hx_sup g) (hd_sup g)).mono fun t ht => by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum] using ht
  have hS_ev : ∀ i : I, ∀ᶠ t in 𝓝[≥] (0 : ℝ), x i + t • d i ∈ S i := fun i => by
    have hcont : ContinuousWithinAt (fun t : ℝ => x i + t • d i) (Ici 0) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
    have htend : Tendsto (fun t : ℝ => x i + t • d i) (𝓝[≥] (0 : ℝ))
        (𝓝[{b : G → ℝ | ∀ g, 0 ≤ b g}] (x i)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa only [zero_smul, add_zero] using hcont.tendsto, hnn_ev i⟩
    exact htend.eventually (hS i)
  have hmax_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (∑ i : I, φ i (x i + t • d i)) ≤ ∑ i : I, φ i (x i + (0 : ℝ) • d i) := by
    filter_upwards [eventually_all.2 hnn_ev, hsup_ev, eventually_all.2 hS_ev] with t h1 h2 h3
    simpa only [zero_smul, add_zero] using hmax (fun i => x i + t • d i) h1 h2 h3
  have hderiv_i : ∀ i : I, HasDerivWithinAt (fun t : ℝ => φ i (x i + t • d i))
      (D i (d i)) (Ici 0) 0 := fun i => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hnn_ev i)
    have hlin : HasDerivWithinAt (fun t : ℝ => x i + t • d i) (d i) (Icc 0 (δ / 2)) 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (d i)).const_add (x i)).hasDerivWithinAt
          (s := Icc 0 (δ / 2))
    have hmaps : MapsTo (fun t : ℝ => x i + t • d i) (Icc 0 (δ / 2))
        {b : G → ℝ | ∀ g, 0 ≤ b g} := fun t ht g => by
      have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Ici (0 : ℝ) := by
        refine ⟨?_, ht.1⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        linarith [ht.2]
      exact hsub hmem g
    have hD0 : HasFDerivWithinAt (φ i) (D i) {b : G → ℝ | ∀ g, 0 ≤ b g}
        (x i + (0 : ℝ) • d i) := by simpa only [zero_smul, add_zero] using hD i
    exact (hD0.comp_hasDerivWithinAt 0 hlin hmaps).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE (half_pos hδ))
  have hnonpos := hasDerivWithinAt_nonpos_of_eventually_le
    (HasDerivWithinAt.fun_sum fun i _ => hderiv_i i) hmax_ev
  have heq : (∑ i : I, D i (d i)) = ∑ i : I, ∑ g : G, D i (Pi.single g 1) * d i g :=
    sum_congr rfl fun i _ => continuousLinearMap_apply_eq_sum (D i) (d i)
  linarith

/-- **Unconditional KKT existence for Eisenberg's convex program via Farkas' lemma**
([CodenottiVaradarajan2007], Section 6.2, p. 141): every maximizer `x` of `M.eisenbergObjective`
over `{y | M.IsPositiveUtilityAllocation y}` at which each `M.utility i` has Fréchet derivative
`L i` within `ℝ_+^G` admits nonnegative KKT multipliers `(π, lam)` satisfying `(6.2)`–`(6.4)`. -/
theorem exists_isEisenbergKKT_of_isMaxOn [Finite G] [DecidableEq G] {M : FisherMarket I G}
    {x : I → G → ℝ} {L : I → (G → ℝ) →L[ℝ] ℝ}
    (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (hL : ∀ i : I, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (π : G → ℝ) (lam : I → G → ℝ), M.IsEisenbergKKT x L π lam := by
  have : Fintype G := Fintype.ofFinite G
  have hS : ∀ i : I, ∀ᶠ b in 𝓝[{b : G → ℝ | ∀ g, 0 ≤ b g}] (x i),
      b ∈ {b : G → ℝ | 0 < M.utility i b} := fun i =>
    (hL i).continuousWithinAt.eventually (Ioi_mem_nhds (hx.2 i))
  have hD : ∀ i : I, HasFDerivWithinAt (fun b => M.budget i * Real.log (M.utility i b))
      (M.budget i • ((M.utility i (x i))⁻¹ • L i)) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i) :=
    fun i => ((Real.hasDerivAt_log (hx.2 i).ne').comp_hasFDerivWithinAt (x i) (hL i)).const_mul
      (M.budget i)
  obtain ⟨π, lam, hπ, hlam, hsup_cs, hnn_cs, hstat⟩ :=
    exists_polyhedralAllocation_kkt_multipliers_of_hasFDerivWithinAt hx.1.1 hx.1.2 hD hS
      (fun y h1 h2 h3 => isMaxOn_iff.1 hmax y ⟨⟨h1, h2⟩, h3⟩)
  exact ⟨π, lam, hx, hL, hπ, hlam, hsup_cs, hnn_cs, fun i g => by
    simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc] using hstat i g⟩

/-- **Eisenberg's Equilibrium Theorem (unconditional headline)** (Eisenberg 1961;
[CodenottiVaradarajan2007], Section 6.2, pp. 141–142): in a Fisher market with positive buyer
budgets and concave, positively homogeneous-of-degree-`1` utilities, any optimal solution `x` of
Eisenberg's convex program `max ∑ i, e_i log u_i(x_i)` over positive-utility feasible allocations
at which each `u_i` is differentiable within `ℝ_+^G` admits nonnegative prices `π` forming a Fisher
market equilibrium `(x, π)` with exact budget exhaustion `expenditure π (x i) = M.budget i`. -/
theorem exists_isEquilibrium_of_isMaxOn_eisenbergObjective [Fintype G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (hdiff : ∀ i : I, DifferentiableWithinAt ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ π : G → ℝ, M.IsEquilibrium x π ∧ ∀ i : I, expenditure π (x i) = M.budget i := by
  classical
  let L : I → (G → ℝ) →L[ℝ] ℝ := fun i =>
    fderivWithin ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  have hL : ∀ i : I, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i) :=
    fun i => (hdiff i).hasFDerivWithinAt
  obtain ⟨π, lam, hkkt⟩ := exists_isEisenbergKKT_of_isMaxOn hx hmax hL
  exact ⟨π, hkkt.isEquilibrium hbudget hconc hhom, hkkt.expenditure_eq_budget hhom⟩

/-- **Exact-clearing Eisenberg Equilibrium Theorem** ([CodenottiVaradarajan2007], Section 6.2,
p. 142): under the hypotheses of `exists_isEquilibrium_of_isMaxOn_eisenbergObjective` together with
a designated buyer `i₀` whose utility is monotone on `ℝ_+^G`, reassigning any zero-price surplus
yields an exact-clearing Fisher market equilibrium `(x', π)` (`∑ i, x' i g = M.supply g`). -/
theorem exists_isEquilibrium_exactClearing_of_isMaxOn_eisenbergObjective [Fintype G]
    {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (i₀ : I)
    (hmono : ∀ ⦃b₁ b₂ : G → ℝ⦄, (∀ g, 0 ≤ b₁ g) → (∀ g, b₁ g ≤ b₂ g) →
      M.utility i₀ b₁ ≤ M.utility i₀ b₂)
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (hdiff : ∀ i : I, DifferentiableWithinAt ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    ∃ (x' : I → G → ℝ) (π : G → ℝ),
      M.IsEquilibrium x' π ∧ ∀ g : G, ∑ i : I, x' i g = M.supply g := by
  classical
  let L : I → (G → ℝ) →L[ℝ] ℝ := fun i =>
    fderivWithin ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)
  have hL : ∀ i : I, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i) :=
    fun i => (hdiff i).hasFDerivWithinAt
  obtain ⟨π, lam, hkkt⟩ := exists_isEisenbergKKT_of_isMaxOn hx hmax hL
  obtain ⟨x', heq, hclr⟩ := hkkt.exists_isEquilibrium_exactClearing hbudget hconc hhom i₀ hmono
  exact ⟨x', π, heq, hclr⟩

/-- **Converse of Eisenberg's theorem**: in any Fisher market with positive budgets and positively
homogeneous degree-`1` utilities (no concavity or differentiability required), every
positive-utility equilibrium allocation `x` globally maximizes `M.eisenbergObjective` over all
positive-utility feasible allocations. -/
theorem IsEquilibrium.isMaxOn_eisenbergObjective [Fintype G] {M : FisherMarket I G}
    {x : I → G → ℝ} {π : G → ℝ} (heq : M.IsEquilibrium x π)
    (hbudget : ∀ i, 0 < M.budget i)
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    (hpos : ∀ i, 0 < M.utility i (x i)) :
    IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x := by
  -- Every buyer exhausts their budget by degree-1 homogeneity and `u_i(x_i) > 0`.
  have hexp_eq : ∀ i : I, expenditure π (x i) = M.budget i := fun i => by
    have hdem := Market.mem_demandSet.1 (M.mem_demandSet.1 (heq.2.1 i))
    refine le_antisymm hdem.1.2 (le_of_not_gt fun hlt => ?_)
    rcases (expenditure_nonneg heq.1 hdem.1.1).eq_or_lt with hexp0 | hexp_pos
    · have h2 : IsBudgetFeasible π (M.budget i) ((2 : ℝ) • x i) :=
        ⟨fun g => mul_nonneg (by norm_num) (hdem.1.1 g),
          by rw [expenditure_smul_right, ← hexp0, mul_zero]; exact (hbudget i).le⟩
      have hle := hdem.2 _ h2
      rw [hhom i hdem.1.1 two_pos] at hle
      linarith [hpos i]
    · set c : ℝ := M.budget i / expenditure π (x i)
      have hc1 : 1 < c := (one_lt_div hexp_pos).2 hlt
      have hc_feas : IsBudgetFeasible π (M.budget i) (c • x i) :=
        ⟨fun g => mul_nonneg (by linarith) (hdem.1.1 g),
          by rw [expenditure_smul_right, div_mul_cancel₀ _ hexp_pos.ne']⟩
      have hle := hdem.2 _ hc_feas
      rw [hhom i hdem.1.1 (by linarith)] at hle
      nlinarith [hpos i]
  have hsup_eq : expenditure π M.supply = M.totalBudget := by
    calc expenditure π M.supply
        = ∑ g : G, π g * ∑ i : I, x i g :=
            (expenditure_eq_sum π M.supply).trans
              (sum_congr rfl fun g _ => by linarith [heq.2.2.2 g])
      _ = ∑ i : I, expenditure π (x i) := by
            simp only [expenditure_eq_sum, mul_sum]; exact sum_comm
      _ = M.totalBudget := (sum_congr rfl fun i _ => hexp_eq i).trans M.totalBudget_eq_sum.symm
  rw [isMaxOn_iff]
  intro y hy
  -- For each buyer `i`, homogeneity and optimality give `u_i(y_i) / u_i(x_i) ≤ π · y_i / e_i`.
  have hratio : ∀ i : I, M.utility i (y i) / M.utility i (x i) ≤
      expenditure π (y i) / M.budget i := fun i => by
    have hdem := Market.mem_demandSet.1 (M.mem_demandSet.1 (heq.2.1 i))
    have hpy_pos : 0 < expenditure π (y i) := by
      refine lt_of_le_of_ne (expenditure_nonneg heq.1 (hy.1.1 i)) fun h0 => ?_
      set c : ℝ := (M.utility i (x i) + 1) / M.utility i (y i)
      have hc : 0 < c := div_pos (by linarith [hpos i]) (hy.2 i)
      have hc_feas : IsBudgetFeasible π (M.budget i) (c • y i) :=
        ⟨fun g => mul_nonneg hc.le (hy.1.1 i g),
          by rw [expenditure_smul_right, ← h0, mul_zero]; exact (hbudget i).le⟩
      have hle := hdem.2 _ hc_feas
      rw [hhom i (hy.1.1 i) hc, div_mul_cancel₀ _ (hy.2 i).ne'] at hle
      linarith
    set c : ℝ := M.budget i / expenditure π (y i)
    have hc : 0 < c := div_pos (hbudget i) hpy_pos
    have hc_feas : IsBudgetFeasible π (M.budget i) (c • y i) :=
      ⟨fun g => mul_nonneg hc.le (hy.1.1 i g),
        by rw [expenditure_smul_right, div_mul_cancel₀ _ hpy_pos.ne']⟩
    have hle := hdem.2 _ hc_feas
    rw [hhom i (hy.1.1 i) hc] at hle
    have hmul : M.budget i * M.utility i (y i) ≤ M.utility i (x i) * expenditure π (y i) := by
      have h1 := (div_mul_eq_mul_div (M.budget i) (expenditure π (y i)) (M.utility i (y i))).symm ▸
        hle
      exact (div_le_iff₀ hpy_pos).1 h1
    exact (div_le_div_iff₀ (hpos i) (hbudget i)).2 (by linarith)
  have hdiff : M.eisenbergObjective y - M.eisenbergObjective x ≤ 0 := by
    calc M.eisenbergObjective y - M.eisenbergObjective x
        = ∑ i : I, M.budget i * (Real.log (M.utility i (y i)) - Real.log (M.utility i (x i))) := by
            simp only [eisenbergObjective, ← sum_sub_distrib, ← mul_sub]
      _ ≤ ∑ i : I, M.budget i * (M.utility i (y i) / M.utility i (x i) - 1) :=
            sum_le_sum fun i _ => by
              rw [← Real.log_div (hy.2 i).ne' (hpos i).ne']
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hy.2 i) (hpos i))) (hbudget i).le
      _ ≤ ∑ i : I, (expenditure π (y i) - M.budget i) :=
            sum_le_sum fun i _ => by
              have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hratio i) 1) (hbudget i).le
              have h2 : M.budget i * (expenditure π (y i) / M.budget i - 1) =
                  expenditure π (y i) - M.budget i := by
                rw [mul_sub, mul_one, mul_div_cancel₀ _ (hbudget i).ne']
              exact h1.trans_eq h2
      _ = (∑ g : G, π g * ∑ i : I, y i g) - M.totalBudget := by
            rw [sum_sub_distrib, ← M.totalBudget_eq_sum]
            congr 1
            simp only [expenditure_eq_sum, mul_sum]
            exact sum_comm
      _ ≤ expenditure π M.supply - M.totalBudget :=
            sub_le_sub_right ((expenditure_eq_sum π M.supply).symm ▸
              sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hy.1.2 g) (heq.1 g)) _
      _ = 0 := by rw [hsup_eq, sub_self]
  linarith

/-- **Full equivalence of Eisenberg's convex program** (Eisenberg 1961;
[CodenottiVaradarajan2007], Section 6.2, pp. 141–142): for a Fisher market with positive budgets,
concave positively homogeneous-of-degree-`1` utilities, and a positive-utility feasible allocation
`x` at which each `M.utility i` is differentiable within `ℝ_+^G`, `x` participates in a Fisher
market equilibrium `(x, π)` if and only if `x` maximizes `M.eisenbergObjective` over
`{y | M.IsPositiveUtilityAllocation y}`. -/
theorem exists_isEquilibrium_iff_isMaxOn_eisenbergObjective [Fintype G] {M : FisherMarket I G}
    (hbudget : ∀ i, 0 < M.budget i)
    (hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hhom : ∀ i, IsHomogeneousDegOne (M.utility i))
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hdiff : ∀ i : I, DifferentiableWithinAt ℝ (M.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i)) :
    (∃ π : G → ℝ, M.IsEquilibrium x π) ↔
      IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x :=
  ⟨fun ⟨_, heq⟩ => heq.isMaxOn_eisenbergObjective hbudget hhom hx.2,
    fun hmax =>
      let ⟨π, heq, _⟩ :=
        exists_isEquilibrium_of_isMaxOn_eisenbergObjective hbudget hconc hhom hx hmax hdiff
      ⟨π, heq⟩⟩

end EisenbergProgram

end FisherMarket

/-! ### Concrete instances: Linear Fisher markets and CES Fisher markets -/

section Instances

variable {I G : Type*} [Fintype G]

/-- Linear utility `linearUtility v` is positively homogeneous of degree `1` on `ℝ_+^G`. -/
theorem isHomogeneousDegOne_linearUtility (v : G → ℝ) :
    IsHomogeneousDegOne (linearUtility v) := by
  intro b _ c _
  simp only [linearUtility_eq_sum, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun g _ => by ring

/-- Linear utility `linearUtility v` is concave on `ℝ_+^G`. -/
theorem concaveOn_linearUtility (v : G → ℝ) :
    ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (linearUtility v) := by
  refine ⟨fun x hx y hy a b ha hb _ g => add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hb (hy g)),
    fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [linearUtility_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun g _ => by ring

/-- Linear utility `linearUtility v` is Fréchet differentiable everywhere. -/
theorem differentiableAt_linearUtility (v b : G → ℝ) :
    DifferentiableAt ℝ (linearUtility v) b := by
  have heq : linearUtility v = fun x : G → ℝ => ∑ g : G, v g * x g :=
    funext fun x => linearUtility_eq_sum v x
  rw [heq]
  exact DifferentiableAt.fun_sum fun g _ =>
    (differentiableAt_const (v g)).mul (differentiableAt_pi.1 differentiableAt_id g)

/-- On `LinearFisherMarket`, `toFisherMarket.eisenbergObjective` coincides with
`LinearFisherMarket.eisenbergGaleObjective`. -/
theorem LinearFisherMarket.toFisherMarket_eisenbergObjective [Fintype I]
    (M : LinearFisherMarket I G) (x : I → G → ℝ) :
    M.toFisherMarket.eisenbergObjective x = M.eisenbergGaleObjective x := by
  simp only [FisherMarket.eisenbergObjective_eq, LinearFisherMarket.eisenbergGaleObjective_eq,
    LinearFisherMarket.toFisherMarket_budget, LinearFisherMarket.toFisherMarket_utility,
    LinearFisherMarket.buyerUtility_eq]

/-- CES utility `cesUtility α ρ` (`α ≥ 0`, `ρ ≠ 0`) is positively homogeneous of degree `1`. -/
theorem isHomogeneousDegOne_cesUtility {α : G → ℝ} {ρ : ℝ}
    (hα : ∀ g, 0 ≤ α g) (hρ : ρ ≠ 0) :
    IsHomogeneousDegOne (cesUtility α ρ) :=
  fun _ hb _ hc => cesUtility_smul hα hρ hb hc

/-- Explicit Fréchet derivative of `cesUtility α ρ` at any strictly positive bundle `b > 0`
(`α > 0`, `ρ ≠ 0`). -/
theorem hasFDerivAt_cesUtility [Nonempty G] {α b : G → ℝ} {ρ : ℝ}
    (hα : ∀ g, 0 < α g) (hρ : ρ ≠ 0) (hb : ∀ g, 0 < b g) :
    HasFDerivAt (cesUtility α ρ)
      (((∑ k : G, α k * (b k) ^ ρ) ^ (1 / ρ - 1)) •
        ∑ g : G, (α g * (b g) ^ (ρ - 1)) • ContinuousLinearMap.proj (R := ℝ) g) b := by
  set S : ℝ := ∑ k : G, α k * (b k) ^ ρ
  have hS_pos : 0 < S :=
    sum_pos (fun k _ => mul_pos (hα k) (Real.rpow_pos_of_pos (hb k) ρ)) univ_nonempty
  have hterm : ∀ g : G,
      HasFDerivAt (fun x : G → ℝ => α g * (x g) ^ ρ)
        ((α g * (ρ * (b g) ^ (ρ - 1))) • ContinuousLinearMap.proj (R := ℝ) g) b := fun g => by
    have hproj : HasFDerivAt (fun x : G → ℝ => x g) (ContinuousLinearMap.proj (R := ℝ) g) b :=
      hasFDerivAt_apply g b
    have hrpow : HasDerivAt (fun t : ℝ => t ^ ρ) (ρ * (b g) ^ (ρ - 1)) (b g) :=
      Real.hasDerivAt_rpow_const (Or.inl (hb g).ne')
    have hcomp := (hrpow.comp_hasFDerivAt b hproj).const_mul (α g)
    simp only [Function.comp_apply, smul_smul] at hcomp
    exact hcomp
  have hsum : HasFDerivAt (fun x : G → ℝ => ∑ g : G, α g * (x g) ^ ρ)
      (∑ g : G, (α g * (ρ * (b g) ^ (ρ - 1))) • ContinuousLinearMap.proj (R := ℝ) g) b :=
    HasFDerivAt.fun_sum fun g _ => hterm g
  have houter : HasDerivAt (fun t : ℝ => t ^ (1 / ρ)) ((1 / ρ) * S ^ (1 / ρ - 1)) S :=
    Real.hasDerivAt_rpow_const (Or.inl hS_pos.ne')
  have hcomp := houter.comp_hasFDerivAt b hsum
  have hev : cesUtility α ρ =ᶠ[𝓝 b] fun x : G → ℝ => (∑ g : G, α g * (x g) ^ ρ) ^ (1 / ρ) := by
    have hopen : IsOpen {x : G → ℝ | ∀ g, 0 < x g} := by
      simpa only [Set.ofPred_forall] using
        isOpen_iInter_of_finite fun g : G => isOpen_lt continuous_const (continuous_apply g)
    exact Filter.eventually_of_mem (hopen.mem_nhds hb) fun x hx => cesUtility_of_bundle_pos α ρ hx
  have hfinal := hcomp.congr_of_eventuallyEq hev
  convert hfinal using 1
  ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  field_simp [hρ]

/-- **Automatic strict positivity of CES Eisenberg maximizers**: in a Fisher market with CES
utilities `cesUtility (α i) (ρ i)` (`α > 0`, `ρ < 1`, `ρ ≠ 0`), positive buyer budgets, and
positive good supplies, every maximizer `x` of `M.eisenbergObjective` over positive-utility feasible
allocations assigns strictly positive quantity `0 < x i g` of every good to every buyer. -/
theorem cesFisherMarket_pos_of_isMaxOn [Fintype I] {M : FisherMarket I G}
    {α : I → G → ℝ} {ρ : I → ℝ}
    (hutil : ∀ i, M.utility i = cesUtility (α i) (ρ i))
    (hα : ∀ i g, 0 < α i g) (hρ1 : ∀ i, ρ i < 1) (hρ0 : ∀ i, ρ i ≠ 0)
    (hbudget : ∀ i, 0 < M.budget i) (hsupply : ∀ g, 0 < M.supply g)
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x)
    (i₀ : I) (g₀ : G) :
    0 < x i₀ g₀ := by
  classical
  by_contra hnot
  have hx0 : x i₀ g₀ = 0 := le_antisymm (not_lt.1 hnot) (hx.1.1 i₀ g₀)
  rcases lt_or_gt_of_ne (hρ0 i₀) with hneg | hpos
  · have hu0 : M.utility i₀ (x i₀) = 0 := by
      rw [hutil i₀]
      exact cesUtility_of_neg_of_exists_nonpos (α i₀) hneg ⟨g₀, hx0.le⟩
    linarith [hx.2 i₀]
  -- For `0 < ρ i₀`, since `x i₀ g₀ = 0`, an extra bundle `z ≥ 0` raises buyer `i₀`'s term of the
  -- objective by at least `(e₀ / ρ₀) log (1 + α₀ (z g₀) ^ ρ₀ / U₀)`, of order `(z g₀) ^ ρ₀`.
  set U₀ : ℝ := ∑ g : G, α i₀ g * x i₀ g ^ ρ i₀ with hU₀_def
  have hux : M.utility i₀ (x i₀) = U₀ ^ (1 / ρ i₀) := by rw [hutil i₀, cesUtility_of_pos_exp hpos]
  have hU₀ : 0 < U₀ := by
    refine (sum_nonneg fun g _ => mul_nonneg (hα i₀ g).le
      (Real.rpow_nonneg (hx.1.1 i₀ g) _)).lt_of_ne fun h => ?_
    have h0 := hx.2 i₀
    rw [hux, hU₀_def, ← h, Real.zero_rpow (one_div_pos.2 hpos).ne'] at h0
    exact h0.false
  have hgain : ∀ z : G → ℝ, (∀ g, 0 ≤ z g) → 0 < M.utility i₀ (x i₀ + z) ∧
      M.budget i₀ / ρ i₀ * Real.log (1 + α i₀ g₀ * z g₀ ^ ρ i₀ / U₀) ≤
        M.budget i₀ * Real.log (M.utility i₀ (x i₀ + z)) -
          M.budget i₀ * Real.log (M.utility i₀ (x i₀)) := by
    intro z hz
    refine ⟨(hx.2 i₀).trans_le ?_, ?_⟩
    · rw [hutil i₀]
      exact cesUtility_mono (fun g => (hα i₀ g).le) (hρ0 i₀) (hx.1.1 i₀)
        fun g => le_add_of_nonneg_right (hz g)
    have hw : 0 < U₀ + α i₀ g₀ * z g₀ ^ ρ i₀ :=
      add_pos_of_pos_of_nonneg hU₀ (mul_nonneg (hα i₀ g₀).le (Real.rpow_nonneg (hz g₀) _))
    have hle : U₀ + α i₀ g₀ * z g₀ ^ ρ i₀ ≤ ∑ g : G, α i₀ g * (x i₀ + z) g ^ ρ i₀ := by
      rw [hU₀_def, ← add_sum_erase _ _ (mem_univ g₀), ← add_sum_erase _ _ (mem_univ g₀)]
      simp only [Pi.add_apply, hx0, zero_add, Real.zero_rpow hpos.ne', mul_zero]
      have := sum_le_sum fun g (_ : g ∈ univ.erase g₀) => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx.1.1 i₀ g) (le_add_of_nonneg_right (hz g)) hpos.le) (hα i₀ g).le
      linarith
    have hlog : 1 / ρ i₀ * Real.log (U₀ + α i₀ g₀ * z g₀ ^ ρ i₀) ≤
        Real.log (M.utility i₀ (x i₀ + z)) := by
      rw [← Real.log_rpow hw, hutil i₀, cesUtility_of_pos_exp hpos]
      exact Real.log_le_log (Real.rpow_pos_of_pos hw _)
        (Real.rpow_le_rpow hw.le hle (one_div_pos.2 hpos).le)
    rw [hux, Real.log_rpow hU₀, one_add_div hU₀.ne', Real.log_div hw.ne' hU₀.ne']
    linear_combination mul_le_mul_of_nonneg_left hlog (hbudget i₀).le
  rcases (hx.1.2 g₀).eq_or_lt with hfull | hslack
  · -- Good `g₀` is fully allocated, so some buyer `i₁` holds `c = x i₁ g₀ > 0`. Move the fraction
    -- `t` of `x i₁` to `i₀`: by homogeneity `i₁` loses exactly `e₁ log (1 - t) ≥ -2 e₁ t`, while
    -- `i₀` gains at least `2 K t ^ ρ₀`, which wins for small `t` since `ρ₀ < 1`.
    obtain ⟨i₁, -, hc⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (g := fun i => x i g₀) (by rw [sum_const_zero, hfull]; exact hsupply g₀)
    have hne : i₁ ≠ i₀ := by rintro rfl; exact hc.ne' hx0
    set A : ℝ := α i₀ g₀ * x i₁ g₀ ^ ρ i₀ / U₀
    have hA : 0 < A := div_pos (mul_pos (hα i₀ g₀) (Real.rpow_pos_of_pos hc _)) hU₀
    set K : ℝ := M.budget i₀ * A / (3 * ρ i₀)
    have hK : 0 < K := div_pos (mul_pos (hbudget i₀) hA) (by positivity)
    have hsmall : ∀ p : ℝ, 0 < p → ∀ C : ℝ, 0 < C → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ p < C :=
      fun p hp C hC =>
        ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hp).eventually
          (gt_mem_nhds hC)
    obtain ⟨t, ⟨ht0, ht⟩, htA, htK⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (1 / 2) from
      Ioo_mem_nhdsGT (by norm_num)).and
      ((hsmall _ hpos _ (one_div_pos.2 hA)).and
        (hsmall _ (sub_pos.2 (hρ1 i₀)) _ (div_pos hK (hbudget i₁))))).exists
    have h1t : 0 < 1 - t := by linarith
    have hsmul : x i₁ - t • x i₁ = (1 - t) • x i₁ := by rw [sub_smul, one_smul]
    have hu₁ : M.utility i₁ (x i₁ - t • x i₁) = (1 - t) * M.utility i₁ (x i₁) := by
      rw [hsmul, hutil i₁, cesUtility_smul (fun g => (hα i₁ g).le) (hρ0 i₁) (hx.1.1 i₁) h1t]
    have hz : ∀ g, 0 ≤ (t • x i₁) g := fun g => mul_nonneg ht0.le (hx.1.1 i₁ g)
    obtain ⟨hu₀, hgain₀⟩ := hgain _ hz
    have hx' := hx.update (b := x i₁ - t • x i₁) (fun g => hsmul ▸ mul_nonneg h1t.le (hx.1.1 i₁ g))
      (hu₁ ▸ mul_pos h1t (hx.2 i₁)) fun g => by
        have hle : Function.update x i₁ (x i₁ - t • x i₁) ≤ x :=
          update_le_self_iff.2 (sub_le_self _ (smul_nonneg ht0.le fun g => hx.1.1 i₁ g))
        exact (sum_le_sum fun j _ => hle j g).trans (hx.1.2 g)
    have hy := hx'.update (b := x i₀ + t • x i₁) (fun g => add_nonneg (hx.1.1 i₀ g) (hz g)) hu₀
      fun g => by
        have hsum := congrFun (Fintype.sum_update_sub_add_eq x hne (t • x i₁)) g
        simp only [Finset.sum_apply] at hsum
        exact hsum ▸ hx.1.2 g
    have hobj := isMaxOn_iff.1 hmax _ hy
    rw [FisherMarket.eisenbergObjective_update, FisherMarket.eisenbergObjective_update,
      Function.update_of_ne hne.symm, hu₁, Real.log_mul h1t.ne' (hx.2 i₁).ne'] at hobj
    -- Loss bound `log (1 - t) ≥ -2 t` (as `t ≤ 1 / 2`) and gain bound `log (1 + s) ≥ 2 s / 3`
    -- (as `s = A t ^ ρ₀ ≤ 1`).
    have hloss : -(2 * t) ≤ Real.log (1 - t) := by
      have := Real.one_sub_inv_le_log_of_pos h1t
      have := inv_mul_cancel₀ h1t.ne'
      nlinarith
    have hs : α i₀ g₀ * (t • x i₁) g₀ ^ ρ i₀ / U₀ = A * t ^ ρ i₀ := by
      rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow ht0.le hc.le]; ring
    rw [hs] at hgain₀
    have hs1 : A * t ^ ρ i₀ < 1 := (lt_div_iff₀' hA).1 htA
    have htρ := Real.rpow_pos_of_pos ht0 (ρ i₀)
    have hlog₀ := (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith : A * t ^ ρ i₀ + 2 ≤ 3)).trans (Real.le_log_one_add_of_nonneg (by positivity))
    have hloss_lt : M.budget i₁ * t < K * t ^ ρ i₀ := calc
      M.budget i₁ * t = M.budget i₁ * t ^ (1 - ρ i₀) * t ^ ρ i₀ := by
        rw [mul_assoc, ← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
      _ < K * t ^ ρ i₀ := mul_lt_mul_of_pos_right ((lt_div_iff₀' (hbudget i₁)).1 htK) htρ
    have hKt : M.budget i₀ / ρ i₀ * (2 * (A * t ^ ρ i₀) / 3) = 2 * K * t ^ ρ i₀ := by
      simp only [K]; field_simp
    have := mul_le_mul_of_nonneg_left hlog₀ (div_pos (hbudget i₀) hpos).le
    have := mul_le_mul_of_nonneg_left hloss (hbudget i₁).le
    linarith
  · -- Good `g₀` has unused supply `δ > 0`; giving it to `i₀` strictly raises the objective.
    set δ : ℝ := M.supply g₀ - ∑ i : I, x i g₀ with hδ_def
    have hδ : 0 < δ := sub_pos.2 hslack
    have hz : ∀ g, 0 ≤ (Pi.single g₀ δ : G → ℝ) g := fun g => by
      by_cases hg : g = g₀ <;> simp [hg, hδ.le]
    obtain ⟨hu₀, hgain₀⟩ := hgain _ hz
    have hy := hx.update (b := x i₀ + Pi.single g₀ δ) (fun g => add_nonneg (hx.1.1 i₀ g) (hz g))
        hu₀ fun g => by
          have hsum := add_sum_erase univ (fun j => x j g) (mem_univ i₀)
          rw [sum_apply_update_of_mem (mem_univ i₀) (fun _ (v : G → ℝ) => v g)]
          rcases eq_or_ne g g₀ with rfl | hg
          · simp only [Pi.add_apply, Pi.single_eq_same]
            linarith
          · simp only [Pi.add_apply, Pi.single_eq_of_ne hg, add_zero]
            linarith [hx.1.2 g]
    have hobj := isMaxOn_iff.1 hmax _ hy
    rw [FisherMarket.eisenbergObjective_update] at hobj
    rw [Pi.single_eq_same] at hgain₀
    have := mul_pos (div_pos (hbudget i₀) hpos) (Real.log_pos (lt_add_of_pos_right 1
      (div_pos (mul_pos (hα i₀ g₀) (Real.rpow_pos_of_pos hδ (ρ i₀))) hU₀)))
    linarith

/-- **Unconditional CES Fisher Market Equilibrium via Eisenberg's Program**
([CodenottiVaradarajan2007], Section 6.2, pp. 141–142): in any Fisher market with CES utilities
`cesUtility (α i) (ρ i)` (`α > 0`, `ρ < 1`, `ρ ≠ 0`), positive budgets, and positive supplies,
every maximizer `x` of `M.eisenbergObjective` over positive-utility feasible allocations is
strictly positive and admits strictly positive prices `π` forming an exact-clearing Fisher market
equilibrium `(x, π)`. -/
theorem cesFisherMarket_exists_isEquilibrium_of_isMaxOn [Fintype I] [Nonempty I] [Nonempty G]
    {M : FisherMarket I G} {α : I → G → ℝ} {ρ : I → ℝ}
    (hutil : ∀ i, M.utility i = cesUtility (α i) (ρ i))
    (hα : ∀ i g, 0 < α i g) (hρ1 : ∀ i, ρ i < 1) (hρ0 : ∀ i, ρ i ≠ 0)
    (hbudget : ∀ i, 0 < M.budget i) (hsupply : ∀ g, 0 < M.supply g)
    {x : I → G → ℝ} (hx : M.IsPositiveUtilityAllocation x)
    (hmax : IsMaxOn M.eisenbergObjective {y | M.IsPositiveUtilityAllocation y} x) :
    ∃ π : G → ℝ, (∀ g, 0 < π g) ∧ M.IsEquilibrium x π ∧ ∀ g : G, ∑ i : I, x i g = M.supply g := by
  classical
  have hx_pos : ∀ i g, 0 < x i g :=
    cesFisherMarket_pos_of_isMaxOn hutil hα hρ1 hρ0 hbudget hsupply hx hmax
  have hconc : ∀ i, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i) := fun i =>
    hutil i ▸ concaveOn_cesUtility (hα i) (hρ1 i).le (hρ0 i)
  have hhom : ∀ i, IsHomogeneousDegOne (M.utility i) := fun i =>
    hutil i ▸ isHomogeneousDegOne_cesUtility (fun g => (hα i g).le) (hρ0 i)
  let L : I → (G → ℝ) →L[ℝ] ℝ := fun i =>
    ((∑ k : G, α i k * (x i k) ^ (ρ i)) ^ (1 / ρ i - 1)) •
      ∑ g : G, (α i g * (x i g) ^ (ρ i - 1)) • ContinuousLinearMap.proj (R := ℝ) g
  have hL : ∀ i, HasFDerivWithinAt (M.utility i) (L i) {b : G → ℝ | ∀ g, 0 ≤ b g} (x i) :=
    fun i => (hutil i ▸ hasFDerivAt_cesUtility (hα i) (hρ0 i) (hx_pos i)).hasFDerivWithinAt
  obtain ⟨π, lam, hkkt⟩ := FisherMarket.exists_isEisenbergKKT_of_isMaxOn hx hmax hL
  have hπ_pos : ∀ g : G, 0 < π g := fun g => by
    let i₀ : I := Classical.arbitrary I
    have hlam0 : lam i₀ g = 0 :=
      (mul_eq_zero.1 (hkkt.nonneg_slackness i₀ g)).resolve_right (hx_pos i₀ g).ne'
    have hstat := hkkt.stationarity i₀ g
    rw [hlam0, sub_zero] at hstat
    have hLi_pos : 0 < L i₀ (Pi.single g 1) := by
      dsimp only [L]
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hsum_val :
          ∑ k : G, α i₀ k * (x i₀ k) ^ (ρ i₀ - 1) * (Pi.single (M := fun _ => ℝ) g (1 : ℝ)) k =
            α i₀ g * (x i₀ g) ^ (ρ i₀ - 1) := by
        rw [Finset.sum_eq_single g (fun k _ hkg => by simp [Pi.single_eq_of_ne hkg])
          (fun h => (h (Finset.mem_univ g)).elim)]
        simp only [Pi.single_eq_same, mul_one]
      rw [hsum_val]
      have hS_pos : 0 < ∑ k : G, α i₀ k * (x i₀ k) ^ (ρ i₀) :=
        sum_pos (fun k _ => mul_pos (hα i₀ k) (Real.rpow_pos_of_pos (hx_pos i₀ k) _)) univ_nonempty
      exact mul_pos (Real.rpow_pos_of_pos hS_pos _)
        (mul_pos (hα i₀ g) (Real.rpow_pos_of_pos (hx_pos i₀ g) _))
    rw [← hstat]
    exact mul_pos (div_pos (hbudget i₀) (hx.2 i₀)) hLi_pos
  have heq := hkkt.isEquilibrium hbudget hconc hhom
  exact ⟨π, hπ_pos, heq, fun g => heq.sum_eq_supply_of_price_pos (hπ_pos g)⟩

end Instances

end Cslib.GameTheory.Market
