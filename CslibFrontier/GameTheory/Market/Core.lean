/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.Welfare
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The core of an exchange economy and the Debreu–Scarf replica theorem

In an Arrow–Debreu exchange economy `E : ExchangeMarket I G`, a nonempty coalition `S : Finset I`
**blocks** (improves upon) an allocation `x` if `S` can redistribute its own initial endowments
`∑ i ∈ S, E.endowment i` among its members so that every member of `S` is weakly better off and at
least one member is strictly better off. The **core** (`ExchangeMarket.IsInCore`) consists of all
feasible allocations that no coalition can block ([DebreuScarf1963]).

Building on `CslibFrontier.GameTheory.Market.Welfare`, this module formalizes the cooperative-to-
competitive core theory of exchange economies:

1. **Core inclusion of competitive equilibria**
   (`ExchangeMarket.IsCompetitiveEquilibrium.isInCore`): in any locally nonsatiated exchange
   economy (with no convexity or continuity assumptions), every competitive equilibrium allocation
   belongs to the core, strengthening the First Welfare Theorem (`IsInCore.isParetoOptimal`) and
   individual rationality (`IsInCore.individuallyRational`).
2. **`r`-fold replica economies and equal treatment (`ExchangeMarket.replica`,
   `ExchangeMarket.eq_of_isInCore_replica`):** replicating each trader type `r ≥ 1` times on
   `I × Fin r` preserves competitive equilibria (hence every competitive equilibrium remains in the
   core of `E.replica r` for all `r ≥ 1`). Conversely, when utilities are strictly concave on
   `ℝ_+^G` (`StrictConcaveOn`), the **equal-treatment theorem** ([DebreuScarf1963]) shows via the
   underdog coalition of minimum-utility replicas that every allocation in the core of `E.replica r`
   assigns identical consumption bundles to all replicas of the same type.
3. **Debreu–Scarf core shrinking / equivalence theorem
   (`ExchangeMarket.exists_priceQuasiEquilibrium_of_forall_replica_isInCore`,
   `ExchangeMarket.exists_isCompetitiveEquilibrium_iff_forall_replica_isInCore`):** if a symmetric
   allocation `x` belongs to the core of `E.replica r` for **every** `r ≥ 1` in a locally
   nonsatiated economy with convex preferences (`HasConvexPreferences`), separating `negOrthant G`
   from the finite convex hull of strictly preferred net trades via integer replica coalitions
   produces a nonzero nonnegative price vector `p` supporting `(x, p)` as a price quasi-equilibrium
   of `E` **without lump-sum transfers** (`∀ i, expenditure p (x i) = E.income p i`). Under
   continuity on `ℝ_+^G` and strictly positive endowments (`∀ i g, 0 < E.endowment i g`), `x`
   participates in a competitive equilibrium of `E` if and only if its replication lies in the core
   of `E.replica r` for every `r ≥ 1`.

## Main definitions

* `Cslib.GameTheory.Market.ExchangeMarket.IsBlockedBy`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsInCore`: coalition blocking and the core of an exchange
  market ([DebreuScarf1963]).
* `Cslib.GameTheory.Market.ExchangeMarket.replica`: `r`-fold replica exchange economy on
  `I × Fin r`.

## Main results

* `Cslib.GameTheory.Market.ExchangeMarket.IsInCore.isParetoOptimal`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsInCore.individuallyRational`: core allocations are
  Pareto optimal and individually rational.
* `Cslib.GameTheory.Market.ExchangeMarket.IsCompetitiveEquilibrium.isInCore`: every competitive
  equilibrium allocation of a locally nonsatiated exchange economy lies in the core.
* `Cslib.GameTheory.Market.ExchangeMarket.eq_of_isInCore_replica`: **equal-treatment property** of
  replica-core allocations under strictly concave utilities ([DebreuScarf1963]).
* `ExchangeMarket.exists_priceQuasiEquilibrium_of_forall_replica_isInCore`,
  `ExchangeMarket.exists_isCompetitiveEquilibrium_of_forall_replica_isInCore`,
  `ExchangeMarket.exists_isCompetitiveEquilibrium_iff_forall_replica_isInCore`:
  **Debreu–Scarf core shrinking / equivalence theorem** ([DebreuScarf1963]).

## References

* [ArrowDebreu1954]
* [DebreuScarf1963] (primary PDF unverified)
-/

public section

namespace Cslib.GameTheory.Market

open Finset
open scoped BigOperators

namespace ExchangeMarket

/-! ### Coalition blocking, core allocations, and inclusion of competitive equilibria -/

section Core

variable {I G : Type*} [Fintype I] [Fintype G] (E : ExchangeMarket I G)

/-- Nonempty coalition `S : Finset I` **blocks** allocation `x` via `z : I → G → ℝ` if `z` is
nonnegative on `S`, uses at most the coalition's aggregate endowment `∑ i ∈ S, E.endowment i g` of
every good, leaves every member of `S` weakly better off, and makes at least one member strictly
better off ([DebreuScarf1963]). -/
@[expose] def IsBlockedBy (S : Finset I) (z x : I → G → ℝ) : Prop :=
  S.Nonempty ∧
    (∀ i ∈ S, ∀ g, 0 ≤ z i g) ∧
    (∀ g : G, ∑ i ∈ S, z i g ≤ ∑ i ∈ S, E.endowment i g) ∧
    (∀ i ∈ S, E.utility i (x i) ≤ E.utility i (z i)) ∧
    ∃ i ∈ S, E.utility i (x i) < E.utility i (z i)

/-- A feasible allocation `x` belongs to the **core** of `E` if no nonempty coalition blocks `x`. -/
@[expose] def IsInCore (x : I → G → ℝ) : Prop :=
  E.IsFeasibleAllocation x ∧ ∀ (S : Finset I) (z : I → G → ℝ), ¬ E.IsBlockedBy S z x

omit [Fintype G] in
/-- Blocking by the grand coalition `Finset.univ` rules out Pareto improvements, so every core
allocation is Pareto optimal when `I` is nonempty. -/
theorem IsInCore.isParetoOptimal [Nonempty I] {E : ExchangeMarket I G} {x : I → G → ℝ}
    (hcore : E.IsInCore x) : E.IsParetoOptimal x :=
  ⟨hcore.1, fun ⟨y, hy_feas, hy_le, ⟨i₀, hi₀⟩⟩ =>
    hcore.2 univ y ⟨univ_nonempty, fun i _ => hy_feas.1 i,
      fun g => by simpa only [← E.totalSupply_eq_sum] using hy_feas.2 g,
      fun i _ => hy_le i, ⟨i₀, mem_univ i₀, hi₀⟩⟩⟩

omit [Fintype G] in
/-- Blocking by singleton coalitions `{i}` ensures **individual rationality**: every trader weakly
prefers their core bundle `x i` to their initial endowment `E.endowment i`. -/
theorem IsInCore.individuallyRational {E : ExchangeMarket I G} {x : I → G → ℝ}
    (hcore : E.IsInCore x) (i : I) :
    E.utility i (E.endowment i) ≤ E.utility i (x i) := by
  by_contra! hlt
  exact hcore.2 {i} E.endowment ⟨singleton_nonempty i,
    fun j hj g => mem_singleton.1 hj ▸ E.endowment_nonneg i g, fun _ => le_rfl,
    fun j hj => mem_singleton.1 hj ▸ hlt.le, ⟨i, mem_singleton_self i, hlt⟩⟩

/-- **Competitive equilibria belong to the core** ([DebreuScarf1963]): in any locally nonsatiated
exchange economy (with no convexity hypothesis), no coalition can block a competitive equilibrium
allocation. -/
theorem IsCompetitiveEquilibrium.isInCore {E : ExchangeMarket I G} {x : I → G → ℝ} {p : G → ℝ}
    (heq : E.IsCompetitiveEquilibrium x p)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i)) :
    E.IsInCore x := by
  refine ⟨heq.isFeasibleAllocation, fun S z hblock => ?_⟩
  obtain ⟨_, hz_nn, hz_endow, hz_le, ⟨i₀, hi₀S, hi₀_lt⟩⟩ := hblock
  have hsum_le : ∑ i ∈ S, expenditure p (z i) ≤ ∑ i ∈ S, E.income p i := by
    simp only [income_eq, ← expenditure_sum]
    exact expenditure_mono heq.1 hz_endow
  exact not_exists_paretoImprovementOn (X := fun _ => {b | ∀ g, 0 ≤ b g})
    (fun i _ => mem_demandSetOn.2 <| by
      obtain ⟨hx, hmax⟩ := Market.mem_demandSet.1 ((E.mem_demandSet).1 (heq.2.1 i))
      exact ⟨⟨hx.1, hx.2⟩, fun b' ⟨hb'1, hb'2⟩ => hmax b' ⟨hb'1, hb'2⟩⟩)
    (fun i _ => hlns i) (fun i hi => hz_nn i hi) hsum_le ⟨hz_le, i₀, hi₀S, hi₀_lt⟩

end Core

/-! ### `r`-fold replica economies and the equal-treatment theorem -/

section Replica

variable {I G : Type*} [Fintype I] [Fintype G]

/-- The **`r`-fold replica exchange economy** ([DebreuScarf1963]): replaces each trader `i : I` with
`r` identical traders `(i, c) : I × Fin r` having endowment `E.endowment i` and utility
`E.utility i`. -/
def replica (E : ExchangeMarket I G) (r : ℕ) : ExchangeMarket (I × Fin r) G where
  endowment ic := E.endowment ic.1
  utility ic := E.utility ic.1
  endowment_nonneg ic := E.endowment_nonneg ic.1

omit [Fintype I] [Fintype G] in
@[simp] theorem replica_endowment (E : ExchangeMarket I G) (r : ℕ) (ic : I × Fin r) :
    (E.replica r).endowment ic = E.endowment ic.1 := by rfl

omit [Fintype I] [Fintype G] in
@[simp] theorem replica_utility (E : ExchangeMarket I G) (r : ℕ) (ic : I × Fin r) :
    (E.replica r).utility ic = E.utility ic.1 := by rfl

omit [Fintype I] in
@[simp] theorem replica_income (E : ExchangeMarket I G) (r : ℕ) (p : G → ℝ) (ic : I × Fin r) :
    (E.replica r).income p ic = E.income p ic.1 := by
  rw [income_eq, replica_endowment, ← income_eq]

omit [Fintype G] in
theorem replica_totalSupply (E : ExchangeMarket I G) (r : ℕ) (g : G) :
    (E.replica r).totalSupply g = (r : ℝ) * E.totalSupply g := by
  simp only [totalSupply_eq_sum, replica_endowment, Fintype.sum_prod_type, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sum]

omit [Fintype G] in
theorem replica_excessDemand (E : ExchangeMarket I G) (r : ℕ) (x : I → G → ℝ) (g : G) :
    (E.replica r).excessDemand (fun ic => x ic.1) g = (r : ℝ) * E.excessDemand x g := by
  simp only [excessDemand_eq, replica_totalSupply, Fintype.sum_prod_type, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_sum]

/-- Every competitive equilibrium `(x, p)` of `E` lifts to a symmetric competitive equilibrium of
`E.replica r` for every `r : ℕ`. -/
theorem IsCompetitiveEquilibrium.replica {E : ExchangeMarket I G} {x : I → G → ℝ} {p : G → ℝ}
    (heq : E.IsCompetitiveEquilibrium x p) (r : ℕ) :
    (E.replica r).IsCompetitiveEquilibrium (fun ic => x ic.1) p := by
  refine ⟨heq.1, fun ic => (mem_demandSet ..).2 ((replica_income E r p ic).symm ▸
      (E.mem_demandSet).1 (heq.2.1 ic.1)),
    fun g => E.replica_excessDemand r x g ▸
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (heq.2.2.1 g), fun g => ?_⟩
  rw [E.replica_excessDemand r x g]
  calc
    p g * ((r : ℝ) * E.excessDemand x g) = (r : ℝ) * (p g * E.excessDemand x g) := by ring
    _ = 0 := by rw [heq.2.2.2 g, mul_zero]

/-- Consequently, in any locally nonsatiated exchange economy, the symmetric replication of every
competitive equilibrium allocation belongs to the core of `E.replica r` for all `r`. -/
theorem IsCompetitiveEquilibrium.replica_isInCore {E : ExchangeMarket I G} {x : I → G → ℝ}
    {p : G → ℝ} (heq : E.IsCompetitiveEquilibrium x p)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i)) (r : ℕ) :
    (E.replica r).IsInCore (fun ic => x ic.1) :=
  (heq.replica r).isInCore fun ic => hlns ic.1

omit [Fintype G] in
/-- **Equal-treatment theorem in the core** ([DebreuScarf1963]): if every trader's utility function
is strictly concave on `ℝ_+^G` (`StrictConcaveOn`), then for any `r ≥ 1`, every allocation `y` in
the core of `E.replica r` assigns identical consumption bundles `y (i, c₁) = y (i, c₂)` to all
replicas of the same type `i`. -/
theorem eq_of_isInCore_replica {E : ExchangeMarket I G} {r : ℕ} [NeZero r]
    (hsc : ∀ i : I, StrictConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (E.utility i))
    {y : I × Fin r → G → ℝ} (hcore : (E.replica r).IsInCore y)
    (i : I) (c₁ c₂ : Fin r) :
    y (i, c₁) = y (i, c₂) := by
  classical
  by_contra hne
  have hr_pos : 0 < r := NeZero.pos r
  have hr_rpos : 0 < (r : ℝ) := Nat.cast_pos.2 hr_pos
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.1 hr_pos
  -- For each type `k : I`, pick a worst-off replica `cMin k : Fin r`.
  choose cMin hcMin using fun k : I =>
    Finite.exists_min (fun c : Fin r => E.utility k (y (k, c)))
  -- Form the underdog coalition `U = {(k, cMin k) | k : I}` and type-average allocation `avg`.
  let emb : I ↪ I × Fin r := ⟨fun k => (k, cMin k), fun _ _ h => (Prod.mk.inj h).1⟩
  have hemb : ∀ k : I, emb k = (k, cMin k) := fun _ => rfl
  let U : Finset (I × Fin r) := univ.map emb
  let avg : I → G → ℝ := fun k => ∑ c : Fin r, (1 / (r : ℝ)) • y (k, c)
  let z : I × Fin r → G → ℝ := fun ic => avg ic.1
  have hw_pos : ∀ _c ∈ (univ : Finset (Fin r)), (0 : ℝ) < 1 / (r : ℝ) :=
    fun _ _ => one_div_pos.2 hr_rpos
  have hw_sum : ∑ _c : Fin r, (1 / (r : ℝ)) = 1 := by
    simp [hr_rpos.ne']
  have hmin_le : ∀ k : I, E.utility k (y (k, cMin k)) ≤
      ∑ c : Fin r, (1 / (r : ℝ)) * E.utility k (y (k, c)) := fun k => by
    calc
      E.utility k (y (k, cMin k))
        = ∑ _c : Fin r, (1 / (r : ℝ)) * E.utility k (y (k, cMin k)) := by
          rw [← sum_mul, hw_sum, one_mul]
      _ ≤ ∑ c : Fin r, (1 / (r : ℝ)) * E.utility k (y (k, c)) :=
          sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hcMin k c) (one_div_nonneg.2 hr_rpos.le)
  -- Show `U` blocks `y` via `z`.
  refine hcore.2 U z ⟨⟨emb i, mem_map.2 ⟨i, mem_univ i, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro ic _ g
    simp only [z, avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_nonneg fun c _ => mul_nonneg (one_div_nonneg.2 hr_rpos.le) (hcore.1.1 (ic.1, c) g)
  · intro g
    simp only [U, z, avg, sum_map, hemb, replica_endowment, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← mul_sum]
    rw [one_div_mul_eq_div, div_le_iff₀' hr_rpos, ← E.totalSupply_eq_sum, ← E.replica_totalSupply]
    simpa only [Fintype.sum_prod_type] using hcore.1.2 g
  · intro ic hic
    obtain ⟨k, -, rfl⟩ := mem_map.1 hic
    exact (hmin_le k).trans (by
      simpa only [hemb, replica_utility, z, smul_eq_mul] using
        (hsc k).concaveOn.le_map_sum (fun c hc => (hw_pos c hc).le)
          hw_sum fun c _ => hcore.1.1 (k, c))
  · exact ⟨emb i, mem_map.2 ⟨i, mem_univ i, rfl⟩, (hmin_le i).trans_lt
      (StrictConcaveOn.sum_mul_lt_of_ne (hsc i) hw_pos hw_sum
        (fun c _ => hcore.1.1 (i, c)) ⟨c₁, mem_univ c₁, c₂, mem_univ c₂, hne⟩)⟩

end Replica

/-! ### Debreu–Scarf core shrinking and core equivalence theorem -/

section DebreuScarf

variable {I G : Type*} [Fintype I] [Fintype G]

/-- **Debreu–Scarf core shrinking theorem (price quasi-equilibrium form)** ([DebreuScarf1963]):
let `E` be a locally nonsatiated exchange economy (`[Nonempty I]`, `[Nonempty G]`) whose traders
have convex preferences (`HasConvexPreferences`). If an allocation `x : I → G → ℝ` belongs to the
core of `E.replica r` for **every** `r ≥ 1`, then there exists a nonzero nonnegative price vector
`p` supporting `(x, p)` as a price quasi-equilibrium of the **original** economy `E` (with no
transfers, satisfying `∀ i, expenditure p (x i) = E.income p i`). -/
theorem exists_priceQuasiEquilibrium_of_forall_replica_isInCore [Nonempty I] [Nonempty G]
    (E : ExchangeMarket I G)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i))
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    {x : I → G → ℝ}
    (hcore : ∀ (r : ℕ) [NeZero r], (E.replica r).IsInCore (fun ic => x ic.1)) :
    ∃ p : G → ℝ, E.IsPriceQuasiEquilibrium x p ∧
      ∀ i : I, expenditure p (x i) = E.income p i := by
  classical
  have hfeas1 := (hcore 1).1
  have hx_feas : E.IsFeasibleAllocation x :=
    ⟨fun i g => hfeas1.1 (i, 0) g, fun g => by
      simpa only [E.replica_totalSupply 1 g, Nat.cast_one, one_mul, Fintype.sum_prod_type,
        Fin.sum_univ_one] using hfeas1.2 g⟩
  -- `P i`: trader `i`'s strictly preferred nonnegative bundles, convex by `hconv i`.
  let P : I → Set (G → ℝ) := fun i => {b | (∀ g, 0 ≤ b g) ∧ E.utility i (x i) < E.utility i b}
  -- Convex combinations (weights `w`) of preferred net trades, with free disposal.
  let K : Set (G → ℝ) :=
    {z | ∃ (w : I → ℝ) (b : I → G → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, b i ∈ P i) ∧
      ∑ i, w i • (b i - E.endowment i) ≤ z}
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨w₁, b₁, hw₁, hw₁_sum, hb₁, hz₁⟩ z₂ ⟨w₂, b₂, hw₂, hw₂_sum, hb₂, hz₂⟩ t₁ t₂ ht₁ ht₂ ht
    -- Merge each trader's two bundles into one preferred bundle `b i` by convexity of `P i`.
    choose b hb hb_eq using fun i => (hconv i (hx_feas.1 i)).exists_mem_add_smul_eq
      (hb₁ i) (hb₂ i) (mul_nonneg ht₁ (hw₁ i)) (mul_nonneg ht₂ (hw₂ i))
    refine ⟨t₁ • w₁ + t₂ • w₂, b, fun i => add_nonneg (mul_nonneg ht₁ (hw₁ i))
      (mul_nonneg ht₂ (hw₂ i)), ?_, hb, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hw₁_sum,
        hw₂_sum, mul_one, ht]
    calc ∑ i, (t₁ • w₁ + t₂ • w₂) i • (b i - E.endowment i)
        = t₁ • ∑ i, w₁ i • (b₁ i - E.endowment i) + t₂ • ∑ i, w₂ i • (b₂ i - E.endowment i) := by
          rw [smul_sum, smul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_sub,
            hb_eq i]
          module
      _ ≤ t₁ • z₁ + t₂ • z₂ :=
          add_le_add (smul_le_smul_of_nonneg_left hz₁ ht₁) (smul_le_smul_of_nonneg_left hz₂ ht₂)
  -- Key Debreu–Scarf step: `K` misses `negOrthant G`, by rounding `M * w i` up to replica counts.
  have hdisj : Disjoint (negOrthant G) K := by
    rw [Set.disjoint_left]
    rintro z hz_neg ⟨w, b, hw, hw_sum, hb, hz_le⟩
    obtain ⟨δ, hδ, hD_le⟩ : ∃ δ > 0, ∀ g, ∑ i, w i * (b i g - E.endowment i g) ≤ -δ := by
      obtain ⟨g₀, hg₀⟩ := Finite.exists_max z
      refine ⟨-z g₀, neg_pos.2 (mem_negOrthant.1 hz_neg g₀), fun g => ?_⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_neg] using
        (hz_le g).trans (hg₀ g)
    set B : ℝ := ∑ i, ∑ g, |b i g - E.endowment i g|
    obtain ⟨M, hM⟩ := exists_nat_gt (B / δ)
    let k : I → ℕ := fun i => ⌊(M : ℝ) * w i⌋₊ + 1
    have hk : ∀ i, 0 ≤ (k i : ℝ) - M * w i ∧ (k i : ℝ) - M * w i ≤ 1 ∧ k i ≤ M + 1 := fun i => by
      have hMw := mul_nonneg M.cast_nonneg (hw i)
      refine ⟨by push_cast [k]; linarith [Nat.lt_floor_add_one ((M : ℝ) * w i)],
        by push_cast [k]; linarith [Nat.floor_le hMw], Nat.succ_le_succ (Nat.floor_le_of_le ?_)⟩
      exact mul_le_of_le_one_right M.cast_nonneg
        (hw_sum ▸ single_le_sum (fun j _ => hw j) (mem_univ i))
    -- The coalition `C` of the first `k i` replicas of each type `i` in `E.replica (M + 1)`.
    let C : Finset (I × Fin (M + 1)) := {ic | ic.2.val < k ic.1}
    have hsum_C (f : I → ℝ) : ∑ ic ∈ C, f ic.1 = ∑ i, (k i : ℝ) * f i := by
      rw [sum_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [← sum_filter, sum_const, Fin.card_filter_val_lt, min_eq_right (hk i).2.2,
        nsmul_eq_mul]
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hmem : (i₀, (0 : Fin (M + 1))) ∈ C := by simp [C, k]
    refine (hcore (M + 1)).2 C (fun ic => b ic.1) ⟨⟨_, hmem⟩, fun ic _ g => (hb ic.1).1 g,
      fun g => ?_, fun ic _ => (hb ic.1).2.le, _, hmem, (hb i₀).2⟩
    simp only [replica_endowment]
    rw [hsum_C (fun i => b i g), hsum_C (fun i => E.endowment i g), ← sub_nonpos,
      ← sum_sub_distrib]
    -- `∑ k i (b i - e i) = M D + ∑ (k i - M w i) (b i - e i) ≤ -M δ + B < 0`.
    have herr : ∑ i, ((k i : ℝ) - M * w i) * (b i g - E.endowment i g) ≤ B :=
      sum_le_sum fun i _ => ((mul_le_mul_of_nonneg_left (le_abs_self _) (hk i).1).trans
        (mul_le_of_le_one_left (abs_nonneg _) (hk i).2.1)).trans
          (single_le_sum (fun g _ => abs_nonneg (b i g - E.endowment i g)) (mem_univ g))
    calc ∑ i, ((k i : ℝ) * b i g - k i * E.endowment i g)
        = M * ∑ i, w i * (b i g - E.endowment i g) +
            ∑ i, ((k i : ℝ) - M * w i) * (b i g - E.endowment i g) := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ 0 := by
          linarith [mul_le_mul_of_nonneg_left (hD_le g) M.cast_nonneg, (div_lt_iff₀ hδ).1 hM]
  have hzero : ∀ ε : ℝ, 0 < ε → ∃ z ∈ K, ∀ g : G, |z g| < ε := fun ε hε => by
    obtain ⟨b, hb_nn, hb_gt, hb_le⟩ :=
      hx_feas.exists_forall_utility_lt_sum_sub_totalSupply_le hlns (half_pos hε)
    set m : ℝ := (Fintype.card I : ℝ)
    have hm_ge_1 : 1 ≤ m := Nat.one_le_cast.2 Fintype.card_pos
    let y : G → ℝ := ∑ i, (1 / m) • (b i - E.endowment i)
    refine ⟨fun g => max (y g) 0, ⟨fun _ => 1 / m, b, fun _ => by positivity, by simp [m],
      fun i => ⟨hb_nn i, hb_gt i⟩, fun g => le_max_left _ _⟩, fun g => ?_⟩
    have hy_le : y g ≤ ε / 2 := by
      simp only [y, ← smul_sum, sum_sub_distrib, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
        ← E.totalSupply_eq_sum, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hb_le g) (by positivity)).trans
        (mul_le_of_le_one_left (half_pos hε).le (div_le_one_of_le₀ hm_ge_1 (by positivity)))
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_lt (hy_le.trans_lt (half_lt_self hε)) hε
  obtain ⟨p, hp_nn, hp_pos, hsep⟩ :=
    exists_price_of_convex_disjoint_negOrthant hK_conv
      (let ⟨z, hz, _⟩ := hzero 1 one_pos; ⟨z, hz⟩) hdisj hzero
  -- Weight `Pi.single i 1` gives `E.income p i ≤ expenditure p b` whenever `u_i(x_i) < u_i(b)`.
  obtain ⟨b₀, hb₀_nn, hb₀_gt, -⟩ :=
    hx_feas.exists_forall_utility_lt_sum_sub_totalSupply_le hlns one_pos
  have hsupp_i : ∀ (i : I) (b : G → ℝ), (∀ g, 0 ≤ b g) → E.utility i (x i) < E.utility i b →
      E.income p i ≤ expenditure p b := fun i b hb_nn hub => by
    have hge0 := hsep (b - E.endowment i) ⟨Pi.single i 1, Function.update b₀ i b,
      Pi.single_nonneg.2 zero_le_one, by simp, (Function.forall_update_iff b₀
        (p := fun j c => c ∈ P j)).2 ⟨⟨hb_nn, hub⟩, fun j _ => ⟨hb₀_nn j, hb₀_gt j⟩⟩,
      by simp [Pi.single_apply]⟩
    rw [expenditure_sub, ← E.income_eq] at hge0; linarith
  -- Approaching `x i` via `hlns i` gives `E.income p i ≤ expenditure p (x i)` for every `i`.
  have hinc_le_exp : ∀ i : I, E.income p i ≤ expenditure p (x i) := fun i => by
    by_contra hlt
    obtain ⟨b, hb_nn, hub, hb_exp⟩ :=
      (hlns i).exists_lt_expenditure_lt hp_nn (hx_feas.1 i) (sub_pos.2 (not_le.1 hlt))
    linarith [hsupp_i i b hb_nn hub]
  -- Feasibility of `x` gives the reverse sum inequality, forcing equality for every trader!
  have hsum_le : ∑ i : I, expenditure p (x i) ≤ ∑ i : I, E.income p i :=
    E.sum_income p ▸ hx_feas.sum_expenditure_le_totalSupply hp_nn
  have hexp_eq_inc : ∀ i : I, expenditure p (x i) = E.income p i := fun i =>
    ((sum_eq_sum_iff_of_le fun j _ => hinc_le_exp j).1
      (le_antisymm (sum_le_sum fun j _ => hinc_le_exp j) hsum_le) i (mem_univ i)).symm
  have hcs : ∀ g : G, p g * E.excessDemand x g = 0 :=
    hx_feas.price_mul_excessDemand_eq_zero hp_nn <| (E.expenditure_excessDemand p x).trans <|
      sum_eq_zero fun i _ => sub_eq_zero.2 (hexp_eq_inc i)
  refine ⟨p, ⟨hp_nn, hp_pos, fun i => ⟨⟨hx_feas.1 i, (hexp_eq_inc i).le⟩, hsupp_i i⟩,
    fun g => by rw [E.excessDemand_eq]; exact sub_nonpos.2 (hx_feas.2 g), hcs⟩, hexp_eq_inc⟩

/-- **Debreu–Scarf core shrinking theorem (full competitive equilibrium)** ([DebreuScarf1963]):
under local nonsatiation, convex preferences, continuity on `ℝ_+^G`, and strictly positive initial
endowments (`∀ i g, 0 < E.endowment i g`), any allocation whose symmetric replication lies in the
core of `E.replica r` for all `r ≥ 1` is a competitive equilibrium allocation of `E`. -/
theorem exists_isCompetitiveEquilibrium_of_forall_replica_isInCore [Nonempty I] [Nonempty G]
    (E : ExchangeMarket I G)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i))
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    (hcont : ∀ i, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hendow_pos : ∀ (i : I) (g : G), 0 < E.endowment i g)
    {x : I → G → ℝ}
    (hcore : ∀ (r : ℕ) [NeZero r], (E.replica r).IsInCore (fun ic => x ic.1)) :
    ∃ p : G → ℝ, (∃ g, 0 < p g) ∧ E.IsCompetitiveEquilibrium x p := by
  obtain ⟨p, hquasi, _⟩ :=
    E.exists_priceQuasiEquilibrium_of_forall_replica_isInCore hlns hconv hcore
  obtain ⟨g₀, hpg₀⟩ := hquasi.2.1
  refine ⟨p, ⟨g₀, hpg₀⟩, hquasi.isCompetitiveEquilibrium_of_income_pos hcont fun i => ?_⟩
  rw [income_eq, expenditure_eq_sum]
  exact lt_of_lt_of_le (mul_pos hpg₀ (hendow_pos i g₀))
    (single_le_sum (fun g _ => mul_nonneg (hquasi.1 g) (E.endowment_nonneg i g)) (mem_univ g₀))

/-- **Debreu–Scarf core equivalence theorem** ([DebreuScarf1963]): in a locally nonsatiated
exchange economy (`[Nonempty I]`, `[Nonempty G]`) with continuous utilities, convex preferences,
and strictly positive initial endowments, an allocation `x` is a competitive equilibrium allocation
if and only if its symmetric replication belongs to the core of `E.replica r` for every `r ≥ 1`. -/
theorem exists_isCompetitiveEquilibrium_iff_forall_replica_isInCore [Nonempty I] [Nonempty G]
    (E : ExchangeMarket I G)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i))
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    (hcont : ∀ i, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hendow_pos : ∀ (i : I) (g : G), 0 < E.endowment i g)
    (x : I → G → ℝ) :
    (∃ p : G → ℝ, E.IsCompetitiveEquilibrium x p) ↔
      ∀ (r : ℕ) [NeZero r], (E.replica r).IsInCore (fun ic => x ic.1) := by
  refine ⟨fun ⟨p, heq⟩ r _ => heq.replica_isInCore hlns r, fun hcore => ?_⟩
  obtain ⟨p, -, heq⟩ :=
    E.exists_isCompetitiveEquilibrium_of_forall_replica_isInCore hlns hconv hcont hendow_pos hcore
  exact ⟨p, heq⟩

end DebreuScarf

end ExchangeMarket

end Cslib.GameTheory.Market
