/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.Basic
public import CslibFrontier.GameTheory.Market.Basic
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leontief exchange economies and correspondence with bimatrix Nash equilibria

In a **Leontief (fixed-proportions) utility function** ([CodenottiVaradarajan2007], Section 6.1.5,
p. 139 and Section 6.5.2, p. 152), a consumer desires goods in fixed nonnegative proportions
`f : G → ℝ`, obtaining utility `leontiefUtility f b = min_{g : f g > 0} (b g / f g)` (or `0` when
no good has positive proportion). At nonnegative prices `π` with positive unit-utility cost
`expenditure π f > 0` and budget `m ≥ 0`, every optimal bundle attains utility
`U* = m / expenditure π f`, allocates at least `U* * f g` to each desired good, and equals
`U* * f g` on every positively priced good (`mem_demandSet_leontiefUtility_iff`).

Following Codenotti, Saberi, Varadarajan, and Ye (2006) as presented in
[CodenottiVaradarajan2007], Section 6.5.2, p. 152, any bimatrix game `(A, B)` with strictly
positive `M × N` payoff matrices induces a bipartite Leontief exchange economy
`bimatrixLeontiefMarket` with traders and goods indexed by `M ⊕ N`:

* every trader `t : M ⊕ N` holds an initial endowment of one unit of good `t`;
* each trader `inl i` (`i : M`) desires goods `inr j` (`j : N`) in proportions given by row `i` of
  `B`;
* each trader `inr j` (`j : N`) desires goods `inl i` (`i : M`) in proportions given by column `j`
  of `A`.

Allowing nonnegative (not strictly positive) equilibrium prices—as required on p. 152—this module
establishes the exact **one-to-one correspondence**
(`bimatrixLeontiefNashEquivEquilibriumPrice`) between mixed Nash equilibria `(x, y)` of
`(A, B)` and normalized equilibrium price vectors `π : M ⊕ N → ℝ` (`∑ g, π g = 1`) of
`bimatrixLeontiefMarket`: equilibrium utilities `(U, V)` correspond via payoff scaling
`(U, V) = (v₂⁻¹ • x, v₁⁻¹ • y)` to Nash strategies, and each Nash support induces a strictly
positive column-stochastic bipartite price transfer whose unique stationary distribution (proved
via `Matrix.exists_vecMul_eq_self_of_mem_rowStochastic` and strict `ℓ₁` contraction) determines
`π` uniquely.

## Main definitions

* `Cslib.GameTheory.Market.leontiefUtility`: fixed-proportions Leontief utility
  `min_{g : 0 < f g} (b g / f g)`.
* `Cslib.GameTheory.Market.LeontiefExchangeMarket`: Arrow–Debreu exchange economy with Leontief
  utilities, bridged to `ExchangeMarket` via `toExchangeMarket`.
* `Cslib.GameTheory.Market.bimatrixLeontiefMarket`: the `(M ⊕ N)`-trader, `(M ⊕ N)`-good bipartite
  Leontief exchange economy encoding a strictly positive bimatrix game `G : BimatrixGame M N`
  ([CodenottiVaradarajan2007], Section 6.5.2, p. 152).

## Main results

* `Cslib.GameTheory.Market.leontiefUtility_smul`,
  `Cslib.GameTheory.Market.concaveOn_leontiefUtility`,
  `Cslib.GameTheory.Market.isLocallyNonsatiated_leontiefUtility`: degree-`1` homogeneity,
  concavity, and local nonsatiation of Leontief utilities.
* `Cslib.GameTheory.Market.mem_demandSet_leontiefUtility_iff`,
  `Cslib.GameTheory.Market.demandSet_leontiefUtility_eq_empty_of_cost_zero`: exact Marshallian
  demand characterization of Leontief consumers at nonnegative prices (including zero-priced goods).
* `Cslib.GameTheory.Market.bimatrixLeontiefMarket_isNash_of_equilibriumPrice`,
  `Cslib.GameTheory.Market.bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash`,
  `Cslib.GameTheory.Market.bimatrixLeontiefNashEquivEquilibriumPrice`: exact one-to-one
  correspondence between mixed Nash equilibria of a strictly positive bimatrix game `(A, B)` and
  normalized nonnegative-price competitive equilibria of `bimatrixLeontiefMarket`
  ([CodenottiVaradarajan2007], Section 6.5.2, p. 152).

## References

* [CodenottiVaradarajan2007], Sections 6.1.5, 6.5.2, and 6.7, pp. 139, 152, 156
-/

public section

namespace Cslib.GameTheory.Market

open Finset Matrix
open scoped BigOperators

/-! ### Leontief (fixed-proportions) utility and Marshallian demand -/

section LeontiefUtility

variable {G : Type*} [Fintype G]

/-- **Leontief (fixed-proportions) utility function** ([CodenottiVaradarajan2007], Section 6.1.5,
p. 139 and Section 6.5.2, p. 152): given nonnegative desired proportions `f : G → ℝ`, the utility
of bundle `b` is `min_{g : 0 < f g} (b g / f g)` (or `0` when no good has `0 < f g`). -/
noncomputable def leontiefUtility (f b : G → ℝ) : ℝ :=
  open Classical in
  if h : (univ.filter fun g : G => 0 < f g).Nonempty then
    (univ.filter fun g : G => 0 < f g).inf' h fun g => b g / f g
  else 0

theorem leontiefUtility_eq_inf' {f b : G → ℝ} [DecidablePred fun g : G => 0 < f g]
    (h : (univ.filter fun g : G => 0 < f g).Nonempty) :
    leontiefUtility f b = (univ.filter fun g : G => 0 < f g).inf' h fun g => b g / f g := by
  have hfilt : @Finset.filter G (fun g => 0 < f g) (Classical.decPred _) univ =
      univ.filter fun g : G => 0 < f g := by
    ext g; simp only [mem_filter, mem_univ, true_and]
  unfold leontiefUtility
  simp only [hfilt, h, ↓reduceDIte]

theorem le_leontiefUtility_iff {f b : G → ℝ} {u : ℝ} (hpos : ∃ g : G, 0 < f g) :
    u ≤ leontiefUtility f b ↔ ∀ g : G, 0 < f g → u * f g ≤ b g := by
  classical
  have hne : (univ.filter fun g : G => 0 < f g).Nonempty := by
    obtain ⟨g, hg⟩ := hpos
    exact ⟨g, mem_filter.2 ⟨mem_univ g, hg⟩⟩
  rw [leontiefUtility_eq_inf' hne, le_inf'_iff]
  constructor
  · intro h g hg
    exact (le_div_iff₀ hg).1 (h g (mem_filter.2 ⟨mem_univ g, hg⟩))
  · intro h g hg
    have hfg := (mem_filter.1 hg).2
    exact (le_div_iff₀ hfg).2 (h g hfg)

theorem leontiefUtility_mul_le {f b : G → ℝ} (hf : ∀ g, 0 ≤ f g) (hb : ∀ g, 0 ≤ b g) (g : G) :
    leontiefUtility f b * f g ≤ b g := by
  rcases (hf g).eq_or_lt with hfg0 | hfg
  · rw [← hfg0, mul_zero]; exact hb g
  · exact (le_leontiefUtility_iff ⟨g, hfg⟩).1 le_rfl g hfg

theorem leontiefUtility_nonneg {f b : G → ℝ} (hb : ∀ g, 0 ≤ b g) : 0 ≤ leontiefUtility f b := by
  classical
  by_cases h : ∃ g : G, 0 < f g
  · exact (le_leontiefUtility_iff h).2 fun g _ => by simpa only [zero_mul] using hb g
  · unfold leontiefUtility
    have hempty : ¬ (univ.filter fun g : G => 0 < f g).Nonempty := fun ⟨g, hg⟩ =>
      h ⟨g, (mem_filter.1 hg).2⟩
    rw [dite_eq_right hempty]

/-- Scaling bundle `b` by `c ≥ 0` scales `leontiefUtility f b` by `c`
([CodenottiVaradarajan2007], Section 6.1.5, p. 139). -/
theorem leontiefUtility_smul {f b : G → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    leontiefUtility f (c • b) = c * leontiefUtility f b := by
  classical
  by_cases h : ∃ g : G, 0 < f g
  · have hne : (univ.filter fun g : G => 0 < f g).Nonempty := by
      obtain ⟨g, hg⟩ := h; exact ⟨g, mem_filter.2 ⟨mem_univ g, hg⟩⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ :=
        exists_mem_eq_inf' hne fun g => b g / f g
      rw [leontiefUtility_eq_inf' hne, leontiefUtility_eq_inf' hne, hg₀_eq]
      calc (univ.filter fun g : G => 0 < f g).inf' hne (fun g => (c • b) g / f g)
          ≤ (c • b) g₀ / f g₀ := inf'_le _ hg₀_mem
        _ = c * (b g₀ / f g₀) := by simp only [Pi.smul_apply, smul_eq_mul]; ring
    · exact (le_leontiefUtility_iff h).2 fun g hfg => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_leontiefUtility_iff h).1 le_rfl g hfg) hc
  · unfold leontiefUtility
    have hempty : ¬ (univ.filter fun g : G => 0 < f g).Nonempty := fun ⟨g, hg⟩ =>
      h ⟨g, (mem_filter.1 hg).2⟩
    simp [dite_eq_right hempty]

/-- `leontiefUtility f` is concave on `{b : G → ℝ | ∀ g, 0 ≤ b g}` (as a finite pointwise minimum
of linear functions). -/
theorem concaveOn_leontiefUtility (f : G → ℝ) :
    ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (leontiefUtility f) := by
  have hconv : Convex ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} := fun x hx y hy a b ha hb _ g =>
    add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hb (hy g))
  refine ⟨hconv, fun x hx y hy a b ha hb _ => ?_⟩
  by_cases h : ∃ g : G, 0 < f g
  · rw [le_leontiefUtility_iff h]
    intro g hfg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((le_leontiefUtility_iff h).1 le_rfl g hfg) ha)
      (mul_le_mul_of_nonneg_left ((le_leontiefUtility_iff h).1 le_rfl g hfg) hb)
  · classical
    unfold leontiefUtility
    have hempty : ¬ (univ.filter fun g : G => 0 < f g).Nonempty := fun ⟨g, hg⟩ =>
      h ⟨g, (mem_filter.1 hg).2⟩
    simp [dite_eq_right hempty]

/-- A Leontief consumer with `f ≥ 0` and at least one desired good (`∃ g, 0 < f g`) is locally
nonsatiated on nonnegative bundles. -/
theorem isLocallyNonsatiated_leontiefUtility {f : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) :
    IsLocallyNonsatiated (leontiefUtility f) := by
  intro b hb ε hε
  set M : ℝ := 1 + ∑ g : G, f g
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun g _ => hf g)
  set δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨fun g => b g + δ * f g, fun g => add_nonneg (hb g) (mul_nonneg hδ.le (hf g)),
    fun g => ?_, ?_⟩
  · have hfg_le : f g ≤ M := by
      have h1 : f g ≤ ∑ k : G, f k := single_le_sum (fun k _ => hf k) (mem_univ g)
      linarith
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hδ.le (hf g))]
    calc δ * f g ≤ δ * M := mul_le_mul_of_nonneg_left hfg_le hδ.le
      _ = ε / 2 := by dsimp only [δ]; field_simp [hM.ne']
      _ < ε := half_lt_self hε
  · have hle : leontiefUtility f b + δ ≤ leontiefUtility f (fun g => b g + δ * f g) := by
      rw [le_leontiefUtility_iff hpos]
      intro g hfg
      rw [add_mul]
      linarith [(le_leontiefUtility_iff (b := b) hpos).1 le_rfl g hfg]
    linarith

/-- Utility of a scalar multiple `c • f` (`c ≥ 0`) of the desired proportion vector equals `c`. -/
theorem leontiefUtility_smul_self {f : G → ℝ} {c : ℝ}
    (hpos : ∃ g : G, 0 < f g) (hc : 0 ≤ c) :
    leontiefUtility f (c • f) = c := by
  have h1 : leontiefUtility f f = 1 := by
    classical
    obtain ⟨g₀, hg₀⟩ := hpos
    have hne : (univ.filter fun g : G => 0 < f g).Nonempty :=
      ⟨g₀, mem_filter.2 ⟨mem_univ g₀, hg₀⟩⟩
    rw [leontiefUtility_eq_inf' hne]
    refine le_antisymm ?_ (le_inf' _ _ fun g hg => by rw [div_self (mem_filter.1 hg).2.ne'])
    exact (inf'_le _ (mem_filter.2 ⟨mem_univ g₀, hg₀⟩)).trans_eq (div_self hg₀.ne')
  rw [leontiefUtility_smul hc, h1, mul_one]

/-- If a Leontief consumer's desired bundle costs `0` at nonnegative prices `p` (`expenditure p f =
0`) while `∃ g, 0 < f g` and `0 ≤ m`, then utility is unbounded on the budget set, so `demandSet` is
empty. -/
theorem demandSet_leontiefUtility_eq_empty_of_cost_zero {f p : G → ℝ} {m : ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hm : 0 ≤ m) (hcost : expenditure p f = 0) :
    demandSet (leontiefUtility f) p m = ∅ := by
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hb
  rw [mem_demandSet] at hb
  set K : ℝ := max 0 (leontiefUtility f b) + 1
  have hK : 0 ≤ K := by positivity
  have hfeas : IsBudgetFeasible p m (K • f) :=
    ⟨fun g => mul_nonneg hK (hf g), by rw [expenditure_smul_right, hcost, mul_zero]; exact hm⟩
  have hle := hb.2 (K • f) hfeas
  rw [leontiefUtility_smul_self hpos hK] at hle
  linarith [le_max_right (0 : ℝ) (leontiefUtility f b)]

/-- **Exact Marshallian demand characterization of a Leontief consumer** at nonnegative prices `p`
with positive unit-utility cost `0 < expenditure p f` and budget `m ≥ 0`: `b` is optimal if and only
if `b` is budget-feasible and `∀ g, 0 < f g → (m / expenditure p f) * f g ≤ b g`. -/
theorem mem_demandSet_leontiefUtility_iff {f p : G → ℝ} {m : ℝ} {b : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hp : ∀ g, 0 ≤ p g)
    (hm : 0 ≤ m) (hcost : 0 < expenditure p f) :
    b ∈ demandSet (leontiefUtility f) p m ↔
      IsBudgetFeasible p m b ∧ ∀ g : G, 0 < f g → (m / expenditure p f) * f g ≤ b g := by
  set U : ℝ := m / expenditure p f
  have hU_nn : 0 ≤ U := div_nonneg hm hcost.le
  have hUf_feas : IsBudgetFeasible p m (U • f) :=
    ⟨fun g => mul_nonneg hU_nn (hf g), by
      rw [expenditure_smul_right, div_mul_cancel₀ m hcost.ne']⟩
  have hbound : ∀ b' : G → ℝ, IsBudgetFeasible p m b' → leontiefUtility f b' ≤ U := fun b' hb' => by
    have hmul : leontiefUtility f b' * expenditure p f ≤ expenditure p b' := by
      rw [expenditure_eq_sum, expenditure_eq_sum, mul_sum]
      refine sum_le_sum fun g _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (leontiefUtility_mul_le hf hb'.1 g) (hp g)
      linarith
    exact (le_div_iff₀ hcost).2 (hmul.trans hb'.2)
  rw [mem_demandSet]
  constructor
  · intro hb
    refine ⟨hb.1, ?_⟩
    rw [← le_leontiefUtility_iff hpos]
    have hge := hb.2 (U • f) hUf_feas
    rwa [leontiefUtility_smul_self hpos hU_nn] at hge
  · rintro ⟨hb_feas, hge⟩
    have hUb : U ≤ leontiefUtility f b := (le_leontiefUtility_iff hpos).2 hge
    exact ⟨hb_feas, fun b' hb' => (hbound b' hb').trans hUb⟩

/-- At an optimal Leontief bundle `b ∈ demandSet (leontiefUtility f) p m`, every good `g` is held at
least in proportion `(m / expenditure p f) * f g`. -/
private theorem mul_le_of_mem_demandSet_leontiefUtility {f p : G → ℝ} {m : ℝ} {b : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hp : ∀ g, 0 ≤ p g)
    (hm : 0 ≤ m) (hcost : 0 < expenditure p f)
    (hb : b ∈ demandSet (leontiefUtility f) p m) (g : G) :
    (m / expenditure p f) * f g ≤ b g := by
  obtain ⟨hb_feas, hge⟩ := (mem_demandSet_leontiefUtility_iff hf hpos hp hm hcost).1 hb
  rcases (hf g).eq_or_lt with hfg | hfg
  · rw [← hfg, mul_zero]; exact hb_feas.1 g
  · exact hge g hfg

/-- At any optimal Leontief bundle `b ∈ demandSet (leontiefUtility f) p m`, every positively priced
good `0 < p g` is purchased in exact proportion `b g = (m / expenditure p f) * f g` (in particular,
undesired positively priced goods with `f g = 0` have `b g = 0`). -/
theorem eq_proportion_of_mem_demandSet_leontiefUtility {f p : G → ℝ} {m : ℝ} {b : G → ℝ}
    (hf : ∀ g, 0 ≤ f g) (hpos : ∃ g : G, 0 < f g) (hp : ∀ g, 0 ≤ p g)
    (hm : 0 ≤ m) (hcost : 0 < expenditure p f)
    (hb : b ∈ demandSet (leontiefUtility f) p m) {g : G} (hpg : 0 < p g) :
    b g = (m / expenditure p f) * f g := by
  set U : ℝ := m / expenditure p f
  have hdiff_nn : ∀ k ∈ (univ : Finset G), 0 ≤ p k * (b k - U * f k) := fun k _ => mul_nonneg
    (hp k) (sub_nonneg.2 (mul_le_of_mem_demandSet_leontiefUtility hf hpos hp hm hcost hb k))
  -- The surplus spending `∑ k, p k * (b k - U * f k) = expenditure p b - m` is nonpositive.
  have hsum0 : ∑ k : G, p k * (b k - U * f k) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hdiff_nn)
    have hexp : ∑ k : G, p k * (b k - U * f k) = expenditure p b - expenditure p (U • f) := by
      simp only [expenditure_eq_sum, mul_sub, sum_sub_distrib, Pi.smul_apply, smul_eq_mul]
    rw [hexp, expenditure_smul_right, div_mul_cancel₀ m hcost.ne']
    linarith [(mem_demandSet.1 hb).1.2]
  have hg0 := (sum_eq_zero_iff_of_nonneg hdiff_nn).1 hsum0 g (mem_univ g)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hg0).resolve_left hpg.ne')

end LeontiefUtility

/-! ### Leontief exchange economies and strictly positive column-stochastic stationary vectors -/

/-- A **Leontief Arrow–Debreu exchange economy** ([CodenottiVaradarajan2007], Section 6.5.2,
p. 152): each trader `i : I` has nonnegative endowment `endowment i` and nonnegative Leontief
desired-proportion vector `proportion i`. -/
structure LeontiefExchangeMarket (I G : Type*) where
  /-- Initial endowment `endowment i g` of good `g` held by trader `i`. -/
  endowment : I → G → ℝ
  /-- Desired fixed proportions `proportion i g` of trader `i`. -/
  proportion : I → G → ℝ
  /-- Initial endowments are nonnegative. -/
  endowment_nonneg : ∀ (i : I) (g : G), 0 ≤ endowment i g
  /-- Desired proportions are nonnegative. -/
  proportion_nonneg : ∀ (i : I) (g : G), 0 ≤ proportion i g

namespace LeontiefExchangeMarket

variable {I G : Type*} [Fintype G] (E : LeontiefExchangeMarket I G)

/-- View `E` as a general `ExchangeMarket I G` with `leontiefUtility (E.proportion i)`. -/
noncomputable def toExchangeMarket : ExchangeMarket I G where
  endowment := E.endowment
  utility i := leontiefUtility (E.proportion i)
  endowment_nonneg := E.endowment_nonneg

@[simp] theorem toExchangeMarket_endowment : E.toExchangeMarket.endowment = E.endowment := by rfl

@[simp] theorem toExchangeMarket_utility (i : I) :
    E.toExchangeMarket.utility i = leontiefUtility (E.proportion i) := by rfl

end LeontiefExchangeMarket

/-- Existence and uniqueness of the stationary probability vector of a nonnegative matrix `K` that
is strictly positive on `s × s`, vanishes on the rows outside `s`, and has unit column sums on `s`
(a column-stochastic matrix with a single closed, aperiodic class `s`): existence via
`Matrix.exists_vecMul_eq_self_of_mem_rowStochastic`, uniqueness via strict `ℓ₁` contraction. -/
private theorem existsUnique_stationary_of_pos_on {T : Type*} [Fintype T] {K : Matrix T T ℝ}
    {s : T → Prop} (hs : ∃ i, s i) (hnn : ∀ i j, 0 ≤ K i j) (hpos : ∀ i j, s i → s j → 0 < K i j)
    (hzero : ∀ i j, ¬ s i → K i j = 0) (hcol : ∀ j, s j → ∑ i : T, K i j = 1) :
    ∃! v : T → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i : T, v i = 1) ∧ K *ᵥ v = v := by
  classical
  obtain ⟨j₀, hj₀⟩ := hs
  have : Nonempty T := ⟨j₀⟩
  -- Existence: redirecting the columns outside `s` to column `j₀` makes `K` column-stochastic.
  let K' : Matrix T T ℝ := of fun i j => K i (if s j then j else j₀)
  have hK' : K'ᵀ ∈ rowStochastic ℝ T := mem_rowStochastic_iff_sum.2 ⟨fun i j => hnn _ _, fun j => by
    by_cases hj : s j <;> simp [K', hj, hcol, hj₀]⟩
  obtain ⟨v₀, hv₀_nn, hv₀_sum, hv₀⟩ := exists_vecMul_eq_self_of_mem_rowStochastic hK'
  rw [vecMul_transpose] at hv₀
  have hv₀_off : ∀ i, ¬ s i → v₀ i = 0 := fun i hi => by
    rw [← congrFun hv₀ i]; simp [K', mulVec, dotProduct, hzero i _ hi]
  have hv₀_fix : K *ᵥ v₀ = v₀ := by
    conv_rhs => rw [← hv₀]
    ext i
    exact sum_congr rfl fun j _ => by by_cases hj : s j <;> simp [K', hj, hv₀_off]
  refine ⟨v₀, ⟨hv₀_nn, hv₀_sum, hv₀_fix⟩, fun v ⟨_, hv_sum, hv_fix⟩ => ?_⟩
  -- Uniqueness: `w = v - v₀` is a fixed point vanishing off `s` that changes sign unless `w = 0`.
  by_contra hne
  set w : T → ℝ := v - v₀
  have hw_fix : K *ᵥ w = w := by rw [mulVec_sub, hv_fix, hv₀_fix]
  have hw_off : ∀ i, ¬ s i → w i = 0 := fun i hi => by
    rw [← congrFun hw_fix i]; simp [mulVec, dotProduct, hzero i _ hi]
  have hw_sum : ∑ i : T, w i = 0 := by simp [w, sum_sub_distrib, hv_sum, hv₀_sum]
  have hw_ne : ∃ i ∈ univ, w i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, mem_univ i, sub_ne_zero.2 hi⟩
  obtain ⟨j₁, -, hj₁⟩ := exists_pos_of_sum_zero_of_exists_nonzero w hw_sum hw_ne
  obtain ⟨j₂, -, hj₂⟩ := exists_pos_of_sum_zero_of_exists_nonzero (s := univ) (-w)
    (by simp only [Pi.neg_apply, sum_neg_distrib, hw_sum, neg_zero]) (by simpa using hw_ne)
  have hs : ∀ j, w j ≠ 0 → s j := fun j hj => by_contra fun h => hj (hw_off j h)
  have hs₁ := hs j₁ hj₁.ne'
  have hs₂ := hs j₂ (by simp only [Pi.neg_apply, neg_pos] at hj₂; exact hj₂.ne)
  simp only [Pi.neg_apply, neg_pos] at hj₂
  -- On `s`, `|w i| < ∑ j, K i j * |w j|` since the terms at `j₁` and `j₂` have opposite signs.
  have hlt : ∀ i, s i → |w i| < ∑ j : T, K i j * |w j| := fun i hi => by
    rw [← congrFun hw_fix i, abs_lt]
    simp only [mulVec, dotProduct]
    rw [← sum_neg_distrib]
    refine ⟨sum_lt_sum (fun j _ => ?_) ⟨j₁, mem_univ _, ?_⟩,
      sum_lt_sum (fun j _ => ?_) ⟨j₂, mem_univ _, ?_⟩⟩
    · nlinarith [neg_abs_le (w j), hnn i j]
    · nlinarith [abs_of_pos hj₁, hpos i j₁ hi hs₁]
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) (hnn i j)
    · nlinarith [abs_of_neg hj₂, hpos i j₂ hi hs₂]
  have hcolw : ∑ i : T, ∑ j : T, K i j * |w j| = ∑ j : T, |w j| := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : s j
    · rw [← sum_mul, hcol j hj, one_mul]
    · simp [hw_off j hj]
  have : ∑ i : T, |w i| < ∑ i : T, ∑ j : T, K i j * |w j| :=
    sum_lt_sum (fun i _ => by
      by_cases hi : s i
      · exact (hlt i hi).le
      · rw [hw_off i hi, abs_zero]
        exact sum_nonneg fun j _ => mul_nonneg (hnn i j) (abs_nonneg _))
      ⟨j₁, mem_univ _, hlt j₁ hs₁⟩
  linarith

/-! ### §6.5.2 Bimatrix-to-Leontief exchange economy correspondence -/

section BimatrixCorrespondence

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Bimatrix-to-Leontief exchange economy** ([CodenottiVaradarajan2007], Section 6.5.2, p. 152;
Codenotti–Saberi–Varadarajan–Ye 2006): given a bimatrix game `G : BimatrixGame M N` with strictly
positive payoff matrices `A, B > 0`, construct the bipartite Leontief exchange economy on `M ⊕ N`
where each trader `t` is endowed with one unit of good `t`, trader `inl i` desires goods `inr j` in
proportions given by row `i` of `B`, and trader `inr j` desires goods `inl i` in proportions given
by column `j` of `A`. -/
noncomputable def bimatrixLeontiefMarket (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) :
    LeontiefExchangeMarket (M ⊕ N) (M ⊕ N) where
  endowment t g := open Classical in if g = t then 1 else 0
  proportion t g :=
    match t, g with
    | Sum.inl i, Sum.inr j => G.B i j
    | Sum.inr j, Sum.inl i => G.A i j
    | _, _ => 0
  endowment_nonneg t g := by
    classical
    split_ifs <;> norm_num
  proportion_nonneg t g := by
    cases t <;> cases g
    · exact le_rfl
    · exact (hB _ _).le
    · exact (hA _ _).le
    · exact le_rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inl_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (i i' : M) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inl i) (Sum.inl i') = 0 := by rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inl_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (i : M) (j : N) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inl i) (Sum.inr j) = G.B i j := by rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inr_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (j : N) (i : M) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inr j) (Sum.inl i) = G.A i j := by rfl

omit [Fintype M] [Fintype N] in
@[simp] theorem bimatrixLeontiefMarket_proportion_inr_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (j j' : N) :
    (bimatrixLeontiefMarket G hA hB).proportion (Sum.inr j) (Sum.inr j') = 0 := by rfl

@[simp] theorem bimatrixLeontiefMarket_totalSupply (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (g : M ⊕ N) :
    (bimatrixLeontiefMarket G hA hB).toExchangeMarket.totalSupply g = 1 := by
  classical
  rw [ExchangeMarket.totalSupply_eq_sum]
  simp only [LeontiefExchangeMarket.toExchangeMarket_endowment, bimatrixLeontiefMarket]
  rw [sum_eq_single g (fun t _ hne => ite_eq_right fun h => hne h.symm)
    (fun h => (h (mem_univ g)).elim)]
  simp

@[simp] theorem bimatrixLeontiefMarket_income (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) (t : M ⊕ N) :
    (bimatrixLeontiefMarket G hA hB).toExchangeMarket.income π t = π t := by
  classical
  rw [ExchangeMarket.income_eq, expenditure_eq_sum]
  simp only [LeontiefExchangeMarket.toExchangeMarket_endowment, bimatrixLeontiefMarket]
  rw [sum_eq_single t (fun g _ hne => by simp [hne]) (fun h => (h (mem_univ t)).elim)]
  simp

@[simp] theorem bimatrixLeontiefMarket_cost_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) (i : M) :
    expenditure π ((bimatrixLeontiefMarket G hA hB).proportion (Sum.inl i)) =
      (G.B *ᵥ (π ∘ Sum.inr)) i := by
  rw [expenditure_eq_sum, Fintype.sum_sum_type]
  simp only [bimatrixLeontiefMarket, mul_zero, sum_const_zero, zero_add, mulVec, dotProduct,
    Function.comp_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

@[simp] theorem bimatrixLeontiefMarket_cost_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) (j : N) :
    expenditure π ((bimatrixLeontiefMarket G hA hB).proportion (Sum.inr j)) =
      ((π ∘ Sum.inl) ᵥ* G.A) j := by
  rw [expenditure_eq_sum, Fintype.sum_sum_type]
  simp only [bimatrixLeontiefMarket, mul_zero, sum_const_zero, add_zero, vecMul, dotProduct,
    Function.comp_apply]

/-- Normalized competitive equilibrium price predicate for `bimatrixLeontiefMarket`: `π` sums to
`1` and supports some competitive equilibrium allocation `X`. -/
@[expose] def IsBimatrixLeontiefEquilibriumPrice (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (π : M ⊕ N → ℝ) : Prop :=
  (∑ g : M ⊕ N, π g = 1) ∧
    ∃ X : (M ⊕ N) → (M ⊕ N) → ℝ,
      (bimatrixLeontiefMarket G hA hB).toExchangeMarket.IsCompetitiveEquilibrium X π

omit [Fintype M] [Fintype N] in
/-- Every trader of `bimatrixLeontiefMarket` desires some good. -/
private theorem bimatrixLeontiefMarket_exists_proportion_pos [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) :
    ∀ t, ∃ g, 0 < (bimatrixLeontiefMarket G hA hB).proportion t g
  | Sum.inl i => ⟨Sum.inr (Classical.arbitrary N), hB i _⟩
  | Sum.inr j => ⟨Sum.inl (Classical.arbitrary M), hA _ j⟩

/-- Demand for good `inl i` when every trader `t` buys `W t` units of utility. -/
private theorem bimatrixLeontiefMarket_sum_proportion_inl (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (W : M ⊕ N → ℝ) (i : M) :
    ∑ t, W t * (bimatrixLeontiefMarket G hA hB).proportion t (Sum.inl i) =
      (G.A *ᵥ (W ∘ Sum.inr)) i := by
  simp [Fintype.sum_sum_type, mulVec, dotProduct, mul_comm]

/-- Demand for good `inr j` when every trader `t` buys `W t` units of utility. -/
private theorem bimatrixLeontiefMarket_sum_proportion_inr (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) (W : M ⊕ N → ℝ) (j : N) :
    ∑ t, W t * (bimatrixLeontiefMarket G hA hB).proportion t (Sum.inr j) =
      ((W ∘ Sum.inl) ᵥ* G.B) j := by
  simp [Fintype.sum_sum_type, vecMul, dotProduct]

/-- **Characterization of equilibrium price vectors** `π` of `bimatrixLeontiefMarket`: writing
`p = π ∘ inl`, `q = π ∘ inr`, `U i = p i / (B *ᵥ q) i` and `V j = q j / (p ᵥ* A) j` for the traders'
utility levels, `π` supports a competitive equilibrium iff `π ≥ 0`, all unit-utility costs are
positive, `(A *ᵥ V) i ≤ 1` with equality when `p i > 0`, and `(U ᵥ* B) j ≤ 1` with equality when
`q j > 0`. The equilibrium allocation is `X t = W t • proportion t` at utility levels `W`. -/
private theorem bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff
    [Nonempty M] [Nonempty N] {G : BimatrixGame M N} {hA : ∀ i j, 0 < G.A i j}
    {hB : ∀ i j, 0 < G.B i j} {π : M ⊕ N → ℝ} :
    (∃ X, (bimatrixLeontiefMarket G hA hB).toExchangeMarket.IsCompetitiveEquilibrium X π) ↔
      let p : M → ℝ := π ∘ Sum.inl
      let q : N → ℝ := π ∘ Sum.inr
      let U : M → ℝ := fun i => p i / (G.B *ᵥ q) i
      let V : N → ℝ := fun j => q j / (p ᵥ* G.A) j
      (∀ g, 0 ≤ π g) ∧ (∀ i, 0 < (G.B *ᵥ q) i) ∧ (∀ j, 0 < (p ᵥ* G.A) j) ∧
        (∀ i, (G.A *ᵥ V) i ≤ 1 ∧ (0 < p i → (G.A *ᵥ V) i = 1)) ∧
        (∀ j, (U ᵥ* G.B) j ≤ 1 ∧ (0 < q j → (U ᵥ* G.B) j = 1)) := by
  set E := bimatrixLeontiefMarket G hA hB
  -- Uniformly in the trader `t`, with cost `c t` and utility level `W t = π t / c t`.
  set c : M ⊕ N → ℝ := fun t => expenditure π (E.proportion t) with hc_def
  set W : M ⊕ N → ℝ := fun t => π t / c t with hW_def
  have hpos := bimatrixLeontiefMarket_exists_proportion_pos G hA hB
  have hdem : ∀ b t, b ∈ E.toExchangeMarket.demandSet π t ↔
      b ∈ demandSet (leontiefUtility (E.proportion t)) π (π t) := fun b t => by
    rw [ExchangeMarket.mem_demandSet, E.toExchangeMarket_utility, bimatrixLeontiefMarket_income]
  have hexcess : ∀ (X : M ⊕ N → M ⊕ N → ℝ) g,
      E.toExchangeMarket.excessDemand X g = ∑ t, X t g - 1 := fun X g => by
    rw [ExchangeMarket.excessDemand_eq, bimatrixLeontiefMarket_totalSupply]
  have key : (∃ X, E.toExchangeMarket.IsCompetitiveEquilibrium X π) ↔
      (∀ g, 0 ≤ π g) ∧ (∀ t, 0 < c t) ∧
        ∀ g, ∑ t, W t * E.proportion t g ≤ 1 ∧ (0 < π g → ∑ t, W t * E.proportion t g = 1) := by
    constructor
    · rintro ⟨X, hπ, hX, hle, hcomp⟩
      have hc : ∀ t, 0 < c t := fun t =>
        (expenditure_nonneg hπ (E.proportion_nonneg t)).lt_of_ne' fun h0 => by
          simpa [demandSet_leontiefUtility_eq_empty_of_cost_zero (E.proportion_nonneg t) (hpos t)
            (hπ t) h0] using (hdem _ _).1 (hX t)
      have hXdem := fun t => (hdem _ _).1 (hX t)
      refine ⟨hπ, hc, fun g => ⟨?_, fun hg => ?_⟩⟩
      · calc ∑ t, W t * E.proportion t g ≤ ∑ t, X t g := sum_le_sum fun t _ =>
              mul_le_of_mem_demandSet_leontiefUtility (E.proportion_nonneg t) (hpos t) hπ (hπ t)
                (hc t) (hXdem t) g
          _ ≤ 1 := by linarith [hexcess X g, hle g]
      · have h1 := (mul_eq_zero.1 (hcomp g)).resolve_left hg.ne'
        rw [hexcess, sub_eq_zero] at h1
        rw [← h1]
        exact sum_congr rfl fun t _ => (eq_proportion_of_mem_demandSet_leontiefUtility
          (E.proportion_nonneg t) (hpos t) hπ (hπ t) (hc t) (hXdem t) hg).symm
    · rintro ⟨hπ, hc, hW⟩
      refine ⟨fun t => W t • E.proportion t, hπ, fun t => (hdem _ _).2 ?_, fun g => ?_, fun g => ?_⟩
      · rw [mem_demandSet_leontiefUtility_iff (E.proportion_nonneg t) (hpos t) hπ (hπ t) (hc t)]
        refine ⟨⟨fun g => mul_nonneg (div_nonneg (hπ t) (hc t).le) (E.proportion_nonneg t g), ?_⟩,
          fun g _ => le_rfl⟩
        rw [expenditure_smul_right, div_mul_cancel₀ _ (hc t).ne']
      · simp only [hexcess, Pi.smul_apply, smul_eq_mul]; linarith [(hW g).1]
      · simp only [hexcess, Pi.smul_apply, smul_eq_mul]
        rcases (hπ g).eq_or_lt with h | h
        · rw [← h, zero_mul]
        · rw [(hW g).2 h, sub_self, mul_zero]
  rw [key]
  simp only [E, Sum.forall, hW_def, hc_def, bimatrixLeontiefMarket_sum_proportion_inl,
    bimatrixLeontiefMarket_sum_proportion_inr, bimatrixLeontiefMarket_cost_inl,
    bimatrixLeontiefMarket_cost_inr, Function.comp_def, forall_and]
  tauto

/-- Explicit mixed-strategy profile extracted from an equilibrium price vector `π` of
`bimatrixLeontiefMarket`: normalize the Leontief equilibrium utility profiles
`U i = π (inl i) / (B *ᵥ q) i` and `V j = π (inr j) / (p ᵥ* A) j`. -/
@[expose] noncomputable def bimatrixLeontiefToStrategy (G : BimatrixGame M N) (π : M ⊕ N → ℝ) :
    (M → ℝ) × (N → ℝ) :=
  let U : M → ℝ := fun i => π (Sum.inl i) / (G.B *ᵥ (π ∘ Sum.inr)) i
  let V : N → ℝ := fun j => π (Sum.inr j) / ((π ∘ Sum.inl) ᵥ* G.A) j
  ((∑ i : M, U i)⁻¹ • U, (∑ j : N, V j)⁻¹ • V)

/-- **Market equilibrium → Bimatrix Nash equilibrium** ([CodenottiVaradarajan2007], Section 6.5.2,
p. 152): any competitive equilibrium `(X, π)` of `bimatrixLeontiefMarket G hA hB` projects via
`bimatrixLeontiefToStrategy G π` to a mixed Nash equilibrium `(x, y)` of `G`. -/
theorem bimatrixLeontiefMarket_isNash_of_equilibriumPrice [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} {hA : ∀ i j, 0 < G.A i j} {hB : ∀ i j, 0 < G.B i j}
    {X : (M ⊕ N) → (M ⊕ N) → ℝ} {π : M ⊕ N → ℝ}
    (heq : (bimatrixLeontiefMarket G hA hB).toExchangeMarket.IsCompetitiveEquilibrium X π) :
    G.IsNash (bimatrixLeontiefToStrategy G π).1 (bimatrixLeontiefToStrategy G π).2 := by
  obtain ⟨hπ, hcost_inl, hcost_inr, hAV, hUB⟩ :=
    bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff.1 ⟨X, heq⟩
  set p : M → ℝ := π ∘ Sum.inl
  set q : N → ℝ := π ∘ Sum.inr
  set U : M → ℝ := fun i => p i / (G.B *ᵥ q) i
  set V : N → ℝ := fun j => q j / (p ᵥ* G.A) j
  have hU_nn : ∀ i, 0 ≤ U i := fun i => div_nonneg (hπ _) (hcost_inl i).le
  have hV_nn : ∀ j, 0 ≤ V j := fun j => div_nonneg (hπ _) (hcost_inr j).le
  -- `U = 0` would force `p = 0`, hence a zero cost `p ᵥ* A`; symmetrically for `V`.
  have hU_ne : U ≠ 0 := fun h => (hcost_inr (Classical.arbitrary N)).ne' <| by
    have hp0 (i : M) : p i = 0 := (div_eq_zero_iff.1 (congrFun h i)).resolve_right (hcost_inl i).ne'
    simp [vecMul, dotProduct, hp0]
  have hV_ne : V ≠ 0 := fun h => (hcost_inl (Classical.arbitrary M)).ne' <| by
    have hq0 (j : N) : q j = 0 := (div_eq_zero_iff.1 (congrFun h j)).resolve_right (hcost_inr j).ne'
    simp [mulVec, dotProduct, hq0]
  have hU_inv : 0 ≤ (∑ i : M, U i)⁻¹ := inv_nonneg.2 (sum_nonneg fun i _ => hU_nn i)
  have hV_inv : 0 ≤ (∑ j : N, V j)⁻¹ := inv_nonneg.2 (sum_nonneg fun j _ => hV_nn j)
  rw [BimatrixGame.isNash_iff, BimatrixGame.isBestResponse₁_iff, BimatrixGame.isBestResponse₂_iff]
  refine ⟨⟨isMixedStrategy_inv_sum_smul hU_nn hU_ne,
      fun i hi => BimatrixGame.isPureBestResponse₁_iff.2 fun i' => ?_⟩,
    ⟨isMixedStrategy_inv_sum_smul hV_nn hV_ne,
      fun j hj => BimatrixGame.isPureBestResponse₂_iff.2 fun j' => ?_⟩⟩
  · have hpi : 0 < p i :=
      (div_pos_iff_of_pos_right (hcost_inl i)).1 (pos_of_mul_pos_right hi hU_inv)
    change (G.A *ᵥ ((∑ j : N, V j)⁻¹ • V)) i' ≤ (G.A *ᵥ ((∑ j : N, V j)⁻¹ • V)) i
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [(hAV i).2 hpi]
    exact mul_le_mul_of_nonneg_left (hAV i').1 hV_inv
  · have hqj : 0 < q j :=
      (div_pos_iff_of_pos_right (hcost_inr j)).1 (pos_of_mul_pos_right hj hV_inv)
    change (((∑ i : M, U i)⁻¹ • U) ᵥ* G.B) j' ≤ (((∑ i : M, U i)⁻¹ • U) ᵥ* G.B) j
    simp only [smul_vecMul, Pi.smul_apply, smul_eq_mul]
    rw [(hUB j).2 hqj]
    exact mul_le_mul_of_nonneg_left (hUB j').1 hU_inv

/-- If `x = (∑ i, u i)⁻¹ • u` is a mixed strategy and `(u ᵥ* C) j = 1` on the support of a mixed
strategy `y`, then `u = (y ⬝ᵥ (x ᵥ* C))⁻¹ • x`: the scale of `u` is the inverse of the expected
payoff `y ⬝ᵥ (x ᵥ* C)`. -/
private theorem eq_inv_dotProduct_smul_of_inv_sum_smul_eq {M N : Type*} [Fintype M] [Fintype N]
    {C : Matrix M N ℝ} {u x : M → ℝ} {y : N → ℝ} (hx : (∑ i, u i)⁻¹ • u = x)
    (hx_ms : IsMixedStrategy x) (hy : IsMixedStrategy y) (h1 : ∀ j, 0 < y j → (u ᵥ* C) j = 1) :
    u = (y ⬝ᵥ (x ᵥ* C))⁻¹ • x := by
  have ha : ∑ i, u i ≠ 0 := fun h => hx_ms.ne_zero (by rw [← hx, h, _root_.inv_zero, zero_smul])
  rw [← hx, smul_vecMul, dotProduct_smul, hy.dotProduct_eq_of_forall_pos h1, smul_eq_mul, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- **Bimatrix Nash equilibrium → Unique normalized market equilibrium price**
([CodenottiVaradarajan2007], Section 6.5.2, p. 152): every mixed Nash equilibrium `(x, y)` of a
strictly positive bimatrix game `G` induces a **unique** normalized competitive equilibrium price
vector `π` (`∑ g, π g = 1`) of `bimatrixLeontiefMarket G hA hB` satisfying
`bimatrixLeontiefToStrategy G π = (x, y)`. -/
theorem bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} {hA : ∀ i j, 0 < G.A i j} {hB : ∀ i j, 0 < G.B i j}
    {x : M → ℝ} {y : N → ℝ} (hnash : G.IsNash x y) :
    ∃! π : M ⊕ N → ℝ,
      IsBimatrixLeontiefEquilibriumPrice G hA hB π ∧
        bimatrixLeontiefToStrategy G π = (x, y) := by
  obtain ⟨hbr1, hbr2⟩ := BimatrixGame.isNash_iff.1 hnash
  have hx_ms : IsMixedStrategy x := hbr1.isMixedStrategy
  have hy_ms : IsMixedStrategy y := hbr2.isMixedStrategy
  have hv₁ : 0 < G.payoff₁ x y := G.payoff₁_pos hA hx_ms hy_ms
  have hv₂ : 0 < G.payoff₂ x y := G.payoff₂_pos hB hx_ms hy_ms
  -- The equilibrium utility levels are the payoff-scaled strategies `U = v₂⁻¹ • x`, `V = v₁⁻¹ • y`.
  set U : M → ℝ := (G.payoff₂ x y)⁻¹ • x with hU_def
  set V : N → ℝ := (G.payoff₁ x y)⁻¹ • y with hV_def
  have hU_pos (i : M) : 0 < U i ↔ 0 < x i := smul_pos_iff_of_pos_left (inv_pos.2 hv₂)
  have hV_pos (j : N) : 0 < V j ↔ 0 < y j := smul_pos_iff_of_pos_left (inv_pos.2 hv₁)
  have hU_nn (i : M) : 0 ≤ U i := smul_nonneg (inv_pos.2 hv₂).le (hx_ms.nonneg i)
  have hV_nn (j : N) : 0 ≤ V j := smul_nonneg (inv_pos.2 hv₁).le (hy_ms.nonneg j)
  have hAV (i : M) : (G.A *ᵥ V) i ≤ 1 ∧ (0 < x i → (G.A *ᵥ V) i = 1) := by
    simp only [V, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    refine ⟨(inv_mul_le_iff₀ hv₁).2 (by simpa only [mul_one] using hbr1.le_payoff₁ i), fun hi => ?_⟩
    rw [← hbr1.payoff₁_eq_of_pos hi, inv_mul_cancel₀ hv₁.ne']
  have hUB (j : N) : (U ᵥ* G.B) j ≤ 1 ∧ (0 < y j → (U ᵥ* G.B) j = 1) := by
    simp only [U, smul_vecMul, Pi.smul_apply, smul_eq_mul]
    refine ⟨(inv_mul_le_iff₀ hv₂).2 (by simpa only [mul_one] using hbr2.le_payoff₂ j), fun hj => ?_⟩
    rw [← hbr2.payoff₂_eq_of_pos hj, inv_mul_cancel₀ hv₂.ne']
  -- Equilibrium prices are the fixed points `p = P *ᵥ q`, `q = Q *ᵥ p`, so `q` is a stationary
  -- vector of the matrix `Q * P`, which is strictly positive on the support of `y`.
  let P : Matrix M N ℝ := of fun i j => U i * G.B i j
  let Q : Matrix N M ℝ := of fun j i => V j * G.A i j
  have hP (q : N → ℝ) (i : M) : (P *ᵥ q) i = U i * (G.B *ᵥ q) i := by
    simp only [P, mulVec, dotProduct, of_apply, mul_sum, mul_assoc]
  have hQ (p : M → ℝ) (j : N) : (Q *ᵥ p) j = V j * (p ᵥ* G.A) j := by
    simp only [Q, mulVec, vecMul, dotProduct, of_apply, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hQP_nn (j j' : N) (i : M) : 0 ≤ Q j i * P i j' :=
    mul_nonneg (mul_nonneg (hV_nn j) (hA i j).le) (mul_nonneg (hU_nn i) (hB i j').le)
  obtain ⟨i₀, hi₀⟩ := hx_ms.exists_pos
  obtain ⟨q₀, ⟨hq₀_nn, hq₀_sum, hq₀_fix⟩, hq₀_uniq⟩ :=
    existsUnique_stationary_of_pos_on (K := Q * P) (s := fun j => 0 < y j) hy_ms.exists_pos
      (fun j j' => sum_nonneg fun i _ => hQP_nn j j' i)
      (fun j j' hj _ => sum_pos' (fun i _ => hQP_nn j j' i)
        ⟨i₀, mem_univ _, mul_pos (mul_pos ((hV_pos j).2 hj) (hA i₀ j))
          (mul_pos ((hU_pos i₀).2 hi₀) (hB i₀ j'))⟩)
      (fun j j' hj => sum_eq_zero fun i _ => by
        simp [Q, V, (not_lt.1 hj).antisymm (hy_ms.nonneg j)])
      (fun j' hj' => by
        rw [← (hUB j').2 hj']
        simp only [Matrix.mul_apply, vecMul, dotProduct]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_mul]
        rcases (hx_ms.nonneg i).eq_or_lt with h | h
        · simp [P, U, ← h]
        · have hQi : ∑ j, Q j i = 1 := by
            simpa [Q, mulVec, dotProduct, mul_comm] using (hAV i).2 h
          simp [hQi, P])
  have hq₀_ms : IsMixedStrategy q₀ := isMixedStrategy_iff.2 ⟨hq₀_nn, hq₀_sum⟩
  have hPQ_fix : Q *ᵥ (P *ᵥ q₀) = q₀ := by rw [mulVec_mulVec, hq₀_fix]
  -- Existence: normalize `π₀ = (P *ᵥ q₀, q₀)` to `π = a • π₀`.
  set π₀ : M ⊕ N → ℝ := Sum.elim (P *ᵥ q₀) q₀
  have hπ₀_nn : ∀ g, 0 ≤ π₀ g
    | Sum.inl i => by
      change 0 ≤ (P *ᵥ q₀) i
      rw [hP]
      exact mul_nonneg (hU_nn i) (sum_nonneg fun j _ => mul_nonneg (hB i j).le (hq₀_nn j))
    | Sum.inr j => hq₀_nn j
  obtain ⟨j₀, hj₀⟩ := hq₀_ms.exists_pos
  have ha : 0 < (∑ g, π₀ g)⁻¹ :=
    inv_pos.2 (sum_pos' (fun g _ => hπ₀_nn g) ⟨Sum.inr j₀, mem_univ _, hj₀⟩)
  set a : ℝ := (∑ g, π₀ g)⁻¹
  set π : M ⊕ N → ℝ := a • π₀
  have hπ_ms : IsMixedStrategy π := isMixedStrategy_inv_sum_smul hπ₀_nn
    fun h => hq₀_ms.ne_zero (funext fun j => congrFun h (Sum.inr j))
  set p : M → ℝ := π ∘ Sum.inl
  set q : N → ℝ := π ∘ Sum.inr
  have hp : p = P *ᵥ q := by
    change a • (P *ᵥ q₀) = P *ᵥ (a • q₀); rw [mulVec_smul]
  have hq : q = Q *ᵥ p := by
    change a • q₀ = Q *ᵥ (a • (P *ᵥ q₀)); rw [mulVec_smul, hPQ_fix]
  have hcost_inl (i : M) : 0 < (G.B *ᵥ q) i := by
    change 0 < (G.B *ᵥ (a • q₀)) i
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct_comm]
    exact mul_pos ha (hq₀_ms.dotProduct_pos (hB i))
  have hpi₀ : 0 < p i₀ := by rw [hp, hP]; exact mul_pos ((hU_pos i₀).2 hi₀) (hcost_inl i₀)
  have hcost_inr (j : N) : 0 < (p ᵥ* G.A) j :=
    sum_pos' (fun i _ => mul_nonneg (hπ_ms.nonneg _) (hA i j).le)
      ⟨i₀, mem_univ _, mul_pos hpi₀ (hA i₀ j)⟩
  have hUπ : (fun i => p i / (G.B *ᵥ q) i) = U := funext fun i => by
    rw [div_eq_iff (hcost_inl i).ne', hp]; exact hP q i
  have hVπ : (fun j => q j / (p ᵥ* G.A) j) = V := funext fun j => by
    rw [div_eq_iff (hcost_inr j).ne', hq]; exact hQ p j
  have hAVπ (i : M) : (G.A *ᵥ V) i ≤ 1 ∧ (0 < p i → (G.A *ᵥ V) i = 1) :=
    ⟨(hAV i).1, fun h => (hAV i).2 <| (hU_pos i).1 <|
      pos_of_mul_pos_left (by rwa [← hP, ← hp]) (hcost_inl i).le⟩
  have hUBπ (j : N) : (U ᵥ* G.B) j ≤ 1 ∧ (0 < q j → (U ᵥ* G.B) j = 1) :=
    ⟨(hUB j).1, fun h => (hUB j).2 <| (hV_pos j).1 <|
      pos_of_mul_pos_left (by rwa [← hQ, ← hq]) (hcost_inr j).le⟩
  rw [← hUπ] at hUBπ
  rw [← hVπ] at hAVπ
  have hEq := (bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff (hA := hA) (hB := hB)).2
    ⟨hπ_ms.nonneg, hcost_inl, hcost_inr, hAVπ, hUBπ⟩
  have hproj : bimatrixLeontiefToStrategy G π = (x, y) := by
    change ((∑ i, (fun i => p i / (G.B *ᵥ q) i) i)⁻¹ • (fun i => p i / (G.B *ᵥ q) i),
      (∑ j, (fun j => q j / (p ᵥ* G.A) j) j)⁻¹ • (fun j => q j / (p ᵥ* G.A) j)) = (x, y)
    rw [hUπ, hVπ, hU_def, hV_def]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hx_ms.sum_eq_one, hy_ms.sum_eq_one,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hv₁.ne', mul_inv_cancel₀ hv₂.ne', one_smul]
  refine ⟨π, ⟨⟨hπ_ms.sum_eq_one, hEq⟩, hproj⟩, ?_⟩
  -- Uniqueness: another such `π'` has the same utility levels `U, V`, so `q'` is a multiple of
  -- the stationary vector `q₀` and `π'` a multiple of `π₀`.
  rintro π' ⟨⟨hπ'_sum, hEq'⟩, hproj'⟩
  obtain ⟨hπ', hc'_inl, hc'_inr, hAV', hUB'⟩ :=
    bimatrixLeontiefMarket_exists_isCompetitiveEquilibrium_iff.1 hEq'
  set p' : M → ℝ := π' ∘ Sum.inl
  set q' : N → ℝ := π' ∘ Sum.inr
  set U' : M → ℝ := fun i => p' i / (G.B *ᵥ q') i
  set V' : N → ℝ := fun j => q' j / (p' ᵥ* G.A) j
  have hx_eq : (∑ i, U' i)⁻¹ • U' = x := congrArg Prod.fst hproj'
  have hy_eq : (∑ j, V' j)⁻¹ • V' = y := congrArg Prod.snd hproj'
  have hU'_eq : U' = U := by
    rw [eq_inv_dotProduct_smul_of_inv_sum_smul_eq (C := G.B) hx_eq hx_ms hy_ms fun j hj =>
      (hUB' j).2 ?_, ← BimatrixGame.payoff₂_eq_dotProduct]
    rw [← hy_eq] at hj
    exact (div_pos_iff_of_pos_right (hc'_inr j)).1 (pos_of_mul_pos_right hj
      (inv_nonneg.2 (sum_nonneg fun j _ => div_nonneg (hπ' _) (hc'_inr j).le)))
  have hV'_eq : V' = V := by
    have h := eq_inv_dotProduct_smul_of_inv_sum_smul_eq (C := G.Aᵀ) hy_eq hy_ms hx_ms fun i hi => by
      rw [vecMul_transpose]
      refine (hAV' i).2 ?_
      rw [← hx_eq] at hi
      exact (div_pos_iff_of_pos_right (hc'_inl i)).1 (pos_of_mul_pos_right hi
        (inv_nonneg.2 (sum_nonneg fun i _ => div_nonneg (hπ' _) (hc'_inl i).le)))
    rwa [vecMul_transpose, ← BimatrixGame.payoff₁_eq_dotProduct] at h
  have hp' : p' = P *ᵥ q' := funext fun i => by
    rw [hP, ← hU'_eq]; exact (div_mul_cancel₀ _ (hc'_inl i).ne').symm
  have hq' : q' = Q *ᵥ p' := funext fun j => by
    rw [hQ, ← hV'_eq]; exact (div_mul_cancel₀ _ (hc'_inr j).ne').symm
  have hq'_ms : IsMixedStrategy ((∑ j, q' j)⁻¹ • q') :=
    isMixedStrategy_inv_sum_smul (fun j => hπ' _) fun h => (hc'_inl i₀).ne' (by simp [h])
  set b : ℝ := ∑ j, q' j
  have hb : b ≠ 0 := fun h => hq'_ms.ne_zero (by rw [h, _root_.inv_zero, zero_smul])
  have hq'_eq : q' = b • q₀ := by
    rw [← hq₀_uniq _ ⟨hq'_ms.nonneg, hq'_ms.sum_eq_one, by
      rw [mulVec_smul, ← mulVec_mulVec, ← hp', ← hq']⟩, smul_smul, mul_inv_cancel₀ hb, one_smul]
  have hπ'_eq : π' = b • π₀ := by
    ext (i | j)
    · change p' i = b * (P *ᵥ q₀) i
      rw [hp', hq'_eq, mulVec_smul]; rfl
    · exact congrFun hq'_eq j
  exact IsMixedStrategy.eq_of_smul_eq_smul (c := a) (c' := b)
    (isMixedStrategy_iff.2 ⟨hπ', hπ'_sum⟩) hπ_ms ha.ne' (by rw [hπ'_eq, smul_comm])

/-- **One-to-one correspondence between bimatrix Nash equilibria and normalized Leontief market
equilibrium prices** ([CodenottiVaradarajan2007], Section 6.5.2, p. 152;
Codenotti–Saberi–Varadarajan–Ye 2006). -/
noncomputable def bimatrixLeontiefNashEquivEquilibriumPrice [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j) :
    {xy : (M → ℝ) × (N → ℝ) // G.IsNash xy.1 xy.2} ≃
      {π : M ⊕ N → ℝ // IsBimatrixLeontiefEquilibriumPrice G hA hB π} where
  toFun xy :=
    let hEx := bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash
      (hA := hA) (hB := hB) xy.property
    ⟨hEx.choose, hEx.choose_spec.left.left⟩
  invFun π :=
    ⟨bimatrixLeontiefToStrategy G π.val,
      bimatrixLeontiefMarket_isNash_of_equilibriumPrice π.property.right.choose_spec⟩
  left_inv xy := by
    let hEx := bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash
      (hA := hA) (hB := hB) xy.property
    exact Subtype.ext hEx.choose_spec.left.right
  right_inv π := by
    apply Subtype.ext
    have hnash : G.IsNash (bimatrixLeontiefToStrategy G π.val).1
        (bimatrixLeontiefToStrategy G π.val).2 :=
      bimatrixLeontiefMarket_isNash_of_equilibriumPrice π.property.right.choose_spec
    exact ((bimatrixLeontiefMarket_existsUnique_equilibriumPrice_of_isNash
      (hA := hA) (hB := hB) hnash).choose_spec.right π.val ⟨π.property, rfl⟩).symm

@[simp] theorem bimatrixLeontiefNashEquivEquilibriumPrice_symm_apply
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, 0 < G.A i j) (hB : ∀ i j, 0 < G.B i j)
    (π : {π : M ⊕ N → ℝ // IsBimatrixLeontiefEquilibriumPrice G hA hB π}) :
    ((bimatrixLeontiefNashEquivEquilibriumPrice G hA hB).symm π).val =
      bimatrixLeontiefToStrategy G π.val := by rfl

end BimatrixCorrespondence

end Cslib.GameTheory.Market
