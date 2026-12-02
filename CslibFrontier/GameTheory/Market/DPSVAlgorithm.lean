/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.BalancedFlow
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The DPSV primal-dual algorithm for linear Fisher markets

This module formalizes the main primal-dual algorithm of Devanur–Papadimitriou–Saberi–Vazirani
([Vazirani2007], Chapter 5, Sections 5.8 and 5.10, pp. 115–121) for computing exact market
equilibria in linear Fisher markets, building on the equality-network, balanced-flow, tight-set,
and rationality infrastructure of `CslibFrontier.GameTheory.Market.BalancedFlow`.

## Main definitions

* `Cslib.GameTheory.Market.LinearFisherMarket.dpsvInitPrice`: initial price construction
  ([Vazirani2007], Section 5.8, p. 115) setting baseline prices to `1 / n` and lowering goods
  with no incident equality edge to `max_i (u i g / α i)`.
* `Cslib.GameTheory.Market.LinearFisherMarket.scaleActivePrices`,
  `Cslib.GameTheory.Market.LinearFisherMarket.activeGoods`,
  `Cslib.GameTheory.Market.LinearFisherMarket.event2Ratio`: active-subgraph scaling, active goods,
  and Event 2 new-edge ratio.
* `Cslib.GameTheory.Market.LinearFisherMarket.DPSVPhaseResult`,
  `Cslib.GameTheory.Market.LinearFisherMarket.dpsvPhaseProgram`: one full DPSV phase in
  `Cslib.FreeM (MaxFlowQuery I G)` executing Event-2 iterations until Event 1 terminates the phase.
* `Cslib.GameTheory.Market.LinearFisherMarket.DPSVResult`,
  `Cslib.GameTheory.Market.LinearFisherMarket.dpsvProgram`: full DPSV algorithm in
  `Cslib.FreeM (MaxFlowQuery I G)` returning equilibrium allocations, equilibrium prices, and the
  number of phases executed.

## Main results

* `Cslib.GameTheory.Market.LinearFisherMarket.dpsvInitPrice_spec`: initialized prices are positive,
  bounded above by `1 / n`, give every good an equality edge, and satisfy `SatisfiesInvariant`
  ([Vazirani2007], Section 5.8, p. 115).
* `Cslib.GameTheory.Market.LinearFisherMarket.price_sub_ge_inv_sq_of_isTightSet`: **Lemma 5.13**
  ([Vazirani2007], Section 5.10, p. 119; note the printed typo `r ≤ Δ` where `s ≤ Δ` is meant):
  a strict price increase of a good appearing in tight sets of two phases is at least `1 / Δ ^ 2`.
* `Cslib.GameTheory.Market.LinearFisherMarket.sum_sq_drop_of_transfer` (**Lemma 5.16**, p. 120) and
  `Cslib.GameTheory.Market.LinearFisherMarket.surplusSqNorm_le_sub_sq_of_isBalancedFlow`
  (**Lemma 5.15**, p. 119): any feasible flow whose surplus on buyer `i` differs from a balanced
  flow by `δ` exceeds the balanced squared `ℓ₂` surplus norm by at least `δ ^ 2`.
* `Cslib.GameTheory.Market.LinearFisherMarket.mem_activeGoods`,
  `Cslib.GameTheory.Market.LinearFisherMarket.event2Ratio_eq_none_iff`,
  `Cslib.GameTheory.Market.LinearFisherMarket.one_lt_event2Ratio`, and
  `Cslib.GameTheory.Market.LinearFisherMarket.le_event2Ratio_iff`: membership and bound
  characterizations of `activeGoods` and `event2Ratio` for applying Lemmas 5.17, 5.18, and 5.20.
* `Cslib.GameTheory.Market.LinearFisherMarket.isEqualityFlow_scaleActivePrices`
  (**Lemma 5.17**, p. 120),
  `Cslib.GameTheory.Market.LinearFisherMarket.surplusSqNorm_scaleActivePrices_le`
  (**Corollary 5.18**, p. 120),
  `Cslib.GameTheory.Market.LinearFisherMarket.exists_surplus_drop_of_residual_expand`
  (**Lemma 5.19**, p. 120), and
  `Cslib.GameTheory.Market.LinearFisherMarket.surplusSqNorm_drop_of_minSurplus_lt`
  (**Lemma 5.20**, p. 120): per-iteration flow feasibility, monotone potential decrease, and
  quadratic drop when the active minimum surplus decreases.
* `Cslib.GameTheory.Market.LinearFisherMarket.dpsvPhaseProgram_spec`: **Lemma 5.14** (at most
  `n = Fintype.card G` iterations and `2 * n ^ 2` max-flow oracle calls per phase) and
  **Lemma 5.21** (squared `ℓ₂` surplus norm drops by at least `δ ^ 2 / n`, hence by a factor of
  `1 - 1 / (m * n)`, specializing to `1 - 1 / n ^ 2` when `m ≤ n`; [Vazirani2007], pp. 119, 121).
* `Cslib.GameTheory.Market.LinearFisherMarket.dpsvProgram_spec`: **Theorem 5.22**
  ([Vazirani2007], Section 5.10, p. 121): for every non-degenerate unit-supply linear Fisher
  market with integer utilities `u i g ≤ U` and integer budgets `e i` (`M_tot = ∑ i, e i`,
  `Δ = n * U ^ n`), `dpsvProgram` evaluated with any valid max-flow oracle outputs an exact
  market equilibrium in at most `m * n * (Nat.log 2 (m * Δ ^ 4 * M_tot ^ 2) + 1) + n` phases and
  at most `n + 2 * n ^ 2 * phases` max-flow oracle calls (`O(m * n ^ 3 * (log m + log n +
  n log U + log M_tot))`, matching `O(n ^ 4 * (log n + n log U + log M))` when `m ≤ n`). Note
  that this is a max-flow oracle query bound in `Cslib.FreeM`, matching [Vazirani2007], Theorem
  5.22's count of max-flow computations rather than a machine-level bit-complexity runtime.

## Source notes

Four minor slips in the printed text of [Vazirani2007], Sections 5.8 and 5.10 are addressed
explicitly in this formalization:
1. Section 5.8 (p. 116) states that equilibrium is reached when the Section 5.7.1 balanced-flow
   subroutine terminates in Case 1; in fact Case 1 with positive uniform shift `X > 0` can occur
   far from equilibrium, and the actual halting condition is that all buyer surpluses vanish
   (`∀ i, M.surplus f i = 0`, matching Section 5.5, p. 110 and Section 5.6, p. 111).
2. Section 5.8 (p. 116) claims that for all `x > 1`, buyers in `B \ H` immediately lose all
   equality edges to `J`; this fails for zero-spending buyers in `B \ H` whose equality edges all
   lie in `J`. Running Event 1 on `(J, H)` still preserves the Invariant and the full potential
   drop `δ_{k-1} ^ 2` at Event 1 unconditionally, and once total surplus falls below `1` (hence
   below every integral budget `e i ≥ 1`), every buyer spends positively so no such buyer exists
   and Event 1 yields a genuine tight set in `N(p')`.
3. Section 5.10, Lemma 5.13 (p. 119) prints `q ≤ Δ and r ≤ Δ` for fractions `p/q` and `r/s`,
   where `s ≤ Δ` is meant.
4. Section 5.10, Lemma 5.21 and Theorem 5.22 (p. 121) write `n` for both `|A|` and `|B|`
   (despite Section 5.2, p. 105 writing `|A| = n` and `|B| = n'`). All bounds here track
   `m = Fintype.card I` and `n = Fintype.card G` explicitly.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Cslib (FreeM)

universe u

/-! ### Auxiliary bang-per-buck and equilibrium helpers -/

section Helpers

variable {I G : Type*}

/-- Maximum bang-per-buck `α_i(p) = max_g (M.utility i g / p g)` of buyer `i` at prices `p`
(`0` when `G` is empty). -/
private noncomputable def maxBangPerBuck [Fintype G] (M : LinearFisherMarket I G)
    (p : G → ℝ) (i : I) : ℝ :=
  if hG : (Finset.univ : Finset G).Nonempty then
    Finset.univ.sup' hG fun g => M.bangPerBuck p i g
  else 0

private theorem bangPerBuck_le_maxBangPerBuck [Fintype G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (i : I) (g : G) :
    M.bangPerBuck p i g ≤ maxBangPerBuck M p i := by
  have hG : (Finset.univ : Finset G).Nonempty := ⟨g, Finset.mem_univ g⟩
  simpa only [maxBangPerBuck, hG, ↓reduceDIte] using
    Finset.le_sup' (fun g' => M.bangPerBuck p i g') (Finset.mem_univ g)

private theorem maxBangPerBuck_eq_of_mem [Fintype G] {M : LinearFisherMarket I G} {p : G → ℝ}
    {i : I} {c : ℝ} {g₀ : G} (hle : ∀ g, M.bangPerBuck p i g ≤ c)
    (heq : M.bangPerBuck p i g₀ = c) : maxBangPerBuck M p i = c :=
  le_antisymm (by
    have hG : (Finset.univ : Finset G).Nonempty := ⟨g₀, Finset.mem_univ g₀⟩
    simpa only [maxBangPerBuck, hG, ↓reduceDIte] using Finset.sup'_le hG _ fun g _ => hle g)
    (heq ▸ bangPerBuck_le_maxBangPerBuck i g₀)

private theorem isEqualityEdge_iff_eq_maxBangPerBuck [Fintype G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (i : I) (g : G) :
    M.IsEqualityEdge p i g ↔ M.bangPerBuck p i g = maxBangPerBuck M p i :=
  ⟨fun h => (maxBangPerBuck_eq_of_mem h rfl).symm,
    fun h g' => h.symm ▸ bangPerBuck_le_maxBangPerBuck i g'⟩

private theorem maxBangPerBuck_pos [Fintype G] {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) {i : I} (hbuyer : ∃ g, 0 < M.utility i g) :
    0 < maxBangPerBuck M p i :=
  let ⟨g, hg⟩ := hbuyer
  (div_pos hg (hp g)).trans_le (bangPerBuck_eq M p i g ▸ bangPerBuck_le_maxBangPerBuck i g)

private theorem exists_isEqualityEdge [Finite G] [Nonempty G] (M : LinearFisherMarket I G)
    (p : G → ℝ) (i : I) : ∃ g : G, M.IsEqualityEdge p i g := by
  have := Fintype.ofFinite G
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := G))
    (fun g' => M.bangPerBuck p i g')
  exact ⟨g, (isEqualityEdge_iff_eq_maxBangPerBuck i g).2 (by
    simpa only [maxBangPerBuck, Finset.univ_nonempty, ↓reduceDIte] using hg.symm)⟩

private theorem IsEqualityFlow.surplus_nonneg [Fintype I] [Fintype G]
    {M : LinearFisherMarket I G} {p : G → ℝ} {f : G → I → ℝ} (hf : M.IsEqualityFlow p f) (i : I) :
    0 ≤ M.surplus f i :=
  sub_nonneg.2 (hf.2.2.2 i)

private theorem IsBalancedFlow.surplus_le_of_residualReachable [Fintype I] [Fintype G]
    {M : LinearFisherMarket I G} {p : G → ℝ} {f : G → I → ℝ} (hp : ∀ g, 0 ≤ p g)
    (hbal : M.IsBalancedFlow p f) {u v : I} (hreach : M.ResidualReachable p f u v) :
    M.surplus f v ≤ M.surplus f u := by
  by_contra hlt
  exact (isBalancedFlow_iff_satisfiesPropertyOne (hbal.isMaxEqualityFlow hp)).1 hbal u v
    (not_le.1 hlt) hreach

private theorem exists_flow_pos_of_surplus_lt [Fintype G] {M : LinearFisherMarket I G}
    {f : G → I → ℝ} {i : I} (h : M.surplus f i < M.budget i) : ∃ g : G, 0 < f g i := by
  have hpos : (0 : ℝ) < ∑ g : G, f g i := by unfold surplus at h; linarith
  obtain ⟨g, -, hg⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa)
  exact ⟨g, hg⟩

private theorem goodValue_eq_sum_flow [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (hinv : M.SatisfiesInvariant p)
    {f : G → I → ℝ} (hfmax : M.IsMaxEqualityFlow p f) {S : Finset G} {T : Finset I}
    (hzero : ∀ g ∈ S, ∀ i ∉ T, ¬ 0 < f g i) :
    M.goodValue p S = ∑ g ∈ S, ∑ i ∈ T, f g i :=
  Finset.sum_congr rfl fun g hg => (hfmax.sum_buyer_eq hp hinv g).symm.trans <|
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      le_antisymm (not_lt.1 (hzero g hg i hi)) (hfmax.1.1 g i)).symm

/-- **Zero-surplus equilibrium recovery** ([Vazirani2007], Lemma 5.2, p. 109; Section 5.6, p. 111):
if `p` is positive and satisfies the Invariant and `f` is a maximum equality flow in `N(p)` whose
buyer surpluses all vanish, then `(moneyFlowToAlloc f p, p)` is a market equilibrium. -/
private theorem isEquilibrium_of_surplus_eq_zero [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) (hgood : ∀ g, ∃ i, 0 < M.utility i g)
    (hinv : M.SatisfiesInvariant p) {f : G → I → ℝ}
    (hfmax : M.IsMaxEqualityFlow p f) (hsurp : ∀ i, M.surplus f i = 0) :
    M.IsEquilibrium (moneyFlowToAlloc f p) p :=
  isEquilibrium_moneyFlowToAlloc hp hbuyer hgood hfmax.1.1 hfmax.1.2.1
    (hfmax.sum_buyer_eq (fun g => (hp g).le) hinv) fun i => sub_eq_zero.1 (hsurp i) |>.symm

private theorem sum_surplus_eq [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 ≤ p g)
    (hinv : M.SatisfiesInvariant p) {f : G → I → ℝ} (hfmax : M.IsMaxEqualityFlow p f) :
    ∑ i : I, M.surplus f i = (∑ i : I, M.budget i) - ∑ g : G, p g * M.supply g := by
  simp only [surplus, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => hfmax.sum_buyer_eq hp hinv g)

end Helpers

/-! ### Section 5.10: Lemmas 5.13, 5.15, and 5.16 -/

section PotentialLemmas

variable {I G : Type*}

/-- **Lemma 5.13** ([Vazirani2007], Section 5.10, p. 119): in a unit-supply linear Fisher market
with integer utilities `u i g ≤ U` and integer budgets `e i`, if good `g` belongs to tight sets at
two positive Invariant-preserving price vectors `p₁` and `p₂` with `p₁ g < p₂ g`, then
`p₂ g - p₁ g ≥ 1 / Δ ^ 2`, where `Δ = Fintype.card G * U ^ Fintype.card G`.

Note: [Vazirani2007], p. 119 prints `q ≤ Δ and r ≤ Δ` for fractions `p/q` and `r/s`, where
`s ≤ Δ` is intended. -/
theorem price_sub_ge_inv_sq_of_isTightSet [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {p₁ p₂ : G → ℝ} (hp₁ : ∀ g, 0 < p₁ g) (hp₂ : ∀ g, 0 < p₂ g)
    (hinv₁ : M.SatisfiesInvariant p₁) (hinv₂ : M.SatisfiesInvariant p₂)
    {S₁ S₂ : Finset G} (hS₁ : M.IsTightSet p₁ S₁) (hS₂ : M.IsTightSet p₂ S₂)
    {g : G} (hg₁ : g ∈ S₁) (hg₂ : g ∈ S₂) (hlt : p₁ g < p₂ g) :
    1 / ((Fintype.card G * U ^ Fintype.card G : ℕ) : ℝ) ^ 2 ≤ p₂ g - p₁ g := by
  obtain ⟨q₁, hq₁, -, hden₁⟩ :=
    exists_rat_price_of_isTightSet hsup hu hU he hbuyer hp₁ hinv₁ hS₁ hg₁
  obtain ⟨q₂, hq₂, -, hden₂⟩ :=
    exists_rat_price_of_isTightSet hsup hu hU he hbuyer hp₂ hinv₂ hS₂ hg₂
  have hd₁ : (0 : ℝ) < q₁.den := Nat.cast_pos.2 q₁.den_pos
  have hd₂ : (0 : ℝ) < q₂.den := Nat.cast_pos.2 q₂.den_pos
  have hlt_mul : (q₁.num : ℝ) * q₂.den < q₂.num * q₁.den :=
    (div_lt_div_iff₀ hd₁ hd₂).1 (by rwa [← Rat.cast_def, ← Rat.cast_def, hq₁, hq₂])
  have hnum_lt : q₁.num * (q₂.den : ℤ) < q₂.num * (q₁.den : ℤ) := by exact_mod_cast hlt_mul
  have hdiff_r : (1 : ℝ) ≤ (q₂.num : ℝ) * q₁.den - q₁.num * q₂.den := by
    cast_linarith only [hnum_lt]
  have hq_diff : p₂ g - p₁ g =
      ((q₂.num : ℝ) * q₁.den - q₁.num * q₂.den) / ((q₁.den : ℝ) * q₂.den) := by
    rw [← hq₁, ← hq₂, Rat.cast_def, Rat.cast_def]
    field_simp
  rw [hq_diff]
  calc
    1 / ((Fintype.card G * U ^ Fintype.card G : ℕ) : ℝ) ^ 2
        ≤ 1 / ((q₁.den : ℝ) * q₂.den) := by
          rw [sq]
          gcongr
    _ ≤ ((q₂.num : ℝ) * q₁.den - q₁.num * q₂.den) / ((q₁.den : ℝ) * q₂.den) := by gcongr

/-- **Lemma 5.16** ([Vazirani2007], Section 5.10, p. 120): elementary quadratic potential-drop
inequality for shifting `δ ≥ ∑ j ∈ s, δ_vec j` from `a + δ` onto `b j - δ_vec j` with
`0 ≤ b j ≤ a` and `0 ≤ δ_vec j`. -/
theorem sum_sq_drop_of_transfer {ι : Type*} {s : Finset ι} {a δ : ℝ} {b δ_vec : ι → ℝ}
    (ha : 0 ≤ a) (hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ a) (hδ : ∀ j ∈ s, 0 ≤ δ_vec j)
    (hsum : ∑ j ∈ s, δ_vec j ≤ δ) :
    a ^ 2 + ∑ j ∈ s, (b j) ^ 2 ≤
      (a + δ) ^ 2 + ∑ j ∈ s, (b j - δ_vec j) ^ 2 - δ ^ 2 := by
  have hterm : ∑ j ∈ s, (-2 * a * δ_vec j) ≤ ∑ j ∈ s, ((b j - δ_vec j) ^ 2 - (b j) ^ 2) :=
    Finset.sum_le_sum fun j hj => by nlinarith [(hb j hj).2, hδ j hj, sq_nonneg (δ_vec j)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hterm
  nlinarith

/-- **Lemma 5.15** ([Vazirani2007], Section 5.10, p. 119): for any feasible equality flow `f` and
balanced flow `fStar` in `N(p)` and any buyer `i`, the squared `ℓ₂` surplus norm drops by at least
`(M.surplus f i - M.surplus fStar i) ^ 2`.

Proved directly via convexity of the feasible flow polytope: first-order optimality of `fStar`
gives `∑ j, γ*_j * (γ_j - γ*_j) ≥ 0`, hence `‖γ‖² - ‖γ*‖² ≥ ‖γ - γ*‖² ≥ (γ_i - γ*_i)²`. -/
theorem surplusSqNorm_le_sub_sq_of_isBalancedFlow [Fintype I] [Fintype G]
    {M : LinearFisherMarket I G} {p : G → ℝ} {f fStar : G → I → ℝ}
    (hf : M.IsEqualityFlow p f) (hbal : M.IsBalancedFlow p fStar) (i : I) :
    M.surplusSqNorm fStar ≤ M.surplusSqNorm f - (M.surplus f i - M.surplus fStar i) ^ 2 := by
  let d : I → ℝ := fun j => M.surplus f j - M.surplus fStar j
  let inner : ℝ := ∑ j : I, M.surplus fStar j * d j
  let dnorm : ℝ := ∑ j : I, (d j) ^ 2
  have hdnorm_nn : 0 ≤ dnorm := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hinner_nn : 0 ≤ inner := by
    by_contra hneg
    push Not at hneg
    set t : ℝ := min (1 / 2) (-inner / (dnorm + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.2 hneg) (by linarith))
    have h1t : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2) (-inner / (dnorm + 1))]
    let ft : G → I → ℝ := fun g j => (1 - t) * fStar g j + t * f g j
    have hft : M.IsEqualityFlow p ft := by
      refine ⟨fun g j => add_nonneg (mul_nonneg h1t (hbal.1.1 g j))
          (mul_nonneg ht_pos.le (hf.1 g j)), fun g j hpos => ?_, fun g => ?_, fun j => ?_⟩
      · rcases (hbal.1.1 g j).eq_or_lt with h0 | h1
        · exact hf.2.1 g j (by dsimp only [ft] at hpos; nlinarith)
        · exact hbal.1.2.1 g j h1
      · simp only [ft, Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith [hbal.1.2.2.1 g, hf.2.2.1 g]
      · simp only [ft, Finset.sum_add_distrib, ← Finset.mul_sum]
        nlinarith [hbal.1.2.2.2 j, hf.2.2.2 j]
    have hsurp_t (j : I) : M.surplus ft j = M.surplus fStar j + t * d j := by
      simp only [surplus, ft, d, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hexpand : M.surplusSqNorm ft - M.surplusSqNorm fStar = t * (2 * inner + t * dnorm) := by
      simp only [surplusSqNorm, hsurp_t, inner, dnorm, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have htd : t * (dnorm + 1) ≤ -inner := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have hneg_step : 2 * inner + t * dnorm < 0 := by nlinarith
    linarith [hbal.2 ft hft, mul_neg_of_pos_of_neg ht_pos hneg_step]
  have hdiff : M.surplusSqNorm f - M.surplusSqNorm fStar = 2 * inner + dnorm := by
    simp only [surplusSqNorm, inner, dnorm, d, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith [Finset.single_le_sum (f := fun j => (d j) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)]

end PotentialLemmas

/-! ### Section 5.8: Price initialization and the Invariant -/

section Initialization

variable {I G : Type*} [Fintype I] [Fintype G]

/-- **DPSV initial price vector** ([Vazirani2007], Section 5.8, p. 115): starting from uniform
prices `p₀ g = 1 / n` with bang-per-buck `α i = max_g (u i g / p₀ g)`, sets
`p g = max_i (u i g / α i)`. Goods that already have an incident equality edge at `p₀` keep price
`1 / n`, while goods with no incident equality edge are lowered to `max_i (u i g / α i) < 1 / n`.
-/
noncomputable def dpsvInitPrice (M : LinearFisherMarket I G) (g : G) : ℝ :=
  if hG : (Finset.univ : Finset G).Nonempty then
    if hI : (Finset.univ : Finset I).Nonempty then
      let p0 : G → ℝ := fun _ => 1 / (Fintype.card G : ℝ)
      let α : I → ℝ := fun i => Finset.univ.sup' hG fun g' => M.bangPerBuck p0 i g'
      Finset.univ.sup' hI fun i => M.utility i g / α i
    else 0
  else 0

/-- **Initialization correctness** ([Vazirani2007], Section 5.8, p. 115): in a non-degenerate
unit-supply market where every buyer has budget at least `1`, `M.dpsvInitPrice` is strictly
positive, bounded above by `1 / n`, keeps price `1 / n` on every good already having an incident
equality edge at uniform prices `1 / n`, gives every good an incident equality edge, and satisfies
`M.SatisfiesInvariant`. -/
theorem dpsvInitPrice_spec [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g, M.supply g = 1) (hbud : ∀ i, 1 ≤ M.budget i) :
    (∀ g, 0 < M.dpsvInitPrice g) ∧
      (∀ g, M.dpsvInitPrice g ≤ 1 / (Fintype.card G : ℝ)) ∧
      (∀ g, (∃ i, M.IsEqualityEdge (fun _ => 1 / (Fintype.card G : ℝ)) i g) →
        M.dpsvInitPrice g = 1 / (Fintype.card G : ℝ)) ∧
      (∀ g, ∃ i, M.IsEqualityEdge M.dpsvInitPrice i g) ∧
      M.SatisfiesInvariant M.dpsvInitPrice := by
  by_cases hG : (Finset.univ : Finset G).Nonempty
  · obtain ⟨i_any, -⟩ := hnd.good_desired hG.choose
    have hI : (Finset.univ : Finset I).Nonempty := ⟨i_any, Finset.mem_univ i_any⟩
    have hn_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 (Finset.card_pos.2 hG)
    let p0 : G → ℝ := fun _ => 1 / (Fintype.card G : ℝ)
    let α : I → ℝ := maxBangPerBuck M p0
    have hp0_pos : ∀ g, 0 < p0 g := fun _ => div_pos one_pos hn_pos
    have hα_pos : ∀ i, 0 < α i := fun i => maxBangPerBuck_pos hp0_pos (hnd.buyer_nonsatiated i)
    have hinit_eq (g : G) : M.dpsvInitPrice g = Finset.univ.sup' hI fun i => M.utility i g / α i :=
      by simp [dpsvInitPrice, α, maxBangPerBuck, hG, hI, p0]
    have hp_pos (g : G) : 0 < M.dpsvInitPrice g :=
      let ⟨i, hi⟩ := hnd.good_desired g
      (div_pos hi (hα_pos i)).trans_le
        (hinit_eq g ▸ Finset.le_sup' (fun k => M.utility k g / α k) (Finset.mem_univ i))
    have hp_le (g : G) : M.dpsvInitPrice g ≤ 1 / (Fintype.card G : ℝ) :=
      hinit_eq g ▸ Finset.sup'_le hI _ fun i _ => (div_le_comm₀ (hα_pos i) (hp0_pos g)).2
        (bangPerBuck_eq M p0 i g ▸ bangPerBuck_le_maxBangPerBuck (p := p0) i g)
    have hbb_le (i : I) (g : G) : M.bangPerBuck M.dpsvInitPrice i g ≤ α i :=
      bangPerBuck_eq M _ i g ▸ (div_le_comm₀ (hp_pos g) (hα_pos i)).2
        (hinit_eq g ▸ Finset.le_sup' (fun k => M.utility k g / α k) (Finset.mem_univ i))
    have hgood_edge (g : G) : ∃ i, M.IsEqualityEdge M.dpsvInitPrice i g := by
      obtain ⟨i, -, hi_eq⟩ := Finset.exists_mem_eq_sup' hI fun k => M.utility k g / α k
      have hmul := (eq_div_iff (hα_pos i).ne').1 ((hinit_eq g).trans hi_eq)
      refine ⟨i, fun g' => (hbb_le i g').trans_eq ?_⟩
      rw [bangPerBuck_eq, eq_div_iff (hp_pos g).ne']
      linarith
    have hsum_le_one : ∑ g : G, M.dpsvInitPrice g ≤ 1 :=
      (Finset.sum_le_sum fun g _ => hp_le g).trans (by simp [mul_inv_cancel₀ hn_pos.ne'])
    have hinv : M.SatisfiesInvariant M.dpsvInitPrice := by
      rw [satisfiesInvariant_iff fun g => (hp_pos g).le]
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
      · simpa [goodValue, budgetSum] using Finset.sum_nonneg fun i _ => M.budget_nonneg i
      · obtain ⟨i₀, hE₀⟩ := hgood_edge g₀
        calc
          M.goodValue M.dpsvInitPrice S = ∑ g ∈ S, M.dpsvInitPrice g := by simp [goodValue, hsup]
          _ ≤ ∑ g : G, M.dpsvInitPrice g := Finset.sum_le_univ_sum_of_nonneg fun g => (hp_pos g).le
          _ ≤ 1 := hsum_le_one
          _ ≤ M.budget i₀ := hbud i₀
          _ ≤ M.budgetSum (M.buyerNeighborhood M.dpsvInitPrice S) :=
              Finset.single_le_sum (fun i _ => M.budget_nonneg i)
                (mem_buyerNeighborhood.2 ⟨g₀, hg₀, hE₀⟩)
    have hp_eq_of_edge (g : G) :
        (∃ i, M.IsEqualityEdge p0 i g) → M.dpsvInitPrice g = 1 / (Fintype.card G : ℝ) := by
      rintro ⟨i, hE⟩
      refine le_antisymm (hp_le g) ?_
      have hmul := (div_eq_iff (hp0_pos g).ne').1
        (bangPerBuck_eq M p0 i g ▸ (isEqualityEdge_iff_eq_maxBangPerBuck i g).1 hE)
      have hge : 1 / (Fintype.card G : ℝ) = M.utility i g / α i :=
        (eq_div_iff (hα_pos i).ne').2 (by linarith)
      exact hge.trans_le (hinit_eq g ▸
        Finset.le_sup' (fun k => M.utility k g / α k) (Finset.mem_univ i))
    exact ⟨hp_pos, hp_le, hp_eq_of_edge, hgood_edge, hinv⟩
  · have : IsEmpty G := ⟨fun g => hG ⟨g, Finset.mem_univ g⟩⟩
    refine ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      (satisfiesInvariant_iff isEmptyElim).2 fun S => ?_⟩
    rw [Finset.eq_empty_of_isEmpty S]
    simpa [goodValue, budgetSum] using Finset.sum_nonneg fun i _ => M.budget_nonneg i

end Initialization

/-! ### Section 5.8 & 5.10: Active subgraph, Event 1 / Event 2, and Lemmas 5.17–5.20 -/

section PhaseMechanics

variable {I G : Type u}

/-- Scale prices of goods in `J` by `x` while leaving goods outside `J` unchanged
([Vazirani2007], Section 5.8, p. 116). -/
@[expose] def scaleActivePrices [DecidableEq G] (p : G → ℝ) (J : Finset G) (x : ℝ) (g : G) : ℝ :=
  if g ∈ J then x * p g else p g

private theorem scaleActivePrices_pos [DecidableEq G] {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (J : Finset G) {x : ℝ} (hx : 0 < x) (g : G) :
    0 < scaleActivePrices p J x g := by
  unfold scaleActivePrices
  split_ifs <;> positivity [hp g]

private theorem le_scaleActivePrices [DecidableEq G] {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (J : Finset G) {x : ℝ} (hx : 1 ≤ x) (g : G) :
    p g ≤ scaleActivePrices p J x g := by
  unfold scaleActivePrices
  split_ifs
  · nlinarith [hp g]
  · exact le_rfl

/-- Scaling the goods in `J` by `x` scales the value of `S ∩ J` and keeps that of `S \ J`. -/
private theorem goodValue_scaleActivePrices [DecidableEq G] (M : LinearFisherMarket I G)
    (p : G → ℝ) (J S : Finset G) (x : ℝ) :
    M.goodValue (scaleActivePrices p J x) S =
      x * M.goodValue p (S ∩ J) + M.goodValue p (S \ J) := by
  rw [goodValue, ← Finset.sum_inter_add_sum_sdiff S J, goodValue, goodValue, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun g hg => ?_
  · simp only [scaleActivePrices, (Finset.mem_inter.1 hg).2, ↓reduceIte]; ring
  · simp only [scaleActivePrices, (Finset.mem_sdiff.1 hg).2, ↓reduceIte]

private theorem goodValue_scaleActivePrices_of_subset [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) {J S : Finset G} (hS : S ⊆ J) (x : ℝ) :
    M.goodValue (scaleActivePrices p J x) S = x * M.goodValue p S := by
  rw [goodValue_scaleActivePrices, Finset.inter_eq_left.2 hS, Finset.sdiff_eq_empty_iff_subset.2 hS]
  simp [goodValue]

/-- Active goods `J = {g | ∃ i ∈ H, M.IsEqualityEdge p i g}` desired by buyers in `H`
([Vazirani2007], Section 5.8, p. 116). -/
noncomputable def activeGoods [Fintype G] (M : LinearFisherMarket I G) (p : G → ℝ)
    (H : Finset I) : Finset G :=
  open scoped Classical in Finset.univ.filter fun g => ∃ i ∈ H, M.IsEqualityEdge p i g

/-- Membership in `M.activeGoods p H`: good `g` is active iff some buyer `i ∈ H` has an equality
edge to `g` at prices `p`. -/
theorem mem_activeGoods [Fintype G] {M : LinearFisherMarket I G} {p : G → ℝ}
    {H : Finset I} {g : G} :
    g ∈ M.activeGoods p H ↔ ∃ i ∈ H, M.IsEqualityEdge p i g := by
  classical
  simp [activeGoods]

/-- Every buyer has an equality edge, so a nonempty `H` has a nonempty set of active goods. -/
private theorem activeGoods_nonempty [Fintype G] {M : LinearFisherMarket I G} (p : G → ℝ)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {H : Finset I} (hH : H.Nonempty) :
    (M.activeGoods p H).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := hH
  have : Nonempty G := let ⟨g₀, _⟩ := hbuyer i₀; ⟨g₀⟩
  obtain ⟨g, hE⟩ := exists_isEqualityEdge M p i₀
  exact ⟨g, mem_activeGoods.2 ⟨i₀, hi₀, hE⟩⟩

/-- Submarket restricting buyer budgets to `H` (zeroing budgets outside `H`) while keeping supplies
and utilities unchanged, allowing `findTightSetProgram` to run directly on `(J, H)` for Event 1
([Vazirani2007], Sections 5.8–5.9). -/
private noncomputable def activeMarket (M : LinearFisherMarket I G) (H : Finset I) :
    LinearFisherMarket I G where
  budget i := open scoped Classical in if i ∈ H then M.budget i else 0
  supply := M.supply
  utility := M.utility
  budget_nonneg i := by
    classical
    split_ifs
    · exact M.budget_nonneg i
    · exact le_rfl
  supply_nonneg := M.supply_nonneg
  utility_nonneg := M.utility_nonneg

private theorem activeMarket_budgetSum [DecidableEq I] (M : LinearFisherMarket I G)
    (H T : Finset I) :
    (M.activeMarket H).budgetSum T = M.budgetSum (T ∩ H) := by
  classical
  simp only [budgetSum, activeMarket, ← Finset.sum_ite_mem]
  convert rfl

private theorem activeMarket_isEqualityEdge (M : LinearFisherMarket I G) (H : Finset I)
    (p : G → ℝ) (i : I) (g : G) :
    (M.activeMarket H).IsEqualityEdge p i g ↔ M.IsEqualityEdge p i g := by
  simp [IsEqualityEdge, bangPerBuck_eq, activeMarket]

private theorem activeMarket_buyerNeighborhood [Fintype I] (M : LinearFisherMarket I G)
    (H : Finset I) (p : G → ℝ) (S : Finset G) :
    (M.activeMarket H).buyerNeighborhood p S = M.buyerNeighborhood p S := by
  ext i
  simp [mem_buyerNeighborhood, activeMarket_isEqualityEdge]

private theorem activeMarket_goodValue (M : LinearFisherMarket I G) (H : Finset I)
    (p : G → ℝ) (S : Finset G) :
    (M.activeMarket H).goodValue p S = M.goodValue p S := rfl

/-- `minTightRatio_mul_goodValue_le` on the active market `(J, H)`, restated in `M`. -/
private theorem active_minTightRatio_mul_goodValue_le [Fintype I] [DecidableEq I]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g) (hsup_pos : ∀ g, 0 < M.supply g)
    {H : Finset I} {J : Finset G} (hJ : J.Nonempty) {S : Finset G} (hS : S ⊆ J) :
    (M.activeMarket H).minTightRatio p J hJ * M.goodValue p S ≤
      M.budgetSum (M.buyerNeighborhood p S ∩ H) := by
  have h := minTightRatio_mul_goodValue_le (M := M.activeMarket H) hJ
    (fun g _ => mul_pos (hp g) (hsup_pos g)) hS
  rwa [activeMarket_goodValue, activeMarket_buyerNeighborhood, activeMarket_budgetSum] at h

/-- `tightSetAtMinRatio_spec` on the active market `(J, H)`, restated in `M`. -/
private theorem active_tightSetAtMinRatio_spec [Fintype I] [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g) (hsup_pos : ∀ g, 0 < M.supply g)
    {H : Finset I} {J : Finset G} (hJ : J.Nonempty) :
    let S := (M.activeMarket H).tightSetAtMinRatio p J hJ
    S ⊆ J ∧ S.Nonempty ∧
      (M.activeMarket H).minTightRatio p J hJ * M.goodValue p S =
        M.budgetSum (M.buyerNeighborhood p S ∩ H) := by
  obtain ⟨hsub, hne, htight, -⟩ := tightSetAtMinRatio_spec (M := M.activeMarket H) (p := p) hJ
    (fun g _ => mul_pos (hp g) (hsup_pos g))
  rw [activeMarket_goodValue, activeMarket_buyerNeighborhood, activeMarket_budgetSum] at htight
  exact ⟨hsub, hne, htight⟩

/-- Candidate `(buyer, good)` pairs for Event 2: active buyer `i ∈ H`, inactive good `g ∉ J`, and
strictly positive utility `0 < M.utility i g`. -/
private noncomputable def event2Pairs [Fintype G] [DecidableEq G]
    (M : LinearFisherMarket I G) (H : Finset I) (J : Finset G) : Finset (I × G) :=
  open scoped Classical in
  (H ×ˢ (Finset.univ \ J)).filter fun ig => 0 < M.utility ig.1 ig.2

private theorem mem_event2Pairs [Fintype G] [DecidableEq G] {M : LinearFisherMarket I G}
    {H : Finset I} {J : Finset G} {ig : I × G} :
    ig ∈ event2Pairs M H J ↔ ig.1 ∈ H ∧ ig.2 ∉ J ∧ 0 < M.utility ig.1 ig.2 := by
  classical simp [event2Pairs, and_assoc]

/-- **Event-2 scale ratio** ([Vazirani2007], Section 5.8, p. 116): the smallest `x > 1` at which
an active buyer `i ∈ H` gains a new equality edge to an inactive good `g ∉ J`, or `none` when no
buyer in `H` derives positive utility from any good outside `J`. -/
noncomputable def event2Ratio [Fintype G] [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) (H : Finset I) (J : Finset G) : Option ℝ :=
  open scoped Classical in
  if h : (event2Pairs M H J).Nonempty then
    some ((event2Pairs M H J).inf' h fun ig =>
      maxBangPerBuck M p ig.1 * p ig.2 / M.utility ig.1 ig.2)
  else none

/-- Closure of an active buyer set `H` under incoming residual paths in `R(p, f) - {s, t}`. -/
private def IsResidualClosed (M : LinearFisherMarket I G)
    (p : G → ℝ) (f : G → I → ℝ) (H : Finset I) : Prop :=
  ∀ u v : I, M.ResidualReachable p f u v → v ∈ H → u ∈ H

private theorem mem_of_activeGoods_flow_pos [Fintype G]
    {M : LinearFisherMarket I G} {p : G → ℝ} {f : G → I → ℝ} {H : Finset I}
    (hclosed : IsResidualClosed M p f H)
    {g : G} (hg : g ∈ M.activeGoods p H) {k : I} (hpos : 0 < f g k) :
    k ∈ H :=
  let ⟨i, hiH, hE⟩ := mem_activeGoods.1 hg
  hclosed k i (.single ⟨g, hpos, hE⟩) hiH

/-- `M.event2Ratio p H J = none` iff no buyer `i ∈ H` derives positive utility from any good
`g ∉ J`. -/
theorem event2Ratio_eq_none_iff [Fintype G] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} {H : Finset I} {J : Finset G} :
    M.event2Ratio p H J = none ↔ ∀ i ∈ H, ∀ g ∉ J, M.utility i g = 0 := by
  classical
  simp only [event2Ratio, dite_eq_right_iff, reduceCtorEq, imp_false,
    Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem, Prod.forall,
    mem_event2Pairs, not_and]
  exact ⟨fun h i hi g hg => le_antisymm (not_lt.1 (h i g hi hg)) (M.utility_nonneg i g),
    fun h i g hi hg hu => hu.ne' (h i hi g hg)⟩

/-- At positive prices `p`, every Event-2 scale ratio `r` returned by
`M.event2Ratio p H (M.activeGoods p H)` satisfies `1 < r`. -/
theorem one_lt_event2Ratio [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {H : Finset I} {x2 : ℝ} (hx2 : M.event2Ratio p H (M.activeGoods p H) = some x2) :
    1 < x2 := by
  classical
  unfold event2Ratio at hx2
  split_ifs at hx2 with hne
  injection hx2 with hx2
  rw [← hx2, Finset.lt_inf'_iff]
  intro ig hig
  obtain ⟨hiH, hgNot, hu_pos⟩ := mem_event2Pairs.1 hig
  have hlt : M.bangPerBuck p ig.1 ig.2 < maxBangPerBuck M p ig.1 :=
    (bangPerBuck_le_maxBangPerBuck ig.1 ig.2).lt_of_ne fun heq =>
      hgNot (mem_activeGoods.2 ⟨ig.1, hiH, (isEqualityEdge_iff_eq_maxBangPerBuck ig.1 ig.2).2 heq⟩)
  rw [bangPerBuck_eq, div_lt_iff₀ (hp ig.2)] at hlt
  exact (one_lt_div hu_pos).2 (by linarith)

/-- Characterization of upper bounds on `M.event2Ratio p H J` at positive prices `p`: `x` does not
exceed the Event-2 ratio (vacuously when `M.event2Ratio p H J = none`) iff for every active buyer
`i ∈ H` and inactive good `g ∉ J` with `0 < M.utility i g`, there exists a good `g'` such that
`x * M.bangPerBuck p i g ≤ M.bangPerBuck p i g'`. -/
theorem le_event2Ratio_iff [Fintype G] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 < p g) {H : Finset I} {J : Finset G} {x : ℝ} :
    (∀ r, M.event2Ratio p H J = some r → x ≤ r) ↔
      ∀ i ∈ H, ∀ g ∉ J, 0 < M.utility i g →
        ∃ g' : G, x * M.bangPerBuck p i g ≤ M.bangPerBuck p i g' := by
  classical
  constructor
  · intro hx i hi g hg hu
    have hmem : (i, g) ∈ event2Pairs M H J := mem_event2Pairs.2 ⟨hi, hg, hu⟩
    have hne : (event2Pairs M H J).Nonempty := ⟨(i, g), hmem⟩
    have hle : x ≤ maxBangPerBuck M p i * p g / M.utility i g :=
      (hx ((event2Pairs M H J).inf' hne fun ig =>
          maxBangPerBuck M p ig.1 * p ig.2 / M.utility ig.1 ig.2)
        (by simp [event2Ratio, hne])).trans (Finset.inf'_le _ hmem)
    have : Nonempty G := ⟨g⟩
    obtain ⟨g', hE'⟩ := exists_isEqualityEdge M p i
    refine ⟨g', ?_⟩
    rw [(isEqualityEdge_iff_eq_maxBangPerBuck i g').1 hE', bangPerBuck_eq, ← mul_div_assoc]
    exact (div_le_iff₀ (hp g)).2 ((le_div_iff₀ hu).1 hle)
  · intro h r hr
    unfold event2Ratio at hr
    split_ifs at hr with hne
    injection hr with hr
    rw [← hr, Finset.le_inf'_iff]
    intro ig hig
    obtain ⟨hi, hg, hu⟩ := mem_event2Pairs.1 hig
    obtain ⟨g', hg'⟩ := h ig.1 hi ig.2 hg hu
    have hmax := hg'.trans (bangPerBuck_le_maxBangPerBuck ig.1 g')
    rw [bangPerBuck_eq, ← mul_div_assoc, div_le_iff₀ (hp ig.2)] at hmax
    exact (le_div_iff₀ hu).2 hmax

private theorem bangPerBuck_scaleActivePrices_of_mem [DecidableEq G] (M : LinearFisherMarket I G)
    (p : G → ℝ) {J : Finset G} (x : ℝ) (i : I) {g : G} (hg : g ∈ J) :
    M.bangPerBuck (scaleActivePrices p J x) i g = M.bangPerBuck p i g / x := by
  simp only [bangPerBuck_eq, scaleActivePrices, hg, ↓reduceIte, div_mul_eq_div_div_swap]

private theorem bangPerBuck_scaleActivePrices_of_notMem [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) {J : Finset G} (x : ℝ) (i : I) {g : G} (hg : g ∉ J) :
    M.bangPerBuck (scaleActivePrices p J x) i g = M.bangPerBuck p i g := by
  simp only [bangPerBuck_eq, scaleActivePrices, hg, ↓reduceIte]

/-- Equality-edge characterization for active buyers `i ∈ H` when scaling `J = M.activeGoods p H`
by `1 ≤ x` not exceeding `event2Ratio`. -/
private theorem active_buyer_equalityEdge_scale [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {H : Finset I} {x : ℝ} (hx1 : 1 ≤ x)
    (hx_le : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x ≤ r)
    {i : I} (hi : i ∈ H) :
    let J := M.activeGoods p H
    let p' := scaleActivePrices p J x
    maxBangPerBuck M p' i = maxBangPerBuck M p i / x ∧
      (∀ g ∈ J, M.IsEqualityEdge p' i g ↔ M.IsEqualityEdge p i g) := by
  intro J p'
  have hx_pos : 0 < x := by linarith
  have : Nonempty G := let ⟨g, _⟩ := hbuyer i; ⟨g⟩
  obtain ⟨g₀, hE₀⟩ := exists_isEqualityEdge M p i
  have hmax_eq : maxBangPerBuck M p' i = maxBangPerBuck M p i / x := by
    refine maxBangPerBuck_eq_of_mem (g₀ := g₀) (fun g => ?_) ?_
    · by_cases hgJ : g ∈ J
      · rw [bangPerBuck_scaleActivePrices_of_mem M p x i hgJ]
        exact div_le_div_of_nonneg_right (bangPerBuck_le_maxBangPerBuck i g) hx_pos.le
      · rw [bangPerBuck_scaleActivePrices_of_notMem M p x i hgJ]
        rcases (M.utility_nonneg i g).eq_or_lt with hu0 | hu_pos
        · rw [bangPerBuck_eq, ← hu0, zero_div]
          exact div_nonneg (maxBangPerBuck_pos hp (hbuyer i)).le hx_pos.le
        · obtain ⟨g', hg'⟩ := (le_event2Ratio_iff hp).1 hx_le i hi g hgJ hu_pos
          exact (le_div_iff₀ hx_pos).2
            (by linarith [hg'.trans (bangPerBuck_le_maxBangPerBuck i g')])
    · rw [bangPerBuck_scaleActivePrices_of_mem M p x i (mem_activeGoods.2 ⟨i, hi, hE₀⟩),
        (isEqualityEdge_iff_eq_maxBangPerBuck i g₀).1 hE₀]
  refine ⟨hmax_eq, fun g hgJ => ?_⟩
  rw [isEqualityEdge_iff_eq_maxBangPerBuck, isEqualityEdge_iff_eq_maxBangPerBuck, hmax_eq,
    bangPerBuck_scaleActivePrices_of_mem M p x i hgJ, div_left_inj₀ hx_pos.ne']

/-- At the Event-2 ratio `x2`, some active buyer `i ∈ H` gains an equality edge to a good outside
`J = M.activeGoods p H`. -/
private theorem exists_equalityEdge_of_event2Ratio [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {H : Finset I} {x2 : ℝ}
    (hratio : M.event2Ratio p H (M.activeGoods p H) = some x2) :
    ∃ i ∈ H, ∃ g ∉ M.activeGoods p H,
      M.IsEqualityEdge (scaleActivePrices p (M.activeGoods p H) x2) i g := by
  have hx2_gt1 := one_lt_event2Ratio hp hratio
  have hx2_le : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x2 ≤ r := fun r hr =>
    (Option.some.inj (hratio.symm.trans hr)).le
  unfold event2Ratio at hratio
  split_ifs at hratio with hne
  injection hratio with hx2_eq
  obtain ⟨ig, hig_mem, hig_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun ig : I × G => maxBangPerBuck M p ig.1 * p ig.2 / M.utility ig.1 ig.2)
  obtain ⟨hiH, hgNot, hu_pos⟩ := mem_event2Pairs.1 hig_mem
  refine ⟨ig.1, hiH, ig.2, hgNot, ?_⟩
  rw [isEqualityEdge_iff_eq_maxBangPerBuck,
    (active_buyer_equalityEdge_scale hp hbuyer hx2_gt1.le hx2_le hiH).1,
    bangPerBuck_scaleActivePrices_of_notMem M p x2 ig.1 hgNot, bangPerBuck_eq, ← hx2_eq, hig_eq]
  have hα_pos := maxBangPerBuck_pos hp (hbuyer ig.1)
  field_simp [hu_pos.ne', (hp ig.2).ne', hα_pos.ne']

/-- Equality-edge characterization for buyers `k` having at least one equality edge outside `J`
when `J` is scaled by `x ≥ 1` (and strictly dropped on `J` when `x > 1`). -/
private theorem outside_buyer_equalityEdge_scale [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {J : Finset G} {x : ℝ} (hx1 : 1 ≤ x)
    {k : I} {g_out : G} (hg_out : g_out ∉ J) (hE_out : M.IsEqualityEdge p k g_out) :
    let p' := scaleActivePrices p J x
    maxBangPerBuck M p' k = maxBangPerBuck M p k ∧
      (∀ g ∉ J, M.IsEqualityEdge p' k g ↔ M.IsEqualityEdge p k g) ∧
      (1 < x → ∀ g ∈ J, ¬ M.IsEqualityEdge p' k g) := by
  intro p'
  have hx_pos : 0 < x := by linarith
  have hmax_eq : maxBangPerBuck M p' k = maxBangPerBuck M p k := by
    refine maxBangPerBuck_eq_of_mem (g₀ := g_out) (fun g => ?_) ?_
    · by_cases hgJ : g ∈ J
      · rw [bangPerBuck_scaleActivePrices_of_mem M p x k hgJ]
        exact (div_le_self (bangPerBuck_eq M p k g ▸ div_nonneg (M.utility_nonneg k g) (hp g).le)
          hx1).trans (bangPerBuck_le_maxBangPerBuck k g)
      · rw [bangPerBuck_scaleActivePrices_of_notMem M p x k hgJ]
        exact bangPerBuck_le_maxBangPerBuck k g
    · rw [bangPerBuck_scaleActivePrices_of_notMem M p x k hg_out]
      exact (isEqualityEdge_iff_eq_maxBangPerBuck k g_out).1 hE_out
  refine ⟨hmax_eq, fun g hgJ => ?_, fun hx_gt g hgJ hE => ?_⟩
  · rw [isEqualityEdge_iff_eq_maxBangPerBuck, isEqualityEdge_iff_eq_maxBangPerBuck, hmax_eq,
      bangPerBuck_scaleActivePrices_of_notMem M p x k hgJ]
  · rw [isEqualityEdge_iff_eq_maxBangPerBuck, hmax_eq,
      bangPerBuck_scaleActivePrices_of_mem M p x k hgJ] at hE
    have hlt := (div_le_div_of_nonneg_right (bangPerBuck_le_maxBangPerBuck k g) hx_pos.le).trans_lt
      (div_lt_self (maxBangPerBuck_pos hp (hbuyer k)) hx_gt)
    linarith

/-- **Lemma 5.17** ([Vazirani2007], Section 5.10, p. 120): if `f` is a feasible equality flow in
`N(p)` and `H` is closed under incoming residual paths in `R(p, f) - {s, t}`, then `f` remains a
feasible equality flow in `N(scaleActivePrices p J x)` for every `x ≥ 1` not exceeding `event2Ratio`
(where `J = M.activeGoods p H`). -/
theorem isEqualityFlow_scaleActivePrices [Fintype I] [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {f : G → I → ℝ}
    (hf : M.IsEqualityFlow p f) {H : Finset I}
    (hclosed : ∀ u v, M.ResidualReachable p f u v → v ∈ H → u ∈ H)
    {x : ℝ} (hx1 : 1 ≤ x)
    (hx_le : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x ≤ r) :
    M.IsEqualityFlow (scaleActivePrices p (M.activeGoods p H) x) f := by
  set J := M.activeGoods p H
  refine ⟨hf.1, fun g i hpos => ?_, fun g =>
    (hf.2.2.1 g).trans (mul_le_mul_of_nonneg_right (le_scaleActivePrices hp J hx1 g)
      (M.supply_nonneg g)), hf.2.2.2⟩
  have hE : M.IsEqualityEdge p i g := hf.2.1 g i hpos
  by_cases hgJ : g ∈ J
  · exact (active_buyer_equalityEdge_scale hp hbuyer hx1 hx_le
      (mem_of_activeGoods_flow_pos hclosed hgJ hpos)).2 g hgJ |>.2 hE
  · exact (outside_buyer_equalityEdge_scale hp hbuyer hx1 hgJ hE).2.1 g hgJ |>.2 hE

/-- **Corollary 5.18** ([Vazirani2007], Section 5.10, p. 120): the squared `ℓ₂` surplus norm is
monotonically nonincreasing across active price-scaling iterations. -/
theorem surplusSqNorm_scaleActivePrices_le [Fintype I] [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {f f' : G → I → ℝ}
    (hf : M.IsEqualityFlow p f) {H : Finset I}
    (hclosed : ∀ u v, M.ResidualReachable p f u v → v ∈ H → u ∈ H)
    {x : ℝ} (hx1 : 1 ≤ x)
    (hx_le : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x ≤ r)
    (hbal' : M.IsBalancedFlow (scaleActivePrices p (M.activeGoods p H) x) f') :
    M.surplusSqNorm f' ≤ M.surplusSqNorm f :=
  hbal'.2 f (isEqualityFlow_scaleActivePrices hp hbuyer hf hclosed hx1 hx_le)

/-- **Lemma 5.19** ([Vazirani2007], Section 5.10, p. 120): when `H' = {u | ∃ v ∈ H,
M.ResidualReachable p' f' u v}` expands `H` in the residual graph of a balanced flow `f'` in
`N(p')`, the minimum surplus over `H'` is achieved by some buyer `i ∈ H`. Consequently, if
`δ' < δ` where `δ = min_{i ∈ H} M.surplus f i` and `δ' = min_{u ∈ H'} M.surplus f' u`, then there
exists `i ∈ H` with `M.surplus f i - M.surplus f' i ≥ δ - δ'`. -/
theorem exists_surplus_drop_of_residual_expand [Fintype I] [Fintype G]
    {M : LinearFisherMarket I G} {p' : G → ℝ} (hp' : ∀ g, 0 ≤ p' g)
    {f f' : G → I → ℝ} (hbal' : M.IsBalancedFlow p' f')
    {H : Finset I} (hH : H.Nonempty) :
    let H' : Finset I := open scoped Classical in
      Finset.univ.filter fun u => ∃ v ∈ H, M.ResidualReachable p' f' u v
    have hH' : H'.Nonempty := by
      classical
      obtain ⟨v, hv⟩ := hH
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, v, hv, .refl⟩⟩
    ∃ i ∈ H,
      H.inf' hH (M.surplus f) - H'.inf' hH' (M.surplus f') ≤ M.surplus f i - M.surplus f' i := by
  classical
  intro H' hH'
  obtain ⟨u, huH', hu_eq⟩ := Finset.exists_mem_eq_inf' hH' (M.surplus f')
  obtain ⟨v, hvH, hreach⟩ := (Finset.mem_filter.1 huH').2
  have hv_le := hbal'.surplus_le_of_residualReachable hp' hreach
  exact ⟨v, hvH, by linarith [Finset.inf'_le (M.surplus f) hvH]⟩

/-- **Lemma 5.20** ([Vazirani2007], Section 5.10, p. 120): if the minimum active surplus strictly
drops from `δ` to `δ'` across an iteration, the squared `ℓ₂` surplus norm drops by at least
`(δ - δ') ^ 2`. -/
theorem surplusSqNorm_drop_of_minSurplus_lt [Fintype I] [Fintype G] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {f f' : G → I → ℝ}
    (hf : M.IsEqualityFlow p f) {H : Finset I} (hH : H.Nonempty)
    (hclosed : ∀ u v, M.ResidualReachable p f u v → v ∈ H → u ∈ H)
    {x : ℝ} (hx1 : 1 ≤ x)
    (hx_le : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x ≤ r)
    (hbal' : M.IsBalancedFlow (scaleActivePrices p (M.activeGoods p H) x) f') :
    let p' := scaleActivePrices p (M.activeGoods p H) x
    let H' : Finset I := open scoped Classical in
      Finset.univ.filter fun u => ∃ v ∈ H, M.ResidualReachable p' f' u v
    have hH' : H'.Nonempty := by
      classical
      obtain ⟨v, hv⟩ := hH
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, v, hv, .refl⟩⟩
    H'.inf' hH' (M.surplus f') < H.inf' hH (M.surplus f) →
      M.surplusSqNorm f' ≤
        M.surplusSqNorm f - (H.inf' hH (M.surplus f) - H'.inf' hH' (M.surplus f')) ^ 2 := by
  intro p' H' hH' hlt
  obtain ⟨i, -, hdrop⟩ := exists_surplus_drop_of_residual_expand
    (fun g => (scaleActivePrices_pos hp _ (by linarith) g).le) hbal' hH
  have h515 := surplusSqNorm_le_sub_sq_of_isBalancedFlow
    (isEqualityFlow_scaleActivePrices hp hbuyer hf hclosed hx1 hx_le) hbal' i
  nlinarith

end PhaseMechanics

/-! ### Phase execution, Event 1 / Event 2 invariants, and Lemmas 5.14 & 5.21 -/

section PhaseExecution

variable {I G : Type u} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Output of one phase of the DPSV algorithm ([Vazirani2007], Section 5.8, p. 116). -/
structure DPSVPhaseResult (I G : Type u) where
  /-- Price vector at the end of the phase. -/
  price : G → ℝ
  /-- Balanced equality flow in `N(price)`. -/
  flow : G → I → ℝ
  /-- Active subset `S₁ ⊆ J` achieving Event 1 at the end of the phase. -/
  tightSet : Finset G
  /-- Number of Event-1 / Event-2 iterations executed in the phase. -/
  iters : ℕ

/-- Inner iteration loop of one DPSV phase in `FreeM (MaxFlowQuery I G)` ([Vazirani2007],
Section 5.8, p. 116). -/
private noncomputable def dpsvPhaseLoop (M : LinearFisherMarket I G) :
    ℕ → (G → ℝ) → (G → I → ℝ) → Finset I → FreeM (MaxFlowQuery I G) (DPSVPhaseResult I G)
  | 0, p, f, _ => pure ⟨p, f, ∅, 0⟩
  | k + 1, p, _, H => do
      let J := M.activeGoods p H
      let (x1, S1) ← (M.activeMarket H).findTightSetProgram p J
      match M.event2Ratio p H J with
      | some x2 =>
        if x2 < x1 then
          let p' := scaleActivePrices p J x2
          let f' ← M.balancedFlowProgram p'
          let H' : Finset I := open scoped Classical in
            Finset.univ.filter fun u => ∃ v ∈ H, M.ResidualReachable p' f' u v
          let res ← dpsvPhaseLoop M k p' f' H'
          pure ⟨res.price, res.flow, res.tightSet, res.iters + 1⟩
        else
          let p' := scaleActivePrices p J x1
          let f' ← M.balancedFlowProgram p'
          pure ⟨p', f', S1, 1⟩
      | none =>
        let p' := scaleActivePrices p J x1
        let f' ← M.balancedFlowProgram p'
        pure ⟨p', f', S1, 1⟩

/-- **One full phase of the DPSV algorithm** ([Vazirani2007], Section 5.8, p. 116): given current
prices `p` and balanced flow `f`, returns immediately when all buyer surpluses vanish, and
otherwise initializes `H₀ = {i | M.surplus f i = max_j M.surplus f j}` and runs `dpsvPhaseLoop`
for at most `Fintype.card G` iterations. -/
noncomputable def dpsvPhaseProgram (M : LinearFisherMarket I G) (p : G → ℝ) (f : G → I → ℝ) :
    FreeM (MaxFlowQuery I G) (DPSVPhaseResult I G) :=
  open scoped Classical in
  if ∀ i : I, M.surplus f i = 0 then
    pure ⟨p, f, ∅, 0⟩
  else if hI : (Finset.univ : Finset I).Nonempty then
    let δ := Finset.univ.sup' hI (M.surplus f)
    let H0 := Finset.univ.filter fun i => M.surplus f i = δ
    dpsvPhaseLoop M (Fintype.card G) p f H0
  else
    pure ⟨p, f, ∅, 0⟩

omit [DecidableEq I] [Fintype G] in
/-- Scaling `J` by `1 ≤ x` keeps every buyer adjacent to `S \ J` adjacent to `S`. -/
private theorem buyerNeighborhood_sdiff_subset_scale [Finite G] {M : LinearFisherMarket I G}
    {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {J : Finset G} {x : ℝ}
    (hx1 : 1 ≤ x) (S : Finset G) :
    M.buyerNeighborhood p (S \ J) ⊆ M.buyerNeighborhood (scaleActivePrices p J x) S := by
  have := Fintype.ofFinite G
  intro i hi
  obtain ⟨g, hgSR, hE⟩ := mem_buyerNeighborhood.1 hi
  obtain ⟨hgS, hgJ⟩ := Finset.mem_sdiff.1 hgSR
  exact mem_buyerNeighborhood.2 ⟨g, hgS,
    (outside_buyer_equalityEdge_scale hp hbuyer hx1 hgJ hE).2.1 g hgJ |>.2 hE⟩

/-- Scaling `J = M.activeGoods p H` by `1 ≤ x` not exceeding `event2Ratio`: the active neighbors of
`S ∩ J` and the neighbors of `S \ J` are disjoint and all remain adjacent to `S`. -/
private theorem budgetSum_neighborhood_split_le {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) {H : Finset I} {x : ℝ}
    (hx1 : 1 ≤ x) (hx_le : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x ≤ r)
    (S : Finset G) :
    M.budgetSum (M.buyerNeighborhood p (S ∩ M.activeGoods p H) ∩ H) +
        M.budgetSum (M.buyerNeighborhood p (S \ M.activeGoods p H)) ≤
      M.budgetSum (M.buyerNeighborhood (scaleActivePrices p (M.activeGoods p H) x) S) := by
  set J := M.activeGoods p H
  have hSJ_sub :
      M.buyerNeighborhood p (S ∩ J) ∩ H ⊆ M.buyerNeighborhood (scaleActivePrices p J x) S := by
    intro i hi
    obtain ⟨hiNbr, hiH⟩ := Finset.mem_inter.1 hi
    obtain ⟨g, hgSJ, hE⟩ := mem_buyerNeighborhood.1 hiNbr
    obtain ⟨hgS, hgJ⟩ := Finset.mem_inter.1 hgSJ
    exact mem_buyerNeighborhood.2 ⟨g, hgS,
      (active_buyer_equalityEdge_scale hp hbuyer hx1 hx_le hiH).2 g hgJ |>.2 hE⟩
  have hdisj : Disjoint (M.buyerNeighborhood p (S ∩ J) ∩ H) (M.buyerNeighborhood p (S \ J)) :=
    Finset.disjoint_left.2 fun i hi1 hi2 =>
      let ⟨g, hgSR, hE⟩ := mem_buyerNeighborhood.1 hi2
      (Finset.mem_sdiff.1 hgSR).2 (mem_activeGoods.2 ⟨i, (Finset.mem_inter.1 hi1).2, hE⟩)
  rw [budgetSum, budgetSum, budgetSum, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset hSJ_sub (buyerNeighborhood_sdiff_subset_scale hp hbuyer hx1 S))
    fun i _ _ => M.budget_nonneg i

/-- Invariant preservation under scaling `J = M.activeGoods p H` by `1 ≤ x ≤ min x₁ x₂`. -/
private theorem satisfiesInvariant_scaleActivePrices {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hsup_pos : ∀ g, 0 < M.supply g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) (hinv : M.SatisfiesInvariant p)
    {H : Finset I} (hH : H.Nonempty)
    {x : ℝ} (hx1 : 1 ≤ x)
    (hx_le1 : x ≤ (M.activeMarket H).minTightRatio p (M.activeGoods p H)
      (activeGoods_nonempty p hbuyer hH))
    (hx_le2 : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r → x ≤ r) :
    M.SatisfiesInvariant (scaleActivePrices p (M.activeGoods p H) x) := by
  set J := M.activeGoods p H
  rw [satisfiesInvariant_iff fun g => (scaleActivePrices_pos hp J (by linarith) g).le]
  intro S
  have hSJ : x * M.goodValue p (S ∩ J) ≤ M.budgetSum (M.buyerNeighborhood p (S ∩ J) ∩ H) :=
    (mul_le_mul_of_nonneg_right hx_le1
      (Finset.sum_nonneg fun g _ => mul_nonneg (hp g).le (M.supply_nonneg g))).trans
      (active_minTightRatio_mul_goodValue_le hp hsup_pos _ Finset.inter_subset_right)
  have hSR := (satisfiesInvariant_iff fun g => (hp g).le).1 hinv (S \ J)
  linarith [goodValue_scaleActivePrices M p J S x,
    budgetSum_neighborhood_split_le hp hbuyer hx1 hx_le2 S]

/-- Whenever every buyer in `H` has positive surplus (`0 < δ`), the Event-1 scale ratio on
`(M.activeGoods p H, H)` is strictly greater than `1`. -/
private theorem one_lt_active_minTightRatio {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hsup_pos : ∀ g, 0 < M.supply g) (hinv : M.SatisfiesInvariant p)
    {f : G → I → ℝ} (hbal : M.IsBalancedFlow p f) {H : Finset I}
    (hclosed : IsResidualClosed M p f H) (hpos : ∀ i ∈ H, 0 < M.surplus f i)
    (hJ : (M.activeGoods p H).Nonempty) :
    1 < (M.activeMarket H).minTightRatio p (M.activeGoods p H) hJ := by
  classical
  set J := M.activeGoods p H
  set S := (M.activeMarket H).tightSetAtMinRatio p J hJ
  obtain ⟨hSJ, hSne, hStight⟩ := active_tightSetAtMinRatio_spec (H := H) hp hsup_pos hJ
  have hgv_pos : 0 < M.goodValue p S :=
    goodValue_pos_of_nonempty (fun g _ => mul_pos (hp g) (hsup_pos g)) Finset.Subset.rfl hSne
  obtain ⟨g₀, hg₀⟩ := hSne
  obtain ⟨i₀, hi₀H, hE₀⟩ := mem_activeGoods.1 (hSJ hg₀)
  have hsat : M.goodValue p S = ∑ g ∈ S, ∑ i ∈ M.buyerNeighborhood p S ∩ H, f g i :=
    goodValue_eq_sum_flow (fun g => (hp g).le) hinv
      (hbal.isMaxEqualityFlow fun g => (hp g).le) fun g hgS i hiNot hpos_f =>
        hiNot (Finset.mem_inter.2 ⟨mem_buyerNeighborhood.2 ⟨g, hgS, hbal.1.2.1 g i hpos_f⟩,
          mem_of_activeGoods_flow_pos hclosed (hSJ hgS) hpos_f⟩)
  have hsum_le : M.goodValue p S + ∑ i ∈ M.buyerNeighborhood p S ∩ H, M.surplus f i ≤
      M.budgetSum (M.buyerNeighborhood p S ∩ H) := by
    rw [hsat, Finset.sum_comm]
    simp only [budgetSum, surplus, Finset.sum_sub_distrib]
    linarith [Finset.sum_le_sum fun (i : I) (_ : i ∈ M.buyerNeighborhood p S ∩ H) =>
      Finset.sum_le_univ_sum_of_nonneg (s := S) fun g => hbal.1.1 g i]
  have hsurp_pos : 0 < ∑ i ∈ M.buyerNeighborhood p S ∩ H, M.surplus f i :=
    (hpos i₀ hi₀H).trans_le (Finset.single_le_sum (fun i _ => hbal.1.surplus_nonneg i)
      (Finset.mem_inter.2 ⟨mem_buyerNeighborhood.2 ⟨g₀, hg₀, hE₀⟩, hi₀H⟩))
  exact lt_of_mul_lt_mul_right (by linarith) hgv_pos.le

/-- On an Event-2 step (`x2 < x1`), every active buyer in `H` retains strictly positive surplus in
the new balanced flow `f'`. -/
private theorem surplus_pos_of_event2 {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hsup_pos : ∀ g, 0 < M.supply g) (hbud_pos : ∀ i, 0 < M.budget i)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) (hinv : M.SatisfiesInvariant p)
    {H : Finset I} (hJ : (M.activeGoods p H).Nonempty)
    {x2 : ℝ} (hx2_eq : M.event2Ratio p H (M.activeGoods p H) = some x2)
    (hx2_lt : x2 < (M.activeMarket H).minTightRatio p (M.activeGoods p H) hJ)
    {f' : G → I → ℝ} (hinv' : M.SatisfiesInvariant (scaleActivePrices p (M.activeGoods p H) x2))
    (hbal' : M.IsBalancedFlow (scaleActivePrices p (M.activeGoods p H) x2) f')
    {k : I} (hkH : k ∈ H) :
    0 < M.surplus f' k := by
  classical
  set J := M.activeGoods p H
  set p' := scaleActivePrices p J x2
  have hx2_gt1 := one_lt_event2Ratio hp hx2_eq
  have hp'_pos : ∀ g, 0 < p' g := scaleActivePrices_pos hp J (by linarith)
  refine (hbal'.1.surplus_nonneg k).lt_of_ne fun hzero => ?_
  have hk_surp0 : M.surplus f' k = 0 := hzero.symm
  -- Build the zero-surplus tight set `S0 = {g | ∃ u, surplus f' u = 0 ∧ 0 < f' g u}`.
  let T0 : Finset I := Finset.univ.filter fun u => M.surplus f' u = 0
  let S0 : Finset G := Finset.univ.filter fun g => ∃ u ∈ T0, 0 < f' g u
  have hnbr_sub_T0 : M.buyerNeighborhood p' S0 ⊆ T0 := by
    intro j hj
    obtain ⟨g, hgS0, hEj⟩ := mem_buyerNeighborhood.1 hj
    obtain ⟨u, huT0, hpos⟩ := (Finset.mem_filter.1 hgS0).2
    have hle := hbal'.surplus_le_of_residualReachable (fun g => (hp'_pos g).le)
      (.single ⟨g, hpos, hEj⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      le_antisymm (by linarith [(Finset.mem_filter.1 huT0).2]) (hbal'.1.surplus_nonneg j)⟩
  have hS0_tight : M.goodValue p' S0 = M.budgetSum (M.buyerNeighborhood p' S0) := by
    rw [goodValue_eq_sum_flow (fun g => (hp'_pos g).le) hinv'
        (hbal'.isMaxEqualityFlow fun g => (hp'_pos g).le) fun g hg j hj hpos =>
          hj (mem_buyerNeighborhood.2 ⟨g, hg, hbal'.1.2.1 g j hpos⟩), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjT0 := hnbr_sub_T0 hj
    rw [Finset.sum_subset (Finset.subset_univ _) fun g _ hg =>
      le_antisymm (not_lt.1 fun hpos =>
        hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hjT0, hpos⟩)) (hbal'.1.1 g j)]
    exact (sub_eq_zero.1 (Finset.mem_filter.1 hjT0).2).symm
  have hk_in_nbr : k ∈ M.buyerNeighborhood p' S0 := by
    obtain ⟨g, hpos⟩ := exists_flow_pos_of_surplus_lt (hk_surp0.symm ▸ hbud_pos k)
    exact mem_buyerNeighborhood.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, k,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk_surp0⟩, hpos⟩, hbal'.1.2.1 g k hpos⟩
  set SJ := S0 ∩ J
  set SR := S0 \ J
  have hval_split := goodValue_scaleActivePrices M p J S0 x2
  have hinv_SR := (satisfiesInvariant_iff fun g => (hp g).le).1 hinv SR
  have hSJ_ne : SJ.Nonempty := by
    by_contra hempty
    have hgv_SJ : M.goodValue p SJ = 0 := by
      simp [Finset.not_nonempty_iff_eq_empty.1 hempty, goodValue]
    have hk_not_old : k ∉ M.buyerNeighborhood p SR := fun hk_old =>
      let ⟨g, hgSR, hE⟩ := mem_buyerNeighborhood.1 hk_old
      (Finset.mem_sdiff.1 hgSR).2 (mem_activeGoods.2 ⟨k, hkH, hE⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := M.budget)
      (Finset.subset_erase.2 ⟨buyerNeighborhood_sdiff_subset_scale hp hbuyer hx2_gt1.le S0,
        hk_not_old⟩) fun i _ _ => M.budget_nonneg i
    have hadd := Finset.add_sum_erase _ M.budget hk_in_nbr
    rw [hgv_SJ, mul_zero, zero_add] at hval_split
    unfold budgetSum at hS0_tight hinv_SR
    linarith [hbud_pos k]
  have hbud_ge := budgetSum_neighborhood_split_le hp hbuyer hx2_gt1.le
    (fun r hr => (Option.some.inj (hx2_eq.symm.trans hr)).le) S0
  have hgv_pos : 0 < M.goodValue p SJ :=
    goodValue_pos_of_nonempty (fun g _ => mul_pos (hp g) (hsup_pos g)) Finset.Subset.rfl hSJ_ne
  have hmin_le := active_minTightRatio_mul_goodValue_le (H := H) hp hsup_pos hJ
    (Finset.inter_subset_right (s₁ := S0) (s₂ := J))
  linarith [mul_lt_mul_of_pos_right hx2_lt hgv_pos]

open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut in
omit [DecidableEq I] in
/-- On an Event-1 step (`x1 ≤ x2` or `event2Ratio = none`), the squared `ℓ₂` surplus norm drops by
at least `δ ^ 2` where `δ = min_{i ∈ H} M.surplus f i`, even when zero-spending buyers outside `H`
still have equality edges to `J`. -/
private theorem surplusSqNorm_drop_of_event1 {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hsup_pos : ∀ g, 0 < M.supply g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {f f' : G → I → ℝ} (hbal : M.IsBalancedFlow p f)
    {H : Finset I} (hH : H.Nonempty) (hclosed : IsResidualClosed M p f H)
    (hJ : (M.activeGoods p H).Nonempty)
    (hx1_gt1 : 1 < (M.activeMarket H).minTightRatio p (M.activeGoods p H) hJ)
    (hx1_le2 : ∀ r, M.event2Ratio p H (M.activeGoods p H) = some r →
      (M.activeMarket H).minTightRatio p (M.activeGoods p H) hJ ≤ r)
    (hbal' : M.IsBalancedFlow
      (scaleActivePrices p (M.activeGoods p H)
        ((M.activeMarket H).minTightRatio p (M.activeGoods p H) hJ)) f') :
    M.surplusSqNorm f' ≤ M.surplusSqNorm f - (H.inf' hH (M.surplus f)) ^ 2 := by
  classical
  set J := M.activeGoods p H
  set x1 := (M.activeMarket H).minTightRatio p J hJ
  set S1 := (M.activeMarket H).tightSetAtMinRatio p J hJ
  set p' := scaleActivePrices p J x1
  obtain ⟨hS1_sub, hS1_ne, hS1_tight⟩ := active_tightSetAtMinRatio_spec (H := H) hp hsup_pos hJ
  set T1 : Finset I := M.buyerNeighborhood p S1 ∩ H
  have hT1_ne : T1.Nonempty :=
    let ⟨g₀, hg₀⟩ := hS1_ne
    let ⟨i₀, hi₀H, hE₀⟩ := mem_activeGoods.1 (hS1_sub hg₀)
    ⟨i₀, Finset.mem_inter.2 ⟨mem_buyerNeighborhood.2 ⟨g₀, hg₀, hE₀⟩, hi₀H⟩⟩
  -- Build a saturating bipartite flow on `(S1, T1)` via max-flow min-cut on `bipCap`.
  let a : G → ℝ := fun g => p' g * M.supply g
  let E : G → I → Prop := fun g i => M.IsEqualityEdge p i g
  have ha : ∀ g ∈ S1, 0 ≤ a g := fun g _ =>
    mul_nonneg (scaleActivePrices_pos hp J (by linarith) g).le (M.supply_nonneg g)
  have hb : ∀ i ∈ T1, 0 ≤ M.budget i := fun i _ => M.budget_nonneg i
  have hW_nn := bipCap_nonneg (E := E) ha hb
  have hHall : ∀ A ⊆ S1, ∑ g ∈ A, a g ≤ ∑ i ∈ bipNbr T1 E A, M.budget i := by
    intro A hA
    have hnbr : bipNbr T1 E A = M.buyerNeighborhood p A ∩ H := by
      ext i
      simp only [mem_bipNbr, Finset.mem_inter, mem_buyerNeighborhood, T1, E]
      exact ⟨fun ⟨⟨_, hiH⟩, g, hgA, hE⟩ => ⟨⟨g, hgA, hE⟩, hiH⟩,
        fun ⟨⟨g, hgA, hE⟩, hiH⟩ => ⟨⟨⟨g, hA hgA, hE⟩, hiH⟩, g, hgA, hE⟩⟩
    have hval : ∑ g ∈ A, a g = x1 * M.goodValue p A :=
      goodValue_scaleActivePrices_of_subset M p (hA.trans hS1_sub) x1
    rw [hnbr, hval]
    exact active_minTightRatio_mul_goodValue_le hp hsup_pos hJ (hA.trans hS1_sub)
  obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow hW_nn .source .sink
  obtain ⟨hbip, -, -, hnet⟩ := isBipFlow_ofRealFlow hF
  set fsub := ofRealFlow F
  have hnet_eq : ∑ g ∈ S1, ∑ i ∈ T1, fsub g i = x1 * M.goodValue p S1 := by
    rw [← hnet, IsGreatest.unique hFmax (isMaxRealFlow_minRealCutBetween hW_nn (by simp)),
      ← (source_minCut_bipCap_iff ha hb).2 hHall, cutWeight_bipCap_source]
    exact goodValue_scaleActivePrices_of_subset M p hS1_sub x1
  have hsatB : ∀ i ∈ T1, ∑ g ∈ S1, fsub g i = M.budget i :=
    (Finset.sum_eq_sum_iff_of_le hbip.2.2.2).1 (by rw [Finset.sum_comm, hnet_eq, hS1_tight]; rfl)
  -- Patch `f` with `fsub` on `S1 ∪ T1`, keeping `f` on `(univ \ S1) × (univ \ T1)`.
  let ftilde : G → I → ℝ := fun g i => if g ∈ S1 ∨ i ∈ T1 then fsub g i else f g i
  have hf_feas' := isEqualityFlow_scaleActivePrices hp hbuyer hbal.1 hclosed hx1_gt1.le hx1_le2
  have hfsub_zero {g : G} {i : I} (h : g ∉ S1 ∨ i ∉ T1) : fsub g i = 0 :=
    le_antisymm (not_lt.1 fun hpos =>
      h.elim (fun hg => hg (hbip.2.1 g i hpos).1) (fun hi => hi (hbip.2.1 g i hpos).2.1))
      (hbip.1 g i)
  have hftilde_le {g : G} {i : I} (h : g ∉ S1 ∨ i ∉ T1) : ftilde g i ≤ f g i := by
    dsimp only [ftilde]; split_ifs
    · rw [hfsub_zero h]; exact hbal.1.1 g i
    · exact le_rfl
  have hsum_in {i : I} (hi : i ∈ T1) : ∑ g : G, ftilde g i = M.budget i := by
    rw [← Finset.sum_subset (Finset.subset_univ S1) fun g _ hg => by
      simp [ftilde, hi, hfsub_zero (.inl hg)]]
    simpa [ftilde, hi] using hsatB i hi
  have hftilde_feas : M.IsEqualityFlow p' ftilde := by
    refine ⟨fun g i => ?_, fun g i hpos => ?_, fun g => ?_, fun i => ?_⟩
    · dsimp only [ftilde]; split_ifs
      · exact hbip.1 g i
      · exact hbal.1.1 g i
    · dsimp only [ftilde] at hpos; split_ifs at hpos
      · obtain ⟨hg, hi, hE⟩ := hbip.2.1 g i hpos
        exact (active_buyer_equalityEdge_scale hp hbuyer hx1_gt1.le hx1_le2
          (Finset.mem_inter.1 hi).2).2 g (hS1_sub hg) |>.2 hE
      · exact hf_feas'.2.1 g i hpos
    · by_cases hg : g ∈ S1
      · rw [← Finset.sum_subset (Finset.subset_univ T1) fun i _ hi => by
          simp [ftilde, hg, hfsub_zero (.inr hi)]]
        simpa [ftilde, hg] using hbip.2.2.1 g hg
      · exact (Finset.sum_le_sum fun i _ => hftilde_le (.inl hg)).trans (hf_feas'.2.2.1 g)
    · by_cases hi : i ∈ T1
      · exact (hsum_in hi).le
      · exact (Finset.sum_le_sum fun g _ => hftilde_le (.inr hi)).trans (hbal.1.2.2.2 i)
  have hsurp_out {i : I} (hi : i ∉ T1) : M.surplus ftilde i = M.surplus f i := by
    refine congrArg (M.budget i - ·) (Finset.sum_congr rfl fun g _ => ?_)
    by_cases hg : g ∈ S1
    · simp only [ftilde, hg, true_or, ↓reduceIte, hfsub_zero (.inr hi)]
      exact (le_antisymm (not_lt.1 fun hpos => hi (Finset.mem_inter.2
        ⟨mem_buyerNeighborhood.2 ⟨g, hg, hbal.1.2.1 g i hpos⟩,
          mem_of_activeGoods_flow_pos hclosed (hS1_sub hg) hpos⟩)) (hbal.1.1 g i)).symm
    · simp [ftilde, hg, hi]
  have hdiff : M.surplusSqNorm f - M.surplusSqNorm ftilde = ∑ i ∈ T1, (M.surplus f i) ^ 2 := by
    rw [surplusSqNorm, surplusSqNorm, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ T1) fun i _ hi => by rw [hsurp_out hi, sub_self]]
    exact Finset.sum_congr rfl fun i hi => by simp [surplus, hsum_in hi]
  obtain ⟨i₀, hi₀T1⟩ := hT1_ne
  have hinf_le := Finset.inf'_le (M.surplus f) (Finset.mem_inter.1 hi₀T1).2
  have hinf_nn : 0 ≤ H.inf' hH (M.surplus f) :=
    (Finset.le_inf'_iff _ _).2 fun i _ => hbal.1.surplus_nonneg i
  nlinarith only [hdiff, hinf_le, hinf_nn, hbal'.2 ftilde hftilde_feas,
    Finset.single_le_sum (f := fun i => (M.surplus f i) ^ 2) (fun i _ => sq_nonneg _) hi₀T1]

/-- Inductive specification of `dpsvPhaseLoop`: establishes **Lemma 5.14** (at most
`Fintype.card G` iterations and `2 * n * iters` max-flow queries), invariant preservation,
strict price increase on `tightSet`, genuine tightness when total surplus `< min_i M.budget i`,
and the quadratic potential drop `δ ^ 2 / iters` (**Lemma 5.21**). -/
private theorem dpsvPhaseLoop_spec {M : LinearFisherMarket I G}
    (hsup_pos : ∀ g, 0 < M.supply g) (hbud_pos : ∀ i, 0 < M.budget i)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    ∀ (k : ℕ) (p : G → ℝ) (f : G → I → ℝ) (H : Finset I) (hH : H.Nonempty),
      (∀ g, 0 < p g) →
      M.SatisfiesInvariant p →
      M.IsBalancedFlow p f →
      IsResidualClosed M p f H →
      (∀ i ∈ H, 0 < M.surplus f i) →
      Fintype.card G - (M.activeGoods p H).card + 1 ≤ k →
      let prog := dpsvPhaseLoop M k p f H
      let res := prog.eval oracle
      (∀ g, 0 < res.price g) ∧
      (∀ g, p g ≤ res.price g) ∧
      M.SatisfiesInvariant res.price ∧
      M.IsBalancedFlow res.price res.flow ∧
      1 ≤ res.iters ∧
      res.iters ≤ Fintype.card G - (M.activeGoods p H).card + 1 ∧
      prog.countQueries oracle ≤ 2 * Fintype.card G * res.iters ∧
      M.surplusSqNorm res.flow ≤
        M.surplusSqNorm f - (H.inf' hH (M.surplus f)) ^ 2 / (res.iters : ℝ) ∧
      res.tightSet.Nonempty ∧
      (∀ g ∈ res.tightSet, p g < res.price g) ∧
      ((∀ i, ∑ j : I, M.surplus f j < M.budget i) → M.IsTightSet res.price res.tightSet) := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ hk; omega
  | succ k ih =>
    intro p f H hH hp hinv hbal hclosed hpos hk
    set J := M.activeGoods p H
    have hJ : J.Nonempty := activeGoods_nonempty p hbuyer hH
    obtain ⟨hft_eval, hft_q⟩ := findTightSetProgram_spec (M := M.activeMarket H) (p := p) hJ
      (fun g _ => mul_pos (hp g) (hsup_pos g)) horacle
    set x1 := (M.activeMarket H).minTightRatio p J hJ
    set S1 := (M.activeMarket H).tightSetAtMinRatio p J hJ
    have hx1_gt1 := one_lt_active_minTightRatio hp hsup_pos hinv hbal hclosed hpos hJ
    have hft_q_le : ((M.activeMarket H).findTightSetProgram p J).countQueries oracle ≤
        Fintype.card G := hft_q.trans (Finset.card_le_univ J)
    by_cases hev : ∃ x2, M.event2Ratio p H J = some x2 ∧ x2 < x1
    · -- Event 2: scale by `x2 < x1`, recompute balanced flow `f'`, expand `H` to `H'`, recurse.
      obtain ⟨x2, hratio, hlt⟩ := hev
      set p' := scaleActivePrices p J x2
      have hx2_gt1 := one_lt_event2Ratio hp hratio
      have hx2_le2 : ∀ r, M.event2Ratio p H J = some r → x2 ≤ r := fun r hr =>
        (Option.some.inj (hratio.symm.trans hr)).le
      have hp'_pos : ∀ g, 0 < p' g := scaleActivePrices_pos hp J (by linarith)
      have hp_le : ∀ g, p g ≤ p' g := le_scaleActivePrices hp J hx2_gt1.le
      have hinv' := satisfiesInvariant_scaleActivePrices hp hsup_pos hbuyer hinv hH hx2_gt1.le
        hlt.le hx2_le2
      obtain ⟨hf'max, hbal', hbf_q⟩ :=
        balancedFlowProgram_spec (fun g => (hp'_pos g).le) hinv' horacle
      set f' := (M.balancedFlowProgram p').eval oracle
      let H' : Finset I := Finset.univ.filter fun u => ∃ v ∈ H, M.ResidualReachable p' f' u v
      have hH_sub_H' : H ⊆ H' := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, v, hv, .refl⟩
      have hH' : H'.Nonempty := hH.mono hH_sub_H'
      have hclosed' : IsResidualClosed M p' f' H' := fun u v huv hvH' =>
        let ⟨w, hwH, hvw⟩ := (Finset.mem_filter.1 hvH').2
        Finset.mem_filter.2 ⟨Finset.mem_univ u, w, hwH, huv.trans hvw⟩
      have hpos' : ∀ u ∈ H', 0 < M.surplus f' u := fun u hu =>
        let ⟨v, hvH, huv⟩ := (Finset.mem_filter.1 hu).2
        (surplus_pos_of_event2 hp hsup_pos hbud_pos hbuyer hinv hJ hratio hlt hinv' hbal'
          hvH).trans_le (hbal'.surplus_le_of_residualReachable (fun g => (hp'_pos g).le) huv)
      have hJ_ssub : J ⊂ M.activeGoods p' H' := by
        refine (Finset.ssubset_iff_of_subset fun g hgJ => ?_).2 ?_
        · obtain ⟨i, hiH, hE⟩ := mem_activeGoods.1 hgJ
          exact mem_activeGoods.2 ⟨i, hH_sub_H' hiH,
            (active_buyer_equalityEdge_scale hp hbuyer hx2_gt1.le hx2_le2 hiH).2 g hgJ |>.2 hE⟩
        · obtain ⟨i, hiH, g, hgJ, hE⟩ := exists_equalityEdge_of_event2Ratio hp hbuyer hratio
          exact ⟨g, mem_activeGoods.2 ⟨i, hH_sub_H' hiH, hE⟩, hgJ⟩
      have hcard_lt := Finset.card_lt_card hJ_ssub
      have hJ'_le_n := Finset.card_le_univ (M.activeGoods p' H')
      obtain ⟨hih_pos, hih_le, hih_inv, hih_bal, hih_it1, hih_it_le, hih_q, hih_drop,
          hih_Sne, hih_Sstrict, hih_Stight⟩ :=
        ih p' f' H' hH' hp'_pos hinv' hbal' hclosed' hpos' (by omega)
      set δ := H.inf' hH (M.surplus f)
      set δ' := H'.inf' hH' (M.surplus f')
      set r := ((dpsvPhaseLoop M k p' f' H').eval oracle).iters
      have hδ_pos : 0 < δ := by rw [Finset.lt_inf'_iff]; exact hpos
      have hr_pos : (0 : ℝ) < r := by cast_linarith only [hih_it1]
      have htotal_drop : M.surplusSqNorm ((dpsvPhaseLoop M k p' f' H').eval oracle).flow ≤
          M.surplusSqNorm f - δ ^ 2 / ((r + 1 : ℕ) : ℝ) := by
        push_cast
        by_cases hδlt : δ' < δ
        · have h520 := surplusSqNorm_drop_of_minSurplus_lt hp hbuyer hbal.1 hH hclosed
            hx2_gt1.le hx2_le2 hbal' hδlt
          have hsq := sq_nonneg ((r : ℝ) * δ - ((r : ℝ) + 1) * δ')
          have halg : δ ^ 2 / ((r : ℝ) + 1) ≤ (δ - δ') ^ 2 + δ' ^ 2 / r := by
            field_simp; nlinarith only [hsq]
          linarith only [hih_drop, h520, halg]
        · have hstep := surplusSqNorm_scaleActivePrices_le hp hbuyer hbal.1 hclosed hx2_gt1.le
            hx2_le2 hbal'
          have h1 : δ ^ 2 / ((r : ℝ) + 1) ≤ δ' ^ 2 / r :=
            div_le_div₀ (sq_nonneg δ') (by nlinarith only [hδ_pos, not_lt.1 hδlt]) hr_pos
              (by linarith)
          linarith only [hih_drop, hstep, h1]
      have hlow_mono (hlow : ∀ i, ∑ j : I, M.surplus f j < M.budget i) (i : I) :
          ∑ j : I, M.surplus f' j < M.budget i := by
        have h := hlow i
        rw [sum_surplus_eq (fun g => (hp g).le) hinv (hbal.isMaxEqualityFlow fun g => (hp g).le)]
          at h
        rw [sum_surplus_eq (fun g => (hp'_pos g).le) hinv' hf'max]
        linarith [Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_right (hp_le g) (M.supply_nonneg g)]
      have heval : (dpsvPhaseLoop M (k + 1) p f H).eval oracle =
            { (dpsvPhaseLoop M k p' f' H').eval oracle with iters := r + 1 } ∧
          (dpsvPhaseLoop M (k + 1) p f H).countQueries oracle =
            ((M.activeMarket H).findTightSetProgram p J).countQueries oracle +
              (M.balancedFlowProgram p').countQueries oracle +
              (dpsvPhaseLoop M k p' f' H').countQueries oracle := by
        rw [dpsvPhaseLoop, FreeM.eval_bind, FreeM.countQueries_bind, hft_eval]
        simp [J, hratio, hlt, p', f', H', r, Nat.add_assoc]
      dsimp only
      rw [heval.1, heval.2]
      dsimp only
      refine ⟨hih_pos, fun g => (hp_le g).trans (hih_le g), hih_inv, hih_bal, by omega, by omega,
        by linarith only [hft_q_le, hbf_q, hih_q], htotal_drop, hih_Sne,
        fun g hg => (hp_le g).trans_lt (hih_Sstrict g hg), fun hlow => hih_Stight (hlow_mono hlow)⟩
    · -- Event 1 (`event2Ratio = none` or `x1 ≤ x2`): scale by `x1`, `S1` goes tight, stop.
      push Not at hev
      set p' := scaleActivePrices p J x1
      have hp'_pos : ∀ g, 0 < p' g := scaleActivePrices_pos hp J (by linarith)
      have hinv' := satisfiesInvariant_scaleActivePrices hp hsup_pos hbuyer hinv hH hx1_gt1.le
        le_rfl hev
      obtain ⟨-, hbal', hbf_q⟩ :=
        balancedFlowProgram_spec (fun g => (hp'_pos g).le) hinv' horacle
      set f' := (M.balancedFlowProgram p').eval oracle
      have heval : (dpsvPhaseLoop M (k + 1) p f H).eval oracle = ⟨p', f', S1, 1⟩ ∧
          (dpsvPhaseLoop M (k + 1) p f H).countQueries oracle =
            ((M.activeMarket H).findTightSetProgram p J).countQueries oracle +
              (M.balancedFlowProgram p').countQueries oracle := by
        rw [dpsvPhaseLoop, FreeM.eval_bind, FreeM.countQueries_bind, hft_eval]
        cases hratio : M.event2Ratio p H J with
        | none => simp [J, p', f']
        | some x2 => simp [J, not_lt.2 (hev x2 hratio), p', f']
      obtain ⟨hS1_sub, hS1_ne, hS1_tight⟩ := active_tightSetAtMinRatio_spec (H := H) hp hsup_pos hJ
      dsimp only
      rw [heval.1, heval.2]
      dsimp only
      refine ⟨hp'_pos, le_scaleActivePrices hp J hx1_gt1.le, hinv', hbal', le_rfl, by omega,
        by omega, ?_, hS1_ne, fun g hg => (by
          simp only [p', scaleActivePrices, hS1_sub hg, ↓reduceIte]
          nlinarith only [hx1_gt1, hp g]),
        fun hlow => ?_⟩
      · simpa using surplusSqNorm_drop_of_event1 hp hsup_pos hbuyer hbal hH hclosed hJ hx1_gt1
          hev hbal'
      have hnbr_eq : M.buyerNeighborhood p' S1 = M.buyerNeighborhood p S1 ∩ H := by
        ext i
        simp only [Finset.mem_inter, mem_buyerNeighborhood]
        refine ⟨fun ⟨g, hgS1, hE'⟩ => ?_, fun ⟨⟨g, hgS1, hE⟩, hiH⟩ =>
          ⟨g, hgS1, (active_buyer_equalityEdge_scale hp hbuyer hx1_gt1.le hev hiH).2 g
            (hS1_sub hgS1) |>.2 hE⟩⟩
        have hiH : i ∈ H := by
          by_contra hiNotH
          have hsurp_lt : M.surplus f i < M.budget i :=
            (Finset.single_le_sum (fun j _ => hbal.1.surplus_nonneg j) (Finset.mem_univ i)).trans_lt
              (hlow i)
          obtain ⟨g_out, hfg_pos⟩ := exists_flow_pos_of_surplus_lt hsurp_lt
          have hg_out : g_out ∉ J := fun h =>
            hiNotH (mem_of_activeGoods_flow_pos hclosed h hfg_pos)
          exact (outside_buyer_equalityEdge_scale hp hbuyer hx1_gt1.le hg_out
            (hbal.1.2.1 g_out i hfg_pos)).2.2 hx1_gt1 g (hS1_sub hgS1) hE'
        exact ⟨⟨g, hgS1, (active_buyer_equalityEdge_scale hp hbuyer hx1_gt1.le hev hiH).2 g
          (hS1_sub hgS1) |>.1 hE'⟩, hiH⟩
      rw [IsTightSet, goodValue_scaleActivePrices_of_subset M p hS1_sub, hnbr_eq, hS1_tight]

/-- **Lemmas 5.14 and 5.21** ([Vazirani2007], Section 5.10, pp. 119, 121): when `N(p)` satisfies
the Invariant at positive prices `p` and balanced flow `f` has at least one buyer with positive
surplus, `M.dpsvPhaseProgram p f` executes between `1` and `n = Fintype.card G` iterations using
at most `2 * n * iters ≤ 2 * n ^ 2` max-flow oracle calls, preserves positivity and the Invariant,
never decreases prices, strictly raises prices on a nonempty set `res.tightSet` (which is a genuine
tight set in `N(res.price)` whenever total surplus is strictly smaller than every buyer's budget),
and reduces `M.surplusSqNorm` by at least `δ ^ 2 / n` and by a factor of `1 - 1 / (m * n)`
(specializing to `1 - 1 / n ^ 2` when `m = Fintype.card I ≤ n`). -/
theorem dpsvPhaseProgram_spec {M : LinearFisherMarket I G}
    (hsup_pos : ∀ g, 0 < M.supply g) (hbud_pos : ∀ i, 0 < M.budget i)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    {p : G → ℝ} (hp : ∀ g, 0 < p g) (hinv : M.SatisfiesInvariant p)
    {f : G → I → ℝ} (hbal : M.IsBalancedFlow p f) (hnot_eq : ∃ i, 0 < M.surplus f i)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    let m := Fintype.card I
    let n := Fintype.card G
    let prog := M.dpsvPhaseProgram p f
    let res := prog.eval oracle
    (∀ g, 0 < res.price g) ∧
    (∀ g, p g ≤ res.price g) ∧
    M.SatisfiesInvariant res.price ∧
    M.IsBalancedFlow res.price res.flow ∧
    1 ≤ res.iters ∧
    res.iters ≤ n ∧
    prog.countQueries oracle ≤ 2 * n * res.iters ∧
    M.surplusSqNorm res.flow ≤ (1 - 1 / ((m : ℝ) * (n : ℝ))) * M.surplusSqNorm f ∧
    res.tightSet.Nonempty ∧
    (∀ g ∈ res.tightSet, p g < res.price g) ∧
    ((∀ i, ∑ j : I, M.surplus f j < M.budget i) → M.IsTightSet res.price res.tightSet) := by
  classical
  intro m n prog res
  obtain ⟨i_pos, hi_pos⟩ := hnot_eq
  have hnot_all0 : ¬ ∀ i : I, M.surplus f i = 0 := fun h => hi_pos.ne' (h i_pos)
  have hI : (Finset.univ : Finset I).Nonempty := ⟨i_pos, Finset.mem_univ i_pos⟩
  set δ := Finset.univ.sup' hI (M.surplus f)
  have hδ_pos : 0 < δ := hi_pos.trans_le (Finset.le_sup' (M.surplus f) (Finset.mem_univ i_pos))
  let H0 : Finset I := Finset.univ.filter fun i => M.surplus f i = δ
  have hH0 : H0.Nonempty :=
    let ⟨im, _, him⟩ := Finset.exists_mem_eq_sup' hI (M.surplus f)
    ⟨im, Finset.mem_filter.2 ⟨Finset.mem_univ _, him.symm⟩⟩
  have hclosed0 : IsResidualClosed M p f H0 := fun u v huv hvH0 =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, le_antisymm
      (Finset.le_sup' (M.surplus f) (Finset.mem_univ u))
      ((Finset.mem_filter.1 hvH0).2 ▸ hbal.surplus_le_of_residualReachable
        (fun g => (hp g).le) huv)⟩
  have hpos0 : ∀ i ∈ H0, 0 < M.surplus f i := fun i hi => (Finset.mem_filter.1 hi).2.symm ▸ hδ_pos
  have hJ0_card : 1 ≤ (M.activeGoods p H0).card :=
    Finset.one_le_card.2 (activeGoods_nonempty p hbuyer hH0)
  have hJ0_le : (M.activeGoods p H0).card ≤ n := Finset.card_le_univ _
  have hprog_eq : prog = dpsvPhaseLoop M n p f H0 := by
    simp [prog, dpsvPhaseProgram, hnot_all0, hI, δ, H0, n]
  obtain ⟨h1, h2, h3, h4, hit1, hit_le, hq, hdrop, hSne, hSstr, hStight⟩ :=
    dpsvPhaseLoop_spec hsup_pos hbud_pos hbuyer horacle n p f H0 hH0 hp hinv hbal hclosed0
      hpos0 (by omega)
  have hinf0 : H0.inf' hH0 (M.surplus f) = δ :=
    le_antisymm (let ⟨i₀, hi₀⟩ := hH0; (Finset.inf'_le _ hi₀).trans (Finset.mem_filter.1 hi₀).2.le)
      ((Finset.le_inf'_iff _ _).2 fun i hi => (Finset.mem_filter.1 hi).2.ge)
  have hit_le_n : ((dpsvPhaseLoop M n p f H0).eval oracle).iters ≤ n := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Finset.card_pos.2 hI)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnorm_le : M.surplusSqNorm f ≤ (m : ℝ) * δ ^ 2 := by
    rw [surplusSqNorm]
    refine (Finset.sum_le_sum (g := fun _ => δ ^ 2) fun i _ => ?_).trans (by simp [m])
    have hnn := hbal.1.surplus_nonneg i
    have hle := Finset.le_sup' (M.surplus f) (Finset.mem_univ i)
    nlinarith only [hnn, hle]
  have hdrop_factor : M.surplusSqNorm ((dpsvPhaseLoop M n p f H0).eval oracle).flow ≤
      (1 - 1 / ((m : ℝ) * (n : ℝ))) * M.surplusSqNorm f := by
    rw [hinf0] at hdrop
    have hit_pos : (0 : ℝ) < ((dpsvPhaseLoop M n p f H0).eval oracle).iters := by
      cast_linarith only [hit1]
    have hdiv : M.surplusSqNorm f / ((m : ℝ) * n) ≤
        δ ^ 2 / ((dpsvPhaseLoop M n p f H0).eval oracle).iters := calc
      M.surplusSqNorm f / ((m : ℝ) * n) ≤ δ ^ 2 / n :=
        (div_le_div_iff₀ (mul_pos hm_pos hn_pos) hn_pos).2 (by nlinarith only [hnorm_le, hn_pos])
      _ ≤ δ ^ 2 / ((dpsvPhaseLoop M n p f H0).eval oracle).iters := by gcongr
    linarith only [hdrop, hdiv, show (1 - 1 / ((m : ℝ) * n)) * M.surplusSqNorm f =
      M.surplusSqNorm f - M.surplusSqNorm f / ((m : ℝ) * n) by ring]
  simpa only [res, hprog_eq] using
    ⟨h1, h2, h3, h4, hit1, hit_le_n, hq, hdrop_factor, hSne, hSstr, hStight⟩

end PhaseExecution

/-! ### Section 5.10: Full DPSV algorithm and Theorem 5.22 -/

section MainAlgorithm

variable {I G : Type u} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Output of the full DPSV primal-dual algorithm ([Vazirani2007], Sections 5.8 and 5.10). -/
structure DPSVResult (I G : Type u) where
  /-- Market equilibrium allocation `alloc i g = f g i / price g`. -/
  alloc : I → G → ℝ
  /-- Market equilibrium price vector. -/
  price : G → ℝ
  /-- Number of phases executed before reaching equilibrium. -/
  phases : ℕ

/-- Phase-iteration loop of the DPSV algorithm in `FreeM (MaxFlowQuery I G)`. -/
private noncomputable def dpsvLoop (M : LinearFisherMarket I G) :
    ℕ → (G → ℝ) → (G → I → ℝ) → FreeM (MaxFlowQuery I G) (DPSVResult I G)
  | 0, p, f => pure ⟨moneyFlowToAlloc f p, p, 0⟩
  | k + 1, p, f =>
      open scoped Classical in
      if ∀ i : I, M.surplus f i = 0 then
        pure ⟨moneyFlowToAlloc f p, p, 0⟩
      else do
        let res ← M.dpsvPhaseProgram p f
        let final ← dpsvLoop M k res.price res.flow
        pure ⟨final.alloc, final.price, final.phases + 1⟩

/-- Upper bound `T_max(m, n, U, M_tot)` on the number of DPSV phases for a market with `m` buyers,
`n` goods, integer utilities `≤ U`, and total integer budget `M_tot`. -/
@[expose] def dpsvPhaseBound (m n U M_tot : ℕ) : ℕ :=
  m * n * (Nat.log 2 (m * (n * U ^ n) ^ 4 * M_tot ^ 2) + 1) + n

/-- **The DPSV primal-dual algorithm** ([Vazirani2007], Sections 5.8 and 5.10, pp. 115–121) in
`Cslib.FreeM (MaxFlowQuery I G)`: initializes prices via `M.dpsvInitPrice`, computes an initial
balanced flow via `M.balancedFlowProgram`, and executes DPSV phases until all buyer surpluses
vanish (at most `dpsvPhaseBound` phases using the market's own maximum utility and total budget).
-/
noncomputable def dpsvProgram (M : LinearFisherMarket I G) :
    FreeM (MaxFlowQuery I G) (DPSVResult I G) :=
  open scoped Classical in
  if hG : (Finset.univ : Finset G).Nonempty then
    if hI : (Finset.univ : Finset I).Nonempty then do
      let Umax : ℕ := ⌈(Finset.univ ×ˢ Finset.univ).sup' (hI.product hG)
        (fun ig : I × G => M.utility ig.1 ig.2)⌉₊
      let Mtot : ℕ := ⌈∑ i : I, M.budget i⌉₊
      let limit := dpsvPhaseBound (Fintype.card I) (Fintype.card G) Umax Mtot
      let p0 := M.dpsvInitPrice
      let f0 ← M.balancedFlowProgram p0
      dpsvLoop M limit p0 f0
    else pure ⟨0, 0, 0⟩
  else pure ⟨0, 0, 0⟩

/-- Invariant on goods already seen in a tight set during the endgame: each `g ∈ seen` belonged to
a tight set at some positive Invariant-preserving price `p_g` with `p_start g ≤ p_g g ≤ p g`. -/
private def EndgameSeen (M : LinearFisherMarket I G) (p_start p : G → ℝ) (seen : Finset G) : Prop :=
  ∀ g ∈ seen, ∃ (p_g : G → ℝ) (S_g : Finset G),
    (∀ g', 0 < p_g g') ∧ M.SatisfiesInvariant p_g ∧ M.IsTightSet p_g S_g ∧
    g ∈ S_g ∧ p_start g ≤ p_g g ∧ p_g g ≤ p g

private theorem dpsvLoop_succ_of_zero {M : LinearFisherMarket I G} {k : ℕ}
    {p : G → ℝ} {f : G → I → ℝ} (h : ∀ i : I, M.surplus f i = 0) :
    dpsvLoop M (k + 1) p f = pure ⟨moneyFlowToAlloc f p, p, 0⟩ := by
  simp [dpsvLoop, h]

private theorem dpsvLoop_succ_eval_count {M : LinearFisherMarket I G} {k : ℕ}
    {p : G → ℝ} {f : G → I → ℝ}
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (h : ¬ ∀ i : I, M.surplus f i = 0) :
    let res := (M.dpsvPhaseProgram p f).eval oracle
    let final := (dpsvLoop M k res.price res.flow).eval oracle
    (dpsvLoop M (k + 1) p f).eval oracle = ⟨final.alloc, final.price, final.phases + 1⟩ ∧
      (dpsvLoop M (k + 1) p f).countQueries oracle =
        (M.dpsvPhaseProgram p f).countQueries oracle +
          (dpsvLoop M k res.price res.flow).countQueries oracle := by
  simp [dpsvLoop, h]

/-- Helper for `dpsvLoop_endgame`: under low starting gap `< 1 / Δ^2`, any non-terminal phase
produces a genuine tight set `res.tightSet` at `res.price` whose goods cannot already lie in
`seen` (by Lemma 5.13). -/
private theorem endgame_phase_tight_not_seen {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle)
    {p_start p : G → ℝ} {f : G → I → ℝ} {seen : Finset G}
    (hstart_gap : (∑ i : I, M.budget i) - ∑ g : G, p_start g <
      1 / ((Fintype.card G * U ^ Fintype.card G : ℕ) : ℝ) ^ 2)
    (hp : ∀ g, 0 < p g) (hp_start : ∀ g, p_start g ≤ p g)
    (hinv : M.SatisfiesInvariant p) (hbal : M.IsBalancedFlow p f)
    (hnot_eq : ∃ i, 0 < M.surplus f i)
    (hseen : EndgameSeen M p_start p seen) :
    let res := (M.dpsvPhaseProgram p f).eval oracle
    M.IsTightSet res.price res.tightSet ∧
      ∃ g₀ ∈ res.tightSet, g₀ ∉ seen := by
  classical
  set n := Fintype.card G
  set Δ : ℕ := n * U ^ n
  have hbud_ge1 (i : I) : 1 ≤ M.budget i :=
    he i ▸ Nat.one_le_cast.2 (Nat.cast_pos.1 (he i ▸ hnd.budget_pos i))
  obtain ⟨hp', hp_le, hinv', -, -, -, -, -, hSne, hSstr, hStight⟩ :=
    dpsvPhaseProgram_spec hnd.supply_pos hnd.budget_pos hnd.buyer_nonsatiated
      hp hinv hbal hnot_eq horacle
  set res := (M.dpsvPhaseProgram p f).eval oracle
  obtain ⟨g₀, hg₀⟩ := hSne
  have hlow (i : I) : ∑ j : I, M.surplus f j < M.budget i := by
    have hsum_eq := sum_surplus_eq (fun g => (hp g).le) hinv
      (hbal.isMaxEqualityFlow fun g => (hp g).le)
    simp only [hsup, mul_one] at hsum_eq
    obtain ⟨j₀, hj₀⟩ := hnd.good_desired g₀
    have hU_ge1 : 1 ≤ U := Nat.succ_le_of_lt (Nat.cast_pos.1 (hu j₀ g₀ ▸ hj₀)) |>.trans (hU j₀ g₀)
    have hΔ_ge1 : (1 : ℝ) ≤ Δ := Nat.one_le_cast.2
      (Nat.mul_pos (Fintype.card_pos_iff.2 ⟨g₀⟩) (Nat.pow_pos hU_ge1))
    have hinv_le1 : 1 / (Δ : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).2 (by nlinarith only [hΔ_ge1])
    linarith [hbud_ge1 i, Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hp_start g]
  have htight' : M.IsTightSet res.price res.tightSet := hStight hlow
  refine ⟨htight', g₀, hg₀, fun hg₀_mem => ?_⟩
  obtain ⟨p_g, S_g, hpg_pos, hpg_inv, hpg_tight, hg₀S, hpg_start, hpg_le⟩ := hseen g₀ hg₀_mem
  have h513 := price_sub_ge_inv_sq_of_isTightSet hsup hu hU he hnd.buyer_nonsatiated
    hpg_pos hp' hpg_inv hinv' hpg_tight htight' hg₀S hg₀ (by linarith [hSstr g₀ hg₀])
  have h1 := (satisfiesInvariant_iff fun g => (hp' g).le).1 hinv' Finset.univ
  simp only [goodValue, budgetSum, hsup, mul_one] at h1
  have hbud := Finset.sum_le_univ_sum_of_nonneg (s := M.buyerNeighborhood res.price Finset.univ)
    M.budget_nonneg
  have hle := Finset.single_le_sum (fun g _ => sub_nonneg.2 ((hp_start g).trans (hp_le g)))
    (Finset.mem_univ g₀)
  rw [Finset.sum_sub_distrib] at hle
  linarith

omit [DecidableEq I] [DecidableEq G] in
private theorem exists_surplus_pos_of_not_all_zero
    {M : LinearFisherMarket I G} {p : G → ℝ} {f : G → I → ℝ}
    (hf : M.IsEqualityFlow p f) (h : ¬ ∀ i : I, M.surplus f i = 0) :
    ∃ i : I, 0 < M.surplus f i := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (hf.surplus_nonneg i).lt_of_ne (Ne.symm hi)⟩

/-- **Endgame termination** ([Vazirani2007], Theorem 5.22, p. 121): once total surplus drops below
`1 / Δ ^ 2`, every subsequent phase creates a genuine tight set on a good not previously tight
during the endgame (by Lemma 5.13), so `dpsvLoop` reaches exact equilibrium in at most `n` phases.
-/
private theorem dpsvLoop_endgame {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle)
    {p_start : G → ℝ}
    (hstart_gap : (∑ i : I, M.budget i) - ∑ g : G, p_start g <
      1 / ((Fintype.card G * U ^ Fintype.card G : ℕ) : ℝ) ^ 2) :
    ∀ (k : ℕ) (seen : Finset G) (p : G → ℝ) (f : G → I → ℝ),
      (∀ g, 0 < p g) →
      (∀ g, p_start g ≤ p g) →
      M.SatisfiesInvariant p →
      M.IsBalancedFlow p f →
      EndgameSeen M p_start p seen →
      Fintype.card G - seen.card ≤ k →
      let prog := dpsvLoop M k p f
      let res := prog.eval oracle
      M.IsEquilibrium res.alloc res.price ∧
        res.phases ≤ Fintype.card G - seen.card ∧
        prog.countQueries oracle ≤ 2 * (Fintype.card G) ^ 2 * res.phases := by
  classical
  set n := Fintype.card G
  intro k
  induction k with
  | zero =>
    intro seen p f hp hp_start hinv hbal hseen hk
    have hall_seen : seen = Finset.univ :=
      Finset.eq_univ_of_card _ (by have := Finset.card_le_univ seen; omega)
    have hsurp0 : ∀ i : I, M.surplus f i = 0 := by
      by_contra hnot
      obtain ⟨-, g₀, -, hg₀⟩ := endgame_phase_tight_not_seen hnd hsup hu hU he horacle hstart_gap
        hp hp_start hinv hbal (exists_surplus_pos_of_not_all_zero hbal.1 hnot) hseen
      exact hg₀ (hall_seen ▸ Finset.mem_univ g₀)
    simp only [dpsvLoop, FreeM.eval_pure, FreeM.countQueries_pure]
    exact ⟨isEquilibrium_of_surplus_eq_zero hp hnd.buyer_nonsatiated hnd.good_desired hinv
      (hbal.isMaxEqualityFlow fun g => (hp g).le) hsurp0, Nat.zero_le _, by simp⟩
  | succ k ih =>
    intro seen p f hp hp_start hinv hbal hseen hk
    by_cases hsurp0 : ∀ i : I, M.surplus f i = 0
    · dsimp only
      rw [dpsvLoop_succ_of_zero hsurp0, FreeM.eval_pure, FreeM.countQueries_pure]
      exact ⟨isEquilibrium_of_surplus_eq_zero hp hnd.buyer_nonsatiated hnd.good_desired hinv
        (hbal.isMaxEqualityFlow fun g => (hp g).le) hsurp0, Nat.zero_le _, by simp⟩
    · have hnot_eq := exists_surplus_pos_of_not_all_zero hbal.1 hsurp0
      obtain ⟨hp', hp_le, hinv', hbal', -, hit_le, hq_phase, -, -, -, -⟩ :=
        dpsvPhaseProgram_spec hnd.supply_pos hnd.budget_pos hnd.buyer_nonsatiated
          hp hinv hbal hnot_eq horacle
      obtain ⟨htight', g₀, hg₀, hg₀_not_seen⟩ :=
        endgame_phase_tight_not_seen hnd hsup hu hU he horacle hstart_gap hp hp_start hinv hbal
          hnot_eq hseen
      obtain ⟨heval, hcount⟩ := dpsvLoop_succ_eval_count (k := k) (oracle := oracle) hsurp0
      set res := (M.dpsvPhaseProgram p f).eval oracle
      have hcard_seen' := Finset.card_insert_of_notMem hg₀_not_seen
      have hle_univ := Finset.card_le_univ (insert g₀ seen)
      have hseen' : EndgameSeen M p_start res.price (insert g₀ seen) := fun g hg => by
        rcases Finset.mem_insert.1 hg with rfl | hg_old
        · exact ⟨res.price, res.tightSet, hp', hinv', htight', hg₀,
            (hp_start g).trans (hp_le g), le_rfl⟩
        · obtain ⟨p_g, S_g, h1, h2, h3, h4, h5, h6⟩ := hseen g hg_old
          exact ⟨p_g, S_g, h1, h2, h3, h4, h5, h6.trans (hp_le g)⟩
      obtain ⟨hih_eq, hih_ph, hih_q⟩ := ih (insert g₀ seen) res.price res.flow hp'
        (fun g => (hp_start g).trans (hp_le g)) hinv' hbal' hseen' (by omega)
      dsimp only
      rw [heval, hcount]
      dsimp only
      exact ⟨hih_eq, by omega, by nlinarith only [hq_phase, hit_le, hih_q]⟩

/-- **Geometric decay prefix** for `dpsvLoop`: after at most `t` phases, either `dpsvLoop` has
already terminated at equilibrium, or it continues from `(p_t, f_t)` whose squared `ℓ₂` surplus
norm has decayed by `(1 - 1 / (m * n)) ^ t`. -/
private theorem dpsvLoop_decay {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    ∀ (t r : ℕ) (p : G → ℝ) (f : G → I → ℝ),
      (∀ g, 0 < p g) →
      M.SatisfiesInvariant p →
      M.IsBalancedFlow p f →
      let m := Fintype.card I
      let n := Fintype.card G
      let prog := dpsvLoop M (t + r) p f
      let res := prog.eval oracle
      (M.IsEquilibrium res.alloc res.price ∧ res.phases ≤ t ∧
        prog.countQueries oracle ≤ 2 * n ^ 2 * res.phases) ∨
      ∃ (p' : G → ℝ) (f' : G → I → ℝ),
        (∀ g, 0 < p' g) ∧
        M.SatisfiesInvariant p' ∧
        M.IsBalancedFlow p' f' ∧
        M.surplusSqNorm f' ≤ (1 - 1 / ((m : ℝ) * (n : ℝ))) ^ t * M.surplusSqNorm f ∧
        res = ⟨((dpsvLoop M r p' f').eval oracle).alloc,
          ((dpsvLoop M r p' f').eval oracle).price,
          ((dpsvLoop M r p' f').eval oracle).phases + t⟩ ∧
        prog.countQueries oracle ≤
          2 * n ^ 2 * t + (dpsvLoop M r p' f').countQueries oracle := by
  classical
  intro t
  induction t with
  | zero =>
    intro r p f hp hinv hbal
    exact Or.inr ⟨p, f, hp, hinv, hbal, by simp, by simp, by simp⟩
  | succ t ih =>
    intro r p f hp hinv hbal
    set m := Fintype.card I
    set n := Fintype.card G
    have hadd : t + 1 + r = (t + r) + 1 := by omega
    by_cases hsurp0 : ∀ i : I, M.surplus f i = 0
    · left
      rw [hadd, dpsvLoop_succ_of_zero hsurp0, FreeM.eval_pure, FreeM.countQueries_pure]
      exact ⟨isEquilibrium_of_surplus_eq_zero hp hnd.buyer_nonsatiated hnd.good_desired hinv
        (hbal.isMaxEqualityFlow fun g => (hp g).le) hsurp0, Nat.zero_le _, by simp⟩
    · obtain ⟨i₀, hpos_i₀⟩ := exists_surplus_pos_of_not_all_zero hbal.1 hsurp0
      obtain ⟨hp₁, -, hinv₁, hbal₁, -, hit_le, hq_phase, hdrop₁, -, -, -⟩ :=
        dpsvPhaseProgram_spec hnd.supply_pos hnd.budget_pos hnd.buyer_nonsatiated
          hp hinv hbal ⟨i₀, hpos_i₀⟩ horacle
      obtain ⟨heval_step, hcount_step⟩ :=
        dpsvLoop_succ_eval_count (k := t + r) (oracle := oracle) hsurp0
      set res₁ := (M.dpsvPhaseProgram p f).eval oracle
      rcases ih r res₁.price res₁.flow hp₁ hinv₁ hbal₁ with
          ⟨heq, hph, hq⟩ | ⟨p', f', hp', hinv', hbal', hnorm', hres', hq'⟩
      · left
        rw [hadd, heval_step, hcount_step]
        dsimp only
        exact ⟨heq, by omega, by nlinarith only [hq_phase, hit_le, hq]⟩
      · right
        have hmn1 : (1 : ℝ) ≤ (m : ℝ) * n := by
          obtain ⟨g₀, -⟩ := hnd.buyer_nonsatiated i₀
          exact_mod_cast Nat.mul_pos (Fintype.card_pos_iff.2 ⟨i₀⟩) (Fintype.card_pos_iff.2 ⟨g₀⟩)
        have hfactor_nn : 0 ≤ 1 - 1 / ((m : ℝ) * n) :=
          sub_nonneg.2 ((div_le_one (by linarith)).2 hmn1)
        refine ⟨p', f', hp', hinv', hbal', ?_, ?_, ?_⟩
        · calc
            M.surplusSqNorm f' ≤ (1 - 1 / ((m : ℝ) * n)) ^ t * M.surplusSqNorm res₁.flow := hnorm'
            _ ≤ (1 - 1 / ((m : ℝ) * n)) ^ t * ((1 - 1 / ((m : ℝ) * n)) * M.surplusSqNorm f) :=
              mul_le_mul_of_nonneg_left hdrop₁ (pow_nonneg hfactor_nn t)
            _ = (1 - 1 / ((m : ℝ) * n)) ^ (t + 1) * M.surplusSqNorm f := by rw [pow_succ]; ring
        · rw [hadd, heval_step, hres']; simp [Nat.add_assoc]
        · rw [hadd, hcount_step]; nlinarith only [hq_phase, hit_le, hq']

/-- **Theorem 5.22** ([Vazirani2007], Section 5.10, p. 121): for every non-degenerate unit-supply
linear Fisher market with integer utilities `u i g ≤ U` and integer budgets `e i`
(`M_tot = ∑ i, e i`, `m = Fintype.card I`, `n = Fintype.card G`, `Δ = n * U ^ n`), the DPSV
primal-dual algorithm `M.dpsvProgram` evaluated with any valid max-flow oracle computes an exact
market equilibrium `(res.alloc, res.price)` in at most
`dpsvPhaseBound m n U M_tot = m * n * (Nat.log 2 (m * Δ ^ 4 * M_tot ^ 2) + 1) + n` phases and at
most `n + 2 * n ^ 2 * res.phases` max-flow oracle calls — yielding
`O(m * n ^ 3 * (log m + log n + n log U + log M_tot))` max-flow computations (and
`O(n ^ 4 * (log n + n log U + log M_tot))` when `m ≤ n`).

Note: this states the max-flow oracle query complexity in `Cslib.FreeM`, matching [Vazirani2007],
Theorem 5.22's count of max-flow computations rather than a machine-level bit-complexity runtime.
-/
theorem dpsvProgram_spec {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (hsup : ∀ g, M.supply g = 1)
    {u : I → G → ℕ} (hu : ∀ i g, M.utility i g = (u i g : ℝ))
    {U : ℕ} (hU : ∀ i g, u i g ≤ U)
    {e : I → ℕ} (he : ∀ i, M.budget i = (e i : ℝ))
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    let m := Fintype.card I
    let n := Fintype.card G
    let M_tot := ∑ i : I, e i
    let res := M.dpsvProgram.eval oracle
    M.IsEquilibrium res.alloc res.price ∧
      res.phases ≤ dpsvPhaseBound m n U M_tot ∧
      M.dpsvProgram.countQueries oracle ≤ n + 2 * n ^ 2 * res.phases := by
  classical
  intro m n M_tot res
  by_cases hG : (Finset.univ : Finset G).Nonempty
  · set g_any := hG.choose
    obtain ⟨i_any, -⟩ := hnd.good_desired g_any
    have hI : (Finset.univ : Finset I).Nonempty := ⟨i_any, Finset.mem_univ i_any⟩
    set Umax : ℕ := ⌈(Finset.univ ×ˢ Finset.univ).sup' (hI.product hG)
      (fun ig : I × G => M.utility ig.1 ig.2)⌉₊
    set Mtot : ℕ := ⌈∑ i : I, M.budget i⌉₊
    have hMtot_eq : Mtot = M_tot := by simp [Mtot, M_tot, he, ← Nat.cast_sum]
    have hu_le_Umax (i : I) (g : G) : u i g ≤ Umax := Nat.cast_le.1 <| by
      have h1 : M.utility i g ≤ (Finset.univ ×ˢ Finset.univ).sup' (hI.product hG)
          (fun ig : I × G => M.utility ig.1 ig.2) :=
        Finset.le_sup' (f := fun ig : I × G => M.utility ig.1 ig.2)
          (show (i, g) ∈ (Finset.univ : Finset I) ×ˢ (Finset.univ : Finset G) from
            Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_univ g⟩)
      exact (hu i g ▸ h1).trans (Nat.le_ceil _)
    have hUmax_le_U : Umax ≤ U :=
      Nat.ceil_le.2 <| Finset.sup'_le _ _ fun ig _ => hu ig.1 ig.2 ▸ Nat.cast_le.2 (hU ig.1 ig.2)
    have hbud_ge1 (i : I) : 1 ≤ M.budget i :=
      he i ▸ Nat.one_le_cast.2 (Nat.cast_pos.1 (he i ▸ hnd.budget_pos i))
    obtain ⟨hp0_pos, -, -, -, hinv0⟩ := dpsvInitPrice_spec hnd hsup hbud_ge1
    obtain ⟨-, hbal0, hq0⟩ :=
      balancedFlowProgram_spec (M := M) (p := M.dpsvInitPrice) (fun g => (hp0_pos g).le)
        hinv0 horacle
    set f0 := (M.balancedFlowProgram M.dpsvInitPrice).eval oracle
    set Δm : ℕ := n * Umax ^ n
    set K : ℕ := Nat.log 2 (m * Δm ^ 4 * Mtot ^ 2) + 1
    set T1 : ℕ := m * n * K
    have hprog_eq : M.dpsvProgram = (do
        let f0' ← M.balancedFlowProgram M.dpsvInitPrice
        dpsvLoop M (T1 + n) M.dpsvInitPrice f0') := by
      simp only [dpsvProgram, hG, hI, ↓reduceDIte]; rfl
    have hbound_mono : dpsvPhaseBound m n Umax Mtot ≤ dpsvPhaseBound m n U M_tot := by
      rw [hMtot_eq, dpsvPhaseBound, dpsvPhaseBound]
      gcongr
    dsimp only [res]
    rw [hprog_eq, FreeM.eval_bind, FreeM.countQueries_bind]
    rcases dpsvLoop_decay hnd horacle T1 n M.dpsvInitPrice f0 hp0_pos hinv0 hbal0 with
        ⟨heq, hph, hq⟩ | ⟨p1, f1, hp1, hinv1, hbal1, hnorm1, hres1, hq1⟩
    · exact ⟨heq, (hph.trans (Nat.le_add_right T1 n)).trans hbound_mono,
        by dsimp only [n, f0] at *; omega⟩
    · have hm_pos : 1 ≤ m := Finset.card_pos.2 hI
      have hn_pos : 1 ≤ n := Finset.card_pos.2 hG
      have hUmax_pos : 1 ≤ Umax :=
        let ⟨i₀, hi₀⟩ := hnd.good_desired g_any
        (Nat.succ_le_of_lt (Nat.cast_pos.1 (hu i₀ g_any ▸ hi₀))).trans (hu_le_Umax i₀ g_any)
      have hΔm_pos : 1 ≤ Δm := Nat.mul_pos hn_pos (Nat.pow_pos hUmax_pos)
      have hMtot_pos : 1 ≤ Mtot := hMtot_eq ▸
        (Nat.succ_le_of_lt (Nat.cast_pos.1 (he i_any ▸ hnd.budget_pos i_any))).trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_any))
      have hnorm0_le : M.surplusSqNorm f0 ≤ (Mtot : ℝ) ^ 2 := calc
        M.surplusSqNorm f0 ≤ ∑ i : I, (M.budget i) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hnn := hbal0.1.surplus_nonneg i
          have hle : M.surplus f0 i ≤ M.budget i :=
            sub_le_self _ (Finset.sum_nonneg fun g _ => hbal0.1.1 g i)
          nlinarith only [hnn, hle]
        _ ≤ (∑ i : I, M.budget i) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => M.budget_nonneg i
        _ = (Mtot : ℝ) ^ 2 := by rw [hMtot_eq]; simp [M_tot, he]
      have hmn_r : (1 : ℝ) ≤ (m : ℝ) * n := by cast_nlinarith only [hm_pos, hn_pos]
      have hbase_nn : 0 ≤ 1 - 1 / ((m : ℝ) * n) :=
        sub_nonneg.2 ((div_le_one (by positivity)).2 hmn_r)
      have hblock : (1 - 1 / ((m : ℝ) * n)) ^ (m * n) ≤ 1 / 2 := by
        have h1 := Real.one_sub_pow_le_one_div_one_add_mul (by positivity)
          ((div_le_one (by positivity)).2 hmn_r) (m * n)
        have hmul : ((m * n : ℕ) : ℝ) * (1 / ((m : ℝ) * n)) = 1 := by push_cast; field_simp
        linarith [hmul ▸ h1]
      have hnorm1_lt : M.surplusSqNorm f1 < 1 / ((m : ℝ) * (Δm : ℝ) ^ 4) := calc
        M.surplusSqNorm f1 ≤ ((1 - 1 / ((m : ℝ) * n)) ^ (m * n)) ^ K * (Mtot : ℝ) ^ 2 := by
          rw [← pow_mul]
          exact hnorm1.trans (mul_le_mul_of_nonneg_left hnorm0_le (pow_nonneg hbase_nn _))
        _ ≤ (1 / 2 : ℝ) ^ K * (Mtot : ℝ) ^ 2 := by gcongr
        _ = 1 / (2 : ℝ) ^ K * (Mtot : ℝ) ^ 2 := by rw [one_div_pow]
        _ < 1 / ((m * Δm ^ 4 * Mtot ^ 2 : ℕ) : ℝ) * (Mtot : ℝ) ^ 2 := by
            gcongr; exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        _ = 1 / ((m : ℝ) * (Δm : ℝ) ^ 4) := by push_cast; field_simp
      have hgap_p1 : (∑ i : I, M.budget i) - ∑ g : G, p1 g < 1 / (Δm : ℝ) ^ 2 := by
        have hsum_eq := sum_surplus_eq (fun g => (hp1 g).le) hinv1
          (hbal1.isMaxEqualityFlow fun g => (hp1 g).le)
        simp only [hsup, mul_one] at hsum_eq
        have hcs : (∑ i : I, M.surplus f1 i) ^ 2 < (1 / (Δm : ℝ) ^ 2) ^ 2 := calc
          (∑ i : I, M.surplus f1 i) ^ 2 ≤ (m : ℝ) * M.surplusSqNorm f1 := by
            simpa [m, surplusSqNorm] using
              sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := M.surplus f1)
          _ < (m : ℝ) * (1 / ((m : ℝ) * (Δm : ℝ) ^ 4)) := by gcongr
          _ = (1 / (Δm : ℝ) ^ 2) ^ 2 := by field_simp
        nlinarith only [hsum_eq, hcs,
          Finset.sum_nonneg (s := Finset.univ) fun i _ => hbal1.1.surplus_nonneg i,
          show (0 : ℝ) < 1 / (Δm : ℝ) ^ 2 by positivity]
      obtain ⟨hend_eq, hend_ph, hend_q⟩ :=
        dpsvLoop_endgame hnd hsup hu hu_le_Umax he horacle hgap_p1 n ∅ p1 f1
          hp1 (fun _ => le_rfl) hinv1 hbal1 (fun _ h => absurd h (Finset.notMem_empty _))
          (by simp [n])
      rw [hres1]
      dsimp only
      simp only [Finset.card_empty, Nat.sub_zero] at hend_ph
      exact ⟨hend_eq, (show _ + T1 ≤ T1 + n by omega).trans hbound_mono,
        by dsimp only [n, f0] at *; nlinarith only [hq0, hq1, hend_q]⟩
  · have : IsEmpty G := ⟨fun g => hG ⟨g, Finset.mem_univ g⟩⟩
    have : IsEmpty I := ⟨fun i => let ⟨g, _⟩ := hnd.buyer_nonsatiated i; isEmptyElim g⟩
    rw [show res = ⟨0, 0, 0⟩ by simp [res, dpsvProgram],
      show M.dpsvProgram.countQueries oracle = 0 by simp [dpsvProgram]]
    exact ⟨(isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired).2
      ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, Nat.zero_le _, by simp⟩

end MainAlgorithm

end Cslib.GameTheory.Market.LinearFisherMarket
