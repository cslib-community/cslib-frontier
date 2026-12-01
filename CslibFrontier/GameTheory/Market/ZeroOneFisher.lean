/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.BalancedFlow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A max-flow query bound for 0/1 linear Fisher markets

This module gives a max-flow oracle program for linear Fisher markets with `0/1` utilities
(`∀ i g, M.utility i g = 0 ∨ M.utility i g = 1`). If the market is non-degenerate
(`M.IsNonDegenerate`: positive budgets and supplies, every buyer desires some good and every good is
desired by some buyer) and the oracle answers every query on nonnegative capacities with a maximum
flow (`IsValidMaxFlowOracle`), then the program computes an exact equilibrium with at most
`n (n + 1) / 2 + 1 = O(n²)` max-flow queries (`n = |G|`), independently of buyer budgets and good
supplies. It is a step towards Exercise 5.1 of [Vazirani2007] (Chapter 5, p. 133), which asks for a
strongly polynomial algorithm, and does not prove that running-time claim: a `FreeM` program is
charged only for its queries, so its real arithmetic and other work are not bounded here. The
running time remains open under #7789.

## Algorithm

Unlike the general linear DPSV algorithm (`CslibFrontier.GameTheory.Market.DPSVAlgorithm`,
Theorem 5.22), which depends logarithmically on `M = ∑ e_i` and `U = max u_{i g}`, under `0/1`
utilities every buyer's bang-per-buck on a desired good `g` is simply `1 / p_g`, so buyers always
prefer their cheapest desired goods. Raising prices uniformly on the remaining active goods `A ⊆ G`
above the previously frozen price threshold `prevPrice` decouples frozen buyers (who desire at least
one frozen good in `G \ A` priced `≤ prevPrice`) from active buyers (`activeBuyers A`). Each round
invokes `LinearFisherMarket.findTightSetProgram` (`CslibFrontier.GameTheory.Market.BalancedFlow`,
Lemma 5.11) on `A` at auxiliary prices `p_cur g = if g ∈ A then prevPrice + 1 else p g` to find
the exact minimum tight ratio `x*` and maximal tight set `S* ⊆ A` in at most `|A|` max-flow oracle
calls, freezes `p g := x* * (prevPrice + 1) > prevPrice` on `S*`, and removes `S*` from `A`.
Because `|A|` strictly shrinks by `|S*| ≥ 1` in every round, all goods freeze in at most `n` rounds
and at most `n (n + 1) / 2` max-flow calls; one final max-flow call on `M.equalityNetwork p*`
recovers an exact equilibrium allocation by Lemma 5.2 (`isEquilibrium_of_isMaxRealFlow`).

## Main definitions

* `Cslib.GameTheory.Market.LinearFisherMarket.IsZeroOneUtilities`: predicate `∀ i g, M.utility i g
  = 0 ∨ M.utility i g = 1`.
* `Cslib.GameTheory.Market.LinearFisherMarket.ZeroOneResult`: equilibrium allocation, equilibrium
  price vector, and number of peeling rounds executed.
* `Cslib.GameTheory.Market.LinearFisherMarket.zeroOneFisherProgram`: tight-set
  peeling program in `Cslib.FreeM (MaxFlowQuery I G)` for `0/1` linear Fisher markets.

## Main results

* `Cslib.GameTheory.Market.LinearFisherMarket.zeroOneFisherProgram_spec`: a step towards
  Exercise 5.1 ([Vazirani2007], p. 133), not its running-time claim: for every non-degenerate `0/1`
  linear Fisher market (with arbitrary positive real budgets and supplies) and every valid max-flow
  oracle `oracle`, `zeroOneFisherProgram` computes an exact market equilibrium in at most
  `Fintype.card G` peeling rounds and at most `Fintype.card G * (Fintype.card G + 1) / 2 + 1`
  max-flow queries.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Finset Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut
open Cslib (FreeM)

universe u

section ZeroOne

variable {I G : Type u}

/-- A linear Fisher market has **`0/1` utilities** ([Vazirani2007], Exercise 5.1, p. 133) if every
marginal utility `M.utility i g` is either `0` or `1`. -/
@[expose] def IsZeroOneUtilities (M : LinearFisherMarket I G) : Prop :=
  ∀ (i : I) (g : G), M.utility i g = 0 ∨ M.utility i g = 1

/-- Output of the `0/1` linear Fisher market program `zeroOneFisherProgram`. -/
structure ZeroOneResult (I G : Type u) where
  /-- Exact equilibrium allocation. -/
  allocation : I → G → ℝ
  /-- Exact equilibrium price vector. -/
  price : G → ℝ
  /-- Number of tight-set peeling rounds executed. -/
  rounds : ℕ

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Auxiliary price vector setting active goods `g ∈ A` to `prevPrice + 1` while keeping frozen
goods `g ∉ A` at their frozen prices `p g`. -/
private def auxPrice (A : Finset G) (p : G → ℝ) (prevPrice : ℝ) (g : G) : ℝ :=
  if g ∈ A then prevPrice + 1 else p g

/-- Buyers who desire (with utility `1`) at least one good of `S`. -/
private noncomputable def desirers (M : LinearFisherMarket I G) (S : Finset G) : Finset I :=
  open scoped Classical in
  Finset.univ.filter fun i => ∃ g ∈ S, M.utility i g = 1

/-- Peeling loop for `0/1` linear Fisher markets: while active goods `A` remain, invoke
`findTightSetProgram` on `A` at `auxPrice A p prevPrice`, freeze `S*` at `x* * (prevPrice + 1)`,
and remove `S*` from `A`. -/
private noncomputable def zeroOnePriceLoop (M : LinearFisherMarket I G) :
    ℕ → Finset G → (G → ℝ) → ℝ → FreeM (MaxFlowQuery I G) ((G → ℝ) × ℕ)
  | 0, _, p, _ => pure (p, 0)
  | fuel + 1, A, p, prevPrice =>
      if A = ∅ then pure (p, 0)
      else do
        let pCur := auxPrice A p prevPrice
        let res ← M.findTightSetProgram pCur A
        let newPrice := res.1 * (prevPrice + 1)
        let p' := fun g => if g ∈ res.2 then newPrice else p g
        let tail ← zeroOnePriceLoop M fuel (A \ res.2) p' newPrice
        pure (tail.1, tail.2 + 1)

/-- Tight-set peeling program for `0/1` linear Fisher markets (after [Vazirani2007], Exercise 5.1,
p. 133): iteratively peels tight subsets of goods via `findTightSetProgram` in at most `|G|` rounds
and `|G| (|G| + 1) / 2` max-flow oracle calls, then runs one final max-flow call on
`M.equalityNetwork p*` to compute an exact equilibrium allocation. -/
noncomputable def zeroOneFisherProgram (M : LinearFisherMarket I G) :
    FreeM (MaxFlowQuery I G) (ZeroOneResult I G) := do
  let pr ← zeroOnePriceLoop M (Fintype.card G) Finset.univ (fun _ => 0) 0
  let pStar := pr.1
  let F ← FreeM.lift (MaxFlowQuery.maxFlow (M.equalityNetwork pStar))
  pure { allocation := moneyFlowToAlloc (ofRealFlow F) pStar, price := pStar, rounds := pr.2 }

/-- Loop invariant maintained across peeling rounds of `zeroOnePriceLoop`: frozen goods `g ∉ A` are
priced at most `prevPrice` and clear exactly against the buyers desiring them, and every nonempty
set of active goods is over-demanded at price `prevPrice` by the remaining buyers. -/
private structure ZeroOneInv (M : LinearFisherMarket I G) (A : Finset G) (p : G → ℝ)
    (prevPrice : ℝ) : Prop where
  prev_nonneg : 0 ≤ prevPrice
  frozen_price : ∀ g ∉ A, 0 < p g ∧ p g ≤ prevPrice
  frozen_clear : M.goodValue p (Finset.univ \ A) = M.budgetSum (desirers M (Finset.univ \ A))
  frozen_inv : ∀ S ⊆ Finset.univ \ A,
    M.goodValue p S ≤ M.budgetSum (M.buyerNeighborhood (auxPrice A p prevPrice) S)
  active_gap : ∀ S ⊆ A, S.Nonempty →
    prevPrice * (∑ g ∈ S, M.supply g) <
      M.budgetSum (desirers M S \ desirers M (Finset.univ \ A))

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
private theorem mem_desirers {M : LinearFisherMarket I G} {S : Finset G} {i : I} :
    i ∈ desirers M S ↔ ∃ g ∈ S, M.utility i g = 1 := by
  simp [desirers]

omit [Fintype G] in
private theorem desirers_union (M : LinearFisherMarket I G) (S T : Finset G) :
    desirers M (S ∪ T) = desirers M S ∪ desirers M T := by
  ext i
  simp only [mem_desirers, Finset.mem_union, or_and_right, exists_or]

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
/-- In a `0/1` non-degenerate market, any positive utility equals `1`. -/
private theorem utility_eq_one_of_pos {M : LinearFisherMarket I G} (h01 : M.IsZeroOneUtilities)
    {i : I} {g : G} (hpos : 0 < M.utility i g) : M.utility i g = 1 :=
  (h01 i g).resolve_left hpos.ne'

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
/-- Under `0/1` utilities and positive prices `q`, a buyer's equality edges into `S` are exactly
its edges to goods of `S` that are among the cheapest goods it desires. -/
private theorem mem_buyerNeighborhood_iff {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities) {q : G → ℝ} (hq : ∀ g, 0 < q g)
    {S : Finset G} {i : I} :
    i ∈ M.buyerNeighborhood q S ↔
      ∃ g ∈ S, M.utility i g = 1 ∧ ∀ g', M.utility i g' = 1 → q g ≤ q g' := by
  simp only [mem_buyerNeighborhood, IsEqualityEdge, bangPerBuck_eq]
  refine exists_congr fun g => and_congr_right fun _ => ⟨fun h => ?_, fun h g' => ?_⟩
  · have hu : M.utility i g = 1 := (h01 i g).resolve_left fun h0 => by
      obtain ⟨g₁, hg₁⟩ := hnd.buyer_nonsatiated i
      have h₁ := h g₁
      rw [h0, zero_div] at h₁
      exact (div_pos hg₁ (hq g₁)).not_ge h₁
    refine ⟨hu, fun g' hu' => ?_⟩
    have h' := h g'
    rwa [hu, hu', one_div_le_one_div (hq g') (hq g)] at h'
  · obtain ⟨hu, hmin⟩ := h
    rcases h01 i g' with h0 | h1
    · rw [h0, hu, zero_div]
      exact (one_div_pos.2 (hq g)).le
    · rw [h1, hu]
      exact one_div_le_one_div_of_le (hq g) (hmin g' h1)

/-- Under `ZeroOneInv`, prices agreeing with `p` on frozen goods and exceeding `prevPrice` on active
goods are positive. -/
private theorem pos_of_frozen_agree {M : LinearFisherMarket I G} {A : Finset G} {p q : G → ℝ}
    {prevPrice : ℝ} (hinv : ZeroOneInv M A p prevPrice) (hq : ∀ g ∉ A, q g = p g)
    (hgt : ∀ g ∈ A, prevPrice < q g) (g : G) : 0 < q g := by
  by_cases hg : g ∈ A
  · linarith [hgt g hg, hinv.prev_nonneg]
  · rw [hq g hg]
    exact (hinv.frozen_price g hg).1

omit [Fintype I] [Fintype G] [DecidableEq I] in
private theorem auxPrice_gt {A : Finset G} {p : G → ℝ} {prevPrice : ℝ} {g : G} (hg : g ∈ A) :
    prevPrice < auxPrice A p prevPrice g := by
  rw [auxPrice, ite_eq_left hg]
  exact lt_add_one prevPrice

/-- Under `ZeroOneInv`, for any active subset `S ⊆ A`, `buyerNeighborhood (auxPrice A p prevPrice)`
on `S` is precisely the set of buyers desiring some good in `S` but no frozen good. -/
private theorem buyerNeighborhood_auxPrice_active {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {A : Finset G} {p : G → ℝ} {prevPrice : ℝ} (hinv : ZeroOneInv M A p prevPrice)
    {S : Finset G} (hSA : S ⊆ A) :
    M.buyerNeighborhood (auxPrice A p prevPrice) S =
      desirers M S \ desirers M (Finset.univ \ A) := by
  ext i
  simp only [mem_buyerNeighborhood_iff hnd h01
      (pos_of_frozen_agree (q := auxPrice A p prevPrice) hinv (fun _ hg => ite_eq_right hg)
        fun _ => auxPrice_gt),
    Finset.mem_sdiff, mem_desirers, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hgS, hu, hmin⟩
    refine ⟨⟨g, hgS, hu⟩, fun ⟨g₀, hg₀A, hu₀⟩ => ?_⟩
    have h₀ := hmin g₀ hu₀
    rw [auxPrice, ite_eq_left (hSA hgS), auxPrice, ite_eq_right hg₀A] at h₀
    linarith [(hinv.frozen_price g₀ hg₀A).2]
  · rintro ⟨⟨g, hgS, hu⟩, hnf⟩
    refine ⟨g, hgS, hu, fun g' hu' => ?_⟩
    have hg'A : g' ∈ A := by_contra fun h => hnf ⟨g', h, hu'⟩
    simp [auxPrice, hSA hgS, hg'A]

/-- Under `ZeroOneInv`, for any frozen subset `S ⊆ univ \ A`, `buyerNeighborhood` at `auxPrice`
consists solely of buyers desiring frozen goods, and remains unchanged if prices on `A` are modified
to values strictly above `prevPrice`. -/
private theorem buyerNeighborhood_frozen_eq {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {A : Finset G} {p p' : G → ℝ} {prevPrice : ℝ} (hinv : ZeroOneInv M A p prevPrice)
    (hagree : ∀ g ∉ A, p' g = p g) (hgt : ∀ g ∈ A, prevPrice < p' g)
    {S : Finset G} (hSf : S ⊆ Finset.univ \ A) :
    M.buyerNeighborhood p' S = M.buyerNeighborhood (auxPrice A p prevPrice) S ∧
      M.buyerNeighborhood p' S ⊆ desirers M (Finset.univ \ A) := by
  have hmem_iff : ∀ q : G → ℝ, (∀ g ∉ A, q g = p g) → (∀ g ∈ A, prevPrice < q g) → ∀ i,
      i ∈ M.buyerNeighborhood q S ↔
        ∃ g ∈ S, M.utility i g = 1 ∧ ∀ g' ∉ A, M.utility i g' = 1 → p g ≤ p g' := by
    intro q hq hqgt i
    rw [mem_buyerNeighborhood_iff hnd h01 (pos_of_frozen_agree hinv hq hqgt)]
    refine exists_congr fun g => and_congr_right fun hgS => and_congr_right fun _ => ?_
    have hgA : g ∉ A := (Finset.mem_sdiff.1 (hSf hgS)).2
    rw [hq g hgA]
    refine ⟨fun h g' hg'A hu' => hq g' hg'A ▸ h g' hu', fun h g' hu' => ?_⟩
    by_cases hg'A : g' ∈ A
    · exact (hinv.frozen_price g hgA).2.trans (hqgt g' hg'A).le
    · exact hq g' hg'A ▸ h g' hg'A hu'
  refine ⟨Finset.ext fun i => (hmem_iff p' hagree hgt i).trans
    (hmem_iff _ (fun _ hg => ite_eq_right hg) (fun _ => auxPrice_gt) i).symm, fun i hi => ?_⟩
  obtain ⟨g, hgS, hu, -⟩ := (hmem_iff p' hagree hgt i).1 hi
  exact mem_desirers.2 ⟨g, hSf hgS, hu⟩

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
private theorem goodValue_eq_mul_of_eqOn {M : LinearFisherMarket I G} {q : G → ℝ} {c : ℝ}
    {S : Finset G} (h : ∀ g ∈ S, q g = c) : M.goodValue q S = c * ∑ g ∈ S, M.supply g := by
  rw [goodValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g hg => by rw [h g hg]

private theorem zeroOneInv_empty {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {p : G → ℝ} {prevPrice : ℝ} (hinv : ZeroOneInv M ∅ p prevPrice) :
    (∀ g, 0 < p g) ∧ M.goodValue p Finset.univ = M.budgetSum Finset.univ ∧
      M.SatisfiesInvariant p := by
  have hp_pos : ∀ g, 0 < p g := fun g => (hinv.frozen_price g (by simp)).1
  have haux_eq : auxPrice ∅ p prevPrice = p := by funext g; simp [auxPrice]
  have hfb : desirers M Finset.univ = Finset.univ :=
    Finset.eq_univ_of_forall fun i => by
      obtain ⟨g, hg⟩ := hnd.buyer_nonsatiated i
      exact mem_desirers.2 ⟨g, Finset.mem_univ g, utility_eq_one_of_pos h01 hg⟩
  refine ⟨hp_pos, by simpa [hfb] using hinv.frozen_clear, ?_⟩
  rw [satisfiesInvariant_iff (fun g => (hp_pos g).le)]
  intro S
  simpa [haux_eq] using hinv.frozen_inv S (by simp)

private theorem zeroOnePriceLoop_empty (M : LinearFisherMarket I G) (fuel : ℕ) (p : G → ℝ)
    (prevPrice : ℝ) : zeroOnePriceLoop M fuel ∅ p prevPrice = pure (p, 0) := by
  cases fuel <;> simp [zeroOnePriceLoop]

private theorem zeroOnePriceLoop_spec {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    ∀ (fuel : ℕ) (A : Finset G) (p : G → ℝ) (prevPrice : ℝ)
      (_hinv : ZeroOneInv M A p prevPrice) (_hcard : A.card ≤ fuel),
      let res := (zeroOnePriceLoop M fuel A p prevPrice).eval oracle
      (∀ g, 0 < res.1 g) ∧
      M.goodValue res.1 Finset.univ = M.budgetSum Finset.univ ∧
      M.SatisfiesInvariant res.1 ∧
      res.2 ≤ A.card ∧
      (zeroOnePriceLoop M fuel A p prevPrice).countQueries oracle ≤
        A.card * (A.card + 1) / 2 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro A p prevPrice hinv hcard
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    obtain ⟨hp_pos, hclear, hsat⟩ := zeroOneInv_empty hnd h01 hinv
    rw [zeroOnePriceLoop_empty]
    exact ⟨hp_pos, hclear, hsat, le_rfl, Nat.zero_le _⟩
  | succ fuel ih =>
    intro A p prevPrice hinv hcard
    rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · obtain ⟨hp_pos, hclear, hsat⟩ := zeroOneInv_empty hnd h01 hinv
      rw [zeroOnePriceLoop_empty]
      exact ⟨hp_pos, hclear, hsat, le_rfl, Nat.zero_le _⟩
    set pCur := auxPrice A p prevPrice with hpCur
    have hprev1_pos : 0 < prevPrice + 1 := by linarith [hinv.prev_nonneg]
    have hpCur_pos : ∀ g ∈ A, 0 < pCur g * M.supply g := fun g hg => by
      rw [hpCur, auxPrice, ite_eq_left hg]
      exact mul_pos hprev1_pos (hnd.supply_pos g)
    obtain ⟨hft_eval, hft_q⟩ := findTightSetProgram_spec hA_ne hpCur_pos horacle
    set xRatio := M.minTightRatio pCur A hA_ne
    set SStar := M.tightSetAtMinRatio pCur A hA_ne
    obtain ⟨hS_sub, hS_ne, hS_tight, hS_max⟩ := tightSetAtMinRatio_spec hA_ne hpCur_pos
    set newPrice := xRatio * (prevPrice + 1) with hnew
    set A' := A \ SStar
    set p' : G → ℝ := fun g => if g ∈ SStar then newPrice else p g
    set F := desirers M (Finset.univ \ A)
    have hF : ∀ S ⊆ A, M.buyerNeighborhood pCur S = desirers M S \ F :=
      fun _ => buyerNeighborhood_auxPrice_active hnd h01 hinv
    have hgv_pCur : ∀ S ⊆ A, M.goodValue pCur S = (prevPrice + 1) * ∑ g ∈ S, M.supply g :=
      fun S hSA => goodValue_eq_mul_of_eqOn fun g hg => ite_eq_left (hSA hg)
    have hgv_p' : ∀ S ⊆ SStar, M.goodValue p' S = xRatio * M.goodValue pCur S := fun S hS => by
      rw [goodValue_eq_mul_of_eqOn fun g hg => ite_eq_left (hS hg), hgv_pCur _ (hS.trans hS_sub),
        hnew, mul_assoc]
    -- The tight set `S*` clears at `newPrice` against the remaining buyers desiring it.
    have hS_clear : newPrice * ∑ g ∈ SStar, M.supply g = M.budgetSum (desirers M SStar \ F) := by
      rw [← hF _ hS_sub, ← hS_tight, hgv_pCur _ hS_sub, hnew, mul_assoc]
    have hprev_lt_new : prevPrice < newPrice :=
      lt_of_mul_lt_mul_right ((hinv.active_gap SStar hS_sub hS_ne).trans_eq hS_clear.symm)
        (Finset.sum_nonneg fun g _ => M.supply_nonneg g)
    have hnew_pos : 0 < newPrice := hinv.prev_nonneg.trans_lt hprev_lt_new
    have hdisj_fS : Disjoint (Finset.univ \ A) SStar :=
      Finset.disjoint_left.2 fun g hg hgS => (Finset.mem_sdiff.1 hg).2 (hS_sub hgS)
    have hfrozen' : Finset.univ \ A' = (Finset.univ \ A) ∪ SStar := by
      ext g
      by_cases hgS : g ∈ SStar
      · simp [A', hgS, hS_sub hgS]
      · simp [A', hgS]
    have hF' : desirers M (Finset.univ \ A') = F ∪ desirers M SStar := by
      rw [hfrozen', desirers_union]
    -- The next auxiliary prices `pCur'` agree with `p` off `A` and are at least `newPrice` on `A`.
    set pCur' := auxPrice A' p' newPrice
    have hpCur' : ∀ g, pCur' g = if g ∈ A then (if g ∈ SStar then newPrice else newPrice + 1)
        else p g := by
      intro g
      by_cases hgS : g ∈ SStar
      · simp [pCur', auxPrice, p', A', hgS, hS_sub hgS]
      · by_cases hgA : g ∈ A <;> simp [pCur', auxPrice, p', A', hgS, hgA]
    have hpCur'_agree : ∀ g ∉ A, pCur' g = p g := fun g hg => by rw [hpCur', ite_eq_right hg]
    have hpCur'_ge : ∀ g ∈ A, newPrice ≤ pCur' g := fun g hg => by
      rw [hpCur', ite_eq_left hg]
      split_ifs <;> linarith
    have hpCur'_gt : ∀ g ∈ A, prevPrice < pCur' g := fun g hg =>
      hprev_lt_new.trans_le (hpCur'_ge g hg)
    have hinv' : ZeroOneInv M A' p' newPrice := by
      refine ⟨hnew_pos.le, fun g hgA' => ?_, ?_, fun S hSf' => ?_, fun S hSA' hSne => ?_⟩
      · by_cases hgS : g ∈ SStar
        · simp [p', hgS, hnew_pos]
        · have hgA : g ∉ A := fun h => hgA' (Finset.mem_sdiff.2 ⟨h, hgS⟩)
          simp only [p', hgS, ↓reduceIte]
          exact ⟨(hinv.frozen_price g hgA).1, (hinv.frozen_price g hgA).2.trans hprev_lt_new.le⟩
      · have h1 : M.goodValue p' (Finset.univ \ A) = M.goodValue p (Finset.univ \ A) :=
          Finset.sum_congr rfl fun g hg => by simp [p', Finset.disjoint_left.1 hdisj_fS hg]
        rw [hF', ← Finset.union_sdiff_self_eq_union, budgetSum,
          Finset.sum_union Finset.disjoint_sdiff, hfrozen', goodValue, Finset.sum_union hdisj_fS,
          ← goodValue, ← goodValue, h1, hinv.frozen_clear, hgv_p' _ subset_rfl, hS_tight,
          hF _ hS_sub]
        rfl
      · -- Split `S` into its part `S ∩ S*` frozen this round and its part `S \ S*` frozen before.
        have hS₁ : S \ SStar ⊆ Finset.univ \ A := fun g hg => by
          obtain ⟨hgS, hgS'⟩ := Finset.mem_sdiff.1 hg
          exact (Finset.mem_union.1 (hfrozen' ▸ hSf' hgS)).resolve_right hgS'
        have hS₂ : S ∩ SStar ⊆ A := Finset.inter_subset_right.trans hS_sub
        obtain ⟨hnb1_eq, hnb1_sub⟩ :=
          buyerNeighborhood_frozen_eq hnd h01 hinv hpCur'_agree hpCur'_gt hS₁
        have hnb2 : M.buyerNeighborhood pCur (S ∩ SStar) ⊆
            M.buyerNeighborhood pCur' (S ∩ SStar) := fun i hi => by
          rw [hF _ hS₂, Finset.mem_sdiff, mem_desirers] at hi
          obtain ⟨⟨g, hg, hu⟩, hnf⟩ := hi
          rw [mem_buyerNeighborhood_iff hnd h01 (pos_of_frozen_agree hinv hpCur'_agree hpCur'_gt)]
          refine ⟨g, hg, hu, fun g' hu' => ?_⟩
          have hg'A : g' ∈ A := by_contra fun h => hnf (mem_desirers.2 ⟨g', by simpa, hu'⟩)
          have hgS := (Finset.mem_inter.1 hg).2
          rw [hpCur', ite_eq_left (hS_sub hgS), ite_eq_left hgS]
          exact hpCur'_ge g' hg'A
        have hdisj : Disjoint (M.buyerNeighborhood pCur (S ∩ SStar))
            (M.buyerNeighborhood pCur' (S \ SStar)) := by
          rw [hF _ hS₂]
          exact Finset.sdiff_disjoint.mono_right hnb1_sub
        have hmono : ∀ T ⊆ S, M.buyerNeighborhood pCur' T ⊆ M.buyerNeighborhood pCur' S :=
          fun T hT i hi => by
            obtain ⟨g, hg, hE⟩ := mem_buyerNeighborhood.1 hi
            exact mem_buyerNeighborhood.2 ⟨g, hT hg, hE⟩
        calc M.goodValue p' S
            = M.goodValue p' (S ∩ SStar) + M.goodValue p' (S \ SStar) :=
              (Finset.sum_inter_add_sum_sdiff S SStar _).symm
          _ ≤ M.budgetSum (M.buyerNeighborhood pCur (S ∩ SStar)) +
                M.budgetSum (M.buyerNeighborhood pCur' (S \ SStar)) := by
              gcongr ?_ + ?_
              · rw [hgv_p' _ Finset.inter_subset_right]
                exact minTightRatio_mul_goodValue_le hA_ne hpCur_pos hS₂
              · have heq_gv : M.goodValue p' (S \ SStar) = M.goodValue p (S \ SStar) :=
                  Finset.sum_congr rfl fun g hg => by simp [p', (Finset.mem_sdiff.1 hg).2]
                rw [heq_gv, hnb1_eq]
                exact hinv.frozen_inv _ hS₁
          _ = M.budgetSum (M.buyerNeighborhood pCur (S ∩ SStar) ∪
                M.buyerNeighborhood pCur' (S \ SStar)) := (Finset.sum_union hdisj).symm
          _ ≤ M.budgetSum (M.buyerNeighborhood pCur' S) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.union_subset (hnb2.trans (hmono _ Finset.inter_subset_left))
                  (hmono _ Finset.sdiff_subset))
                fun i _ _ => M.budget_nonneg i
      · -- `S* ∪ S` is not tight at `x*`, so `S` is over-demanded at `newPrice`.
        have hSA : S ⊆ A := hSA'.trans Finset.sdiff_subset
        have hdisj_SS : Disjoint SStar S :=
          Finset.disjoint_right.2 fun g hg => (Finset.mem_sdiff.1 (hSA' hg)).2
        have hU_sub : SStar ∪ S ⊆ A := Finset.union_subset hS_sub hSA
        have hlt_U : xRatio * M.goodValue pCur (SStar ∪ S) <
            M.budgetSum (M.buyerNeighborhood pCur (SStar ∪ S)) :=
          (minTightRatio_mul_goodValue_le hA_ne hpCur_pos hU_sub).lt_of_ne fun heq => by
            obtain ⟨g, hg⟩ := hSne
            exact Finset.disjoint_right.1 hdisj_SS hg
              (hS_max _ hU_sub heq (Finset.mem_union_right _ hg))
        have hsplit : M.buyerNeighborhood pCur (SStar ∪ S) =
            (desirers M SStar \ F) ∪ (desirers M S \ (F ∪ desirers M SStar)) := by
          rw [hF _ hU_sub, desirers_union]
          ext i
          simp only [Finset.mem_union, Finset.mem_sdiff]
          tauto
        have hdisj : Disjoint (desirers M SStar \ F) (desirers M S \ (F ∪ desirers M SStar)) :=
          Finset.disjoint_left.2 fun i h1 h2 =>
            (Finset.mem_sdiff.1 h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.1 h1).1)
        rw [hsplit, budgetSum, Finset.sum_union hdisj, ← budgetSum, ← budgetSum, ← hS_clear,
          hgv_pCur _ hU_sub, Finset.sum_union hdisj_SS] at hlt_U
        rw [hF']
        linear_combination hlt_U
    have hcard_lt : A'.card < A.card := Finset.card_lt_card (Finset.sdiff_ssubset hS_sub hS_ne)
    obtain ⟨hp_pos, hclear, hsat, hrounds, hq_tail⟩ := ih A' p' newPrice hinv' (by omega)
    have htri : A.card + A'.card * (A'.card + 1) / 2 ≤ A.card * (A.card + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      have := Nat.div_mul_le_self (A'.card * (A'.card + 1)) 2
      nlinarith
    simp only [zeroOnePriceLoop, Finset.ne_empty_iff_nonempty.2 hA_ne, ↓reduceIte,
      FreeM.eval_bind, FreeM.countQueries_bind, FreeM.eval_pure, FreeM.countQueries_pure, ← hpCur,
      hft_eval]
    exact ⟨hp_pos, hclear, hsat, hrounds.trans_lt hcard_lt,
      (Nat.add_le_add hft_q hq_tail).trans htri⟩

/-- Step towards Exercise 5.1 of [Vazirani2007] (Chapter 5, p. 133), not its running-time claim: a
bound on the max-flow queries of one program. For every non-degenerate `0/1` linear Fisher market
`M` (with arbitrary positive real budgets and supplies) and any valid max-flow oracle `oracle`,
`M.zeroOneFisherProgram` computes an exact market equilibrium in at most `|G|` peeling rounds and at
most `|G| (|G| + 1) / 2 + 1 = O(|G|²)` max-flow queries. Only queries are counted; arithmetic and
other work are not, and the running time remains open under #7789. -/
theorem zeroOneFisherProgram_spec {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    let res := M.zeroOneFisherProgram.eval oracle
    M.IsEquilibrium res.allocation res.price ∧
    res.rounds ≤ Fintype.card G ∧
    M.zeroOneFisherProgram.countQueries oracle ≤
      Fintype.card G * (Fintype.card G + 1) / 2 + 1 := by
  classical
  have hinit : ZeroOneInv M Finset.univ (fun _ => 0) 0 := by
    refine ⟨le_rfl, fun _ h => absurd (Finset.mem_univ _) h,
      by simp [goodValue, budgetSum, desirers], fun S _ => ?_, fun S _ ⟨g₀, hg₀⟩ => ?_⟩
    · simp only [goodValue, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun i _ => M.budget_nonneg i
    · obtain ⟨i₀, hi₀⟩ := hnd.good_desired g₀
      have hmem : i₀ ∈ desirers M S \ desirers M (Finset.univ \ Finset.univ) :=
        Finset.mem_sdiff.2
          ⟨mem_desirers.2 ⟨g₀, hg₀, utility_eq_one_of_pos h01 hi₀⟩, by simp [desirers]⟩
      rw [zero_mul, budgetSum]
      exact (hnd.budget_pos i₀).trans_le (Finset.single_le_sum (fun i _ => M.budget_nonneg i) hmem)
  obtain ⟨hp_pos, hclear, hsat, hrounds, hq_loop⟩ :=
    zeroOnePriceLoop_spec hnd h01 horacle (Fintype.card G) Finset.univ (fun _ => 0) 0 hinit
      (by simp)
  set pr := (zeroOnePriceLoop M (Fintype.card G) Finset.univ (fun _ => 0) 0).eval oracle
  set pStar := pr.1
  have hW_nn : ∀ u v, 0 ≤ M.equalityNetwork pStar u v :=
    M.equalityNetwork_nonneg fun g => (hp_pos g).le
  obtain ⟨hF_feas, hF_max⟩ := horacle (M.equalityNetwork pStar) hW_nn
  have hsrc : cutWeight (M.equalityNetwork pStar) ({.source} : Finset (FlowVertex I G)) =
      minRealCutBetween (M.equalityNetwork pStar) .source .sink := hsat
  have hsink : cutWeight (M.equalityNetwork pStar)
      (Finset.univ \ ({.sink} : Finset (FlowVertex I G))) =
      minRealCutBetween (M.equalityNetwork pStar) .source .sink := by
    rw [← hsrc, cutWeight_equalityNetwork_source, cutWeight_equalityNetwork_sink]
    exact hclear.symm
  have heq : M.IsEquilibrium
      (moneyFlowToAlloc (ofRealFlow (oracle (.maxFlow (M.equalityNetwork pStar)))) pStar) pStar :=
    isEquilibrium_of_isMaxRealFlow hp_pos hnd.buyer_nonsatiated hnd.good_desired hsrc hsink
      hF_feas hF_max
  have heval : M.zeroOneFisherProgram.eval oracle =
      { allocation := moneyFlowToAlloc
          (ofRealFlow (oracle (.maxFlow (M.equalityNetwork pStar)))) pStar
        price := pStar
        rounds := pr.2 } := by
    simp [zeroOneFisherProgram, FreeM.eval_bind, FreeM.eval_lift, pr, pStar]
  have hcount : M.zeroOneFisherProgram.countQueries oracle =
      (zeroOnePriceLoop M (Fintype.card G) Finset.univ (fun _ => 0) 0).countQueries oracle + 1 := by
    simp [zeroOneFisherProgram, FreeM.countQueries_bind, FreeM.countQueries_lift]
  rw [heval, hcount]
  refine ⟨heq, by simpa using hrounds, ?_⟩
  have hcard_univ : (Finset.univ : Finset G).card = Fintype.card G := Finset.card_univ
  rw [hcard_univ] at hq_loop
  omega

end ZeroOne

end Cslib.GameTheory.Market.LinearFisherMarket
