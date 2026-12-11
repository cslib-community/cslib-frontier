/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk.BlockDecomposition
public import CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation
import CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk.CoinDecoupling
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Expander Random Walks Fool Low-Degree `𝔽₂`-Polynomials

This module combines the balanced block decomposition (`ExpanderWalk.BlockDecomposition`) with
coin-event disjoint-interval decoupling (`ExpanderWalk.CoinDecoupling`) to prove that
balanced-label spectral expander walks fool all low-degree `𝔽₂`-polynomials independently of the
walk length `n` (a clean-room formalization after the public ECCC abstract of Gil Cohen
[Cohen2026PolyPRG], ECCC `TR26-243`). The abstract of [Cohen2026PolyPRG] states `O(d² λ)`; the
bound proved here is `256 * d * λ` (implying `256 * d^2 * λ` for `d ≥ 1`), completely independent
of the walk length `n`. Note that any 1-bit-per-step walk `expanderWalkDist G val n` with `|D| ≥ 2`
consumes `log₂ |V| + (n - 1) * log₂ |D| ≥ n` seed bits, so this is a pseudorandom-walk theorem
against degree-`≤ d` tests ([CohenPeriTaShma2021]) and never achieves seed length `< n`:

> For every `D`-regular multigraph `G : RotationMap V D` (`[Nonempty V] [Nonempty D]`) with
> spectral expansion `G.spectralExpansion ≤ λ` and every balanced vertex labeling `val : V → Bool`
> (`𝔼 v, signVal (val v) = 0`), the length-`(n - 1)` random walk `expanderWalkDist G val n` on
> `BitString n` fools every degree-`≤ d` `ZMod 2`-polynomial `p` within error `256 * d * λ`
> (`expanderWalk_fools_lowDegree_polySign`, `expanderWalk_fools_lowDegree_bitVal`).

## Main results

* `Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_polySign`,
  `Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_bitVal`: balanced-label
  `λ`-spectral expander walks fool degree-`≤ d` `ZMod 2`-polynomials within `256 * d * λ`
  (and `128 * d * λ` for `{0, 1}`-valued acceptance), independently of walk length `n`.

## Implementation notes

The proof is split across three cohesive modules:

* `ExpanderWalk.BlockDecomposition` (`public import`): defines `expanderWalkBits` /
  `expanderWalkDist`, proves `abs_centeredBlockBias_le`, and proves the balanced-label bias
  expansion `bias_expanderWalkDist_eq_sum_validDecomps`. Because `ExpanderWalk` imports it
  publicly (preserving callers of `expanderWalkBits` / `expanderWalkDist`), `ExpanderWalk`
  defines no new public main definitions locally and re-exports `BlockDecomposition`'s 7
  block-decomposition declarations (`centeredBlockBias`, `centeredBlockBias_map_add`,
  `abs_centeredBlockBias_le`, `validDecomps`, `validDecomps_nodup`, `mem_validDecomps_iff`,
  `bias_expanderWalkDist_eq_sum_validDecomps`) alongside `expanderWalkBits` and
  `expanderWalkDist`.
* `ExpanderWalk.CoinDecoupling` (private `import`): introduces `CoinEvent` and `IsOffsetBlock`,
  proves exact joint probabilities (`expect_prod_coinEvent`), bounds the rescaled block `ℓ₁`-norm
  (`sum_abs_rescaled_blocks_le`), and proves the fixed-coin cancellation bound
  (`abs_sum_blocks_fixed_coins_le`). Keeping this import private avoids exposing decoupling
  internals on `ExpanderWalk`'s public surface.
* `ExpanderWalk` (this module): proves the bijection between `validDecomps` and
  `validBlockSigma n` (packaging each normalized block's shift invariants in the private
  `Prop`-valued structure `BlockShiftSpec`) and assembles
  `expanderWalk_fools_lowDegree_polySign` and `expanderWalk_fools_lowDegree_bitVal`. It also
  retains a 4-vertex non-vacuity witness (`shearTranslationBalancedLabel` and
  `shearTranslationWalk_fools_lowDegree` on `(shearTranslation 2).lazy.pow t`, using a private
  balancedness lemma) kept public for existing downstream entries and tests; because the powered
  4-vertex graph has non-seed-compressing degree `16 ^ t`, it serves strictly as a
  hypothesis-satisfiability witness rather than a main result or seed-saving PRG.

## References

* [G. Cohen, *Fooling Low-Degree Polynomials: PRGs with Optimal Dependence on Input Length and
  Expander Walks*, ECCC TR26-243][Cohen2026PolyPRG]
* [G. Cohen, N. Peri, A. Ta-Shma, *Expander Random Walks: A Fourier-Analytic Approach*,
  STOC 2021][CohenPeriTaShma2021]
-/

public section

namespace Cslib.Probability.CohenPolyPRG

open Finset Cslib.BitString Cslib.RotationMap
open scoped BigOperators

/-! ### 1. Block-decomposition bijection and coin-event reindexing -/

/-- Strictly ordered, pairwise separated non-empty block choices `(T, choice)` in `Fin n` with
block sizes at least `2`. -/
private def validBlockSigma (n : ℕ) : Finset (Σ _T : Finset (Fin n), Fin n → Finset ℕ) :=
  (univ.erase (∅ : Finset (Fin n))).sigma fun T =>
    (Fintype.piFinset fun a : Fin n => if a ∈ T then validOffsetBlocks n else {∅}).filter
      fun choice =>
        (∀ a ∈ T, a.val + blockSpan (choice a) < n) ∧
        ((T.sort (· ≤ ·)).Pairwise fun a₁ a₂ => a₁.val + blockSpan (choice a₁) < a₂.val)

private def blockToList {n : ℕ} (a : Fin n) (Δ : Finset ℕ) : List ℕ :=
  (Δ.sort (· ≤ ·)).map (· + a.val)

private def toDecomp {n : ℕ} (T : Finset (Fin n)) (choice : Fin n → Finset ℕ) : List (List ℕ) :=
  (T.sort (· ≤ ·)).map fun a => blockToList a (choice a)

/-- Coin-event decoupling identity: averaging the `2 ^ (blockSpan + 1)`-rescaled coin-filtered
block sum over `b : BitString n` recovers the exact sum over `validBlockSigma n`. -/
private theorem expect_coinEvent_blocks_eq_sum_validBlockSigma {n : ℕ}
    (w : Fin n → Finset ℕ → ℝ) (f : Finset (Fin n) → ℝ) :
    (𝔼 b : BitString n, ∑ r ∈ Icc 1 n,
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n =>
            if a ∈ T then coinOffsetBlocks b a else {∅}),
          (∏ a ∈ T, (2 : ℝ) ^ (blockSpan (choice a) + 1) * w a (choice a)) *
            f (T.biUnion fun a => shiftBlock a (choice a))) =
    ∑ x ∈ validBlockSigma n,
      (∏ a ∈ x.1, w a (x.2 a)) * f (x.1.biUnion fun a => shiftBlock a (x.2 a)) := by
  let coeff (a : Fin n) (Δ : Finset ℕ) : ℝ := (2 : ℝ) ^ (blockSpan Δ + 1) * w a Δ
  -- Rewrite the coin-filtered sum for a fixed `b` as a sum over `validBlockSigma n` weighted by
  -- the product of `CoinEvent` indicators.
  have hcomb (b : BitString n) :
      (∑ r ∈ Icc 1 n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n =>
            if a ∈ T then coinOffsetBlocks b a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) * f (T.biUnion fun a => shiftBlock a (choice a))) =
      ∑ x ∈ validBlockSigma n,
        ((x.1.sort (· ≤ ·)).map fun a =>
            if CoinEvent b a.val (blockSpan (x.2 a)) then (1 : ℝ) else 0).prod *
          ((∏ a ∈ x.1, coeff a (x.2 a)) * f (x.1.biUnion fun a => shiftBlock a (x.2 a))) := by
    rw [validBlockSigma, sum_sigma]
    have hpart_T : univ.erase (∅ : Finset (Fin n)) =
        (Icc 1 n).biUnion fun r => (univ : Finset (Fin n)).powersetCard r := by
      ext T
      simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_powersetCard,
        subset_univ, true_and]
      exact ⟨fun hne => ⟨#T, ⟨card_pos.2 (ne_empty_iff_nonempty.1 hne),
          (card_le_univ T).trans_eq (Fintype.card_fin n)⟩, rfl⟩,
        fun ⟨r, ⟨hr1, _⟩, hcard⟩ => (card_pos.1 (by omega)).ne_empty⟩
    have hdisj_T : Set.PairwiseDisjoint (Icc 1 n : Set ℕ) fun r =>
        (univ : Finset (Fin n)).powersetCard r := fun _ _ _ _ hne =>
      disjoint_left.2 fun _ h1 h2 =>
        hne ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)
    rw [hpart_T, sum_biUnion hdisj_T]
    refine sum_congr rfl fun r _ => sum_congr rfl fun T _ => ?_
    have hsub : Fintype.piFinset (fun a : Fin n => if a ∈ T then coinOffsetBlocks b a else {∅}) ⊆
        (Fintype.piFinset fun a : Fin n => if a ∈ T then validOffsetBlocks n else {∅}).filter
          fun choice => (∀ a ∈ T, a.val + blockSpan (choice a) < n) ∧
            ((T.sort (· ≤ ·)).Pairwise fun a₁ a₂ => a₁.val + blockSpan (choice a₁) < a₂.val) := by
      intro choice hch
      have ha_coin (a : Fin n) (ha : a ∈ T) : CoinEvent b a.val (blockSpan (choice a)) :=
        (mem_coinOffsetBlocks.1 (by simpa [ha] using Fintype.mem_piFinset.1 hch a)).2
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a => ?_, fun a ha => (ha_coin a ha).add_lt,
        List.Pairwise.imp_of_mem (fun {a₁ a₂} h1 h2 hlt =>
          coinEvent_add_lt_of_lt (ha_coin a₁ ((Finset.mem_sort _).1 h1))
            (ha_coin a₂ ((Finset.mem_sort _).1 h2)) hlt)
          T.sortedLT_sort.pairwise⟩
      have ha := Fintype.mem_piFinset.1 hch a
      by_cases haT : a ∈ T
      · simp only [haT, ↓reduceIte] at ha ⊢
        exact mem_validOffsetBlocks.2 (mem_coinOffsetBlocks.1 ha).1
      · simpa [haT] using ha
    symm
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun choice hch => ?_
      have hprod1 : ((T.sort (· ≤ ·)).map fun a =>
          if CoinEvent b a.val (blockSpan (choice a)) then (1 : ℝ) else 0).prod = 1 :=
        List.prod_eq_one fun x hx => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
          have haT : a ∈ T := (Finset.mem_sort (· ≤ ·)).1 ha
          have hcoin : CoinEvent b a.val (blockSpan (choice a)) :=
            (mem_coinOffsetBlocks.1 (by simpa [haT] using Fintype.mem_piFinset.1 hch a)).2
          simp [hcoin]
      rw [hprod1, one_mul]
    · intro choice hch hnot
      have hfail : ∃ a ∈ T, ¬ CoinEvent b a.val (blockSpan (choice a)) := by_contra fun hall => by
        push Not at hall
        refine hnot (Fintype.mem_piFinset.2 fun a => ?_)
        have ha := Fintype.mem_piFinset.1 (mem_filter.1 hch).1 a
        by_cases haT : a ∈ T
        · simp only [haT, ↓reduceIte] at ha ⊢
          exact mem_coinOffsetBlocks.2 ⟨mem_validOffsetBlocks.1 ha, hall a haT⟩
        · simpa [haT] using ha
      obtain ⟨a₀, ha₀T, hnotc⟩ := hfail
      rw [List.prod_eq_zero (List.mem_map.2
        ⟨a₀, (Finset.mem_sort (· ≤ ·)).2 ha₀T, by simp [hnotc]⟩), zero_mul]
  -- Swap expectation and sum, evaluate each coin-event probability, and cancel `2 ^ (L + 1)`.
  refine (expect_congr rfl fun b _ => hcomb b).trans ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp_rw [mul_comm _ ((∏ a ∈ x.1, coeff a (x.2 a)) * _), ← mul_expect]
  rw [mul_comm]
  obtain ⟨_, hbd, hpw⟩ := mem_filter.1 (mem_sigma.1 hx).2
  let I : List (ℕ × ℕ) := (x.1.sort (· ≤ ·)).map fun a => (a.val, blockSpan (x.2 a))
  have hexp : (𝔼 b : BitString n, ((x.1.sort (· ≤ ·)).map fun a =>
        if CoinEvent b a.val (blockSpan (x.2 a)) then (1 : ℝ) else 0).prod) =
      (1 / 2 : ℝ) ^ (I.map fun q => q.2 + 1).sum := by
    have h := expect_prod_coinEvent I
      (fun q hq => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
        exact hbd a ((Finset.mem_sort _).1 ha))
      (List.Pairwise.map _ (fun _ _ h => h) hpw)
    simpa [I, List.map_map, Function.comp_def] using h
  rw [hexp, ← mul_assoc]
  congr 1
  have hsum_I : (I.map fun q => q.2 + 1).sum = ∑ a ∈ x.1, (blockSpan (x.2 a) + 1) := by
    simp only [I, List.map_map, Function.comp_def]
    exact (x.1.sort_nodup (· ≤ ·)).sum_map_eq_sum_of_mem_iff fun _ => Finset.mem_sort _
  rw [hsum_I, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  dsimp only [coeff]
  rw [← mul_assoc, one_div_pow, one_div, inv_mul_cancel₀ (by positivity), one_mul]

private theorem toDecomp_mem_validDecomps {n : ℕ}
    {x : Σ _T : Finset (Fin n), Fin n → Finset ℕ} (hx : x ∈ validBlockSigma n) :
    toDecomp x.1 x.2 ∈ validDecomps
      (((x.1.biUnion fun a => shiftBlock a (x.2 a)).map ⟨Fin.val, Fin.val_injective⟩).sort
        (· ≤ ·)) := by
  obtain ⟨hpi, hbd, hpw⟩ := mem_filter.1 (mem_sigma.1 hx).2
  rw [mem_validDecomps_iff]
  refine ⟨?_, fun blk hblk => ?_⟩
  · -- Verify that flattening `toDecomp x.1 x.2` is strictly sorted with the same elements as the
    -- shifted union.
    have hfl_sorted : (toDecomp x.1 x.2).flatten.Pairwise (· < ·) := by
      dsimp only [toDecomp]
      rw [List.pairwise_flatten]
      refine ⟨fun blk hblk => ?_, List.Pairwise.map _ (fun a₁ a₂ h12 u hu v hv => ?_) hpw⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hblk
        exact (x.2 a).sortedLT_sort.pairwise.map (· + a.val) fun _ _ h => by omega
      · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        obtain ⟨v', _, rfl⟩ := List.mem_map.1 hv
        have : u' ≤ blockSpan (x.2 a₁) := Finset.le_sup (f := id) ((Finset.mem_sort (· ≤ ·)).1 hu')
        omega
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (hfl_sorted.imp fun h => le_of_lt h) (Finset.pairwise_sort _ _) ?_
    refine (List.perm_ext_iff_of_nodup (hfl_sorted.imp fun h => ne_of_lt h)
      (Finset.sort_nodup _ _)).2 fun m => ?_
    rw [List.mem_flatten, Finset.mem_sort]
    dsimp only [toDecomp, blockToList]
    simp only [List.mem_map, Finset.mem_sort, mem_map, Function.Embedding.coeFn_mk,
      mem_biUnion, mem_shiftBlock]
    constructor
    · rintro ⟨_, ⟨a, haT, rfl⟩, hm⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      rw [Finset.mem_sort] at hu
      have hlt' : a.val + u < n :=
        lt_of_le_of_lt (Nat.add_le_add_left (Finset.le_sup (f := id) hu) a.val) (hbd a haT)
      exact ⟨⟨a.val + u, hlt'⟩, ⟨a, haT, Nat.le_add_right _ _, by simpa using hu⟩,
        by simp [add_comm]⟩
    · rintro ⟨i, ⟨a, haT, hia, him⟩, rfl⟩
      exact ⟨_, ⟨a, haT, rfl⟩,
        List.mem_map.2 ⟨i.val - a.val, (Finset.mem_sort (· ≤ ·)).2 him, by omega⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hblk
    have haT : a ∈ x.1 := (Finset.mem_sort (· ≤ ·)).1 ha
    have hblk := mem_validOffsetBlocks.1 (by simpa [haT] using Fintype.mem_piFinset.1 hpi a)
    simpa [blockToList] using hblk.two_le_card

private theorem toDecomp_injOn {n : ℕ} :
    Set.InjOn (fun x : Σ _T : Finset (Fin n), Fin n → Finset ℕ => toDecomp x.1 x.2)
      (validBlockSigma n : Set (Σ _T : Finset (Fin n), Fin n → Finset ℕ)) := by
  intro x hx y hy hxy
  dsimp only at hxy
  -- Each block's head recovers its anchor `a.val`, so `x.1 = y.1`.
  have hhead_blk (z : Σ _T : Finset (Fin n), Fin n → Finset ℕ) (hz : z ∈ validBlockSigma n)
      (a : Fin n) (ha : a ∈ z.1) : (blockToList a (z.2 a)).head? = some a.val := by
    have h0 : 0 ∈ z.2 a :=
      (mem_validOffsetBlocks.1
        (by simpa [ha] using Fintype.mem_piFinset.1 (mem_filter.1 (mem_sigma.1 hz).2).1 a)).zero_mem
    have hsort : (z.2 a).sort (· ≤ ·) = 0 :: ((z.2 a).erase 0).sort (· ≤ ·) := by
      conv_lhs => rw [← insert_erase h0]
      exact Finset.sort_insert (· ≤ ·) (fun _ _ => Nat.zero_le _) (notMem_erase 0 _)
    simp [blockToList, hsort]
  have hT_eq : x.1 = y.1 := by
    have hmap_head (z : Σ _T : Finset (Fin n), Fin n → Finset ℕ) (hz : z ∈ validBlockSigma n) :
        (toDecomp z.1 z.2).map List.head? = (z.1.sort (· ≤ ·)).map fun a => some a.val := by
      simp only [toDecomp, List.map_map, Function.comp_def]
      exact List.map_congr_left fun a ha => hhead_blk z hz a ((Finset.mem_sort (· ≤ ·)).1 ha)
    have hheads := (hmap_head x hx).symm.trans (congrArg (List.map List.head?) hxy |>.trans
      (hmap_head y hy))
    ext a
    have hmem_iff (Z : Finset (Fin n)) :
        a ∈ Z ↔ some a.val ∈ (Z.sort (· ≤ ·)).map (fun b => some b.val) := by
      simp only [List.mem_map, Option.some.injEq, Finset.mem_sort]
      exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => Fin.ext hba ▸ hb⟩
    rw [hmem_iff x.1, hheads, ← hmem_iff y.1]
  -- Match each block coordinatewise on `Tx`, and use the default `∅` outside `Tx`.
  rcases x with ⟨Tx, chx⟩
  rcases y with ⟨Ty, chy⟩
  dsimp only at hT_eq
  subst hT_eq
  congr 1
  funext a
  by_cases ha : a ∈ Tx
  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 ha)
    have hsort_eq : blockToList a (chx a) = blockToList a (chy a) := by
      have hxy_idx := congrArg (fun L => L[idx]?) hxy
      simp only [toDecomp, List.getElem?_map, List.getElem?_eq_getElem hidx, hget,
        Option.map_some, Option.some.injEq] at hxy_idx
      exact hxy_idx
    ext u
    have hmem_blk (ch : Fin n → Finset ℕ) : u ∈ ch a ↔ u + a.val ∈ blockToList a (ch a) := by
      simp only [blockToList, List.mem_map, Finset.mem_sort]
      exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, hv, hvu⟩ => (by omega : v = u) ▸ hv⟩
    rw [hmem_blk chx, hsort_eq, ← hmem_blk chy]
  · have h1 := Fintype.mem_piFinset.1 (mem_filter.1 (mem_sigma.1 hx).2).1 a
    have h2 := Fintype.mem_piFinset.1 (mem_filter.1 (mem_sigma.1 hy).2).1 a
    simp only [ha, ↓reduceIte, mem_singleton] at h1 h2
    rw [h1, h2]

/-- Invariants of normalizing a strictly increasing block `blk` in `[0, n)` by subtracting its
head `a`. -/
private structure BlockShiftSpec {n : ℕ} (blk : List ℕ) (a : Fin n) (Δ : Finset ℕ) : Prop where
  /-- Shifting `Δ` back by `a` recovers `blk`. -/
  blockToList_eq : blockToList a Δ = blk
  /-- The normalized offset block belongs to `validOffsetBlocks n`. -/
  mem_validOffsetBlocks : Δ ∈ validOffsetBlocks n
  /-- The span of `Δ` is achieved by some element `y ∈ blk` with `a.val ≤ y`. -/
  exists_span_mem : ∃ y ∈ blk, a.val ≤ y ∧ blockSpan Δ = y - a.val

private theorem block_shift_spec {n : ℕ} {blk : List ℕ} (hne : blk ≠ [])
    (hsorted : blk.Pairwise (· < ·)) (hlen : 2 ≤ blk.length) (hlt : ∀ x ∈ blk, x < n)
    (a : Fin n) (ha : a.val = blk.head hne) :
    BlockShiftSpec blk a (blk.toFinset.image (· - a.val)) := by
  set Δ : Finset ℕ := blk.toFinset.image (· - a.val)
  have hhead_le : ∀ x ∈ blk, a.val ≤ x := fun x hx => by
    cases blk with
    | nil => exact absurd rfl hne
    | cons h0 tl =>
      exact (List.mem_cons.1 hx).elim (fun h => ha.le.trans_eq h.symm)
        (fun htl => ha ▸ ((List.pairwise_cons.1 hsorted).1 x htl).le)
  have h0mem : 0 ∈ Δ := mem_image.2 ⟨a.val, List.mem_toFinset.2 (ha ▸ List.head_mem hne),
    Nat.sub_self _⟩
  refine ⟨?_, mem_validOffsetBlocks.2 ⟨fun u hu => ?_, h0mem, ?_⟩, ?_⟩
  · refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      ((Finset.pairwise_sort _ (· ≤ ·)).map _ fun _ _ h => by omega)
      (hsorted.imp fun h => le_of_lt h) ?_
    have hnd : (blockToList a Δ).Nodup := (Finset.sort_nodup _ _).map fun _ _ h => by omega
    refine (List.perm_ext_iff_of_nodup hnd (hsorted.imp fun h => ne_of_lt h)).2 fun x => ?_
    simp only [blockToList, Δ, List.mem_map, Finset.mem_sort, mem_image, List.mem_toFinset]
    refine ⟨?_, fun hx => ⟨x - a.val, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hhead_le x hx)⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    rw [Nat.sub_add_cancel (hhead_le y hy)] at hyx
    exact hyx ▸ hy
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    have := hlt y (List.mem_toFinset.1 hy)
    exact mem_range.2 (by omega)
  · have hinj : Set.InjOn (· - a.val) (blk.toFinset : Set ℕ) := fun x hx y hy hxy => by
      dsimp only at hxy
      have := hhead_le x (List.mem_toFinset.1 hx)
      have := hhead_le y (List.mem_toFinset.1 hy)
      omega
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup (hsorted.imp fun h => ne_of_lt h)]
    exact hlen
  · obtain ⟨y, hy, hy_eq⟩ := mem_image.1 (blockSpan_mem ⟨0, h0mem⟩)
    exact ⟨y, List.mem_toFinset.1 hy, hhead_le y (List.mem_toFinset.1 hy), hy_eq.symm⟩

private theorem exists_validBlockSigma_toDecomp {n : ℕ} {S : Finset (Fin n)} (hSne : S ≠ ∅)
    {ds : List (List ℕ)}
    (hds : ds ∈ validDecomps ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·))) :
    ∃ x ∈ validBlockSigma n,
      (x.1.biUnion fun a => shiftBlock a (x.2 a)) = S ∧ toDecomp x.1 x.2 = ds := by
  let S_nat : Finset ℕ := S.map ⟨Fin.val, Fin.val_injective⟩
  obtain ⟨hfl, hlen⟩ := (mem_validDecomps_iff _ ds).1 hds
  have hfl_pw : ds.flatten.Pairwise (· < ·) := hfl ▸ S_nat.sortedLT_sort.pairwise
  have hpw_rel := List.pairwise_iff_getElem.1 (List.pairwise_flatten.1 hfl_pw).2
  have hblk_ne (blk : List ℕ) (hb : blk ∈ ds) : blk ≠ [] :=
    List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) (hlen blk hb))
  have hblk_lt_n (blk : List ℕ) (hb : blk ∈ ds) (x : ℕ) (hx : x ∈ blk) : x < n :=
    let ⟨i, _, hix⟩ := mem_map.1 ((Finset.mem_sort (· ≤ ·)).1
      (hfl ▸ List.mem_flatten.2 ⟨blk, hb, hx⟩))
    hix ▸ i.isLt
  -- Extract the strictly increasing list of block heads `T` and normalize each block by its head.
  let mkHead (blk : List ℕ) (hb : blk ∈ ds) : Fin n :=
    ⟨blk.head (hblk_ne blk hb), hblk_lt_n blk hb _ (List.head_mem _)⟩
  let headsList : List (Fin n) := ds.attach.map fun ⟨blk, hb⟩ => mkHead blk hb
  have hheads_pw : headsList.Pairwise (· < ·) := List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    simp only [headsList, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach, mkHead] at hi hj ⊢
    exact hpw_rel i j hi hj hij _ (List.head_mem _) _ (List.head_mem _)
  let T : Finset (Fin n) := headsList.toFinset
  have hT_sort : T.sort (· ≤ ·) = headsList :=
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hheads_pw.imp fun h => ne_of_lt h)).2
      fun a => by simp [T, Finset.mem_sort]).eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (Finset.pairwise_sort _ _) (hheads_pw.imp fun h => le_of_lt h)
  let choice (a : Fin n) : Finset ℕ :=
    if h : ∃ blk ∈ ds, blk.head? = some a.val then h.choose.toFinset.image (· - a.val) else ∅
  have hchoice_eq (blk : List ℕ) (hb : blk ∈ ds) :
      choice (mkHead blk hb) = blk.toFinset.image (· - (mkHead blk hb).val) := by
    have hex : ∃ b' ∈ ds, b'.head? = some (blk.head (hblk_ne blk hb)) :=
      ⟨blk, hb, List.head?_eq_some_head _⟩
    have huniq : hex.choose = blk := by
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.1 hex.choose_spec.1
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 hb
      have hhd : hex.choose.head (hblk_ne _ hex.choose_spec.1) = blk.head (hblk_ne blk hb) := by
        simpa [List.head?_eq_some_head (hblk_ne _ hex.choose_spec.1)] using hex.choose_spec.2
      have hlt_ne (a b : ℕ) (ha : a < ds.length) (hb' : b < ds.length) (h : a < b) :
          ds[a].head (hblk_ne _ (List.getElem_mem ha)) ≠
            ds[b].head (hblk_ne _ (List.getElem_mem hb')) :=
        ne_of_lt (hpw_rel a b ha hb' h _ (List.head_mem _) _ (List.head_mem _))
      have hij : i = j := by_contra fun h => (lt_or_gt_of_ne h).elim
        (fun hlt => hlt_ne i j hi hj hlt (by simp only [hi_eq, hj_eq, hhd]))
        (fun hgt => hlt_ne j i hj hi hgt (by simp only [hi_eq, hj_eq, hhd]))
      exact hi_eq.symm.trans (hij ▸ hj_eq)
    simp only [choice, mkHead, hex, ↓reduceDIte, huniq]
  have hspec (blk : List ℕ) (hb : blk ∈ ds) :=
    block_shift_spec (hblk_ne blk hb) ((List.pairwise_flatten.1 hfl_pw).1 blk hb) (hlen blk hb)
      (hblk_lt_n blk hb) (mkHead blk hb) rfl
  have htoDecomp : toDecomp T choice = ds := by
    simp only [toDecomp, hT_sort, headsList, List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := Subtype.val)
        (fun p _ => (hchoice_eq p.val p.property).symm ▸ (hspec p.val p.property).blockToList_eq),
      List.attach_map_subtype_val]
  have hT_ne : T ≠ ∅ := fun h0 => hSne <| Finset.map_eq_empty.1 <| card_eq_zero.1 <| by
    have hds0 : ds = [] := List.eq_nil_of_length_eq_zero <| by
      simpa [headsList] using
        congrArg List.length (by simpa [h0] using hT_sort.symm : headsList = [])
    have hlen0 := congrArg List.length (by simpa [hds0] using hfl.symm : S_nat.sort (· ≤ ·) = [])
    simpa only [Finset.length_sort, List.length_nil] using hlen0
  -- Package `⟨T, choice⟩` and check membership in `validBlockSigma n` and union recovery.
  refine ⟨⟨T, choice⟩, mem_sigma.2 ⟨mem_erase.2 ⟨hT_ne, mem_univ _⟩, mem_filter.2 ⟨?_, ?_, ?_⟩⟩, ?_,
    htoDecomp⟩
  · refine Fintype.mem_piFinset.2 fun a => ?_
    by_cases haT : a ∈ T
    · obtain ⟨⟨blk, hb⟩, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 haT)
      simp only [haT, ↓reduceIte, hchoice_eq blk hb]
      exact (hspec blk hb).mem_validOffsetBlocks
    · have hnot : ¬ ∃ blk ∈ ds, blk.head? = some a.val := fun ⟨blk, hb, hhd⟩ => haT <|
        List.mem_toFinset.2 <| List.mem_map.2 ⟨⟨blk, hb⟩, List.mem_attach _ _, Fin.ext <| by
          simpa [mkHead, List.head?_eq_some_head (hblk_ne blk hb)] using hhd⟩
      simp [haT, choice, hnot]
  · intro a haT
    obtain ⟨⟨blk, hb⟩, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 haT)
    obtain ⟨y, hy, hle, hsp⟩ := (hspec blk hb).exists_span_mem
    have := hblk_lt_n blk hb y hy
    simp only [hchoice_eq blk hb, hsp]
    omega
  · rw [hT_sort, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [headsList, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach] at hi hj ⊢
    obtain ⟨y, hy, hle, hsp⟩ := (hspec ds[i] (List.getElem_mem hi)).exists_span_mem
    have := hpw_rel i j hi hj hij y hy _ (List.head_mem (hblk_ne _ (List.getElem_mem hj)))
    simp only [hchoice_eq ds[i] (List.getElem_mem hi), hsp, mkHead] at hle ⊢
    omega
  · ext i
    have hi_iff : i ∈ S ↔ i.val ∈ (toDecomp T choice).flatten := by
      rw [htoDecomp, hfl, Finset.mem_sort]
      simp only [mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ => Fin.ext hji ▸ hj⟩
    rw [hi_iff, List.mem_flatten]
    simp only [toDecomp, blockToList, List.mem_map, Finset.mem_sort, mem_biUnion, mem_shiftBlock]
    exact ⟨fun ⟨a, haT, hia, him⟩ => ⟨_, ⟨a, haT, rfl⟩,
        List.mem_map.2 ⟨i.val - a.val, (Finset.mem_sort (· ≤ ·)).2 him, by omega⟩⟩,
      fun ⟨_, ⟨a, haT, rfl⟩, hm⟩ =>
        (List.mem_map.1 hm).elim fun u hu => ⟨a, haT, by omega,
          by simpa [show i.val - a.val = u by omega] using (Finset.mem_sort (· ≤ ·)).1 hu.1⟩⟩

private theorem sum_validDecomps_eq_sum_validBlockSigma {n : ℕ} {V D : Type*} [Fintype V]
    [Fintype D] (G : RotationMap V D) (σ : V → ℝ) (f : Finset (Fin n) → ℝ) :
    (∑ S ∈ univ.erase (∅ : Finset (Fin n)), f S *
        ((validDecomps ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·))).map fun ds =>
          (ds.map (centeredBlockBias G σ)).prod).sum) =
      ∑ x ∈ validBlockSigma n,
        (∏ a ∈ x.1, centeredBlockBias G σ ((x.2 a).sort (· ≤ ·))) *
          f (x.1.biUnion fun a => shiftBlock a (x.2 a)) := by
  let targetS (x : Σ _T : Finset (Fin n), Fin n → Finset ℕ) : Finset (Fin n) :=
    x.1.biUnion fun a => shiftBlock a (x.2 a)
  have hmaps_S : ∀ x ∈ validBlockSigma n, targetS x ∈ univ.erase (∅ : Finset (Fin n)) :=
    fun x hx => by
      obtain ⟨hT, hch⟩ := mem_sigma.1 hx
      obtain ⟨a₀, ha₀⟩ := ne_empty_iff_nonempty.1 (mem_erase.1 hT).1
      have h0 : 0 ∈ x.2 a₀ :=
        (mem_validOffsetBlocks.1
          (by simpa [ha₀] using Fintype.mem_piFinset.1 (mem_filter.1 hch).1 a₀)).zero_mem
      exact mem_erase.2 ⟨(ne_empty_iff_nonempty.2 ⟨a₀,
        mem_biUnion.2 ⟨a₀, ha₀, (mem_shiftBlock a₀ (x.2 a₀) a₀).2 ⟨le_rfl, by simpa using h0⟩⟩⟩),
        mem_univ _⟩
  symm
  rw [← sum_fiberwise_of_maps_to hmaps_S]
  refine sum_congr rfl fun S hS => ?_
  rw [← List.sum_toFinset _ (validDecomps_nodup _), mul_sum]
  refine sum_nbij (fun x => toDecomp x.1 x.2) (fun x hx => ?_)
    (toDecomp_injOn.mono fun _ hx => (mem_filter.1 hx).1)
    (fun ds hds => ?_) (fun x hx => ?_)
  · obtain ⟨hxV, hxS⟩ := mem_filter.1 hx
    exact List.mem_toFinset.2 (hxS ▸ toDecomp_mem_validDecomps hxV)
  · obtain ⟨x, hxV, hxS, hxd⟩ :=
      exists_validBlockSigma_toDecomp (mem_erase.1 hS).1 (List.mem_toFinset.1 (mem_coe.1 hds))
    exact ⟨x, mem_coe.2 (mem_filter.2 ⟨hxV, hxS⟩), hxd⟩
  · rw [← (mem_filter.1 hx).2, mul_comm]
    congr 1
    simp only [toDecomp, blockToList, List.map_map, Function.comp_def]
    rw [← List.prod_toFinset _ (x.1.sort_nodup (· ≤ ·)), Finset.sort_toFinset]
    exact prod_congr rfl fun a _ => (centeredBlockBias_map_add G σ a.val _).symm

/-! ### 2. Main expander-walk fooling theorems -/

section MainFooling

variable {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

/-- **Expander random walks fool low-degree `𝔽₂`-polynomials** (after [Cohen2026PolyPRG]; the
abstract of [Cohen2026PolyPRG] states `O(d ^ 2 * λ)` and the bound proved here is `256 * d * λ`):
for every `D`-regular multigraph `G : RotationMap V D` (`[Nonempty V] [Nonempty D]`) with
`G.spectralExpansion ≤ λ` and balanced vertex labeling `val : V → Bool`
(`𝔼 v, signVal (val v) = 0`), the length-`(n - 1)` random walk `expanderWalkDist G val n` fools
every degree-`≤ d` `ZMod 2`-polynomial `p` within error `256 * d * λ`, completely independent of the
walk length `n`. (Note that any 1-bit-per-step walk with `|D| ≥ 2` uses at least `n` seed bits.) -/
theorem expanderWalk_fools_lowDegree_polySign (G : RotationMap V D) {lam : ℝ}
    (hG : G.spectralExpansion ≤ lam) (val : V → Bool) (hbal : 𝔼 v : V, signVal (val v) = 0)
    {n d : ℕ} {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools (expanderWalkDist G val n) (256 * (d : ℝ) * lam) (polySign p) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hG
  -- Degree `0` polynomials are constant and fooled with error `0`.
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hp0 : p ∈ Submodule.span (ZMod 2) {(1 : BitString n → ZMod 2)} := by
      have hset : monomial (ZMod 2) '' {S : Finset (Fin n) | #S ≤ 0} = {1} := by
        ext f
        simp [monomial_empty]
      simpa [lowDegree, hset] using hp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hp0
    have hpc : p = fun _ => c := funext fun x => by simpa using (congrFun hc x).symm
    subst hpc
    rw [Fools]
    have h1 : (∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign (fun _ => c) x) =
        (-1 : ℝ) ^ c.val :=
      Probability.PMF.sum_toReal_mul_const (expanderWalkDist G val n) _
    have h2 : (𝔼 x : BitString n, polySign (fun _ => c) x) = (-1 : ℝ) ^ c.val := by
      simp [polySign]
    rw [h1, h2, sub_self, abs_zero]
    positivity
  -- When `d * lam > 1 / 128`, the bound `256 * d * lam > 2` holds trivially since `|polySign| = 1`.
  by_cases hlarge : (1 / 128 : ℝ) < (d : ℝ) * lam
  · rw [Fools]
    have h1 : |∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x| ≤ 1 :=
      Probability.PMF.abs_sum_toReal_mul_le_of_support _ fun x _ => (abs_polySign p x).le
    have h2 : |𝔼 x : BitString n, polySign p x| ≤ 1 :=
      (abs_expect_le _ _).trans_eq <|
        (expect_congr rfl fun x _ => abs_polySign p x).trans (expect_const univ_nonempty 1)
    linarith [abs_sub (∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x)
      (𝔼 x : BitString n, polySign p x)]
  -- Main regime `d * lam ≤ 1 / 128`: expand via Fourier biases, block decompositions, and coins.
  push Not at hlarge
  have hlam_small : 4 * lam ≤ 1 / 32 := by cast_nlinarith only [hd_pos, hlarge, hlam0]
  have hlam4 : 4 * lam < 1 := by linarith
  set α : ℝ := 4 * lam / (1 - 4 * lam)
  have hα0 : 0 ≤ α := div_nonneg (by positivity) (by linarith)
  have hα_le : α ≤ 8 * lam := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have h8dα : 8 * (d : ℝ) * α ≤ 1 / 2 := by nlinarith
  rw [Fools, sum_mul_eq_sum_fourierCoeff_mul_bias, ← add_sum_erase _ _ (mem_univ ∅), bias_empty,
    mul_one, fourierCoeff_empty, add_sub_cancel_left]
  let σ (v : V) : ℝ := signVal (val v)
  have hσ1 (v : V) : σ v ^ 2 = 1 := by
    dsimp only [σ]
    cases val v <;> simp [signVal]
  simp_rw [bias_expanderWalkDist_eq_sum_validDecomps G val hbal]
  rw [sum_validDecomps_eq_sum_validBlockSigma G σ (fourierCoeff (polySign p)),
    ← expect_coinEvent_blocks_eq_sum_validBlockSigma
      (fun _ Δ => centeredBlockBias G σ (Δ.sort (· ≤ ·))) (fourierCoeff (polySign p))]
  -- Bound the decoupled sum uniformly for every fixed coin string `b : BitString n`.
  refine (abs_expect_le _ _).trans ?_
  refine (expect_le_expect fun b _ => ?_).trans_eq
    (expect_const (univ_nonempty : (univ : Finset (BitString n)).Nonempty) (256 * (d : ℝ) * lam))
  let coeff (_ : Fin n) (Δ : Finset ℕ) : ℝ :=
    (2 : ℝ) ^ (blockSpan Δ + 1) * centeredBlockBias G σ (Δ.sort (· ≤ ·))
  have hcoeff_sum (a : Fin n) : ∑ Δ ∈ coinOffsetBlocks b a, |coeff a Δ| ≤ α := by
    have hpt (Δ : Finset ℕ) (_ : Δ ∈ coinOffsetBlocks b a) :
        |coeff a Δ| = (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))| := by
      simp only [coeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _)]
    rw [sum_congr rfl hpt]
    exact sum_abs_rescaled_blocks_le G hσ1 hG hlam4 b a
  calc |∑ r ∈ Icc 1 n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
          ∑ choice ∈ Fintype.piFinset (fun a : Fin n =>
              if a ∈ T then coinOffsetBlocks b a else {∅}),
            (∏ a ∈ T, coeff a (choice a)) *
              fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))|
      ≤ ∑ r ∈ Icc 1 n, |∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
          ∑ choice ∈ Fintype.piFinset (fun a : Fin n =>
              if a ∈ T then coinOffsetBlocks b a else {∅}),
            (∏ a ∈ T, coeff a (choice a)) *
              fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Icc 1 n, (8 * (d : ℝ) * α) ^ r := sum_le_sum fun r _ =>
        abs_sum_blocks_fixed_coins_le hp b (coinOffsetBlocks b)
          (fun a Δ hΔ =>
            let ⟨hblk, hcoin⟩ := mem_coinOffsetBlocks.1 hΔ
            ⟨hblk.zero_mem, hcoin⟩)
          coeff hα0 hcoeff_sum r
    _ ≤ 8 * (d : ℝ) * α / (1 - 8 * (d : ℝ) * α) := by
        rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
        simpa only [pow_one] using
          geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) (by positivity) (by linarith)
    _ ≤ 2 * (8 * (d : ℝ) * α) :=
        (div_le_iff₀ (by linarith)).2 (by nlinarith [show 0 ≤ 8 * (d : ℝ) * α by positivity])
    _ ≤ 256 * (d : ℝ) * lam := by nlinarith

/-- **`{0, 1}`-valued acceptance probability form of expander-walk fooling**:
for every `p ∈ lowDegree (ZMod 2) (Fin n) d`, `expanderWalkDist G val n` fools
`fun x => bitVal ℝ (decide (p x = 1))` within `128 * d * lam`. -/
theorem expanderWalk_fools_lowDegree_bitVal (G : RotationMap V D) {lam : ℝ}
    (hG : G.spectralExpansion ≤ lam) (val : V → Bool) (hbal : 𝔼 v : V, signVal (val v) = 0)
    {n d : ℕ} {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools (expanderWalkDist G val n) (128 * (d : ℝ) * lam)
      (fun x => bitVal ℝ (decide (p x = 1))) := by
  have h := expanderWalk_fools_lowDegree_polySign G hG val hbal hp
  rw [Fools] at h ⊢
  have hrel (x : BitString n) :
      bitVal ℝ (decide (p x = 1)) = (1 - polySign p x) / 2 := by
    have hlt : (p x).val < 2 := ZMod.val_lt (p x)
    rcases (by omega : (p x).val = 0 ∨ (p x).val = 1) with h0 | h1
    · have hp0 : p x = 0 := ZMod.val_injective 2 (by simpa using h0)
      simp [polySign, bitVal, hp0]
    · have hp1 : p x = 1 := ZMod.val_injective 2 (by simpa [ZMod.val_one] using h1)
      simp only [polySign, bitVal, hp1, decide_true, ↓reduceIte, ZMod.val_one]
      norm_num
  simp_rw [hrel]
  have hsum : (∑ x : BitString n, (expanderWalkDist G val n x).toReal * ((1 - polySign p x) / 2)) =
      (1 - ∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x) / 2 := by
    rw [← Probability.PMF.sum_toReal_mul_one_sub, sum_div]
    exact sum_congr rfl fun _ _ => (mul_div_assoc ..).symm
  have hexp : (𝔼 x : BitString n, (1 - polySign p x) / 2) =
      (1 - 𝔼 x : BitString n, polySign p x) / 2 := by
    simp_rw [div_eq_inv_mul, ← mul_expect, expect_sub_distrib,
      expect_const (univ_nonempty : (univ : Finset (BitString n)).Nonempty)]
  calc |∑ x : BitString n, (expanderWalkDist G val n x).toReal * ((1 - polySign p x) / 2) -
          𝔼 x : BitString n, (1 - polySign p x) / 2|
      = |-(∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x -
          𝔼 x : BitString n, polySign p x) / 2| := by
        rw [hsum, hexp]
        congr 1
        ring
    _ = |∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x -
          𝔼 x : BitString n, polySign p x| / 2 := by
        rw [abs_div, abs_neg, abs_two]
    _ ≤ 128 * (d : ℝ) * lam := by linarith

end MainFooling

/-! ### 3. Non-vacuity witness (`shearTranslation`) -/

/-- Balanced vertex labeling on `ZMod 2 × ZMod 2` for `(shearTranslation 2).lazy.pow t`. -/
@[expose] def shearTranslationBalancedLabel (v : ZMod 2 × ZMod 2) : Bool :=
  decide (v.1 = 1)

/-- The vertex labeling `shearTranslationBalancedLabel` has zero average sign. -/
private theorem expect_signVal_shearTranslationBalancedLabel :
    𝔼 v : ZMod 2 × ZMod 2, signVal (shearTranslationBalancedLabel v) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : (∑ v : ZMod 2 × ZMod 2, signVal (shearTranslationBalancedLabel v)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [shearTranslationBalancedLabel, signVal]
    rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num
  rw [hsum, zero_div]

/-- **Non-vacuity instance for `expanderWalk_fools_lowDegree_polySign`**: for every degree `d`,
walk length `n`, and target error `ε > 0`, powering the `4`-vertex lazy shear-translation graph
`(shearTranslation 2).lazy` by `t = ⌈8192 * log (256 * d / ε + 1)⌉` satisfies the hypotheses of
`expanderWalk_fools_lowDegree_polySign` with error `≤ ε` (`t` independent of `n`). Because this
powered `4`-vertex graph has degree `16 ^ t` (`4 * t` seed bits per output bit, `t ≥ 39812` for
`d ≥ 1` and `ε < 2`; dominated on `4` vertices by `K₄` with self-loops) and any 1-bit-per-step walk
with `|D| ≥ 2` uses at least `n` seed bits, this theorem serves only as a concrete
hypothesis-satisfiability witness rather than a seed-saving PRG. -/
theorem shearTranslationWalk_fools_lowDegree (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (p : BitString n → ZMod 2) (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools
      (expanderWalkDist
        ((shearTranslation 2).lazy.pow (Nat.ceil (8192 * Real.log (256 * (d : ℝ) / ε + 1))))
        shearTranslationBalancedLabel n)
      ε (polySign p) := by
  set t : ℕ := Nat.ceil (8192 * Real.log (256 * (d : ℝ) / ε + 1))
  have hlam_base : (shearTranslation 2).lazy.spectralExpansion ≤ 1 - 1 / 8192 :=
    spectralExpansion_lazy_shearTranslation_le 2
  have hlam_pow : ((shearTranslation 2).lazy.pow t).spectralExpansion ≤ (1 - 1 / 8192) ^ t :=
    (spectralExpansion_pow_le _ t).trans
      (pow_le_pow_left₀ (shearTranslation 2).lazy.spectralExpansion_nonneg hlam_base t)
  refine (expanderWalk_fools_lowDegree_polySign _ hlam_pow shearTranslationBalancedLabel
    expect_signVal_shearTranslationBalancedLabel hp).mono ?_
  have ht_ge : 8192 * Real.log (256 * (d : ℝ) / ε + 1) ≤ (t : ℝ) := Nat.le_ceil _
  have harg_pos : 0 < 256 * (d : ℝ) / ε + 1 := by positivity
  have hpow_le : (1 - 1 / 8192 : ℝ) ^ t ≤ (256 * (d : ℝ) / ε + 1)⁻¹ :=
    calc (1 - 1 / 8192 : ℝ) ^ t
        ≤ (Real.exp (-(1 / 8192 : ℝ))) ^ t :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 8192 : ℝ))]) t
      _ = Real.exp (-(t : ℝ) / 8192) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
      _ ≤ Real.exp (-Real.log (256 * (d : ℝ) / ε + 1)) := Real.exp_le_exp.2 (by linarith)
      _ = (256 * (d : ℝ) / ε + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg_pos]
  calc 256 * (d : ℝ) * (1 - 1 / 8192) ^ t
      ≤ 256 * (d : ℝ) * (256 * (d : ℝ) / ε + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 256 * (d : ℝ) / (256 * (d : ℝ) / ε + 1) := (div_eq_mul_inv _ _).symm
    _ ≤ ε := by
        rw [div_le_iff₀ harg_pos]
        have : ε * (256 * (d : ℝ) / ε + 1) = 256 * (d : ℝ) + ε := by
          field_simp [hε.ne']
        linarith

end Cslib.Probability.CohenPolyPRG
