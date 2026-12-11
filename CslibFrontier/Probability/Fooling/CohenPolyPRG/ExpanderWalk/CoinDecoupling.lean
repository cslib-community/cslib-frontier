/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk.BlockDecomposition
public import CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Coin-Event Disjoint-Interval Decoupling and Fixed-Coin Cancellation

This module proves the probabilistic decoupling and fixed-coin Fourier cancellation estimates used
in the expander-walk fooling proof:

1. **Run-start coin events (`CoinEvent`, `expect_prod_coinEvent`):**
   For uniform coins `b : BitString n`, the event `CoinEvent b a L` asks that `a + L < n`,
   `b a = true`, and `b (a + j) = false` for all `1 ≤ j ≤ L`. Any two active events with
   `a₁ < a₂` force disjoint intervals `a₁ + L₁ < a₂` (`coinEvent_add_lt_of_lt`), and any strictly
   separated list of intervals occurs simultaneously with exact probability `2 ^ (-∑ (L_t + 1))`.
2. **Rescaled block `ℓ₁` bound (`sum_abs_rescaled_blocks_le`):**
   Weighting each valid offset block `Δ` starting at `a` by `2 ^ (blockSpan Δ + 1)` gives an
   `ℓ₁`-norm at most `4 * λ / (1 - 4 * λ)` whenever `4 * λ < 1`.
3. **Fixed-coin multilinear Fourier cancellation (`abs_sum_blocks_fixed_coins_le`):**
   For fixed coins `b`, normalizing coordinatewise block weights writes the level-`r` block sum as
   a convex combination of sums over pairwise disjoint blocks. An involutive `ZMod 2`-linear change
   of variables `Φ` reduces each term to `abs_sum_level_fourierCoeff_polySign_le`, giving the bound
   `(8 * d * α) ^ r`.

## Main definitions

* `Cslib.Probability.CohenPolyPRG.blockSpan`, `Cslib.Probability.CohenPolyPRG.shiftBlock`:
  non-dependent offset-block span and shift into `Fin n`.
* `Cslib.Probability.CohenPolyPRG.CoinEvent`: run-start coin event structure with named fields.
* `Cslib.Probability.CohenPolyPRG.IsOffsetBlock`,
  `Cslib.Probability.CohenPolyPRG.validOffsetBlocks`,
  `Cslib.Probability.CohenPolyPRG.coinOffsetBlocks`: valid offset blocks anchored at `0` with
  size at least `2`, and their coin-filtered restriction.

## Main results

* `Cslib.Probability.CohenPolyPRG.coinEvent_add_lt_of_lt`: active coin events starting at
  distinct positions are strictly separated.
* `Cslib.Probability.CohenPolyPRG.expect_prod_coinEvent`: exact joint probability of strictly
  separated run-start coin events.
* `Cslib.Probability.CohenPolyPRG.sum_abs_rescaled_blocks_le`: geometric-series `ℓ₁` bound on
  rescaled centered block biases at a fixed start coordinate.
* `Cslib.Probability.CohenPolyPRG.abs_sum_blocks_fixed_coins_le`: `(8 * d * α) ^ r` fixed-coin
  multilinear Fourier cancellation bound.

## Implementation notes

Block offsets are represented non-dependently as `Finset ℕ` values anchored at `0`, with
`blockSpan` and `shiftBlock` mediating translations into `Fin n`. `CoinEvent` and `IsOffsetBlock`
are modeled as `Prop`-valued structures with named fields rather than nested conjunctions,
eliminating positional projection chains across the decoupling and bijection proofs. The
convex-combination normalization in `abs_sum_blocks_fixed_coins_le` factors its coordinatewise
support and probability weights into named private definitions so the normalization identity is
proved once and reused across both the decoupling identity and the final triangle-inequality bound.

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

/-! ### 1. Non-dependent block offsets and run-start coin events -/

/-- Maximum offset `Δ.sup id` of a finite set of offsets `Δ : Finset ℕ` (`0` when `Δ = ∅`). -/
@[expose] def blockSpan (Δ : Finset ℕ) : ℕ :=
  Δ.sup id

/-- A nonempty offset set attains its `blockSpan`. -/
theorem blockSpan_mem {Δ : Finset ℕ} (hne : Δ.Nonempty) : blockSpan Δ ∈ Δ := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup Δ hne id
  rw [blockSpan, hmax]
  exact hm

/-- Non-dependent shift of an offset set `Δ : Finset ℕ` by `a : Fin n` inside `Fin n`. -/
def shiftBlock {n : ℕ} (a : Fin n) (Δ : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => a.val ≤ i.val ∧ i.val - a.val ∈ Δ

/-- Membership characterization for `shiftBlock`. -/
theorem mem_shiftBlock {n : ℕ} (a : Fin n) (Δ : Finset ℕ) (i : Fin n) :
    i ∈ shiftBlock a Δ ↔ a.val ≤ i.val ∧ i.val - a.val ∈ Δ := by
  simp [shiftBlock]

/-- Run-start coin event `CoinEvent b a L`: `a + L < n`, `b a = true`, and
`b (a + j) = false` for every `1 ≤ j ≤ L`. -/
structure CoinEvent {n : ℕ} (b : BitString n) (a L : ℕ) : Prop where
  /-- The interval `[a, a + L]` stays within `Fin n`. -/
  add_lt : a + L < n
  /-- The starting coin at `a` is `true`. -/
  start_eq_true : ∀ h : a < n, b ⟨a, h⟩ = true
  /-- Every subsequent coin in `(a, a + L]` is `false`. -/
  step_eq_false : ∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ h : a + j < n, b ⟨a + j, h⟩ = false

instance decidableCoinEvent {n : ℕ} (b : BitString n) (a L : ℕ) : Decidable (CoinEvent b a L) := by
  have heq : CoinEvent b a L ↔
      a + L < n ∧ (∀ i : Fin n, i.val = a → b i = true) ∧
        (∀ i : Fin n, a < i.val → i.val ≤ a + L → b i = false) := by
    constructor
    · intro h
      refine ⟨h.add_lt, fun i hi => ?_, fun i h1 h2 => ?_⟩
      · subst hi
        exact h.start_eq_true i.isLt
      · have hidx : (⟨a + (i.val - a), by omega⟩ : Fin n) = i :=
          Fin.ext (Nat.add_sub_cancel' h1.le)
        rw [← hidx]
        exact h.step_eq_false (i.val - a) (by omega) (by omega) (by omega)
    · rintro ⟨hlt, ht, hf⟩
      refine ⟨hlt, fun h => ht ⟨a, h⟩ rfl, fun j h1 h2 h => ?_⟩
      exact hf ⟨a + j, h⟩ (Nat.lt_add_of_pos_right h1) (Nat.add_le_add_left h2 a)
  exact decidable_of_iff' _ heq

/-- Two coin events with `a₁ < a₂` force strictly separated intervals `a₁ + L₁ < a₂`, since
`b (a₁ + j) = false` on `[a₁ + 1, a₁ + L₁]` whereas `b a₂ = true`. -/
theorem coinEvent_add_lt_of_lt {n : ℕ} {b : BitString n} {a₁ L₁ a₂ L₂ : ℕ}
    (h1 : CoinEvent b a₁ L₁) (h2 : CoinEvent b a₂ L₂) (hlt : a₁ < a₂) :
    a₁ + L₁ < a₂ := by
  have h1n := h1.add_lt
  have h2n := h2.add_lt
  by_contra hge
  have hf := h1.step_eq_false (a₂ - a₁) (by omega) (by omega) (by omega)
  have hidx : (⟨a₁ + (a₂ - a₁), by omega⟩ : Fin n) = ⟨a₂, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel' hlt.le)
  rw [hidx, h2.start_eq_true (by omega)] at hf
  exact Bool.noConfusion hf

/-- A valid offset block `Δ ⊆ Finset.range n` anchored at `0` with at least two offsets. -/
structure IsOffsetBlock (n : ℕ) (Δ : Finset ℕ) : Prop where
  /-- Every offset lies strictly below `n`. -/
  subset_range : Δ ⊆ range n
  /-- The anchor offset `0` belongs to `Δ`. -/
  zero_mem : 0 ∈ Δ
  /-- The block contains at least two elements. -/
  two_le_card : 2 ≤ #Δ

/-- All valid offset blocks `Δ ⊆ Finset.range n` with `0 ∈ Δ` and `2 ≤ #Δ`. -/
def validOffsetBlocks (n : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun Δ => 0 ∈ Δ ∧ 2 ≤ #Δ

/-- Membership characterization for `validOffsetBlocks`. -/
theorem mem_validOffsetBlocks {n : ℕ} {Δ : Finset ℕ} :
    Δ ∈ validOffsetBlocks n ↔ IsOffsetBlock n Δ := by
  simp only [validOffsetBlocks, mem_filter, mem_powerset]
  exact ⟨fun ⟨hsub, h0, h2⟩ => ⟨hsub, h0, h2⟩,
    fun h => ⟨h.subset_range, h.zero_mem, h.two_le_card⟩⟩

/-- Offset blocks in `validOffsetBlocks n` whose span satisfies `CoinEvent b a.val`. -/
def coinOffsetBlocks {n : ℕ} (b : BitString n) (a : Fin n) : Finset (Finset ℕ) :=
  (validOffsetBlocks n).filter fun Δ => CoinEvent b a.val (blockSpan Δ)

/-- Membership characterization for `coinOffsetBlocks`. -/
theorem mem_coinOffsetBlocks {n : ℕ} {b : BitString n} {a : Fin n} {Δ : Finset ℕ} :
    Δ ∈ coinOffsetBlocks b a ↔ IsOffsetBlock n Δ ∧ CoinEvent b a.val (blockSpan Δ) := by
  rw [coinOffsetBlocks, mem_filter, mem_validOffsetBlocks]

/-- For any finite list of strictly separated intervals `[a_t, a_t + L_t] ⊆ Fin n`, the coin
events `CoinEvent b a_t L_t` hold simultaneously with exact probability `2 ^ (-∑ (L_t + 1))`. -/
theorem expect_prod_coinEvent {n : ℕ} :
    ∀ (I : List (ℕ × ℕ)),
      (∀ p ∈ I, p.1 + p.2 < n) →
      (I.Pairwise fun p q => p.1 + p.2 < q.1) →
      (𝔼 b : BitString n, (I.map fun p => if CoinEvent b p.1 p.2 then (1 : ℝ) else 0).prod) =
        (1 / 2 : ℝ) ^ (I.map fun p => p.2 + 1).sum := by
  intro I hbound hsep
  -- Collect all coordinates constrained by `I` into `K` and their forced target values into `tgt`.
  let K : Finset (Fin n) := univ.filter fun i : Fin n => ∃ p ∈ I, p.1 ≤ i.val ∧ i.val ≤ p.1 + p.2
  let tgt : Fin n → Bool := fun i => decide (∃ p ∈ I, p.1 = i.val)
  have hno_start (p : ℕ × ℕ) (hpI : p ∈ I) (m : ℕ) (h1 : p.1 < m) (h2 : m ≤ p.1 + p.2) :
      ¬ ∃ q ∈ I, q.1 = m := by
    rintro ⟨q, hqI, rfl⟩
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.1 hpI
    obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.1 hqI
    have hpw := List.pairwise_iff_getElem.1 hsep
    rcases lt_trichotomy ip iq with hlt | rfl | hgt
    · exact absurd (hpw ip iq hip hiq hlt) (by omega)
    · exact lt_irrefl _ h1
    · exact absurd (hpw iq ip hiq hip hgt) (by omega)
  -- Characterize simultaneous coin events by matching `tgt` on `K`.
  have hiff (b : BitString n) : (∀ p ∈ I, CoinEvent b p.1 p.2) ↔ ∀ i ∈ K, b i = tgt i := by
    refine ⟨fun h i hi => ?_, fun h p hpI => ?_⟩
    · obtain ⟨p, hpI, hp1, hp2⟩ := (mem_filter.1 hi).2
      have hcoin := h p hpI
      have hpn := hcoin.add_lt
      by_cases heq : p.1 = i.val
      · have hi_eq : i = ⟨p.1, by omega⟩ := Fin.ext heq.symm
        rw [hi_eq, hcoin.start_eq_true (by omega)]
        exact (decide_eq_true ⟨p, hpI, rfl⟩).symm
      · have hi_eq : i = ⟨p.1 + (i.val - p.1), by omega⟩ :=
          Fin.ext (Nat.add_sub_cancel' hp1).symm
        rw [hi_eq, hcoin.step_eq_false (i.val - p.1) (by omega) (by omega) (by omega), ← hi_eq]
        exact (decide_eq_false (hno_start p hpI i.val (by omega) hp2)).symm
    · have hpn := hbound p hpI
      refine ⟨hpn, fun hlt => ?_, fun j hj1 hj2 hlt => ?_⟩
      · rw [h _ (mem_filter.2 ⟨mem_univ _, p, hpI, le_rfl, Nat.le_add_right _ _⟩)]
        exact decide_eq_true ⟨p, hpI, rfl⟩
      · rw [h _ (mem_filter.2 ⟨mem_univ _, p, hpI, Nat.le_add_right _ _,
          Nat.add_le_add_left hj2 p.1⟩)]
        exact decide_eq_false (hno_start p hpI (p.1 + j) (by omega) (by omega))
  have hprod_eq (b : BitString n) :
      (I.map fun p => if CoinEvent b p.1 p.2 then (1 : ℝ) else 0).prod =
        if (fun i : {i : Fin n // i ∈ K} => b i.val) = (fun i => tgt i.val) then 1 else 0 := by
    have hfun : ((fun i : {i : Fin n // i ∈ K} => b i.val) = fun i => tgt i.val) ↔
        ∀ i ∈ K, b i = tgt i :=
      ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩
    by_cases h : ∀ p ∈ I, CoinEvent b p.1 p.2
    · rw [ite_eq_left (hfun.2 ((hiff b).1 h))]
      exact List.prod_eq_one fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact ite_eq_left (h p hp)
    · rw [ite_eq_right (fun hk => h ((hiff b).2 (hfun.1 hk)))]
      push Not at h
      obtain ⟨p, hp, hnp⟩ := h
      exact List.prod_eq_zero (List.mem_map.2 ⟨p, hp, ite_eq_right hnp⟩)
  -- Since the intervals in `I` are strictly separated, `#K = ∑ (L_t + 1)`.
  have hK_card : #K = (I.map fun p => p.2 + 1).sum := by
    clear hiff hprod_eq hno_start tgt
    induction I with
    | nil => simp [K]
    | cons p tl ih =>
      have hsep_p : ∀ q ∈ tl, p.1 + p.2 < q.1 := (List.pairwise_cons.1 hsep).1
      let Kp : Finset (Fin n) := univ.filter fun i : Fin n => p.1 ≤ i.val ∧ i.val ≤ p.1 + p.2
      let Ktl : Finset (Fin n) :=
        univ.filter fun i : Fin n => ∃ q ∈ tl, q.1 ≤ i.val ∧ i.val ≤ q.1 + q.2
      have hKu : K = Kp ∪ Ktl := by
        ext i
        simp only [K, Kp, Ktl, mem_union, mem_filter, mem_univ, true_and, List.mem_cons]
        aesop
      have hdisj : Disjoint Kp Ktl := disjoint_left.2 fun i h1 h2 => by
        obtain ⟨_, _, h1b⟩ := mem_filter.1 h1
        obtain ⟨q, hq, h2a, _⟩ := (mem_filter.1 h2).2
        exact Nat.not_lt.2 (h2a.trans h1b) (hsep_p q hq)
      have hKp_card : #Kp = p.2 + 1 := by
        have hpn := hbound p (List.mem_cons_self ..)
        rw [← card_range (p.2 + 1)]
        refine card_bij (fun i _ => i.val - p.1)
          (fun i hi => by
            obtain ⟨_, _, hib⟩ := mem_filter.1 hi
            exact mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le_of_le_add ((add_comm p.1 p.2) ▸ hib))))
          (fun i₁ hi₁ i₂ hi₂ h => by
            obtain ⟨_, h1a, _⟩ := mem_filter.1 hi₁
            obtain ⟨_, h2a, _⟩ := mem_filter.1 hi₂
            exact Fin.ext (by omega))
          (fun j hj =>
            let hle : j ≤ p.2 := Nat.lt_succ_iff.1 (mem_range.1 hj)
            ⟨⟨p.1 + j, Nat.lt_of_le_of_lt (Nat.add_le_add_left hle p.1) hpn⟩,
              mem_filter.2 ⟨mem_univ _, Nat.le_add_right _ _, Nat.add_le_add_left hle p.1⟩,
              Nat.add_sub_cancel_left _ _⟩)
      rw [hKu, card_union_of_disjoint hdisj, hKp_card,
        ih (fun q hq => hbound q (List.mem_cons_of_mem p hq)) (List.pairwise_cons.1 hsep).2,
        List.map_cons, List.sum_cons]
  -- Restrict the uniform expectation to the `#K` constrained coordinates.
  simp_rw [hprod_eq]
  rw [Fintype.expect_restrict_coordinates
      (f := fun c : {i : Fin n // i ∈ K} → Bool => if c = (fun i => tgt i.val) then (1 : ℝ) else 0),
    Subsingleton.elim (Subtype.fintype (· ∈ K)) (Finset.Subtype.fintype K),
    Fintype.expect_eq_sum_div_card, sum_ite_eq', ite_eq_left (mem_univ _), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, hK_card, one_div_pow]
  norm_cast

/-! ### 2. Rescaled block `ℓ₁` bound -/

/-- Number of subsets `Δ ⊆ Finset.range (L + 1)` containing `0` and `L` (`L ≥ 1`) is
`2 ^ (L - 1)`. -/
private theorem card_blocks_of_span (L : ℕ) (hL : 1 ≤ L) :
    #{Δ ∈ (range (L + 1)).powerset | 0 ∈ Δ ∧ L ∈ Δ} = 2 ^ (L - 1) := by
  let mid : Finset ℕ := Ico 1 L
  have hbij : #{Δ ∈ (range (L + 1)).powerset | 0 ∈ Δ ∧ L ∈ Δ} = #(mid.powerset) := by
    refine card_nbij' (fun Δ => Δ ∩ mid) (fun T => insert 0 (insert L T)) ?_ ?_ ?_ ?_
    · intro Δ _
      exact mem_coe.2 (mem_powerset.2 inter_subset_right)
    · intro T hT
      have hTm : T ⊆ mid := mem_powerset.1 (mem_coe.1 hT)
      refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 fun x hx => ?_, mem_insert_self ..,
        mem_insert_of_mem (mem_insert_self ..)⟩)
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hxT
      · exact mem_range.2 (by omega)
      · exact mem_range.2 (by omega)
      · have := mem_Ico.1 (hTm hxT)
        exact mem_range.2 (by omega)
    · intro Δ hΔ
      obtain ⟨hsub, h0, hL'⟩ := mem_filter.1 (mem_coe.1 hΔ)
      have hsub' := mem_powerset.1 hsub
      ext x
      simp only [mem_insert, mem_inter, mid, mem_Ico]
      constructor
      · rintro (rfl | rfl | ⟨hx, _⟩)
        · exact h0
        · exact hL'
        · exact hx
      · intro hx
        have hlt := mem_range.1 (hsub' hx)
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · by_cases hxL : x = L
          · exact Or.inr (Or.inl hxL)
          · exact Or.inr (Or.inr ⟨hx, by omega, by omega⟩)
    · intro T hT
      have hTm : T ⊆ mid := mem_powerset.1 (mem_coe.1 hT)
      ext x
      simp only [mem_inter, mem_insert, mid, mem_Ico]
      constructor
      · rintro ⟨rfl | rfl | hxT, h1, h2⟩
        · omega
        · omega
        · exact hxT
      · intro hxT
        exact ⟨Or.inr (Or.inr hxT), mem_Ico.1 (hTm hxT)⟩
  rw [hbij, card_powerset]
  simp [mid]

/-- Finite geometric series bound `∑ j ∈ Icc 1 n, q ^ j ≤ q / (1 - q)` for `0 ≤ q < 1`. -/
theorem sum_Icc_one_pow_le_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Icc 1 n, q ^ j ≤ q / (1 - q) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
  simpa only [pow_one] using geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) hq0 hq1

/-- Sum of `2 ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (sort Δ)|` over all valid blocks `Δ`
starting at `a` with `CoinEvent b a.val (blockSpan Δ)` is at most `4 * lam / (1 - 4 * lam)`. -/
theorem sum_abs_rescaled_blocks_le {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) {σ : V → ℝ}
    (hσ1 : ∀ v, σ v ^ 2 = 1) {lam : ℝ} (hlam : G.spectralExpansion ≤ lam) (hlam4 : 4 * lam < 1)
    {n : ℕ} (b : BitString n) (a : Fin n) :
    ∑ Δ ∈ coinOffsetBlocks b a,
      (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))| ≤
      4 * lam / (1 - 4 * lam) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hlam
  -- Partition `coinOffsetBlocks b a` by span `L = blockSpan Δ ∈ [1, n]`.
  have hmaps : ∀ Δ ∈ coinOffsetBlocks b a, blockSpan Δ ∈ Icc 1 n := fun Δ hΔ => by
    have hblk := (mem_coinOffsetBlocks.1 hΔ).1
    refine mem_Icc.2 ⟨?_, (mem_range.1 (hblk.subset_range (blockSpan_mem ⟨0, hblk.zero_mem⟩))).le⟩
    by_contra hlt1
    have hspan0 : blockSpan Δ = 0 := by omega
    have hsub0 : Δ ⊆ {0} := fun x hx =>
      mem_singleton.2 (Nat.le_zero.1 ((Finset.le_sup (f := id) hx).trans_eq hspan0))
    have := (card_le_card hsub0).trans_eq (card_singleton 0)
    have := hblk.two_le_card
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- Bound each span fiber by `2 ^ (L - 1)` blocks of weight at most `2 ^ (L + 1) * lam ^ L`.
  calc ∑ L ∈ Icc 1 n, ∑ Δ ∈ (coinOffsetBlocks b a).filter (fun Δ => blockSpan Δ = L),
          (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))|
      ≤ ∑ L ∈ Icc 1 n, (4 * lam) ^ L := by
        refine sum_le_sum fun L hL => ?_
        have hL1 : 1 ≤ L := (mem_Icc.1 hL).1
        have hsub_L : (coinOffsetBlocks b a).filter (fun Δ => blockSpan Δ = L) ⊆
            (range (L + 1)).powerset.filter fun Δ => 0 ∈ Δ ∧ L ∈ Δ := by
          intro Δ hΔ
          obtain ⟨hΔC, hmaxL⟩ := mem_filter.1 hΔ
          have hblk := (mem_coinOffsetBlocks.1 hΔC).1
          exact mem_filter.2 ⟨mem_powerset.2 fun x hx =>
            mem_range.2 (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hx).trans_eq hmaxL)),
            hblk.zero_mem, hmaxL ▸ blockSpan_mem ⟨0, hblk.zero_mem⟩⟩
        have hterm (Δ : Finset ℕ)
            (hΔ : Δ ∈ (coinOffsetBlocks b a).filter (fun Δ => blockSpan Δ = L)) :
            (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))| ≤
              (2 : ℝ) ^ (L + 1) * lam ^ L := by
          obtain ⟨hΔC, hmaxL⟩ := mem_filter.1 hΔ
          have h0 : 0 ∈ Δ := (mem_coinOffsetBlocks.1 hΔC).1.zero_mem
          have hsort_ne : Δ.sort (· ≤ ·) ≠ [] :=
            List.ne_nil_of_length_pos (by simp [card_pos.2 ⟨0, h0⟩])
          have hhead : (Δ.sort (· ≤ ·)).head hsort_ne = 0 := by
            rw [List.head_eq_getElem_zero, Finset.sorted_zero_eq_min']
            exact le_antisymm (min'_le Δ 0 h0) (Nat.zero_le _)
          have hlast : (Δ.sort (· ≤ ·)).getLast hsort_ne = blockSpan Δ := by
            rw [List.getLast_eq_getElem, Finset.sorted_last_eq_max', Finset.max'_eq_sup',
              Finset.sup'_eq_sup]
            rfl
          have hbias := abs_centeredBlockBias_le G hσ1 Δ.sortedLT_sort.pairwise hsort_ne
          rw [hlast, hhead, Nat.sub_zero, hmaxL] at hbias
          rw [hmaxL]
          exact mul_le_mul_of_nonneg_left
            (hbias.trans (pow_le_pow_left₀ G.spectralExpansion_nonneg hlam L)) (by positivity)
        have hexp : L - 1 + (L + 1) = 2 * L := by omega
        calc _ ≤ (#((coinOffsetBlocks b a).filter (fun Δ => blockSpan Δ = L)) : ℝ) *
                ((2 : ℝ) ^ (L + 1) * lam ^ L) := by
              rw [← nsmul_eq_mul, ← sum_const]
              exact sum_le_sum hterm
          _ ≤ (2 : ℝ) ^ (L - 1) * ((2 : ℝ) ^ (L + 1) * lam ^ L) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc := (card_le_card hsub_L).trans_eq (card_blocks_of_span L hL1)
              exact_mod_cast hc
          _ = (4 * lam) ^ L := by
              rw [mul_pow, ← mul_assoc, ← pow_add, hexp, pow_mul]
              norm_num
    _ ≤ 4 * lam / (1 - 4 * lam) := sum_Icc_one_pow_le_div (by positivity) hlam4 n

/-! ### 3. Involutive linear change of variables and fixed-coin cancellation -/

/-- Involutive linear-change-of-variables bound: for pairwise disjoint blocks `row a` (`a ∈ A`)
containing `a` and disjoint from `A \ {a}`, and weights `|w a| ≤ α`, summing
`(∏ a ∈ T, w a) * fourierCoeff (polySign p) (T.biUnion row)` over `T ∈ A.powersetCard r` is at
most `(8 * d * α) ^ r`. -/
private theorem abs_sum_powersetCard_biUnion_fourierCoeff_le {n d : ℕ}
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d)
    (A : Finset (Fin n)) (row : Fin n → Finset (Fin n))
    (hself : ∀ a ∈ A, a ∈ row a) (hrest : ∀ a ∈ A, ∀ j ∈ row a, j ≠ a → j ∉ A)
    (hdisj : Set.PairwiseDisjoint (A : Set (Fin n)) row)
    (w : Fin n → ℝ) {α : ℝ} (hα : 0 < α) (hw : ∀ a ∈ A, |w a| ≤ α) (r : ℕ) :
    |∑ T ∈ A.powersetCard r,
        (∏ a ∈ T, w a) * fourierCoeff (polySign p) (T.biUnion row)| ≤
      (8 * (d : ℝ) * α) ^ r := by
  -- Define the involutive `ZMod 2`-linear map `Φ` replacing each `a ∈ A` by `parityOn (row a)`.
  let rowFull (a : Fin n) : Finset (Fin n) := if a ∈ A then row a else {a}
  let Φ (x : BitString n) (a : Fin n) : Bool := parityOn (rowFull a) x
  have hΦ_inv (x : BitString n) : Φ (Φ x) = x := by
    funext a
    by_cases ha : a ∈ A
    · have ha_mem : a ∈ rowFull a := by simp [rowFull, ha, hself a ha]
      have hfix : ∀ j ∈ (rowFull a).erase a, Φ x j = x j := fun j hj => by
        have hjA : j ∉ A := hrest a ha j (by simpa [rowFull, ha] using mem_of_mem_erase hj)
          (mem_erase.1 hj).1
        simp [Φ, rowFull, hjA, parityOn_singleton]
      simp only [Φ]
      rw [parityOn_eq_xor_erase ha_mem, parityOn_congr hfix, parityOn_eq_xor_erase ha_mem]
      cases x a <;> cases parityOn ((rowFull a).erase a) x <;> rfl
    · simp [Φ, rowFull, ha, parityOn_singleton]
  have hdeg_Φ : (fun x : BitString n => p (Φ x)) ∈ lowDegree (ZMod 2) (Fin n) d := by
    simpa only [Bool.false_xor] using comp_affine_mem_lowDegree rowFull (fun _ => false) hp
  -- Transport `T.biUnion row` Fourier coefficients of `polySign p` to level-`r` coefficients
  -- of `polySign (p ∘ Φ)`.
  have hfc_eq (T : Finset (Fin n)) (hTA : T ⊆ A) :
      fourierCoeff (polySign p) (T.biUnion row) = fourierCoeff (polySign fun x => p (Φ x)) T := by
    have hchi (x : BitString n) : chi ℝ (T.biUnion row) x = chi ℝ T (Φ x) := by
      rw [chi_eq_prod_signVal, prod_biUnion (hdisj.subset hTA), chi_eq_prod_signVal]
      refine prod_congr rfl fun a ha => ?_
      simp only [Φ, rowFull, hTA ha, ↓reduceIte, ← chi_eq_prod_signVal, chi_eq_signVal_parityOn]
    rw [fourierCoeff, fourierCoeff]
    simp_rw [hchi]
    exact (Fintype.expect_equiv ⟨Φ, Φ, hΦ_inv, hΦ_inv⟩
      (fun x => polySign (fun y => p (Φ y)) x * chi ℝ T x)
      (fun y => polySign p y * chi ℝ T (Φ y)) fun x => by simp [polySign, hΦ_inv]).symm
  -- Rescale `w` to `v ∈ [-1, 1]` and invoke `abs_sum_level_fourierCoeff_polySign_le`.
  let v (a : Fin n) : ℝ := if a ∈ A then w a / α else 0
  have hv_le (a : Fin n) : |v a| ≤ 1 := by
    by_cases ha : a ∈ A
    · simpa [v, ha, abs_div, abs_of_pos hα, div_le_one hα] using hw a ha
    · simp [v, ha]
  have hrew :
      (∑ T ∈ A.powersetCard r, (∏ a ∈ T, w a) * fourierCoeff (polySign p) (T.biUnion row)) =
        α ^ r * ∑ T : Finset (Fin n) with #T = r,
          fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a := by
    rw [mul_sum]
    have hsub_eq :
        (∑ T : Finset (Fin n) with #T = r,
            α ^ r * (fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a)) =
          ∑ T ∈ A.powersetCard r,
            α ^ r * (fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a) := by
      symm
      refine sum_subset (fun T hT => mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 hT).2⟩)
        fun T hT hnot => ?_
      have hnotSub : ¬ T ⊆ A := fun hsub => hnot (mem_powersetCard.2 ⟨hsub, (mem_filter.1 hT).2⟩)
      obtain ⟨a₀, ha₀T, ha₀A⟩ := Finset.not_subset.1 hnotSub
      rw [prod_eq_zero ha₀T (by simp [v, ha₀A]), mul_zero, mul_zero]
    rw [hsub_eq]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨hTA, hTr⟩ := mem_powersetCard.1 hT
    have hprod_v : α ^ r * ∏ a ∈ T, v a = ∏ a ∈ T, w a := by
      rw [← hTr, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun a ha => ?_
      simp only [v, hTA ha, ↓reduceIte]
      exact mul_div_cancel₀ _ hα.ne'
    rw [hfc_eq T hTA, ← hprod_v]
    ring
  rw [hrew, abs_mul, abs_of_pos (pow_pos hα r)]
  calc α ^ r * |∑ T : Finset (Fin n) with #T = r,
          fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a|
      ≤ α ^ r * (8 * (d : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left (abs_sum_level_fourierCoeff_polySign_le hdeg_Φ v hv_le)
          (pow_nonneg hα.le r)
    _ = (8 * (d : ℝ) * α) ^ r := by rw [mul_comm, ← mul_pow]

private noncomputable def coordNorm {n : ℕ} (C : Fin n → Finset (Finset ℕ))
    (coeff : Fin n → Finset ℕ → ℝ) (a : Fin n) : ℝ :=
  ∑ Δ ∈ C a, |coeff a Δ|

private noncomputable def activeCoords {n : ℕ} (C : Fin n → Finset (Finset ℕ))
    (coeff : Fin n → Finset ℕ → ℝ) : Finset (Fin n) :=
  univ.filter fun a => 0 < coordNorm C coeff a

private noncomputable def activeBlockSupport {n : ℕ} (C : Fin n → Finset (Finset ℕ))
    (coeff : Fin n → Finset ℕ → ℝ) (a : Fin n) : Finset (Finset ℕ) :=
  if a ∈ activeCoords C coeff then C a else {∅}

private noncomputable def normalizedBlockWeight {n : ℕ} (C : Fin n → Finset (Finset ℕ))
    (coeff : Fin n → Finset ℕ → ℝ) (a : Fin n) (Δ : Finset ℕ) : ℝ :=
  if a ∈ activeCoords C coeff then |coeff a Δ| / coordNorm C coeff a
  else if Δ = ∅ then 1 else 0

private theorem sum_normalizedBlockWeight_eq_one {n : ℕ} (C : Fin n → Finset (Finset ℕ))
    (coeff : Fin n → Finset ℕ → ℝ) (a : Fin n) :
    ∑ Δ ∈ activeBlockSupport C coeff a, normalizedBlockWeight C coeff a Δ = 1 := by
  dsimp only [activeBlockSupport, normalizedBlockWeight]
  by_cases ha : a ∈ activeCoords C coeff
  · have hpos : 0 < coordNorm C coeff a := (mem_filter.1 ha).2
    simp only [ha, ↓reduceIte, ← sum_div]
    exact div_self hpos.ne'
  · simp [ha]

/-- Convex-combination decoupling for a multilinear product sum over coordinatewise block choices:
rewrites the weighted sum over `T` (`#T = r`) and `choice ∈ piFinset (if a ∈ T then C a else {∅})`
as an expectation over full assignments `full ∈ piFinset (activeBlockSupport C coeff)` with
normalized weights `normalizedBlockWeight C coeff`. -/
private theorem sum_powersetCard_piFinset_eq_avg_piFinset {n : ℕ}
    (C : Fin n → Finset (Finset ℕ)) (coeff : Fin n → Finset ℕ → ℝ)
    (F : Finset (Fin n) → (Fin n → Finset ℕ) → ℝ)
    (hF : ∀ T f g, (∀ a ∈ T, f a = g a) → F T f = F T g) (r : ℕ) :
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
      ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
        (∏ a ∈ T, coeff a (choice a)) * F T choice) =
    ∑ full ∈ Fintype.piFinset (activeBlockSupport C coeff),
      (∏ a : Fin n, normalizedBlockWeight C coeff a (full a)) *
        ∑ T ∈ (activeCoords C coeff).powersetCard r,
          (∏ a ∈ T, coordNorm C coeff a * (if coeff a (full a) < 0 then -1 else 1)) * F T full := by
  -- Drop subsets `T` touching inactive coordinates (where every coefficient vanishes).
  have hzero_of_notA (a : Fin n) (ha : a ∉ activeCoords C coeff) (Δ : Finset ℕ) (hΔ : Δ ∈ C a) :
      coeff a Δ = 0 := by
    have h0 : coordNorm C coeff a = 0 :=
      le_antisymm (by simpa [activeCoords] using ha) (sum_nonneg fun _ _ => abs_nonneg _)
    exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 Δ hΔ)
  simp_rw [mul_sum]
  rw [sum_comm]
  have hdrop :
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) * F T choice) =
      ∑ T ∈ (activeCoords C coeff).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) * F T choice := by
    symm
    refine sum_subset (fun T hT => mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hT).2⟩)
      fun T hT hnot => sum_eq_zero fun choice hch => ?_
    obtain ⟨a₀, ha₀T, ha₀A⟩ := Finset.not_subset.1 fun hsub =>
      hnot (mem_powersetCard.2 ⟨hsub, (mem_powersetCard.1 hT).2⟩)
    have hΔ : choice a₀ ∈ C a₀ := by simpa [ha₀T] using Fintype.mem_piFinset.1 hch a₀
    rw [prod_eq_zero ha₀T (hzero_of_notA a₀ ha₀A _ hΔ), zero_mul]
  rw [hdrop]
  -- Group full assignments by their restriction to `T` and sum out the `Tᶜ` probability weights.
  refine sum_congr rfl fun T hT => ?_
  have hTA : T ⊆ activeCoords C coeff := (mem_powersetCard.1 hT).1
  let restrictT (full : Fin n → Finset ℕ) (a : Fin n) : Finset ℕ := if a ∈ T then full a else ∅
  have hmaps_T : ∀ full ∈ Fintype.piFinset (activeBlockSupport C coeff),
      restrictT full ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}) :=
    fun full hfull => Fintype.mem_piFinset.2 fun a => by
      by_cases haT : a ∈ T
      · simpa [restrictT, haT, activeBlockSupport, hTA haT] using Fintype.mem_piFinset.1 hfull a
      · simp [restrictT, haT]
  symm
  rw [← sum_fiberwise_of_maps_to hmaps_T]
  refine sum_congr rfl fun choice hch => ?_
  have hfib_term (full : Fin n → Finset ℕ)
      (hf : full ∈ (Fintype.piFinset (activeBlockSupport C coeff)).filter fun f =>
        restrictT f = choice) :
      (∏ a : Fin n, normalizedBlockWeight C coeff a (full a)) *
          ((∏ a ∈ T, coordNorm C coeff a * (if coeff a (full a) < 0 then -1 else 1)) * F T full) =
        (∏ a ∈ Tᶜ, normalizedBlockWeight C coeff a (full a)) *
          ((∏ a ∈ T, coeff a (choice a)) * F T choice) := by
    have hfull_eq (a : Fin n) (ha : a ∈ T) : full a = choice a := by
      simpa [restrictT, ha] using congrFun (mem_filter.1 hf).2 a
    rw [hF T full choice hfull_eq,
      ← prod_mul_prod_compl T (fun a => normalizedBlockWeight C coeff a (full a))]
    have hT_prod : (∏ a ∈ T, normalizedBlockWeight C coeff a (full a)) *
        (∏ a ∈ T, coordNorm C coeff a * (if coeff a (full a) < 0 then -1 else 1)) =
        ∏ a ∈ T, coeff a (choice a) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun a ha => ?_
      have hpos : 0 < coordNorm C coeff a := (mem_filter.1 (hTA ha)).2
      rw [hfull_eq a ha]
      simp only [normalizedBlockWeight, hTA ha, ↓reduceIte]
      rw [div_mul_eq_mul_div, mul_comm (|coeff a (choice a)|), mul_assoc,
        mul_div_cancel_left₀ _ hpos.ne']
      split_ifs with hlt
      · rw [abs_of_neg hlt]
        ring
      · rw [abs_of_nonneg (not_lt.1 hlt), one_mul]
    rw [← hT_prod]
    ring
  rw [sum_congr rfl hfib_term, ← sum_mul]
  have hfib_eq :
      (Fintype.piFinset (activeBlockSupport C coeff)).filter (fun f => restrictT f = choice) =
        Fintype.piFinset (fun a : Fin n => if a ∈ T then {choice a} else
          activeBlockSupport C coeff a) := by
    ext f
    simp only [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨hf, hr⟩ a => by
        by_cases haT : a ∈ T
        · simpa [restrictT, haT] using congrFun hr a
        · simpa [haT] using hf a,
      fun hf => ⟨fun a => by
        by_cases haT : a ∈ T
        · have h1 : f a = choice a := by simpa [haT] using hf a
          simpa [h1, haT, activeBlockSupport, hTA haT] using Fintype.mem_piFinset.1 hch a
        · simpa [haT] using hf a,
      funext fun a => by
        by_cases haT : a ∈ T
        · simpa [restrictT, haT] using hf a
        · have hc : choice a = ∅ := by simpa [haT] using Fintype.mem_piFinset.1 hch a
          simp [restrictT, haT, hc]⟩⟩
  have hcompl :
      ∑ full ∈ Fintype.piFinset (fun a : Fin n =>
          if a ∈ T then {choice a} else activeBlockSupport C coeff a),
        ∏ a ∈ Tᶜ, normalizedBlockWeight C coeff a (full a) = 1 := by
    have hprod_g (f : Fin n → Finset ℕ) :
        (∏ a ∈ Tᶜ, normalizedBlockWeight C coeff a (f a)) =
          ∏ a : Fin n, if a ∈ T then 1 else normalizedBlockWeight C coeff a (f a) := by
      simp [prod_ite, ← sdiff_eq_filter, ← compl_eq_univ_sdiff]
    simp_rw [hprod_g]
    rw [← prod_univ_sum (f := fun a Δ => if a ∈ T then 1 else normalizedBlockWeight C coeff a Δ)]
    exact prod_eq_one fun a _ => by
      by_cases haT : a ∈ T <;> simp [haT, sum_normalizedBlockWeight_eq_one C coeff a]
  rw [hfib_eq, hcompl, one_mul]

/-- Multilinear convex-combination bound for fixed coins `b : BitString n`: for every `r : ℕ`,
summing products of `coeff a (choice a)` over `T` (`#T = r`) and `choice a ∈ C a` with
`∑ Δ ∈ C a, |coeff a Δ| ≤ α` is bounded by `(8 * d * α) ^ r` via the involutive `ZMod 2`-linear
change of variables `Φ_Δ` and `abs_sum_level_fourierCoeff_polySign_le`. -/
theorem abs_sum_blocks_fixed_coins_le {n d : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) (b : BitString n)
    (C : Fin n → Finset (Finset ℕ))
    (hC : ∀ a : Fin n, ∀ Δ ∈ C a, 0 ∈ Δ ∧ CoinEvent b a.val (blockSpan Δ))
    (coeff : Fin n → Finset ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hα_le : ∀ a : Fin n, ∑ Δ ∈ C a, |coeff a Δ| ≤ α) (r : ℕ) :
    |∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) *
            fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))| ≤
      (8 * (d : ℝ) * α) ^ r := by
  -- Handle `r = 0` directly: the unique empty choice gives `|fourierCoeff (polySign p) ∅| ≤ 1`.
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [powersetCard_zero, sum_singleton, notMem_empty, ↓reduceIte,
      Fintype.piFinset_singleton, prod_empty, one_mul, biUnion_empty, pow_zero]
    exact abs_fourierCoeff_le_one_of_abs_le_one (fun x => (abs_polySign p x).le) ∅
  -- Handle the degenerate `α = 0` case directly since every weight vanishes.
  rcases hα.eq_or_lt with rfl | hα_pos
  · trans (0 : ℝ)
    · refine le_of_eq (abs_eq_zero.2 (sum_eq_zero fun T hT => sum_eq_zero fun choice hch => ?_))
      obtain ⟨a₀, ha₀⟩ : T.Nonempty := card_pos.1 ((mem_powersetCard.1 hT).2.symm ▸ hr_pos)
      have h0 : coordNorm C coeff a₀ = 0 :=
        le_antisymm (hα_le a₀) (sum_nonneg fun _ _ => abs_nonneg _)
      have hΔ : choice a₀ ∈ C a₀ := by simpa [ha₀] using Fintype.mem_piFinset.1 hch a₀
      have hc0 : coeff a₀ (choice a₀) = 0 :=
        abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 _ hΔ)
      rw [prod_eq_zero ha₀ hc0, zero_mul]
    · positivity
  -- Establish pairwise disjointness of coin-compatible blocks across distinct start coordinates.
  have hμ_prod_sum :
      ∑ full ∈ Fintype.piFinset (activeBlockSupport C coeff),
        ∏ a : Fin n, normalizedBlockWeight C coeff a (full a) = 1 := by
    rw [← prod_univ_sum]
    exact prod_eq_one fun a _ => sum_normalizedBlockWeight_eq_one C coeff a
  have hblk_disj (a₁ a₂ : Fin n) (Δ₁ Δ₂ : Finset ℕ) (h₁ : Δ₁ ∈ C a₁) (h₂ : Δ₂ ∈ C a₂)
      (hne : a₁ ≠ a₂) : Disjoint (shiftBlock a₁ Δ₁) (shiftBlock a₂ Δ₂) :=
    disjoint_left.2 fun i hi₁ hi₂ => by
      obtain ⟨h1a, h1m⟩ := (mem_shiftBlock a₁ Δ₁ i).1 hi₁
      obtain ⟨h2a, h2m⟩ := (mem_shiftBlock a₂ Δ₂ i).1 hi₂
      have hu1 : i.val - a₁.val ≤ blockSpan Δ₁ := Finset.le_sup (f := id) h1m
      have hu2 : i.val - a₂.val ≤ blockSpan Δ₂ := Finset.le_sup (f := id) h2m
      rcases lt_trichotomy a₁.val a₂.val with hlt | heq | hgt
      · have hsep := coinEvent_add_lt_of_lt (hC a₁ Δ₁ h₁).2 (hC a₂ Δ₂ h₂).2 hlt
        omega
      · exact hne (Fin.ext heq)
      · have hsep := coinEvent_add_lt_of_lt (hC a₂ Δ₂ h₂).2 (hC a₁ Δ₁ h₁).2 hgt
        omega
  -- Bound each fixed full assignment by `(8 * d * α) ^ r` via the involutive change of variables.
  have hfull_bound (full : Fin n → Finset ℕ)
      (hfull : full ∈ Fintype.piFinset (activeBlockSupport C coeff)) :
      |∑ T ∈ (activeCoords C coeff).powersetCard r,
          (∏ a ∈ T, coordNorm C coeff a * (if coeff a (full a) < 0 then -1 else 1)) *
            fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (full a))| ≤
        (8 * (d : ℝ) * α) ^ r := by
    have hmemC (a : Fin n) (ha : a ∈ activeCoords C coeff) : full a ∈ C a := by
      simpa [activeBlockSupport, ha] using Fintype.mem_piFinset.1 hfull a
    refine abs_sum_powersetCard_biUnion_fourierCoeff_le hp (activeCoords C coeff)
      (fun a => shiftBlock a (full a))
      (fun a ha => (mem_shiftBlock a (full a) a).2 ⟨le_rfl, by simpa using (hC a _ (hmemC a ha)).1⟩)
      (fun a ha j hj hja hjA => disjoint_left.1
        (hblk_disj a j _ _ (hmemC a ha) (hmemC j hjA) hja.symm) hj
        ((mem_shiftBlock j (full j) j).2 ⟨le_rfl, by simpa using (hC j _ (hmemC j hjA)).1⟩))
      (fun a₁ ha₁ a₂ ha₂ hne => hblk_disj a₁ a₂ _ _ (hmemC a₁ ha₁) (hmemC a₂ ha₂) hne)
      (fun a => coordNorm C coeff a * (if coeff a (full a) < 0 then -1 else 1))
      hα_pos (fun a _ => ?_) r
    have hsgn1 : |(if coeff a (full a) < 0 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> norm_num
    rw [abs_mul, hsgn1, mul_one, abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    exact hα_le a
  -- Combine via the convex-combination decoupling identity and triangle inequality.
  rw [sum_powersetCard_piFinset_eq_avg_piFinset C coeff
    (fun T ch => fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (ch a)))
    (fun T f g hfg => congrArg _ (biUnion_congr rfl fun a ha => by rw [hfg a ha])) r]
  calc |∑ full ∈ Fintype.piFinset (activeBlockSupport C coeff),
          (∏ a : Fin n, normalizedBlockWeight C coeff a (full a)) * _|
      ≤ ∑ full ∈ Fintype.piFinset (activeBlockSupport C coeff),
          |(∏ a : Fin n, normalizedBlockWeight C coeff a (full a)) * _| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ full ∈ Fintype.piFinset (activeBlockSupport C coeff),
          (∏ a : Fin n, normalizedBlockWeight C coeff a (full a)) * (8 * (d : ℝ) * α) ^ r := by
        refine sum_le_sum fun full hfull => ?_
        have hnn : 0 ≤ ∏ a : Fin n, normalizedBlockWeight C coeff a (full a) := by
          refine prod_nonneg fun a _ => ?_
          dsimp only [normalizedBlockWeight]
          split_ifs with ha
          · exact div_nonneg (abs_nonneg _) (mem_filter.1 ha).2.le
          · norm_num
          · norm_num
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hfull_bound full hfull) hnn
    _ = (8 * (d : ℝ) * α) ^ r := by
        rw [← sum_mul, hμ_prod_sum, one_mul]

end Cslib.Probability.CohenPolyPRG
