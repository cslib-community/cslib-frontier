/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Redundancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import CslibFrontier.Foundations.Data.BitString.List.RankCode
import CslibFrontier.Foundations.Data.BitString.Combination
import Mathlib.Data.Bool.Count
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.List

/-!
# Markov's prefix codes: counting, completeness, and redundancy `(3/2) log₂ log₂ n`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, p. 591] describe Markov's
languages `K(i, n)` and `K(n) = ⋃ᵢ K(i, n)` over `{0, 1}` (`Cslib.Language.MarkovLayer`,
`Cslib.Language.markovCode`) and state, besides the facts proved in
`CslibFrontier.Computability.Languages.Code.Redundancy`, that "every word is a prefix of some word
in `K(n)`", that `|K(i, n)| = binom(n i + 1, i) / (n i + 1)`, and that for an injective,
length-monotonic `κ` with `K_κ = K(2)` one computes `lim ϱ_κ(i) / ((3/2) log₂ log₂ i) ≤ 1`,
which gives Theorem 11.5(2) (p. 590): for `r = 2` there is an injective, length-monotonic `κ`
with `K_κ ∈ L_p ∩ L_ol-free` and `ϱ_κ(n) ≲ (3/2) log₂ log₂ n`, where `f ≲ g` means
`limsup f(n) / g(n) ≤ 1`. The chapter gives no proofs; the proofs here are original.

This module proves:

* the count `(n i + 1) |K(i, n)| = binom(n i + 1, i)` (`Cslib.Language.mul_ncard_markovLayer`),
  by the cycle lemma: every word of length `n i + 1` with `i` letters `1` has weight `-1`, exactly
  one of its rotations satisfies the characterization `Cslib.Language.mem_markovCode_iff`, and the
  rotations of a word of `K(i, n)` are distinct; for `n = 2`, `|K(i, 2)|` is the Catalan number
  (`Cslib.Language.ncard_markovLayer_two`);
* the completeness claim, corrected: read literally it is false, since `00` is a prefix of no
  word of `K(n)` (`Cslib.Language.not_forall_exists_prefix_markovCode`); every word is a prefix
  of a concatenation of words of `K(n)`, i.e. of a word of `K(n)*`
  (`Cslib.Language.exists_prefix_flatten_markovCode`);
* the redundancy bound `ϱ_κ(n) ≤ (3/2) log₂ log₂ n + 7` for `n ≥ 8` and every length-monotonic
  `κ` with `K_κ = K(2)` (`Cslib.Language.redundancy_le_of_range_eq_markovCode`);
* Theorem 11.5(2) (`Cslib.Language.exists_isPrefixFree_isOverlapFree_redundancy_le`).

The bound uses that the `n` code words `κ(0), …, κ(n - 1)` include all of `K(k, 2)` when
`|κ(n)| = 2k + 3`, so the Catalan number `C_k` is at most `n`, together with the elementary
estimate `16^k ≤ (4k + 1) binom(2k, k)²`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Filter Topology Finset

private theorem markovLayer_zero_iff {n : ℕ} {w : List Bool} :
    MarkovLayer n 0 w ↔ w = [false] := by
  refine ⟨fun h => ?_, fun h => h ▸ .zero⟩
  generalize hi : 0 = i at h
  cases h with
  | zero => rfl
  | cons => omega

private theorem markovLayer_two_succ_iff {i : ℕ} {w : List Bool} :
    MarkovLayer 2 (i + 1) w ↔ ∃ j₁ j₂ u v, j₁ + j₂ = i ∧ MarkovLayer 2 j₁ u ∧
      MarkovLayer 2 j₂ v ∧ w = true :: (u ++ v) := by
  constructor
  · intro h
    generalize hi : i + 1 = k at h
    cases h with
    | zero => omega
    | cons j ws hw =>
      refine ⟨j 0, j 1, ws 0, ws 1, ?_, hw 0, hw 1, by simp [List.ofFn_succ]⟩
      simp only [Fin.sum_univ_two] at hi
      omega
  · rintro ⟨j₁, j₂, u, v, rfl, hu, hv, rfl⟩
    simpa [Fin.sum_univ_two, List.ofFn_succ] using
      MarkovLayer.cons ![j₁, j₂] ![u, v] (Fin.forall_fin_two.2 ⟨hu, hv⟩)

private theorem finite_setOf_markovLayer (n i : ℕ) : {w | MarkovLayer n i w}.Finite :=
  (List.finite_length_eq Bool (n * i + 1)).subset fun _ hw => MarkovLayer.length_eq hw

/-- The words of `K(i, n)`, as a finset. -/
private noncomputable def layer (n i : ℕ) : Finset (List Bool) :=
  (finite_setOf_markovLayer n i).toFinset

private theorem mem_layer {n i : ℕ} {w : List Bool} : w ∈ layer n i ↔ MarkovLayer n i w :=
  Set.Finite.mem_toFinset _

/-- Words `1uv` with `u, v ∈ K(2)` determine `u` and `v`. -/
private theorem cons_append_inj {u v u' v' : List Bool} (hu : u ∈ markovCode 2)
    (hu' : u' ∈ markovCode 2) (h : true :: (u ++ v) = true :: (u' ++ v')) : u = u' ∧ v = v' :=
  Cslib.BitString.append_inj_of_isPrefixFree (isPrefixFree_markovCode 2) hu hu'
    (List.cons_injective h)

private theorem card_layer_two (i : ℕ) : (layer 2 i).card = catalan i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases i with _ | m
  · have : layer 2 0 = {[false]} := by ext w; simp [mem_layer, markovLayer_zero_iff]
    simp [this]
  have hT : layer 2 (m + 1) = (antidiagonal m).biUnion fun p =>
      (layer 2 p.1 ×ˢ layer 2 p.2).image fun x => true :: (x.1 ++ x.2) := by
    ext w
    simp only [mem_layer, markovLayer_two_succ_iff, mem_biUnion, mem_antidiagonal, mem_image,
      mem_product]
    constructor
    · rintro ⟨j₁, j₂, u, v, h, hu, hv, rfl⟩
      exact ⟨(j₁, j₂), h, (u, v), ⟨hu, hv⟩, rfl⟩
    · rintro ⟨⟨j₁, j₂⟩, h, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact ⟨j₁, j₂, u, v, h, hu, hv, rfl⟩
  rw [hT, card_biUnion, catalan_succ']
  · refine sum_congr rfl fun p hp => ?_
    have hp' := mem_antidiagonal.1 hp
    rw [card_image_of_injOn, card_product, ih _ (by omega), ih _ (by omega)]
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_layer] at huv huv'
    obtain ⟨rfl, rfl⟩ := cons_append_inj ⟨_, huv.1⟩ ⟨_, huv'.1⟩ h
    rfl
  · intro p hp q hq hpq
    refine disjoint_left.2 fun w hw hw' => hpq ?_
    simp only [mem_image, mem_product, mem_layer, Prod.exists] at hw hw'
    obtain ⟨u, v, ⟨hu, -⟩, rfl⟩ := hw
    obtain ⟨u', v', ⟨hu', -⟩, h⟩ := hw'
    obtain ⟨rfl, -⟩ := cons_append_inj ⟨_, hu'⟩ ⟨_, hu⟩ h
    have h1 := hu.length_eq.symm.trans hu'.length_eq
    have hp' := mem_antidiagonal.1 (mem_coe.1 hp)
    have hq' := mem_antidiagonal.1 (mem_coe.1 hq)
    ext <;> omega

/-- [JurgensenKonstantinidis1997, p. 591] for `n = 2`: `K(i, 2)` has
`binom(2i + 1, i) / (2i + 1)` words, the Catalan number `C_i`. -/
theorem ncard_markovLayer_two (i : ℕ) : {w | MarkovLayer 2 i w}.ncard = catalan i := by
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_markovLayer 2 i)]
  exact card_layer_two i

/-- The weight of a word: `n - 1` for each `1`, and `-1` for each `0`. -/
private def wt (n : ℕ) (w : List Bool) : ℤ := ((n : ℤ) - 1) * w.count true - w.count false

private theorem wt_append (n : ℕ) (u v : List Bool) : wt n (u ++ v) = wt n u + wt n v := by
  simp only [wt, List.count_append]
  push_cast
  ring

private theorem mem_markovCode_iff_wt {n : ℕ} {w : List Bool} :
    w ∈ markovCode n ↔ wt n w = -1 ∧ ∀ p t, t ≠ [] → p ++ t = w → 0 ≤ wt n p :=
  mem_markovCode_iff

/-- The cycle lemma, existence: some rotation of a word of weight `-1` lies in `K(n)`. -/
private theorem exists_rotate_mem_markovCode {n : ℕ} {u : List Bool} (hu : wt n u = -1) :
    ∃ k, 1 ≤ k ∧ k ≤ u.length ∧ u.rotate k ∈ markovCode n := by
  classical
  set N := u.length
  have hN : 1 ≤ N := by
    rcases u with _ | ⟨b, u⟩
    · simp [wt] at hu
    · simp [N]
  set s : ℕ → ℤ := fun j => wt n (u.take j)
  have hsN : s N = -1 := by simpa [s, N] using hu
  obtain ⟨j₀, hj₀, hmin⟩ := (Icc 1 N).exists_min_image s ⟨N, by simp [hN]⟩
  have hex : ∃ k, 1 ≤ k ∧ k ≤ N ∧ ∀ j ∈ Icc 1 N, s k ≤ s j :=
    ⟨j₀, (mem_Icc.1 hj₀).1, (mem_Icc.1 hj₀).2, hmin⟩
  obtain ⟨hk1, hkN, hkmin⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hlt : ∀ j, 1 ≤ j → j < k → s k < s j := fun j h1 h2 => by
    have := Nat.find_min hex h2
    push Not at this
    obtain ⟨j', hj', hj'lt⟩ := this h1 (by omega)
    linarith [hkmin j' hj']
  have hdrop : wt n (u.drop k) = -1 - s k := by
    have := wt_append n (u.take k) (u.drop k)
    rw [List.take_append_drop] at this
    simp only [s]
    linarith
  refine ⟨k, hk1, hkN, mem_markovCode_iff_wt.2 ⟨?_, fun p t ht hpt => ?_⟩⟩
  · simpa [wt, (List.rotate_perm u k).count_eq] using hu
  rw [List.rotate_eq_drop_append_take hkN] at hpt
  rcases List.append_eq_append_iff.1 hpt with ⟨a, hA, -⟩ | ⟨c, rfl, hB⟩
  · have hlen : k + p.length ≤ N := by
      have := congrArg List.length hA
      simp only [List.length_drop, List.length_append] at this
      omega
    have hk' : u.take (k + p.length) = u.take k ++ p := by
      rw [List.take_add, hA, List.take_left']
      rfl
    have := hkmin (k + p.length) (mem_Icc.2 ⟨by omega, hlen⟩)
    simp only [s, hk', wt_append] at this
    linarith
  · have hlen : c.length < k := by
      have := congrArg List.length hB
      simp only [List.length_take, List.length_append] at this
      have := List.length_pos_of_ne_nil ht
      omega
    have hc : c = u.take c.length := by
      have := congrArg (List.take c.length) hB
      rw [List.take_take, List.take_left', min_eq_left hlen.le] at this
      · exact this.symm
      · rfl
    rw [wt_append, hdrop, hc]
    rcases Nat.eq_zero_or_pos c.length with h0 | hpos
    · have := hkmin N (mem_Icc.2 ⟨hN, le_rfl⟩)
      simp only [h0, List.take_zero, wt, List.count_nil, Nat.cast_zero, mul_zero, sub_zero]
      linarith
    · have := hlt _ hpos (by simpa using hlen)
      simp only [s] at this ⊢
      linarith

/-- The cycle lemma, uniqueness: no proper rotation of a word of `K(n)` lies in `K(n)`. -/
private theorem rotate_notMem_markovCode {n : ℕ} {w : List Bool} (hw : w ∈ markovCode n) {d : ℕ}
    (hd : 0 < d) (hdw : d < w.length) : w.rotate d ∉ markovCode n := by
  intro h
  obtain ⟨h1, h2⟩ := mem_markovCode_iff_wt.1 hw
  have h3 := (mem_markovCode_iff_wt.1 h).2
  rw [List.rotate_eq_drop_append_take hdw.le] at h3
  have e1 := h3 (w.drop d) (w.take d) (List.ne_nil_of_length_pos (by simp; omega)) rfl
  have e2 := h2 (w.take d) (w.drop d) (List.ne_nil_of_length_pos (by simp; omega))
    (List.take_append_drop d w)
  have := wt_append n (w.take d) (w.drop d)
  rw [List.take_append_drop] at this
  linarith

/-- The `n i + 1` rotations of the words of `K(i, n)` are pairwise distinct. -/
private theorem rotate_injOn_layer {n i : ℕ} :
    Set.InjOn (fun x : List Bool × ℕ => x.1.rotate x.2) ↑(layer n i ×ˢ range (n * i + 1)) := by
  set N := n * i + 1
  have hlen : ∀ {w}, w ∈ layer n i → w.length = N := fun hw => (mem_layer.1 hw).length_eq
  rintro ⟨w, k⟩ hwk ⟨w', k'⟩ hwk' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hwk hwk'
  simp only at h
  have hw := hlen hwk.1
  have hw' := hlen hwk'.1
  -- `w' = w.rotate (k + N - k')`
  have hrot : w' = w.rotate (k + (N - k')) := by
    have := congrArg (List.rotate · (N - k')) h
    simp only [List.rotate_rotate] at this
    rw [this, Nat.add_sub_cancel' hwk'.2.le, ← hw', List.rotate_length]
  have hkk : k = k' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact rotate_notMem_markovCode ⟨i, mem_layer.1 hwk.1⟩ (d := k + (N - k')) (by omega)
        (by omega) (hrot ▸ ⟨i, mem_layer.1 hwk'.1⟩)
    · have : w.rotate (k + (N - k')) = w.rotate (k - k') := by
        rw [show k + (N - k') = k - k' + w.length by omega, ← List.rotate_rotate,
          ← List.length_rotate w (k - k'), List.rotate_length]
      exact rotate_notMem_markovCode ⟨i, mem_layer.1 hwk.1⟩ (d := k - k') (by omega)
        (by omega) (this ▸ hrot ▸ ⟨i, mem_layer.1 hwk'.1⟩)
  subst hkk
  rw [List.rotate_eq_rotate] at h
  rw [h]

/-- [JurgensenKonstantinidis1997, p. 591]: `K(i, n)` has `binom(n i + 1, i) / (n i + 1)` words,
stated without division: `(n i + 1) |K(i, n)| = binom(n i + 1, i)`. The proof is the cycle lemma:
each word of length `n i + 1` with `i` letters `1` has exactly one rotation in `K(i, n)`, and the
`n i + 1` rotations of a word of `K(i, n)` are distinct. -/
theorem mul_ncard_markovLayer (n i : ℕ) :
    (n * i + 1) * {w | MarkovLayer n i w}.ncard = (n * i + 1).choose i := by
  classical
  set N := n * i + 1
  have hW : ∀ u : List Bool, u ∈ (range (N.choose i)).image (Cslib.BitString.unrankCombination N i)
      ↔ u.length = N ∧ u.count true = i := by
    intro u
    constructor
    · rintro hu
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hu
      exact ⟨Cslib.BitString.length_unrankCombination _ _ _,
        Cslib.BitString.count_true_unrankCombination (mem_range.1 hr)⟩
    · rintro ⟨hl, hc⟩
      refine mem_image.2 ⟨Cslib.BitString.rankCombination u, mem_range.2 ?_, ?_⟩
      · simpa [hl, hc] using Cslib.BitString.rankCombination_lt_choose u
      · simpa [hl, hc] using Cslib.BitString.unrankCombination_rankCombination u
  have hlen : ∀ {w}, w ∈ layer n i → w.length = N := fun hw => (mem_layer.1 hw).length_eq
  have himage : (layer n i ×ˢ range N).image (fun x => x.1.rotate x.2) =
      (range (N.choose i)).image (Cslib.BitString.unrankCombination N i) := by
    ext u
    rw [hW, mem_image]
    constructor
    · rintro ⟨⟨w, k⟩, hwk, rfl⟩
      obtain ⟨hw, -⟩ := mem_product.1 hwk
      exact ⟨by simp [hlen hw], by
        rw [(List.rotate_perm w k).count_eq, (mem_layer.1 hw).count_true]⟩
    · rintro ⟨hl, hc⟩
      have hwt : wt n u = -1 := by
        have := List.count_true_add_count_false u
        simp only [wt]
        rw [hc] at this
        have : (u.count false : ℤ) = N - i := by omega
        rw [this, hc]
        push_cast [N]
        ring
      obtain ⟨k, hk1, hkN, j, hj⟩ := exists_rotate_mem_markovCode hwt
      have hji : j = i := by rw [← hj.count_true, (List.rotate_perm u k).count_eq, hc]
      subst hji
      refine ⟨(u.rotate k, N - k), mem_product.2 ⟨mem_layer.2 hj, mem_range.2 (by omega)⟩, ?_⟩
      dsimp only
      rw [List.rotate_rotate, ← hl, Nat.add_sub_cancel' (hl ▸ hkN), List.rotate_length]
  have hinj := rotate_injOn_layer (n := n) (i := i)
  have hcard := card_image_of_injOn hinj
  rw [himage, card_image_of_injOn (fun a ha b hb h => Cslib.BitString.unrankCombination_injective
    (mem_range.1 ha) (mem_range.1 hb) h), card_range, card_product, card_range] at hcard
  rw [Set.ncard_eq_toFinset_card _ (finite_setOf_markovLayer n i)]
  change N * #(layer n i) = _
  rw [hcard, mul_comm]

/-- The completeness claim of [JurgensenKonstantinidis1997, p. 591], "every word is a prefix of
some word in `K(n)`", is false as printed: `00` is a prefix of no word of `K(n)`, since the
prefix code `K(n)` contains `0`. See `exists_prefix_flatten_markovCode` for the corrected
statement. -/
theorem not_forall_exists_prefix_markovCode (n : ℕ) :
    ¬ ∀ u : List Bool, ∃ w ∈ markovCode n, u <+: w := by
  intro h
  obtain ⟨w, hw, hp⟩ := h [false, false]
  obtain rfl : [false] = w :=
    isPrefixFree_markovCode n _ ⟨0, .zero⟩ _ hw ((List.prefix_append [false] [false]).trans hp)
  simpa using hp.length_le

/-- The completeness claim of [JurgensenKonstantinidis1997, p. 591], corrected: every word over
`{0, 1}` is a prefix of a concatenation of words of `K(n)`, that is, of a word of `K(n)*`. -/
theorem exists_prefix_flatten_markovCode (n : ℕ) (u : List Bool) :
    ∃ ws : List (List Bool), (∀ w ∈ ws, w ∈ markovCode n) ∧ u <+: ws.flatten := by
  induction u with
  | nil => exact ⟨[], by simp, List.nil_prefix⟩
  | cons b u ih =>
    obtain ⟨ws, hws, hu⟩ := ih
    have h0 : [false] ∈ markovCode n := ⟨0, .zero⟩
    cases b
    · refine ⟨[false] :: ws, ?_, by simpa using hu⟩
      simpa [h0] using hws
    · set ws' := ws ++ List.replicate n [false]
      have hws' : ∀ w ∈ ws', w ∈ markovCode n := by
        simp only [ws', List.mem_append, List.mem_replicate]
        rintro w (hw | ⟨-, rfl⟩)
        exacts [hws w hw, h0]
      refine ⟨(true :: (ws'.take n).flatten) :: ws'.drop n, ?_, ?_⟩
      · simp only [List.mem_cons]
        rintro w (rfl | hw)
        · exact cons_flatten_mem_markovCode (fun w hw => hws' w (List.mem_of_mem_take hw))
            (by simp [ws'])
        · exact hws' w (List.mem_of_mem_drop hw)
      · rw [List.flatten_cons, List.cons_append, ← List.flatten_append, List.take_append_drop]
        simpa [ws'] using hu.trans (List.prefix_append _ _)

private theorem sixteen_pow_le (k : ℕ) : 16 ^ k ≤ (4 * k + 1) * k.centralBinom ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have hpos : 0 < (k + 1) ^ 2 * (4 * k + 1) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (k + 1) ^ 2 * (4 * k + 1) * 16 ^ (k + 1)
        ≤ 4 * (4 * k + 5) * (2 * k + 1) ^ 2 * 16 ^ k := by
          have : 16 * ((k + 1) ^ 2 * (4 * k + 1)) ≤ 4 * (4 * k + 5) * (2 * k + 1) ^ 2 := by
            ring_nf
            omega
          calc (k + 1) ^ 2 * (4 * k + 1) * 16 ^ (k + 1)
              = 16 * ((k + 1) ^ 2 * (4 * k + 1)) * 16 ^ k := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ this
      _ ≤ 4 * (4 * k + 5) * (2 * k + 1) ^ 2 * ((4 * k + 1) * k.centralBinom ^ 2) := by gcongr
      _ = (4 * k + 1) * (4 * k + 5) * (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by ring
      _ = (k + 1) ^ 2 * (4 * k + 1) * ((4 * (k + 1) + 1) * (k + 1).centralBinom ^ 2) := by
          rw [← h]
          ring

/-- If `C_k ≤ n`, then `16^k ≤ 4 (k + 1)³ n²` and `2^k ≤ 32 n²`. -/
private theorem pow_le_of_catalan_le {k n : ℕ} (h : catalan k ≤ n) :
    2 ^ (4 * k) ≤ 2 ^ 2 * (k + 1) ^ 3 * n ^ 2 ∧ 2 ^ k ≤ 2 ^ 5 * n ^ 2 := by
  have hc : k.centralBinom ≤ (k + 1) * n := by
    rw [← succ_mul_catalan_eq_centralBinom]
    exact Nat.mul_le_mul_left _ h
  have h16 : 2 ^ (4 * k) ≤ 2 ^ 2 * (k + 1) ^ 3 * n ^ 2 := by
    calc 2 ^ (4 * k) = 16 ^ k := by rw [pow_mul]; norm_num
      _ ≤ (4 * k + 1) * k.centralBinom ^ 2 := sixteen_pow_le k
      _ ≤ (4 * k + 4) * ((k + 1) * n) ^ 2 := by gcongr; omega
      _ = 2 ^ 2 * (k + 1) ^ 3 * n ^ 2 := by ring
  refine ⟨h16, Nat.le_of_mul_le_mul_right (c := 8 ^ k) ?_ (by positivity)⟩
  have hk : (k + 1) ^ 3 ≤ 8 ^ (k + 1) := by
    calc (k + 1) ^ 3 ≤ (2 ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
      _ = 8 ^ (k + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 2 ^ k * 8 ^ k = 2 ^ (4 * k) := by rw [show 8 = 2 ^ 3 by rfl, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ 2 * 8 ^ (k + 1) * n ^ 2 := h16.trans (by gcongr)
    _ = 2 ^ 5 * n ^ 2 * 8 ^ k := by ring

/-- The real-logarithm form of `pow_le_of_catalan_le`. -/
private theorem logb_bounds_of_catalan_le {k n : ℕ} (h : catalan k ≤ n) (hn : 1 ≤ n) :
    (4 * k : ℝ) ≤ 2 + 3 * Real.logb 2 (k + 1) + 2 * Real.logb 2 n ∧
      (k : ℝ) ≤ 5 + 2 * Real.logb 2 n := by
  obtain ⟨h1, h2⟩ := pow_le_of_catalan_le h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : ∀ m : ℕ, Real.logb 2 ((2 : ℝ) ^ m) = m := fun m => by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hlog {a b : ℕ} (hab : a ≤ b) (ha : 0 < a) : Real.logb 2 a ≤ Real.logb 2 b :=
    Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast ha) (by exact_mod_cast hab)
  have e1 := hlog h1 (by positivity)
  have e2 := hlog h2 (by positivity)
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at e1 e2
  rw [hl, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), hl, Real.logb_pow, Real.logb_pow] at e1
  rw [hl, Real.logb_mul (by positivity) (by positivity), hl, Real.logb_pow] at e2
  push_cast at e1 e2
  constructor <;> linarith

/-- [JurgensenKonstantinidis1997, p. 591]: if `κ` is length-monotonic and `K_κ = K(2)`, then
`ϱ_κ(n) ≤ (3/2) log₂ log₂ n + 7` for `n ≥ 8`. The source states the consequence
`lim ϱ_κ(n) / ((3/2) log₂ log₂ n) ≤ 1` for injective `κ`; injectivity is not needed. -/
theorem redundancy_le_of_range_eq_markovCode {κ : ℕ → List Bool}
    (hmono : Monotone fun i => (κ i).length) (hrange : Set.range κ = markovCode 2) {n : ℕ}
    (hn : 8 ≤ n) :
    (redundancy κ n : ℝ) ≤ 3 / 2 * Real.logb 2 (Real.logb 2 n) + 7 := by
  obtain ⟨M, hM⟩ : κ n ∈ markovCode 2 := hrange ▸ ⟨n, rfl⟩
  have hred : (redundancy κ n : ℝ) = 2 * M - Nat.log 2 n := by
    simp only [redundancy, Fintype.card_bool, hM.length_eq]
    push_cast
    ring
  set y := Real.logb 2 n
  have hy3 : (3 : ℝ) ≤ y := by
    have : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
    exact (by exact_mod_cast this : (3 : ℝ) ≤ Nat.log 2 n).trans (Real.natLog_le_logb n 2)
  have hyn : y < Nat.log 2 n + 1 := by
    rw [← Real.natFloor_logb_natCast]
    exact Nat.lt_floor_add_one _
  have hLL : 0 ≤ Real.logb 2 y := Real.logb_nonneg one_lt_two (by linarith)
  rcases M with _ | k
  · rw [hred]
    have := (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)
    push_cast
    linarith
  -- all of `K(k, 2)` occurs among `κ 0, …, κ (n - 1)`
  have hcat : catalan k ≤ n := by
    rw [← card_layer_two]
    refine (card_le_card (t := (range n).image κ) fun w hw => ?_).trans
      (card_image_le.trans (card_range n).le)
    obtain ⟨m, rfl⟩ : w ∈ Set.range κ := hrange ▸ ⟨k, mem_layer.1 hw⟩
    refine mem_image.2 ⟨m, mem_range.2 (lt_of_not_ge fun hnm => ?_), rfl⟩
    have := hmono hnm
    simp only [hM.length_eq, (mem_layer.1 hw).length_eq] at this
    omega
  obtain ⟨h1, h2⟩ := logb_bounds_of_catalan_le hcat (by omega)
  have hk : Real.logb 2 ((k : ℝ) + 1) ≤ 2 + Real.logb 2 y := by
    have : Real.logb 2 ((k : ℝ) + 1) ≤ Real.logb 2 (2 ^ 2 * y) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    rwa [Real.logb_mul (by positivity) (by linarith), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] at this
  rw [hred]
  push_cast
  linarith

/-- An injective, length-monotonic enumeration of `K(2)`. -/
private theorem exists_enum_markovCode :
    ∃ κ : ℕ → List Bool, Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧
      Set.range κ = markovCode 2 := by
  open Cslib.BitString in
  let p : ℕ → Prop := fun m => rankEncode m ∈ markovCode 2
  let wit : ℕ → List Bool := fun i => Nat.rec [false] (fun _ w => true :: ([false] ++ w)) i
  have hwit : ∀ i, MarkovLayer 2 i (wit i) := by
    intro i
    induction i with
    | zero => exact .zero
    | succ i ih =>
      exact (markovLayer_two_succ_iff (i := i)).2 ⟨0, i, [false], wit i, zero_add i, .zero, ih, rfl⟩
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun i => rankDecode (wit i)) ?_ ?_
    · intro i j h
      have := congrArg List.length (rankEquiv.symm.injective h)
      rw [(hwit i).length_eq, (hwit j).length_eq] at this
      omega
    · intro i
      exact ⟨i, by simpa [p, rankEncode_rankDecode] using hwit i⟩
  refine ⟨fun n => rankEncode (Nat.nth p n), rankEquiv.injective.comp (Nat.nth_injective hinf),
    fun a b h => ?_, ?_⟩
  · simp only [length_rankEncode]
    exact Nat.log_mono_right (Nat.succ_le_succ (Nat.nth_monotone hinf h))
  · ext w
    refine ⟨fun ⟨n, hn⟩ => hn ▸ Nat.nth_mem_of_infinite hinf n, fun hw => ?_⟩
    obtain ⟨n, hn⟩ : rankDecode w ∈ Set.range (Nat.nth p) := by
      rw [Nat.range_nth_of_infinite hinf]
      simpa [p, rankEncode_rankDecode] using hw
    exact ⟨n, by simp [hn, rankEncode_rankDecode]⟩

/-- [JurgensenKonstantinidis1997, Theorem 11.5(2), p. 590]: over `{0, 1}` there is an injective,
length-monotonic `κ : ℕ → {0, 1}*` whose image (here Markov's `K(2)`) is an overlap-free prefix
code and whose redundancy satisfies `ϱ_κ(n) ≲ (3/2) log₂ log₂ n`: for every `ε > 0`, eventually
`ϱ_κ(n) ≤ (1 + ε) (3/2) log₂ log₂ n`. The proof is original. -/
theorem exists_isPrefixFree_isOverlapFree_redundancy_le :
    ∃ κ : ℕ → List Bool, Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧
      IsPrefixFree (Set.range κ) ∧ IsOverlapFree (Set.range κ) ∧
      ∀ ε > 0, ∀ᶠ n in atTop,
        (redundancy κ n : ℝ) ≤ (1 + ε) * (3 / 2 * Real.logb 2 (Real.logb 2 n)) := by
  obtain ⟨κ, hinj, hmono, hrange⟩ := exists_enum_markovCode
  refine ⟨κ, hinj, hmono, hrange ▸ isPrefixFree_markovCode 2,
    hrange ▸ isOverlapFree_markovCode 2, fun ε hε => ?_⟩
  have hX : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 n)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp
      ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 8, hX.eventually_ge_atTop (14 / (3 * ε))] with n hn hX'
  have h := redundancy_le_of_range_eq_markovCode hmono hrange hn
  have : 14 / 3 ≤ ε * Real.logb 2 (Real.logb 2 n) := by
    rw [div_le_iff₀ (by positivity)] at hX'
    linarith
  nlinarith

end Cslib.Language
