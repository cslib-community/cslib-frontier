/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.Disjointness
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Foundations.Data.BitString.Positions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal `Ω(n ^ (1 - 2 / k) / p)` streaming lower bounds for frequency moments `F_k` (`k ≥ 3`)

This module combines the multiparty number-in-hand (NIH) unique set-disjointness lower bound in
`CslibFrontier.Computability.Communication.NIH.Disjointness` with the `t`-player `p`-pass
streaming-to-NIH simulation in `CslibFrontier.Computability.Communication.NIH.Protocol` to prove
the optimal **Bar-Yossef–Jayram–Kumar–Sivakumar** (2004) and **Jayram** (2009) polynomial streaming
space lower bounds for approximating higher frequency moments `F_k` (`k ≥ 3`)
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009, Theorem 7, pp. 562–573], sharpening the Alon–Matias–Szegedy `Ω(n ^ (1 - 5 / k))`
(`k ≥ 6`) bound [AlonMatiasSzegedy1999, Section 3]:

1. **`F_k` separation on `UniqueDisjointDomain t n` (`disjStream`,
   `length_disjStream_le_of_mem_uniqueDisjoint`, `freqMoment_disjStream_le_of_disjoint`,
   `pow_le_freqMoment_disjStream_of_not_disjoint`):**
   Encoding each player's `n`-bit vector as the list of its `true` indices via
   `BitString.positions` produces a concatenated stream `disjStream x : List (Fin n)` of length at
   most `n + t - 1` on every `x ∈ UniqueDisjointDomain t n`, with
   `freqMoment k (disjStream x) ≤ n` when the players are disjoint and
   `t ^ k ≤ freqMoment k (disjStream x)` when they share a unique common coordinate.
2. **Optimal `Ω(n ^ (1 - 2 / k) / p)` `p`-pass and one-pass lower bounds for `F_k` (`k ≥ 3`):**
   Choosing `t = ⌈(3 * n) ^ (1 / k)⌉` forces any randomized `p`-pass streaming algorithm (`p ≥ 1`)
   approximating `freqMoment k` (`k ≥ 3`) within relative error `ε < 1 / 2` and failure probability
   at most `1 / 3` on streams of length at most `2 * n` over `Fin n` to satisfy
   `(n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((p * b + 1 : ℕ) : ℝ)`
   (`freqMoment_multiPass_rpow_lower_bound`). Specializing to `p = 1` via `Algorithm.toMultiPass`
   gives the one-pass bound directly on canonical `Cslib.Streaming.Randomized`
   (`freqMoment_onePass_rpow_lower_bound`).

## Scope

Lower bounds are stated directly on `Cslib.Streaming.MultiPass.Randomized` and
`Cslib.Streaming.Randomized` using their canonical `Solves` predicates and the standard `(1 ± ε)`
frequency-moment approximation relation `fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s`.
Public randomness is free and only the working memory `b` between stream items is charged, so the
bounds apply immediately to private-coin and seed-charged algorithms as well.

## Main definitions

* `Cslib.Streaming.disjStream`: reduction from `t`-party unique set disjointness to a stream over
  `Fin n` via `BitString.positions`.

## Main results

* `Cslib.Streaming.length_disjStream_le_of_mem_uniqueDisjoint`,
  `Cslib.Streaming.freqMoment_disjStream_le_of_disjoint`,
  `Cslib.Streaming.pow_le_freqMoment_disjStream_of_not_disjoint`: stream length and `F_k` gap on
  `UniqueDisjointDomain t n`.
* `Cslib.Streaming.freqMoment_multiPass_space_lower_bound`: parametric `(t, δ)` lower bound for
  `p`-pass `F_k` approximation.
* `Cslib.Streaming.freqMoment_multiPass_rpow_lower_bound`: optimal `Ω(n ^ (1 - 2 / k) / p)`
  `p`-pass streaming lower bound for all `k ≥ 3`.
* `Cslib.Streaming.freqMoment_onePass_rpow_lower_bound`: optimal `Ω(n ^ (1 - 2 / k))` one-pass
  streaming lower bound on `Cslib.Streaming.Randomized` for all `k ≥ 3`.

## References

* [N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*, Section 3][AlonMatiasSzegedy1999]
* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, D. Sivakumar, *An information statistics approach to
  data stream and communication complexity*, Section 3, Theorem 3.1, pp. 708–709; Section 7,
  Theorem 7.1][BarYossefJayramKumarSivakumar2004]
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*, Theorem 7, pp. 562–573][Jayram2009]
-/

public section

namespace Cslib.Streaming

open Cslib.Communication

/-! ### Section 1: Reduction from `UniqueDisjointDomain t n` to `freqMoment k` -/

section DisjointnessReduction

/-- The concatenated `t`-player stream over `Fin n` encoding a `t`-party disjointness instance via
`BitString.positions`. -/
@[expose] def disjStream {t n : ℕ} (x : Fin t → BitString n) : List (Fin n) :=
  NIH.fullStream (fun _ => BitString.positions) x

private theorem count_positions {n : ℕ} (v : BitString n) (i : Fin n) :
    (BitString.positions v).count i = if v i = true then 1 else 0 := by
  cases hv : v i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact List.count_eq_zero.2 fun hmem =>
      Bool.noConfusion (hv.symm.trans (BitString.mem_positions.1 hmem))
  | true =>
    simp only [↓reduceIte]
    exact Nat.le_antisymm
      (List.nodup_iff_count_le_one.1 (BitString.nodup_positions v) i)
      (List.count_pos_iff.2 (BitString.mem_positions.2 hv))

private theorem count_disjStream {t n : ℕ} (x : Fin t → BitString n) (i : Fin n) :
    (disjStream x).count i = (Finset.univ.filter fun j : Fin t => x j i = true).card := by
  unfold disjStream NIH.fullStream
  rw [List.count_flatMap]
  have hmap : ((List.finRange t).map (List.count i ∘ fun j => BitString.positions (x j))).sum =
      ∑ j : Fin t, (if x j i = true then 1 else 0) := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => count_positions (x j) i
  rw [hmap, Finset.sum_boole, Nat.cast_id]

/-- On any input in `UniqueDisjointDomain t n` (`1 ≤ t`), the concatenated stream `disjStream x`
has length at most `n + t - 1`. -/
theorem length_disjStream_le_of_mem_uniqueDisjoint {t n : ℕ} (ht : 1 ≤ t)
    {x : Fin t → BitString n} (hx : x ∈ NIH.UniqueDisjointDomain t n) :
    (disjStream x).length ≤ n + t - 1 := by
  have hlen : (disjStream x).length = ∑ i : Fin n, (disjStream x).count i := by
    have hsub : (disjStream x).toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hsum := freqMoment_eq_sum_of_subset (k := 1) one_ne_zero hsub
    have hf1 : freqMoment 1 (disjStream x) = (disjStream x).length := by
      unfold freqMoment
      simp only [pow_one]
      induction disjStream x with
      | nil => simp
      | cons a l ih =>
        by_cases ha : a ∈ l
        · have hmem : a ∈ l.toFinset := List.mem_toFinset.2 ha
          rw [List.toFinset_cons, Finset.insert_eq_of_mem hmem, List.length_cons, ← ih,
            ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun b => l.count b) hmem,
            List.count_cons_self]
          have hcongr : ∑ b ∈ l.toFinset.erase a, (a :: l).count b =
              ∑ b ∈ l.toFinset.erase a, l.count b :=
            Finset.sum_congr rfl fun b hb => List.count_cons_of_ne (Finset.ne_of_mem_erase hb).symm
          rw [hcongr]
          omega
        · have hnot : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.1 h)
          rw [List.toFinset_cons, Finset.sum_insert hnot, List.count_cons_self,
            List.count_eq_zero.2 ha, List.length_cons, ← ih]
          have hcongr : ∑ b ∈ l.toFinset, (a :: l).count b = ∑ b ∈ l.toFinset, l.count b :=
            Finset.sum_congr rfl fun b hb =>
              List.count_cons_of_ne fun hba => hnot (by rwa [hba])
          rw [hcongr]
          omega
    rw [← hf1, hsum]
    exact Finset.sum_congr rfl fun _ _ => pow_one _
  rw [hlen]
  by_cases hall : ∃ i₀ : Fin n, ∀ j : Fin t, x j i₀ = true
  · obtain ⟨i₀, hi₀⟩ := hall
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hc0 : (disjStream x).count i₀ = t := by
      rw [count_disjStream]
      have : (Finset.univ.filter fun j : Fin t => x j i₀ = true) = Finset.univ := by
        ext j; simp [hi₀ j]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (disjStream x).count i ≤ n - 1 := by
      calc ∑ i ∈ Finset.univ.erase i₀, (disjStream x).count i
          ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
            rw [count_disjStream]
            rcases hx.1 i with huniq | hall_i
            · exact Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ =>
                huniq j₁ j₂ (Finset.mem_filter.1 hj₁).2 (Finset.mem_filter.1 hj₂).2
            · exact absurd (hx.2 i i₀ hall_i hi₀) hne
        _ = (Finset.univ.erase i₀).card := by simp
        _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact i₀.elim0
    omega
  · push Not at hall
    have hle : ∑ i : Fin n, (disjStream x).count i ≤ n := by
      calc ∑ i : Fin n, (disjStream x).count i
          ≤ ∑ _i : Fin n, 1 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [count_disjStream]
            rcases hx.1 i with huniq | hall_i
            · exact Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ =>
                huniq j₁ j₂ (Finset.mem_filter.1 hj₁).2 (Finset.mem_filter.1 hj₂).2
            · obtain ⟨j, hj⟩ := hall i
              exact absurd (hall_i j) hj
        _ = n := by simp
    omega

/-- On any disjoint instance (`disjointness t n x = true`) in `UniqueDisjointDomain t n`, every
coordinate occurs at most once, so `freqMoment k (disjStream x) ≤ n` for every `k ≥ 1`. -/
theorem freqMoment_disjStream_le_of_disjoint {t n k : ℕ} (hk : 1 ≤ k)
    {x : Fin t → BitString n} (hx : x ∈ NIH.UniqueDisjointDomain t n)
    (hdisj : NIH.disjointness t n x = true) :
    freqMoment k (disjStream x) ≤ n := by
  rw [freqMoment_eq_sum_of_subset (by omega : k ≠ 0) (Finset.subset_univ _)]
  have hfa : ∀ i : Fin n, ∃ j : Fin t, x j i = false := by
    simpa [NIH.disjointness] using hdisj
  calc ∑ i : Fin n, (disjStream x).count i ^ k
      ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hc1 : (disjStream x).count i ≤ 1 := by
          rw [count_disjStream]
          rcases hx.1 i with huniq | hall_i
          · exact Finset.card_le_one.2 fun j₁ hj₁ j₂ hj₂ =>
              huniq j₁ j₂ (Finset.mem_filter.1 hj₁).2 (Finset.mem_filter.1 hj₂).2
          · obtain ⟨j, hj⟩ := hfa i
            exact Bool.noConfusion (hj.symm.trans (hall_i j))
        calc (disjStream x).count i ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hc1 k
          _ = 1 := one_pow k
    _ = n := by simp

/-- On any intersecting instance (`disjointness t n x = false`), some coordinate occurs `t` times,
so `t ^ k ≤ freqMoment k (disjStream x)` for every `k ≥ 1`. -/
theorem pow_le_freqMoment_disjStream_of_not_disjoint {t n k : ℕ} (hk : 1 ≤ k)
    {x : Fin t → BitString n} (hnd : NIH.disjointness t n x = false) :
    t ^ k ≤ freqMoment k (disjStream x) := by
  have hex : ∃ i : Fin n, ∀ j : Fin t, x j i = true := by
    have hnot : ¬ ∀ i : Fin n, ∃ j : Fin t, x j i = false := by
      simpa [NIH.disjointness] using hnd
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, fun j => Bool.eq_true_of_not_eq_false (hi j)⟩
  obtain ⟨i₀, hi₀⟩ := hex
  rw [freqMoment_eq_sum_of_subset (by omega : k ≠ 0) (Finset.subset_univ _)]
  have hsingle : (disjStream x).count i₀ ^ k ≤ ∑ i : Fin n, (disjStream x).count i ^ k :=
    Finset.single_le_sum (f := fun i => (disjStream x).count i ^ k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have hc : (disjStream x).count i₀ = t := by
    rw [count_disjStream]
    have : (Finset.univ.filter fun j : Fin t => x j i₀ = true) = Finset.univ := by
      ext j; simp [hi₀ j]
    rw [this, Finset.card_univ, Fintype.card_fin]
  rwa [hc] at hsingle

end DisjointnessReduction

/-! ### Section 2: Optimal `Ω(n ^ (1 - 2 / k) / p)` `p`-pass and one-pass `F_k` lower bounds -/

section FrequencyMomentBounds

/-- Reduction from `p`-pass `F_k` approximation to `t`-party NIH unique set disjointness. -/
private theorem nihEcomplexity_uniqueDisjoint_le_of_solves_freqMoment {σ : Type*}
    {n k p t m b : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hp : 0 < p) (ht : 2 ≤ t)
    (htk : 3 * n ≤ t ^ k) (hm : n + t - 1 ≤ m) {ε δ : ℝ} (hε : ε < 1 / 2)
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (hSpace : μ.SpaceLE p m b)
    (hSolves : μ.Solves p δ (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) m) :
    ViewProtocol.PublicCoin.ecomplexity NIH.view δ (fun x z => NIH.disjointness t n x = z)
      (NIH.UniqueDisjointDomain t n) ≤ (p * t - 1) * b + 1 := by
  classical
  let thresh : ℝ := (3 / 2 : ℝ) * (n : ℝ)
  let d : ℝ → Bool := fun y => decide (y < thresh)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hdec : ∀ x ∈ NIH.UniqueDisjointDomain t n, ∀ y : ℝ,
      |y - freqMoment k (disjStream x)| ≤ ε * freqMoment k (disjStream x) →
        d y = NIH.disjointness t n x := by
    intro x hx y hy
    have hyb := abs_le.1 hy
    cases hdisj : NIH.disjointness t n x with
    | true =>
      have hFk : (freqMoment k (disjStream x) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast freqMoment_disjStream_le_of_disjoint hk hx hdisj
      have hlt : y < thresh := by
        dsimp only [thresh]
        by_cases hFk0 : freqMoment k (disjStream x) = 0
        · rw [hFk0, Nat.cast_zero, mul_zero, sub_zero] at hyb
          linarith
        · have hFk_pos : (0 : ℝ) < (freqMoment k (disjStream x) : ℝ) :=
            Nat.cast_pos.2 (Nat.pos_of_ne_zero hFk0)
          nlinarith
      simp [d, hlt]
    | false =>
      have hFk : (t ^ k : ℝ) ≤ (freqMoment k (disjStream x) : ℝ) := by
        exact_mod_cast pow_le_freqMoment_disjStream_of_not_disjoint hk hdisj
      have h3n : (3 * n : ℝ) ≤ (t ^ k : ℝ) := by exact_mod_cast htk
      have hge : thresh ≤ y := by dsimp only [thresh]; nlinarith
      simp [d, not_lt.2 hge]
  have hlen : ∀ x ∈ NIH.UniqueDisjointDomain t n, (disjStream x).length ≤ m := fun x hx =>
    (length_disjStream_le_of_mem_uniqueDisjoint (by omega) hx).trans hm
  have herr : ∀ x ∈ NIH.UniqueDisjointDomain t n,
      μ.errorProb p (fun _ y => d y = NIH.disjointness t n x) (disjStream x) ≤ δ := by
    intro x hx
    unfold MultiPass.Randomized.errorProb
    refine (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ fun A ⟨hA, _⟩ => ?_)).trans (hSolves (disjStream x) (hlen x hx))
    exact fun happ => hA (hdec x hx _ happ)
  exact NIH.ecomplexity_le_of_multiPass_spaceLE μ (by omega : 0 < t) hp hSpace
    (fun _ => BitString.positions) (NIH.UniqueDisjointDomain t n) hlen d (NIH.disjointness t n) herr

/-- **Parametric `(t, δ)` `p`-pass streaming lower bound for `F_k`**
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009, Theorem 7, pp. 562–573]: if `3 * n ≤ t ^ k` (`2 ≤ t`, `1 ≤ k`, `1 ≤ p`), `ε < 1 / 2`,
`δ ≤ 1 / 2`, and a randomized `p`-pass streaming algorithm `μ` uses at most `b` bits of memory on
streams of length at most `m` (`n + t - 1 ≤ m`) to approximate `freqMoment k` within relative error
`ε` and failure probability at most `δ`, then
`n * (√(1 - δ) - √δ)² / (4 * t) ≤ (p * t - 1) * b + 1`. -/
theorem freqMoment_multiPass_space_lower_bound {σ : Type*} {n k p t m b : ℕ}
    (hk : 1 ≤ k) (hp : 0 < p) (ht : 2 ≤ t) (htk : 3 * n ≤ t ^ k) (hm : n + t - 1 ≤ m)
    {ε δ : ℝ} (hε : ε < 1 / 2) (hδ : δ ≤ 1 / 2)
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (hSpace : μ.SpaceLE p m b)
    (hSolves : μ.Solves p δ (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) m) :
    (n : ℝ) * ((Real.sqrt (1 - δ) - Real.sqrt δ) ^ 2 / (4 * t)) ≤
      ((p * t - 1) * b + 1 : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.cast_zero, zero_mul]; positivity
  have hcc := nihEcomplexity_uniqueDisjoint_le_of_solves_freqMoment
    (Nat.pos_of_ne_zero hn0) hk hp ht htk hm hε μ hSpace hSolves
  obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp hcc
  exact NIH.le_depth_of_solves_uniqueDisjoint ht hδ π hπ hdepth

/-- Helper: `2 ≤ ⌈(3 * n) ^ (1 / k)⌉`, `3 * n ≤ t ^ k`, `t ≤ n`, and
`t ^ 2 ≤ 12 * n ^ (2 / k)` for `k ≥ 3` and `n ≥ 4`. -/
private theorem optimal_players_bounds {n k : ℕ} (hk : 3 ≤ k) (hn : 4 ≤ n) :
    let t := Nat.ceil ((3 * n : ℝ) ^ (1 / (k : ℝ)))
    2 ≤ t ∧ 3 * n ≤ t ^ k ∧ t ≤ n ∧
      (t : ℝ) ^ 2 ≤ 12 * (n : ℝ) ^ (2 / (k : ℝ)) := by
  intro t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h3n_pos : (0 : ℝ) < (3 * n : ℝ) := by positivity
  have h3n_ge1 : (1 : ℝ) ≤ (3 * n : ℝ) := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr_ge1 : (1 : ℝ) ≤ (3 * n : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow h3n_ge1 (by positivity)
  have ht_ge2 : 2 ≤ t := by
    have hgt1 : ((1 : ℕ) : ℝ) < (3 * n : ℝ) ^ (1 / (k : ℝ)) := by
      have h3n_gt1 : (1 : ℝ) < (3 * n : ℝ) := by
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simpa only [Nat.cast_one] using Real.one_lt_rpow h3n_gt1 (by positivity)
    exact Nat.lt_ceil.2 hgt1
  have h3n_le_tk : 3 * n ≤ t ^ k := by
    have hle : (3 * n : ℝ) ^ (1 / (k : ℝ)) ≤ (t : ℝ) := Nat.le_ceil _
    have hpow : ((3 * n : ℝ) ^ (1 / (k : ℝ))) ^ k ≤ (t : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) hle k
    have hlhs : ((3 * n : ℝ) ^ (1 / (k : ℝ))) ^ k = (3 * n : ℝ) := by
      rw [← Real.rpow_natCast ((3 * n : ℝ) ^ (1 / (k : ℝ))) k, ← Real.rpow_mul h3n_pos.le]
      have : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_pos.ne'
      rw [this, Real.rpow_one]
    rw [hlhs] at hpow
    exact_mod_cast hpow
  have ht_le_n : t ≤ n := by
    refine Nat.ceil_le.2 ?_
    have h3n_le_nk : (3 * n : ℝ) ≤ (n : ℝ) ^ k := by
      have h3n_le_n3 : 3 * n ≤ n ^ 3 := by
        have : n ^ 3 = n * (n * n) := by ring
        nlinarith
      have hn3_le_nk : n ^ 3 ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast h3n_le_n3.trans hn3_le_nk
    calc (3 * n : ℝ) ^ (1 / (k : ℝ))
        ≤ ((n : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow h3n_pos.le h3n_le_nk (by positivity)
      _ = (n : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul hn_pos.le,
            mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  have ht_sq : (t : ℝ) ^ 2 ≤ 12 * (n : ℝ) ^ (2 / (k : ℝ)) := by
    have ht_lt : (t : ℝ) < (3 * n : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht_le2 : (t : ℝ) ≤ 2 * (3 * n : ℝ) ^ (1 / (k : ℝ)) := by linarith
    have hsq1 : (t : ℝ) ^ 2 ≤ 4 * (3 * n : ℝ) ^ (2 / (k : ℝ)) := by
      have h1 : (t : ℝ) ^ 2 ≤ (2 * (3 * n : ℝ) ^ (1 / (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le2 2
      have h2 : (2 * (3 * n : ℝ) ^ (1 / (k : ℝ))) ^ 2 =
          4 * ((3 * n : ℝ) ^ (1 / (k : ℝ))) ^ 2 := by ring
      have h3 : ((3 * n : ℝ) ^ (1 / (k : ℝ))) ^ 2 = (3 * n : ℝ) ^ (2 / (k : ℝ)) := by
        rw [← Real.rpow_natCast ((3 * n : ℝ) ^ (1 / (k : ℝ))) 2, ← Real.rpow_mul h3n_pos.le]
        congr 1
        push_cast
        ring
      linarith
    have hsplit : (3 * n : ℝ) ^ (2 / (k : ℝ)) =
        (3 : ℝ) ^ (2 / (k : ℝ)) * (n : ℝ) ^ (2 / (k : ℝ)) :=
      Real.mul_rpow (by norm_num) hn_pos.le
    have h3pow : (3 : ℝ) ^ (2 / (k : ℝ)) ≤ 3 := by
      have hexp : 2 / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      calc (3 : ℝ) ^ (2 / (k : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 3 := Real.rpow_one 3
    have hmul : 4 * (3 * n : ℝ) ^ (2 / (k : ℝ)) ≤ 12 * (n : ℝ) ^ (2 / (k : ℝ)) := by
      rw [hsplit]
      have hnp : (0 : ℝ) ≤ (n : ℝ) ^ (2 / (k : ℝ)) := by positivity
      nlinarith
    exact hsq1.trans hmul
  exact ⟨ht_ge2, h3n_le_tk, ht_le_n, ht_sq⟩

/-- **Optimal `Ω(n ^ (1 - 2 / k) / p)` `p`-pass streaming space lower bound for `F_k` (`k ≥ 3`)**
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009, Theorem 7, pp. 562–573]: for every `k ≥ 3`, `n ≥ 4`, `p ≥ 1`, and relative error
`ε < 1 / 2`, any randomized `p`-pass streaming algorithm approximating `freqMoment k` with failure
probability at most `1 / 3` on streams of length at most `2 * n` over `Fin n` using `b` bits of
memory satisfies `(n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((p * b + 1 : ℕ) : ℝ)`. -/
theorem freqMoment_multiPass_rpow_lower_bound {σ : Type*} {n k p b : ℕ}
    (hk : 3 ≤ k) (hn : 4 ≤ n) (hp : 0 < p) {ε : ℝ} (hε : ε < 1 / 2)
    (μ : MultiPass.Randomized σ (Fin n) ℝ) (hSpace : μ.SpaceLE p (2 * n) b)
    (hSolves : μ.Solves p (1 / 3) (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) (2 * n)) :
    (n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((p * b + 1 : ℕ) : ℝ) := by
  let t := Nat.ceil ((3 * n : ℝ) ^ (1 / (k : ℝ)))
  obtain ⟨ht2, h3n, htn, htsq⟩ := optimal_players_bounds hk hn
  have hcc := nihEcomplexity_uniqueDisjoint_le_of_solves_freqMoment
    (by omega : 0 < n) (by omega : 1 ≤ k) hp ht2 h3n (by omega : n + t - 1 ≤ 2 * n)
    hε μ hSpace hSolves
  obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp hcc
  have hnat72 : n ≤ 72 * t * ((p * t - 1) * b + 1) :=
    NIH.le_depth_of_solves_uniqueDisjoint_one_third ht2 π hπ hdepth
  have h72 : (n : ℝ) ≤ 72 * (t : ℝ) * (((p * t - 1) * b + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat72
  have hcomb : ((t : ℝ)) * (((p * t - 1) * b + 1 : ℕ) : ℝ) ≤
      (t : ℝ) ^ 2 * ((p * b + 1 : ℕ) : ℝ) := by
    have hnat : t * ((p * t - 1) * b + 1) ≤ t * t * (p * b + 1) := by
      have hsub : (p * t - 1) * b ≤ p * t * b := Nat.mul_le_mul_right b (Nat.sub_le _ 1)
      have h1 : t * ((p * t - 1) * b + 1) ≤ t * (p * t * b + 1) :=
        Nat.mul_le_mul_left t (Nat.add_le_add_right hsub 1)
      have h2 : t * (p * t * b + 1) ≤ t * t * (p * b + 1) := by
        have ht1 : t ≤ t * t := Nat.le_mul_self t
        have hring : t * (p * t * b) = t * t * (p * b) := by ring
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, hring]
        exact Nat.add_le_add_left ht1 _
      exact h1.trans h2
    have hcast : (t : ℝ) * (((p * t - 1) * b + 1 : ℕ) : ℝ) ≤
        ((t * t : ℕ) : ℝ) * ((p * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [sq, Nat.cast_mul] using hcast
  have hn_le : (n : ℝ) ≤ 864 * (n : ℝ) ^ (2 / (k : ℝ)) * ((p * b + 1 : ℕ) : ℝ) := by
    calc (n : ℝ)
        ≤ 72 * ((t : ℝ) * (((p * t - 1) * b + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ 72 * ((t : ℝ) ^ 2 * ((p * b + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (by norm_num)
      _ ≤ 72 * ((12 * (n : ℝ) ^ (2 / (k : ℝ))) * ((p * b + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right htsq (Nat.cast_nonneg _)
      _ = 864 * (n : ℝ) ^ (2 / (k : ℝ)) * ((p * b + 1 : ℕ) : ℝ) := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow_split : (n : ℝ) = (n : ℝ) ^ (2 / (k : ℝ)) * (n : ℝ) ^ (1 - 2 / (k : ℝ)) := by
    rw [← Real.rpow_add hn_pos]
    simp
  rw [hrpow_split] at hn_le
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 / (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  nlinarith

/-- **Optimal `Ω(n ^ (1 - 2 / k))` one-pass streaming space lower bound for `F_k` (`k ≥ 3`)**
directly on canonical `Cslib.Streaming.Randomized`
[BarYossefJayramKumarSivakumar2004, Section 3, Theorem 3.1, pp. 708–709; Section 7, Theorem 7.1],
[Jayram2009, Theorem 7, pp. 562–573]: for every `k ≥ 3`, `n ≥ 4`, and `ε < 1 / 2`, every one-pass
randomized streaming algorithm approximating `freqMoment k` within relative error `ε` and error at
most `1 / 3` on streams of length at most `2 * n` over `Fin n` using `b` bits of memory satisfies
`(n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((b + 1 : ℕ) : ℝ)`. -/
theorem freqMoment_onePass_rpow_lower_bound {σ : Type*} {n k b : ℕ}
    (hk : 3 ≤ k) (hn : 4 ≤ n) {ε : ℝ} (hε : ε < 1 / 2)
    (μ : Streaming.Randomized σ (Fin n) ℝ)
    (hSpace : μ.SpaceLE (2 * n) b)
    (hSolves : μ.Solves (1 / 3) (fun s y => |y - freqMoment k s| ≤ ε * freqMoment k s) (2 * n)) :
    (n : ℝ) ^ (1 - 2 / (k : ℝ)) ≤ 864 * ((b + 1 : ℕ) : ℝ) := by
  simpa only [one_mul] using freqMoment_multiPass_rpow_lower_bound hk hn one_pos hε
    (μ.map Algorithm.toMultiPass) (MultiPass.Randomized.spaceLE_map_toMultiPass hSpace)
    (MultiPass.Randomized.solves_map_toMultiPass hSolves)

end FrequencyMomentBounds

end Cslib.Streaming
