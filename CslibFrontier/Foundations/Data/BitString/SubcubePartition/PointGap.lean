/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeSearch
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeBound
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Factorial
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.GapScale
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.ProductCover
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Square
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Unbounded

/-!
# The logarithmic gap between full-clause maxima

At every positive deficiency, both maxima are attained. Their difference is at most
the floor logarithm of the deficiency. For every positive denominator `q`, arbitrarily
large deficiencies realize at least a proportion `(q-1)/q` of the ceiling logarithm.
The finite degree optimum also exhibits gaps above both point count maxima.

## Main results

* `isGreatest_minimal_pointCount` proves attainment in the class allowing overlaps.
* `pointGap_le_log` gives the upper bound.
* `pointGap_logarithmic` proves the matching lower scale.
* `hittingDegree_gap_logarithmic` and `hittingDegree_gap_unbounded` compare the greatest
  minimum degree of partitions with the two full-clause maxima.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset (PartialAssignment ι)}

/-- A point cell contributes to every variable's degree. -/
theorem pointCount_le_degree (P : Finset (PartialAssignment ι)) (i : ι) :
    pointCount P ≤ degree P i := by
  apply card_le_card
  intro ρ hr
  obtain ⟨hρ, he⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hρ, fun hi => by
    have := PartialAssignment.mem_free.mpr hi
    simp [he] at this⟩

private theorem tight_of_pos (hp : 0 < pointCount P) : Tight P :=
  tight_iff_degree_pos.mpr fun i => hp.trans_le (pointCount_le_degree P i)

omit [DecidableEq ι] in
/-- Some variable in a minimal cover has degree at most the deficiency plus one
and the floor of its base-two logarithm. -/
theorem IsMinimalCover.exists_degree_le_log [Nonempty ι] (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card = Fintype.card ι + k) : ∃ i, degree P i ≤ k + 1 + Nat.log 2 k := by
  by_contra! hgt
  let a := Nat.log 2 k
  have hpow : k + 1 + a + 1 < 2 ^ (a + 1 + 1) := by
    have he : k < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have := Nat.lt_two_pow_self (n := a + 1)
    rw [pow_succ]
    omega
  have := h.degree_bound (by omega) hpow hgt
  omega

/-- The degree bound caps the point count for every minimal cover. -/
theorem IsMinimalCover.pointCount_le_log (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card = Fintype.card ι + k) :
    pointCount P ≤ k + 1 + Nat.log 2 k := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have := card_filter_le P (fun ρ => ρ.free = ∅)
    rw [Fintype.card_eq_zero] at hk
    unfold pointCount
    omega
  | inr hn =>
    obtain ⟨i, hi⟩ := h.exists_degree_le_log hk
    exact (pointCount_le_degree P i).trans hi

variable {k : ℕ}

private theorem upper (k : ℕ) :
    k + 1 + Nat.log 2 k ∈ upperBounds (pointCounts (fun _ => IsMinimalCover) k) := by
  rintro _ ⟨n, P, hp, _, hc, rfl⟩
  exact hp.pointCount_le_log (by simpa using hc)

/-- Both extrema are genuine maxima whenever the deficiency is positive. -/
theorem isGreatest_minimal_pointCount (hk : 0 < k) :
    IsGreatest (pointCounts (fun _ => IsMinimalCover) k)
      (sSup (pointCounts (fun _ => IsMinimalCover) k)) := by
  have hb : BddAbove (pointCounts (fun _ => IsMinimalCover) k) := ⟨_, upper k⟩
  obtain ⟨n, P, hp, ht, hc, hf⟩ := (isGreatest_pointCount hk).1
  have hn : (pointCounts (fun _ => IsMinimalCover) k).Nonempty :=
    ⟨_, n, P, hp.isMinimalCover, ht, hc, hf⟩
  exact ⟨Nat.sSup_mem hn hb, fun _ hx => le_csSup hb hx⟩

/-- The excess of the full-clause maximum for minimal covers over that
for exact partitions. The results below concern positive deficiency. -/
@[expose] noncomputable def pointGap (k : ℕ) : ℕ :=
  sSup (pointCounts (fun _ => IsMinimalCover) k) - sSup (pointCounts (fun _ => IsPartition) k)

private theorem sSup_partitions (hk : 0 < k) :
    sSup (pointCounts (fun _ => IsPartition) k) =
      sInf {u : ℕ | 2 ^ k ∣ u.factorial} :=
  (isGreatest_pointCount hk).csSup_eq

/-- The gap between the two maxima never exceeds the floor logarithm. -/
theorem pointGap_le_log (hk : 0 < k) : pointGap k ≤ Nat.log 2 k := by
  have := upper k (isGreatest_minimal_pointCount hk).1
  have := le_sInf_pow_dvd_factorial Nat.prime_two hk
  rw [pointGap, sSup_partitions hk]
  omega

private theorem square_transfer (r : ℕ) (hr : 3 ≤ r)
    (hL : r + 2 * r * Nat.clog 2 (4 * r + 1) + 2 * r ≤ 2 * r ^ 2) :
    ∃ k, 2 ^ (r ^ 2) ≤ k ∧ k ≤ 2 ^ (2 * r ^ 2 + Nat.clog 2 (2 * r ^ 2 + 1)) ∧
      2 * r ^ 2 ≤ pointGap k + 3 * r + 2 * r * Nat.clog 2 (4 * r + 1) := by
  let s := Nat.clog 2 (2 * r ^ 2 + 1)
  have hs : 2 * r ^ 2 < 2 ^ s := Nat.le_pow_clog (by decide) _
  obtain ⟨k, hk, hl, hu⟩ := exists_deficiency_square hr s
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  obtain ⟨P, hp, hf, hc⟩ := exists_minimalCover_two_blocks r s (by omega)
  have he : P.card = 2 * r ^ 2 + s + k := by omega
  have ht : Tight P := tight_of_pos (by omega)
  have hm := (isGreatest_minimal_pointCount hk0).2
    (show pointCount P ∈ pointCounts (fun _ => IsMinimalCover) k from ⟨_, P, hp, ht, he, rfl⟩)
  have hb := factorial_le_of_square hr hs hk (by omega)
  refine ⟨k, hl, hu, ?_⟩
  rw [pointGap, sSup_partitions hk0]
  omega

/-- In every tail the gap reaches at least a `(q - 1) / q` fraction of the logarithm.
Together with `pointGap_le_log` this gives a limsup of one. -/
theorem pointGap_logarithmic (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 2 ≤ k ∧ (q - 1) * Nat.clog 2 k ≤ q * pointGap k ∧
      pointGap k ≤ Nat.log 2 k := by
  obtain ⟨k, hk, hl⟩ := exists_gap_ge_clog_mul square_transfer q (K + 2) hq
  exact ⟨k, by omega, by omega, hl, pointGap_le_log (by omega)⟩

/-- The finite optimum obeys the same logarithmic degree bound as all minimal covers. -/
theorem hittingDegree_le_log (hk : 2 ≤ k) : hittingDegree k ≤ k + 1 + Nat.log 2 k := by
  obtain ⟨n, P, hp, _, hc, hm⟩ := (isGreatest_hittingDegree hk).1
  obtain ⟨j, _⟩ := hm.1
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := hp.isMinimalCover.exists_degree_le_log (k := k) (by simpa using hc)
  exact (hm.2 (Set.mem_range_self i)).trans hi

/-- Relative to the greatest point count of partitions, the minimum degree optimum
has a logarithmic upper bound and reaches any fraction below half that scale. -/
theorem hittingDegree_gap_logarithmic (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 2 ≤ k ∧
      let f := sSup (pointCounts (fun _ => IsPartition) k)
      2 * q * f + (q - 1) * Nat.clog 2 k ≤ 2 * q * hittingDegree k ∧
        hittingDegree k ≤ f + Nat.log 2 k := by
  obtain ⟨k, hk, hk0, n, hn, P, hp, ht, hc, hgap⟩ :=
    exists_degree_gap_ge_clog_mul q (K + 2) hq
  have hk2 : 2 ≤ k := by omega
  obtain ⟨m, Q, hQ, htQ, hcQ, hf⟩ := (isGreatest_pointCount hk0).1
  obtain ⟨i, hi⟩ := hp.exists_degree_le_hittingDegree ht hc hk2 hn
  refine ⟨k, by omega, hk2, ?_⟩
  dsimp only
  rw [sSup_partitions hk0]
  constructor
  · rw [← hf]
    exact (hgap m Q hQ htQ hcQ i).trans (Nat.mul_le_mul_left _ hi)
  · have := hittingDegree_le_log hk2
    have := le_sInf_pow_dvd_factorial Nat.prime_two hk0
    omega

/-- Even the largest point count among minimal covers falls arbitrarily far below
the hitting minimum degree optimum. At arbitrarily large deficiencies `k`,
the gap is at least half the iterated floor logarithm of `k`, minus one. -/
theorem hittingDegree_gap_unbounded (G K : ℕ) :
    ∃ k ≥ K, 2 ≤ k ∧
      sSup (pointCounts (fun _ => IsMinimalCover) k) + G ≤ hittingDegree k ∧
      2 * sSup (pointCounts (fun _ => IsMinimalCover) k) + Nat.log 2 (Nat.log 2 k) ≤
        2 * hittingDegree k + 2 := by
  obtain ⟨k, n, hk, hn, hlog, P, hp, ht, hc, hgap⟩ := degree_point_gap_unbounded.{0} (G + 2 * K + 4)
  obtain ⟨m, Q, hQ, _, hcQ, hf⟩ := (isGreatest_minimal_pointCount hk).1
  have hs := hgap Q hQ (by simpa using hcQ)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := hp.isMinimalCover.exists_degree_le_log (k := k) (by simpa using hc)
  have hlarge := hs j
  have := Nat.log_le_self 2 k
  have hk2 : 2 ≤ k := by omega
  obtain ⟨i, hi⟩ := hp.exists_degree_le_hittingDegree ht hc hk2 hn
  have := hs i
  exact ⟨k, by omega, hk2, by omega, by omega⟩

end Cslib.BitString.SubcubePartition
