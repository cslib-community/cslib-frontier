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
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeGap
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Factorial
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.ProductCover
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Square
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Unbounded
import Mathlib.Tactic.Ring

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

variable {k : ℕ}

private theorem upper (k : ℕ) :
    k + 1 + Nat.log 2 k ∈ upperBounds (pointCounts (fun _ => IsMinimalCover) k) := by
  rintro _ ⟨n, P, hp, _, hc, rfl⟩
  exact hp.pointCount_le_log (by simpa using hc.le)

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

private theorem square_transfer (r : ℕ) (hr : 2 ≤ r)
    (hL : r + 2 * r * Nat.clog 2 (4 * r + 1) + 2 * r ≤ 2 * r ^ 2) :
    ∃ k, 2 ^ (r ^ 2) ≤ k ∧ k ≤ 2 ^ (2 * r ^ 2 + Nat.clog 2 (2 * r ^ 2 + 1)) ∧
      2 * r ^ 2 ≤ pointGap k + 3 * r + 2 * r * Nat.clog 2 (4 * r + 1) := by
  let s := Nat.clog 2 (2 * r ^ 2 + 1)
  have hs : 2 * r ^ 2 < 2 ^ s := Nat.le_pow_clog (by decide) _
  obtain ⟨k, hk, hl, hu⟩ := exists_deficiency_square hr s
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  obtain ⟨P, hp, hf, hc⟩ := exists_minimalCover_two_blocks r s
  have he : P.card = 2 * r ^ 2 + s + k := by omega
  have ht : Tight P := tight_of_pointCount_pos (by omega)
  have hm := (isGreatest_minimal_pointCount hk0).2
    (show pointCount P ∈ pointCounts (fun _ => IsMinimalCover) k from ⟨_, P, hp, ht, he, rfl⟩)
  have hb := factorial_le_of_square (r := r) (by omega) hs hk hL
  refine ⟨k, hl, hu, ?_⟩
  rw [pointGap, sSup_partitions hk0]
  omega

/-- In every tail the gap reaches at least a `(q - 1) / q` fraction of the logarithm.
Together with `pointGap_le_log` this gives a limsup of one. -/
theorem pointGap_logarithmic (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 2 ≤ k ∧ (q - 1) * Nat.clog 2 k ≤ q * pointGap k ∧
      pointGap k ≤ Nat.log 2 k := by
  let t := 4 * q + (K + 2) + 12
  let r := 2 ^ (2 * t)
  let c := Nat.clog 2 (4 * r + 1)
  let s := Nat.clog 2 (2 * r ^ 2 + 1)
  have ht : 2 * t < r := Nat.lt_two_pow_self
  have hr : 2 * t ^ 2 + 1 ≤ r := Nat.two_mul_sq_add_one_le_two_pow_two_mul t
  have hs : s ≤ 2 * r :=
    Nat.clog_le_of_le_pow (Nat.two_mul_sq_add_one_le_two_pow_two_mul r)
  have hc : c ≤ 2 * t + 3 :=
    Nat.clog_le_of_le_pow (by rw [pow_add]; change 4 * r + 1 ≤ r * 8; omega)
  have hsmall : q * (5 + 2 * c) ≤ 2 * r := calc
    q * (5 + 2 * c) ≤ q * (8 * t) := Nat.mul_le_mul_left q (by omega)
    _ = 2 * (4 * q) * t := by ring
    _ ≤ 2 * t * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * t ^ 2 := by ring
    _ ≤ 2 * r := by omega
  let E := 3 * r + 2 * r * c
  have hcost : q * (E + s) ≤ 2 * r ^ 2 := calc
    q * (E + s) ≤ q * (E + 2 * r) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
    _ = q * (5 + 2 * c) * r := by unfold E; ring
    _ ≤ 2 * r * r := Nat.mul_le_mul_right _ hsmall
    _ = 2 * r ^ 2 := by ring
  have hguard := (Nat.le_mul_of_pos_left _ hq).trans hcost
  have hfit : r + 2 * r * c + 2 * r ≤ 2 * r ^ 2 := by omega
  obtain ⟨k, hlo, hhi, hg⟩ := square_transfer r (by omega) hfit
  have hlarge := ((show K + 2 ≤ r by omega).trans (Nat.le_self_pow two_ne_zero r)).trans
    Nat.lt_two_pow_self.le
  have hscale : (q - 1) * Nat.clog 2 k ≤ q * pointGap k := by
    refine (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow hhi)).trans ?_
    rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add]
    have hle : 2 * r ^ 2 + s ≤ pointGap k + (E + s) := by
      change 2 * r ^ 2 ≤ pointGap k + 3 * r + 2 * r * c at hg
      omega
    refine (Nat.mul_le_mul_left q hle).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (hcost.trans (Nat.le_add_right _ s)) _
  exact ⟨k, by omega, by omega, hscale, pointGap_le_log (by omega)⟩

/-- The finite optimum obeys the same logarithmic degree bound as all minimal covers. -/
private theorem hittingDegree_le_log (hk : 2 ≤ k) : hittingDegree k ≤ k + 1 + Nat.log 2 k := by
  obtain ⟨n, P, hp, _, hc, hm⟩ := (isGreatest_hittingDegree hk).1
  obtain ⟨j, _⟩ := hm.1
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := hp.isMinimalCover.exists_degree_le_log (k := k) (by simpa using hc.le)
  exact (hm.2 (Set.mem_range_self i)).trans hi

/-- Relative to the greatest point count of partitions, the minimum degree optimum
has a logarithmic upper bound and reaches any fraction below half that scale. -/
theorem hittingDegree_gap_logarithmic (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 2 ≤ k ∧
      let f := sSup (pointCounts (fun _ => IsPartition) k)
      2 * q * f + (q - 1) * Nat.clog 2 k ≤ 2 * q * hittingDegree k ∧
        hittingDegree k ≤ f + Nat.log 2 k := by
  obtain ⟨k, hk, hk0, n, hn, P, hp, _, hc, hgap⟩ :=
    exists_degree_gap_ge_clog_mul q (K + 2) hq
  have hk2 : 2 ≤ k := by omega
  obtain ⟨m, Q, hQ, htQ, hcQ, hf⟩ := (isGreatest_pointCount hk0).1
  obtain ⟨i, hi⟩ := hp.exists_degree_le_hittingDegree hc hk2 hn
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
  obtain ⟨k, n, hk, hn, hlog, P, hp, _, hc, hgap⟩ := degree_point_gap_unbounded.{0} (G + 2 * K + 4)
  obtain ⟨m, Q, hQ, _, hcQ, hf⟩ := (isGreatest_minimal_pointCount hk).1
  have hs := hgap Q hQ (by simpa using hcQ.le)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, hj⟩ := hp.isMinimalCover.exists_degree_le_log (k := k) (by simpa using hc.le)
  have hlarge := hs j
  have := Nat.log_le_self 2 k
  have hk2 : 2 ≤ k := by omega
  obtain ⟨i, hi⟩ := hp.exists_degree_le_hittingDegree hc hk2 hn
  have := hs i
  exact ⟨k, by omega, hk2, by omega, by omega⟩

end Cslib.BitString.SubcubePartition
