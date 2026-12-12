/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate


public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Deficiency47
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeBound
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Factorial
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.GapScale
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.ProductCover
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Square

/-!
# The logarithmic gap between full-clause maxima

At every positive deficiency, both maxima are attained. Their difference is at most
the ceiling logarithm of the deficiency. For every positive denominator `q`, arbitrarily
large deficiencies realize at least a proportion `(q-1)/q` of this logarithm. This states
the limsup-one result in integer form, without real-valued rounding errors.

## Main results

* `isGreatest_minimal_pointCount` proves attainment in the class allowing overlaps.
* `pointGap_le_clog` gives the upper bound.
* `pointGap_logarithmic` proves the matching lower scale.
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

/-- The degree bound caps the point count for every minimal cover. -/
theorem IsMinimalCover.pointCount_le_clog (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card = Fintype.card ι + k) :
    pointCount P ≤ k + 1 + Nat.clog 2 k := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have := card_filter_le P (fun ρ => ρ.free = ∅)
    rw [Fintype.card_eq_zero] at hk
    unfold pointCount
    omega
  | inr hn =>
    by_contra! hgt
    let a := Nat.clog 2 k
    have hpow : k + 1 + a + 1 < 2 ^ (a + 1 + 1) := by
      have he : k ≤ 2 ^ a := Nat.le_pow_clog (by decide) k
      have := Nat.lt_two_pow_self (n := a)
      rw [pow_succ, pow_succ]
      omega
    have := h.degree_bound (by omega) hpow
      (fun i => Nat.le_trans hgt (pointCount_le_degree P i))
    omega

variable {k : ℕ}

private theorem upper (k : ℕ) :
    k + 1 + Nat.clog 2 k ∈ upperBounds (pointCounts (fun _ => IsMinimalCover) k) := by
  rintro _ ⟨n, P, hp, _, hc, rfl⟩
  exact hp.pointCount_le_clog (by simpa using hc)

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

/-- The gap between the two maxima never exceeds the ceiling logarithm. -/
theorem pointGap_le_clog (hk : 0 < k) : pointGap k ≤ Nat.clog 2 k := by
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
Together with `pointGap_le_clog` this gives a limsup of one. -/
theorem pointGap_logarithmic (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 2 ≤ k ∧ (q - 1) * Nat.clog 2 k ≤ q * pointGap k ∧
      pointGap k ≤ Nat.clog 2 k := by
  obtain ⟨k, hk, hl⟩ := exists_gap_ge_clog_mul square_transfer q (K + 2) hq
  exact ⟨k, by omega, by omega, hl, pointGap_le_clog (by omega)⟩

end Cslib.BitString.SubcubePartition
