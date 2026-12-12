/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.DegreeGap
import Mathlib.Tactic.Ring

/-!
# A logarithmic scale for full-clause gaps

The degree and two-block constructions have lower order terms involving ceiling
logarithms. Restricting to `r = 2 ^ (2 * t)` absorbs these terms into an arbitrarily
small fraction of the main term using elementary natural number bounds.

## Main results

* `exists_degree_gap_ge_clog_mul` shows that the minimum degree of a tight partition
  exceeds the largest point count at the same deficiency by at least
  `(q - 1) / (2 * q)` times the ceiling logarithm along an unbounded sequence.
* `exists_gap_ge_clog_mul` converts the two-block estimates into a lower bound along
  arbitrarily large deficiencies.
-/

namespace Cslib.BitString.SubcubePartition

private theorem scale_of_loss {q k x E n : ℕ} (hk : k ≤ 2 ^ n)
    (hx : n ≤ x + E) (hE : q * E ≤ n) : (q - 1) * Nat.clog 2 k ≤ q * x := by
  refine (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow hk)).trans ?_
  rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add]
  refine (Nat.mul_le_mul_left q hx).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add_left hE _

/-- At arbitrarily large deficiencies the gap between minimum variable degree and
maximum point count for tight partitions approaches at least half the logarithm.
The competing partition can have any dimension. -/
public theorem exists_degree_gap_ge_clog_mul (q K : ℕ) (hq : 1 ≤ q) :
    ∃ k ≥ K, 0 < k ∧ ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Tight P ∧ P.card = n + k ∧
        ∀ (m : ℕ) (Q : Finset (PartialAssignment (Fin m))),
          IsPartition Q → Tight Q → Q.card = m + k → ∀ j,
            2 * q * pointCount Q + (q - 1) * Nat.clog 2 k ≤ 2 * q * degree P j := by
  let t := q + K
  let r := 2 ^ (2 * t)
  let e := Nat.clog 2 (2 * r)
  let n := 2 * r + 1 + e
  let k := 2 ^ n - 2 ^ (2 * r + 1) - e + 1
  have ht : 2 * t < r := Nat.lt_two_pow_self
  have hr : 2 * t ^ 2 + 1 ≤ r := Nat.two_mul_sq_add_one_le_two_pow_two_mul t
  have he : e ≤ 2 * t + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ, Nat.mul_comm]
  have hcost : q * (1 + e) ≤ n := by
    calc
      _ ≤ t * (4 * t) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * t ^ 2 := by ring
      _ ≤ n := by omega
  obtain ⟨hlo, hhi, P, hp, htight, hc, hg⟩ := exists_degree_gap (r := r) (by omega)
  have hlarge : 2 * r < k := (2 * r).lt_two_pow_self.trans hlo
  have hscale : (q - 1) * Nat.clog 2 k ≤ q * (2 * r) :=
    scale_of_loss hhi.le (by omega) hcost
  have hk := (show K ≤ 2 * r by omega).trans hlarge.le
  refine ⟨k, hk, Nat.zero_lt_of_lt hlarge, n, by omega, P, hp, htight, hc, ?_⟩
  intro m Q hQ hT hcard j
  calc
    _ ≤ 2 * q * pointCount Q + q * (2 * r) := Nat.add_le_add_left hscale _
    _ = 2 * q * (pointCount Q + r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hg m Q hQ hT hcard j)

/-- Under the two-block estimates the gap reaches a fraction `(q - 1) / q` of the
ceiling logarithm at arbitrarily large indices. -/
public theorem exists_gap_ge_clog_mul {g : ℕ → ℕ}
    (h : ∀ r : ℕ, 3 ≤ r → r + 2 * r * Nat.clog 2 (4 * r + 1) + 2 * r ≤ 2 * r ^ 2 →
      ∃ k, 2 ^ (r ^ 2) ≤ k ∧ k ≤ 2 ^ (2 * r ^ 2 + Nat.clog 2 (2 * r ^ 2 + 1)) ∧
        2 * r ^ 2 ≤ g k + 3 * r + 2 * r * Nat.clog 2 (4 * r + 1))
    (q K : ℕ) (hq : 1 ≤ q) : ∃ k ≥ K, (q - 1) * Nat.clog 2 k ≤ q * g k := by
  let t := 4 * q + K + 12
  let r := 2 ^ (2 * t)
  let c := Nat.clog 2 (4 * r + 1)
  let s := Nat.clog 2 (2 * r ^ 2 + 1)
  have ht : 2 * t < r := Nat.lt_two_pow_self
  have hr : 2 * t ^ 2 + 1 ≤ r := Nat.two_mul_sq_add_one_le_two_pow_two_mul t
  have hs : s ≤ 2 * r :=
    Nat.clog_le_of_le_pow (Nat.two_mul_sq_add_one_le_two_pow_two_mul r)
  have hc : c ≤ 2 * t + 3 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change 4 * r + 1 ≤ r * 8
    omega
  have hsmall : q * (5 + 2 * c) ≤ 2 * r := by
    calc
      q * (5 + 2 * c) ≤ q * (8 * t) := Nat.mul_le_mul_left q (by omega)
      _ = 2 * (4 * q) * t := by ring
      _ ≤ 2 * t * t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 * t ^ 2 := by ring
      _ ≤ 2 * r := by omega
  let E := 3 * r + 2 * r * c
  have hcost : q * (E + s) ≤ 2 * r ^ 2 := by
    calc
      q * (E + s) ≤ q * (E + 2 * r) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
      _ = q * (5 + 2 * c) * r := by
        unfold E
        ring
      _ ≤ 2 * r * r := Nat.mul_le_mul_right _ hsmall
      _ = 2 * r ^ 2 := by ring
  have hguard := (Nat.le_mul_of_pos_left _ hq).trans hcost
  have hfit : r + 2 * r * c + 2 * r ≤ 2 * r ^ 2 := by omega
  obtain ⟨k, hlo, hhi, hg⟩ := h r (by omega) hfit
  rw [Nat.add_assoc] at hg
  have hkr : K ≤ r := by omega
  have hlarge := (hkr.trans (Nat.le_self_pow two_ne_zero r)).trans Nat.lt_two_pow_self.le
  refine ⟨k, hlarge.trans hlo, scale_of_loss hhi ?_ (hcost.trans (Nat.le_add_right _ s))⟩
  rw [← Nat.add_assoc (g k)]
  exact Nat.add_le_add_right hg _

end Cslib.BitString.SubcubePartition
