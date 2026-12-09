/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkIndex
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.SqrtLog
import CslibFrontier.Tactic.NatBound

/-!
# Time for the outer loop over degree arrays

For a linear degree cap, the binary logarithm of the number of degree arrays is
`O(√n log n)`: there are `⌈n^(1/4)⌉²` blocks and each degree has at most `K + 1` values.
For sufficiently large `n` this fits even the smaller scale `n / √log n`.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.exists_arrayCount_le` bounds the full degree-array
  loop by `2 ^ O(n / √log n)` for a linear cap.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

/-- The loop over all degree arrays with a linear cap fits into the exponential factor of
the contraction algorithm. -/
theorem exists_arrayCount_le (c : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ K ≤ c * n,
    arrayCount K n ≤ 2 ^ (4 * (c + 2) * n / Nat.sqrt (Nat.log 2 n)) := by
  obtain ⟨n₀, ht⟩ := Filter.eventually_atTop.mp ((Nat.tendsto_log_atTop one_lt_two).eventually
    (Nat.eventually_mul_add_one_pow_le_pow 1 3 one_lt_two))
  refine ⟨max 2 n₀, fun n hn K hK => ?_⟩
  let t := Nat.log 2 n
  let J := Nat.ceilQuarter n
  have hn₂ : 2 ≤ n := by omega
  have hcube : (t + 1) ^ 3 ≤ n := (by simpa [t] using ht n (by omega) :
      (t + 1) ^ 3 ≤ 2 ^ t).trans (Nat.pow_log_le_self 2 (by omega))
  have hsq : ((J * J * (t + 1)) * t.sqrt) ^ 2 ≤ (4 * n) ^ 2 := by
    have h1 : J ^ 4 ≤ 16 * n := Nat.ceilQuarter_pow_four_le (by omega)
    have h2 : t.sqrt ^ 2 ≤ t + 1 := (Nat.sqrt_le' t).trans (Nat.le_succ t)
    nat_bound
  have hsmall := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hbase : K + 1 ≤ 2 ^ ((c + 2) * (t + 1)) := by
    have h1 : K + 1 ≤ (c + 1) * (n + 1) := by nlinarith
    have h2 : (c + 1) + (t + 1) ≤ (c + 2) * (t + 1) := by nlinarith
    have hnt : n + 1 ≤ 2 ^ (t + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    nat_bound [@Nat.lt_two_pow_self (c + 1)]
  have hdiv : ((c + 2) * (t + 1)) * (J * J) ≤ 4 * (c + 2) * n / t.sqrt := by
    have hpos : 0 < t.sqrt := Nat.one_le_sqrt_log_two hn₂
    nat_bound
  change (K + 1) ^ (J * J) ≤ 2 ^ (4 * (c + 2) * n / t.sqrt)
  nat_bound [Nat.pow_le_pow_left hbase (J * J)]

end Cslib.Circuits.Frontier.IncidenceNetwork
