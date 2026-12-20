/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.RandomizedEquality.PublicCoin
public import CslibFrontier.Computability.Communication.RandomizedEquality.PrivateCoin
import CslibFrontier.Computability.Communication.Equality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-way communication separation for equality (`R^{pub} ≪ R^{priv} ≪ D`)

Re-exports the public-coin (`RandomizedEquality.PublicCoin`) and private-coin
(`RandomizedEquality.PrivateCoin`) randomized communication complexity bounds for `equality`
[KushilevitzNisan1997] (Chapter 3, Examples 3.9 and 3.13, Theorem 3.14), [Newman1991], and
assembles the combined three-way separation (`R^{pub}_{1/3}(EQ_n) = 2`,
`R^{priv}_{1/3}(EQ_n) = Θ(log n)`, `D(EQ_n) = n + 1`).

## Main definitions

* `Cslib.Communication.eqHashProtocol`, `Cslib.Communication.eqHashPublicCoin`,
  `Cslib.Communication.eqTwoBitPublicCoin`: public-coin equality protocols.

## Main results

* `Cslib.Communication.PublicCoin.ecomplexityFun_equality_one_third`: `R^{pub}_{1/3}(EQ) = 2`.
* `Cslib.Communication.PrivateCoin.ecomplexityFun_equality_le_clog_add`,
  `Cslib.Communication.PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one`,
  `Cslib.Communication.PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log`:
  `Θ(log n)` private-coin bounds for `equality`.
* `Cslib.Communication.threeWay_equality_separation`,
  `Cslib.Communication.strict_threeWay_equality_separation`,
  `Cslib.Communication.exists_mul_threeWay_equality_separation`: combined three-way separation.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*, Chapter 3, Examples 3.9 & 3.13,
  Theorem 3.14][KushilevitzNisan1997]
* [I. Newman, *Private vs. common random bits in communication complexity*][Newman1991]
-/

public section

namespace Cslib.Communication

section ThreeWaySeparation

/-- **Kushilevitz–Nisan three-way communication separation on `n`-bit `equality`**
([KushilevitzNisan1997], Chapter 3): for every `0 < n`,
* public-coin complexity at error `1 / 3` is exactly `2`;
* private-coin complexity at error `1 / 3` is `Θ(log n)` (between `⌈log₂ n⌉ / 2` /
  `⌊log₂ n⌋ - ⌈log₂(⌊log₂ n⌋ + 1)⌉` and `⌈log₂ n⌉ + 9`);
* deterministic complexity is exactly `n + 1`. -/
theorem threeWay_equality_separation {n : ℕ} (hn : 0 < n) :
    PublicCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) = 2 ∧
    (Nat.clog 2 n : ℕ∞) ≤
      2 * PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) + 1 ∧
    (Nat.log 2 n : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) +
        Nat.clog 2 (Nat.log 2 n + 1) ∧
    PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
      Nat.clog 2 n + 9 ∧
    Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) = n + 1 := by
  have hcard : 1 < Fintype.card (BitString n) := by
    rw [BitString.card]
    exact Nat.one_lt_two_pow hn.ne'
  refine ⟨PublicCoin.ecomplexityFun_equality_one_third hcard,
    PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one n,
    PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log n,
    PrivateCoin.ecomplexityFun_equality_le_clog_add n, ?_⟩
  exact ecomplexity_equality hn

private theorem exists_nat_privateCoin_equality_bounds {n : ℕ} (hn : 0 < n) :
    ∃ c : ℕ,
      PublicCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) = 2 ∧
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) = c ∧
      Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) = n + 1 ∧
      Nat.clog 2 n ≤ 2 * c + 1 ∧ c ≤ Nat.clog 2 n + 9 := by
  obtain ⟨hpub, hpriv_lo, _, hpriv_hi, hdet⟩ := threeWay_equality_separation hn
  cases h : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)
    using ENat.recTopCoe with
  | top =>
    rw [h] at hpriv_hi
    exact absurd hpriv_hi (by simp)
  | coe c =>
    rw [h] at hpriv_lo hpriv_hi
    exact ⟨c, hpub, rfl, hdet, by exact_mod_cast hpriv_lo, by exact_mod_cast hpriv_hi⟩

/-- **Strict three-way separation for all `n ≥ 33`**:
`R^{pub}_{1/3}(EQ_n) = 2 < R^{priv}_{1/3}(EQ_n) < D(EQ_n) = n + 1`. -/
theorem strict_threeWay_equality_separation {n : ℕ} (hn : 33 ≤ n) :
    PublicCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) <
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ∧
    PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) <
      Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) := by
  obtain ⟨c, hpub, hpriv, hdet, hc_lo, hc_hi⟩ :=
    exists_nat_privateCoin_equality_bounds (by omega : 0 < n)
  rw [hpub, hpriv, hdet]
  have hclog_ge : 6 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega : 2 ^ 5 < n)
  have hclog_lt : Nat.clog 2 n + 9 < n + 1 := by
    have hlt_pow : Nat.clog 2 n ≤ n - 9 := by
      refine Nat.clog_le_of_le_pow ?_
      have hbase : ∀ m : ℕ, 33 ≤ m → m ≤ 2 ^ (m - 9) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 32
          · subst hk; decide
          · have hih := ih (by omega)
            have hsub : k + 1 - 9 = (k - 9) + 1 := by omega
            rw [hsub, pow_succ]
            omega
      exact hbase n hn
    omega
  exact ⟨by exact_mod_cast (by omega : 2 < c), by exact_mod_cast (by omega : c < n + 1)⟩

/-- **Arbitrary multiplicative three-way separation**: for every factor `K : ℕ`, there exists `N`
such that for all `n ≥ N`, `K * R^{pub}_{1/3}(EQ_n) < R^{priv}_{1/3}(EQ_n)` and
`K * R^{priv}_{1/3}(EQ_n) < D(EQ_n)`. -/
theorem exists_mul_threeWay_equality_separation (K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (K : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3)
          (equality : BitString n → BitString n → Bool) <
        PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ∧
      (K : ℕ∞) * PrivateCoin.ecomplexityFun (1 / 3)
          (equality : BitString n → BitString n → Bool) <
        Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) := by
  let M : ℕ := max (4 * K + 2) (10 * (K + 1))
  refine ⟨2 ^ M + 1, fun n hn => ?_⟩
  obtain ⟨c, hpub, hpriv, hdet, hc_lo, hc_hi⟩ :=
    exists_nat_privateCoin_equality_bounds (n := n)
      (by have : 0 < 2 ^ M := Nat.two_pow_pos M; omega)
  rw [hpub, hpriv, hdet]
  have hclog_ge : M + 1 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega : 2 ^ M < n)
  have hM1 : 4 * K + 2 ≤ M := le_max_left _ _
  have hM2 : 10 * (K + 1) ≤ M := le_max_right _ _
  have h1 : K * 2 < c := by omega
  have hlog_linear : ∀ k : ℕ, 10 * (K + 1) ≤ k → K * (k + 9) < 2 ^ (k - 1) + 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : j < 10 * (K + 1)
      · have hj_eq : j + 1 = 10 * (K + 1) := by omega
        rw [hj_eq]
        have hsub : 10 * (K + 1) - 1 = 10 * K + 9 := by omega
        rw [hsub]
        have hpow1 : 2 ^ (10 * K + 9) = 512 * (2 ^ 10) ^ K := by
          rw [pow_add, pow_mul]
          norm_num
          ring
        have hpow2 : ∀ t : ℕ, (t + 1) ^ 2 ≤ (2 ^ 10) ^ t := by
          intro t
          induction t with
          | zero => norm_num
          | succ t iht =>
            have hstep : (t + 2) ^ 2 ≤ 1024 * (t + 1) ^ 2 := by
              have hL : (t + 2) ^ 2 = t * t + 4 * t + 4 := by ring
              have hR : 1024 * (t + 1) ^ 2 = 1024 * (t * t) + 2048 * t + 1024 := by ring
              omega
            calc (t + 1 + 1) ^ 2 = (t + 2) ^ 2 := by ring
              _ ≤ 1024 * (t + 1) ^ 2 := hstep
              _ ≤ 1024 * (2 ^ 10) ^ t := Nat.mul_le_mul_left _ iht
              _ = (2 ^ 10) ^ (t + 1) := by rw [pow_succ]; norm_num; ring
        have hquad : K * (10 * (K + 1) + 9) ≤ 20 * (K + 1) ^ 2 := by nlinarith
        have hbig : 20 * (K + 1) ^ 2 < 512 * (2 ^ 10) ^ K + 1 := by
          have hK2 := hpow2 K
          have : 1 ≤ (2 ^ 10) ^ K := Nat.one_le_pow _ _ (by decide)
          nlinarith
        omega
      · have hih := ih (Nat.le_of_not_lt hj)
        have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hsub, pow_succ]
        have hK_le : K < 2 ^ (j - 1) := by
          have h1' : K ≤ j - 1 := by omega
          exact h1'.trans_lt (j - 1).lt_two_pow_self
        have : K * (j + 1 + 9) = K * (j + 9) + K := by ring
        omega
  have hclog_lt_n : K * (Nat.clog 2 n + 9) < n + 1 := by
    have hclog_ge2 : 10 * (K + 1) ≤ Nat.clog 2 n := by omega
    have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hpos : 0 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).1 (Nat.sub_lt hpos Nat.one_pos)
    have hstep := hlog_linear (Nat.clog 2 n) hclog_ge2
    omega
  have h2 : K * c < n + 1 := (Nat.mul_le_mul_left K hc_hi).trans_lt hclog_lt_n
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end ThreeWaySeparation

end Cslib.Communication
