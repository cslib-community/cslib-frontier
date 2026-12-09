/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.AlmostEverywhere
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.HardDiagonal
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Nat.Size

/-!
# The length parameters of the protocol of Murray and Williams, Theorem 3.1

The Merlin–Arthur protocol of [MurrayWilliams2018], Theorem 3.1 ([Santhanam2009] for the
language `K`) runs on the instances of length `n` with quasi-polynomial parameters, all of the
form `2 ^ O((log n) ^ j)`. This file defines them from the exponent `r` of the padding
(`Cslib.Complexity.EasyWitness.QuasiPoly.padLen`), the exponent `c` of the polynomial length bound
of the reduction to `K` and the exponent `d` of the polynomial bound on the checker's coins:

* `instBound r c n = 2 ^ ((c + 1) * (⌊log₂ n⌋ + 1) ^ r)`: the length of the instances of `K` that
  the protocol builds. It exceeds `padLen r n` and the length of the reduction of a padded word.
* `advBound r c n`: the largest advice length, `instBound r c n` for `n ≥ 2` and `n` below.
* `gateBound r c n`: the bound on the size of the circuits that the advice describes
  (`padLen r (advBound r c n) + 2`).
* `proofLen r c n` and `coinLen r c d n`: the lengths of the proof and of the coin string.

The lengths are zero at `n < 2`, so that the bounds `2 ^ (⌊log₂ n⌋ + 1) ^ k` of a `QPMA` hold
there as well. Every lemma here is arithmetic.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.length_evalPrefix_le_proofLen`: the framed code
  of a circuit of at most `gateBound r c n` gates on at most `instBound r c n` inputs fits in the
  proof.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.proofLen_add_coinLen_le`: the proof and the
  coins together have quasi-polynomial length.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.eventually_mul_pow_le_gateBound`: the circuit
  bound dominates every `d * (m + padLen r m + 4) ^ d` (the hypothesis `hs₁` of
  `eventually_lt_or_lt_of_le`).

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
-/

open Filter

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly.Protocol

/-- The length of the instances of `K` built by the protocol, at the padding exponent `r` and the
exponent `c` of the length bound of the reduction: `2 ^ ((c + 1) * (⌊log₂ n⌋ + 1) ^ r)`. -/
def instBound (r c n : ℕ) : ℕ := 2 ^ ((c + 1) * (Nat.log 2 n + 1) ^ r)

/-- The largest value of the advice at length `n` (`s₂` of [MurrayWilliams2018], Theorem 3.1):
`n` below `2` and `instBound r c n` from there. -/
def advBound (r c n : ℕ) : ℕ := if n < 2 then n else instBound r c n

/-- The bound on the number of gates of the circuits that the advice describes (`s₁` of
[MurrayWilliams2018], Theorem 3.1): `padLen r (advBound r c n) + 2`. -/
def gateBound (r c n : ℕ) : ℕ := padLen r (advBound r c n) + 2

/-- The exponent of the length of the proofs. -/
def proofExp (r c n : ℕ) : ℕ := 2 * ((c + 2) ^ r * (Nat.log 2 n + 1) ^ (r * r)) + 12

/-- The length of the proofs at instance length `n`: zero below `2`, `2 ^ proofExp r c n` from
there. -/
def proofLen (r c n : ℕ) : ℕ := if n < 2 then 0 else 2 ^ proofExp r c n

/-- The exponent of the number of coins. -/
def coinExp (r c d n : ℕ) : ℕ := d * ((c + 1) * (Nat.log 2 n + 1) ^ r + 2)

/-- The number of coins at instance length `n`: zero below `2`, `2 ^ coinExp r c d n` from
there. -/
def coinLen (r c d n : ℕ) : ℕ := if n < 2 then 0 else 2 ^ coinExp r c d n

/-- The exponent `k` of the quasi-polynomial bounds of the protocol. -/
def qpmaExp (r c d : ℕ) : ℕ := 2 * (c + 2) ^ r + d * (c + 3) + 12 + (r * r + 1)

section arithmetic

variable {r c d n : ℕ}

private theorem one_le_lg (n : ℕ) : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left 1 _

private theorem two_le_lg (hn : 2 ≤ n) : 2 ≤ Nat.log 2 n + 1 := by
  have := Nat.log_pos (b := 2) (n := n) (by norm_num) hn
  omega

/-- The padding is at most the instance length of the protocol. -/
theorem padLen_le_instBound (r c n : ℕ) : padLen r n ≤ instBound r c n := by
  refine Nat.pow_le_pow_right (by norm_num) ?_
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos c)

/-- The instance length of the protocol exceeds `n`. -/
private theorem lt_instBound (hr : r ≠ 0) (c n : ℕ) : n < instBound r c n :=
  (lt_padLen hr n).trans_le (padLen_le_instBound r c n)

/-- On `n ≥ 2` the largest advice is `instBound r c n`. -/
theorem advBound_of_two_le (hn : 2 ≤ n) : advBound r c n = instBound r c n := by
  simp [advBound, not_lt.mpr hn]

/-- The largest advice is at least `n`. -/
theorem le_advBound (hr : r ≠ 0) (c n : ℕ) : n ≤ advBound r c n := by
  unfold advBound
  split_ifs with h
  · exact le_rfl
  · exact (lt_instBound hr c n).le

/-- The proofs are longer than the instances of the protocol. -/
theorem instBound_le_proofLen (hr : r ≠ 0) (hn : 2 ≤ n) : instBound r c n ≤ proofLen r c n := by
  have h1 := one_le_lg n
  have hn' : ¬ n < 2 := not_lt.mpr hn
  simp only [proofLen, hn', ↓reduceIte]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  unfold proofExp
  have hrr : (Nat.log 2 n + 1) ^ r ≤ (Nat.log 2 n + 1) ^ (r * r) :=
    Nat.pow_le_pow_right h1 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr))
  have hc : c + 1 ≤ (c + 2) ^ r := (Nat.le_succ _).trans (Nat.le_self_pow hr _)
  have h := Nat.mul_le_mul hc hrr
  omega

/-- The value of the circuit bound at `n ≥ 2`. -/
private theorem gateBound_eq (hn : 2 ≤ n) :
    gateBound r c n = 2 ^ (((c + 1) * (Nat.log 2 n + 1) ^ r + 1) ^ r) + 2 := by
  rw [gateBound, advBound_of_two_le hn, padLen, instBound,
    Nat.log_pow (by norm_num : 1 < 2)]

/-- **The framed code of the circuit fits in the proof.** A circuit with at most `gateBound r c n`
gates and at most `instBound r c n` inputs has a framed code, of length at most
`124 * (size + 1) * (⌊log₂ (a + size + 1)⌋ + 1)`, below `proofLen r c n`. -/
theorem length_evalPrefix_le_proofLen (hr : r ≠ 0) (hn : 2 ≤ n) {a size : ℕ}
    (ha : a ≤ instBound r c n) (hs : size ≤ gateBound r c n) :
    124 * (size + 1) * (Nat.log 2 (a + size + 1) + 1) ≤ proofLen r c n := by
  set t := (Nat.log 2 n + 1) ^ r with ht
  have ht1 : 1 ≤ t := Nat.one_le_pow _ _ (one_le_lg n)
  set u := (c + 2) ^ r * t ^ r with hu
  have hexp : proofExp r c n = 2 * u + 12 := by
    rw [proofExp, hu, ht, ← pow_mul]
  have hct : (c + 1) * t + 1 ≤ (c + 2) * t := by
    have : (c + 2) * t = (c + 1) * t + t := by ring
    omega
  have hu1 : ((c + 1) * t + 1) ^ r ≤ u := by
    rw [hu, ← mul_pow]
    exact Nat.pow_le_pow_left hct r
  have hu2 : (c + 1) * t ≤ u :=
    ((Nat.le_succ _).trans (Nat.le_self_pow hr _)).trans hu1
  have hu3 : 1 ≤ u := le_trans (Nat.mul_pos (Nat.succ_pos c) ht1) hu2
  have hg : gateBound r c n ≤ 2 ^ u + 2 := by
    rw [gateBound_eq hn]
    exact Nat.add_le_add_right (by nat_log) 2
  have h2u : 2 ≤ 2 ^ u := by nat_log
  have ha' : a ≤ 2 ^ u := by unfold instBound at ha; nat_log
  have hs' : size ≤ 2 * 2 ^ u := by omega
  have hX : a + size + 1 < 2 ^ (u + 3) := by rw [pow_add]; omega
  have hlog : Nat.log 2 (a + size + 1) + 1 ≤ u + 3 := Nat.succ_le_of_lt (by nat_log)
  have hsz : size + 1 ≤ 2 ^ (u + 2) := by nat_log
  have hn' : ¬ n < 2 := not_lt.mpr hn
  rw [proofLen]
  simp only [hn', ↓reduceIte]
  rw [hexp]
  nat_log

/-- The exponents of the proof and of the coins are below `B * L ^ (r * r)`. -/
private theorem exps_le (hr : r ≠ 0) (c d n : ℕ) :
    proofExp r c n ≤ (2 * (c + 2) ^ r + d * (c + 3) + 12) * (Nat.log 2 n + 1) ^ (r * r) ∧
    coinExp r c d n ≤ (2 * (c + 2) ^ r + d * (c + 3) + 12) * (Nat.log 2 n + 1) ^ (r * r) := by
  have h1 := one_le_lg n
  unfold proofExp coinExp
  have hrr : (Nat.log 2 n + 1) ^ r ≤ (Nat.log 2 n + 1) ^ (r * r) :=
    Nat.pow_le_pow_right h1 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr))
  have hX : 1 ≤ (Nat.log 2 n + 1) ^ (r * r) := Nat.one_le_pow _ _ h1
  generalize (Nat.log 2 n + 1) ^ (r * r) = X at *
  generalize (Nat.log 2 n + 1) ^ r = Y at *
  generalize (c + 2) ^ r = Z
  constructor
  · nlinarith [Nat.mul_le_mul_left 12 hX, Nat.zero_le (d * (c + 3) * X)]
  · nlinarith [Nat.mul_le_mul_left (d * (c + 1)) hrr, Nat.mul_le_mul_left (2 * d) hX,
      Nat.zero_le (2 * Z * X), Nat.zero_le (12 * X)]

/-- The arithmetic behind the quasi-polynomial bounds: `B * L ^ m + 1 ≤ L ^ (B + (m + 1))` for
`L ≥ 2`. -/
private theorem mul_pow_succ_le (B m : ℕ) {L : ℕ} (hL2 : 2 ≤ L) :
    B * L ^ m + 1 ≤ L ^ (B + (m + 1)) := by
  have h3 : B + 2 ≤ 2 ^ (B + 1) := Nat.lt_two_pow_self
  have h4 : 2 ^ (B + 1) ≤ L ^ (B + 1) := Nat.pow_le_pow_left hL2 _
  have h5 : 1 ≤ L ^ m := Nat.one_le_pow _ _ (by omega)
  calc B * L ^ m + 1 ≤ (B + 2) * L ^ m := by nlinarith
    _ ≤ L ^ (B + 1) * L ^ m := Nat.mul_le_mul_right _ (h3.trans h4)
    _ = L ^ (B + (m + 1)) := by rw [← pow_add]; congr 1; omega

/-- **The proofs and the coins together have quasi-polynomial length**
`2 ^ (⌊log₂ n⌋ + 1) ^ k`, for `k = qpmaExp r c d`. -/
theorem proofLen_add_coinLen_le (hr : r ≠ 0) (c d n : ℕ) :
    proofLen r c n + coinLen r c d n ≤ 2 ^ (Nat.log 2 n + 1) ^ qpmaExp r c d := by
  by_cases hn : n < 2
  · simp [proofLen, coinLen, hn]
  have hn2 : 2 ≤ n := not_lt.mp hn
  have hL2 := two_le_lg hn2
  obtain ⟨h1, h2⟩ := exps_le hr c d n
  set L := Nat.log 2 n + 1 with hL
  set B := 2 * (c + 2) ^ r + d * (c + 3) + 12 with hB
  have hpow : B * L ^ (r * r) + 1 ≤ L ^ (B + (r * r + 1)) := mul_pow_succ_le B _ hL2
  rw [show qpmaExp r c d = B + (r * r + 1) from rfl]
  simp only [proofLen, coinLen, hn, ↓reduceIte]
  nat_log

/-- The largest advice is at most `2 ^ (⌊log₂ n⌋ + 1) ^ k`, for `k = qpmaExp r c d`. -/
theorem advBound_le (hr : r ≠ 0) (c d n : ℕ) :
    advBound r c n ≤ 2 ^ (Nat.log 2 n + 1) ^ qpmaExp r c d := by
  by_cases hn : n < 2
  · have hlog : Nat.log 2 n = 0 := Nat.log_of_lt hn
    simp only [advBound, hn, ↓reduceIte, hlog, zero_add, one_pow]
    omega
  · simp only [advBound, hn, ↓reduceIte]
    exact (instBound_le_proofLen hr (not_lt.mp hn)).trans
      ((Nat.le_add_right _ _).trans (proofLen_add_coinLen_le hr c d n))

/-- The advice, a number of at most `advBound r c n`, has `O((log n) ^ k)` bits. -/
theorem length_bits_le (hr : r ≠ 0) (hn : 2 ≤ n) {a : ℕ} (ha : a ≤ instBound r c n) :
    a.bits.length ≤ (Nat.log 2 n + 1) ^ qpmaExp r c d := by
  have hL2 := two_le_lg hn
  set L := Nat.log 2 n + 1 with hL
  set B := 2 * (c + 2) ^ r + d * (c + 3) + 12 with hB
  have hsize : a.bits.length ≤ (c + 1) * L ^ r + 1 := by
    rw [show a.bits.length = a.size from Nat.size_eq_bits_len a]
    refine Nat.size_le.mpr (lt_of_le_of_lt ha ?_)
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hpow : B * L ^ (r * r) + 1 ≤ L ^ (B + (r * r + 1)) := mul_pow_succ_le B _ hL2
  have hB' : c + 1 ≤ B := by
    have h6 : c + 2 ≤ (c + 2) ^ r := Nat.le_self_pow hr _
    omega
  have hrr : L ^ r ≤ L ^ (r * r) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr))
  rw [show qpmaExp r c d = B + (r * r + 1) from rfl]
  have : (c + 1) * L ^ r ≤ B * L ^ (r * r) := Nat.mul_le_mul hB' hrr
  omega

/-- **The padded reduction fits in the instance.** If `f` has output length at most
`C₀ * (|w| + 1) ^ D₀`, then at `c = C₀ + 2 * D₀` the reduction of a word padded to length
`n + padLen r n` has length at most `instBound r c n`. -/
theorem length_le_instBound (hr : r ≠ 0) {C₀ D₀ n : ℕ} {m : ℕ} (hm : m = n + padLen r n)
    {ℓ : ℕ} (hℓ : ℓ ≤ C₀ * (m + 1) ^ D₀) : ℓ ≤ instBound r (C₀ + 2 * D₀) n := by
  set L := Nat.log 2 n + 1 with hL
  have hL1 : 1 ≤ L := one_le_lg n
  have hlt := lt_padLen hr n
  have hm1 : m + 1 ≤ 2 ^ (L ^ r + 1) := by
    have : padLen r n = 2 ^ (L ^ r) := rfl
    rw [hm, this]
    nat_log
  have hL2 : 1 ≤ L ^ r := Nat.one_le_pow _ _ hL1
  have : C₀ + (L ^ r + 1) * D₀ ≤ (C₀ + 2 * D₀ + 1) * L ^ r := by nlinarith
  unfold instBound
  nat_log

/-- The coin string is long enough for the coins of the checker on an instance of length at
most `instBound r c n`, when the checker's coin polynomial satisfies
`q x ≤ 2 ^ d * (x + 1) ^ d`. -/
theorem eval_le_coinLen (q : Polynomial ℕ) (hq : ∀ x, q.eval x ≤ 2 ^ d * (x + 1) ^ d)
    (hn : 2 ≤ n) {y : ℕ} (hy : y ≤ instBound r c n) : q.eval y ≤ coinLen r c d n := by
  have hn' : ¬ n < 2 := not_lt.mpr hn
  simp only [coinLen, hn', ↓reduceIte, coinExp]
  have := hq y
  have : d + ((c + 1) * (Nat.log 2 n + 1) ^ r + 1) * d =
      d * ((c + 1) * (Nat.log 2 n + 1) ^ r + 2) := by ring
  unfold instBound at hy
  nat_log

/-- `padLen r` is monotone. -/
private theorem padLen_mono (r : ℕ) : Monotone (padLen r) := by
  intro x y h
  unfold padLen
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) r)

/-- **The hypothesis `hs₁` of `eventually_lt_or_lt_of_le`**: the circuit bound dominates every
`d * (m + padLen r m + 4) ^ d` at all large `m`, when `r ≥ 2`. -/
theorem eventually_mul_pow_le_gateBound (hr : 2 ≤ r) (c d : ℕ) :
    ∀ᶠ m in atTop, d * (m + padLen r m + 4) ^ d ≤ gateBound r c m := by
  have hr0 : r ≠ 0 := by omega
  have hT : Tendsto (padLen r) atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_padLen hr0 n).le) tendsto_id
  filter_upwards [hT.eventually (eventually_mul_pow_le_padLen hr (d * 3 ^ d) d),
    eventually_ge_atTop 2] with m hm hm2
  have hlt := lt_padLen hr0 m
  calc d * (m + padLen r m + 4) ^ d ≤ d * (3 * (padLen r m + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = d * 3 ^ d * (padLen r m + 1) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ padLen r (padLen r m) := hm
    _ ≤ padLen r (instBound r c m) := padLen_mono r (padLen_le_instBound r c m)
    _ ≤ gateBound r c m := by
        rw [gateBound, advBound_of_two_le hm2]
        omega

end arithmetic

end Cslib.Complexity.EasyWitness.QuasiPoly.Protocol
