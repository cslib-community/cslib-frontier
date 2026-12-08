/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.AlmostEverywhere
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.HardDiagonal
import Mathlib.Data.Nat.Size

/-!
# The length parameters of the protocol of Murray and Williams, Theorem 3.1

The Merlin–Arthur protocol of [MurrayWilliams2018], Theorem 3.1 ([Santhanam2009] for the
language `K`) runs on the instances of length `n` with quasi-polynomial parameters, all of the
form `2 ^ O((log n) ^ j)`. This file defines them from the exponent `c` of the polynomial length
bound of the reduction to `K` and the exponent `d` of the polynomial bound on the checker's coins:

* `instBound c n = 2 ^ ((c + 1) * (⌊log₂ n⌋ + 1) ^ 2)`: the length of the instances of `K` that
  the protocol builds. It exceeds `padLen n` and the length of the reduction of a padded word.
* `advBound c n`: the largest advice length, `instBound c n` for `n ≥ 2` and `n` below.
* `gateBound c n`: the bound on the size of the circuits that the advice describes
  (`padLen (advBound c n) + 2`, so that `padLen (advBound c n) + 2 ≤ gateBound c n`).
* `proofLen c n` and `coinLen c d n`: the lengths of the proof and of the coin string.

The lengths are zero at `n < 2`, so that the bounds `2 ^ (⌊log₂ n⌋ + 1) ^ k` of a `QPMA` hold
there as well. Every lemma here is arithmetic.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.length_evalPrefix_le_proofLen`: the framed code
  of a circuit of at most `gateBound c n` gates on at most `instBound c n` inputs fits in the
  proof.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.proofLen_add_coinLen_le`: the proof and the
  coins together have quasi-polynomial length.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol.eventually_mul_pow_le_gateBound`: the circuit
  bound dominates every `d * (m + padLen m + 4) ^ d` (the hypothesis `hs₁` of
  `eventually_poly_lt_or_lt`).

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
-/

open Filter

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly.Protocol

/-- The length of the instances of `K` built by the protocol, at the exponent `c` of the length
bound of the reduction: `2 ^ ((c + 1) * (⌊log₂ n⌋ + 1) ^ 2)`. -/
def instBound (c n : ℕ) : ℕ := 2 ^ ((c + 1) * (Nat.log 2 n + 1) ^ 2)

/-- The largest value of the advice at length `n` (`s₂` of [MurrayWilliams2018], Theorem 3.1):
`n` below `2` and `instBound c n` from there. -/
def advBound (c n : ℕ) : ℕ := if n < 2 then n else instBound c n

/-- The bound on the number of gates of the circuits that the advice describes (`s₁` of
[MurrayWilliams2018], Theorem 3.1): `padLen (advBound c n) + 2`. -/
def gateBound (c n : ℕ) : ℕ := padLen (advBound c n) + 2

/-- The exponent of the length of the proofs. -/
def proofExp (c n : ℕ) : ℕ := 2 * ((c + 2) ^ 2 * (Nat.log 2 n + 1) ^ 4) + 12

/-- The length of the proofs at instance length `n`: zero below `2`, `2 ^ proofExp c n` from
there. -/
def proofLen (c n : ℕ) : ℕ := if n < 2 then 0 else 2 ^ proofExp c n

/-- The exponent of the number of coins. -/
def coinExp (c d n : ℕ) : ℕ := d * ((c + 1) * (Nat.log 2 n + 1) ^ 2 + 2)

/-- The number of coins at instance length `n`: zero below `2`, `2 ^ coinExp c d n` from
there. -/
def coinLen (c d n : ℕ) : ℕ := if n < 2 then 0 else 2 ^ coinExp c d n

/-- The exponent `k` of the quasi-polynomial bounds of the protocol. -/
def qpmaExp (c d : ℕ) : ℕ := 2 * (c + 2) ^ 2 + d * (c + 3) + 12 + 5

section arithmetic

variable {c d n : ℕ}

private theorem one_le_lg (n : ℕ) : 1 ≤ Nat.log 2 n + 1 := Nat.le_add_left 1 _

private theorem two_le_lg (hn : 2 ≤ n) : 2 ≤ Nat.log 2 n + 1 := by
  have := Nat.log_pos (b := 2) (n := n) (by norm_num) hn
  omega

/-- The padding is at most the instance length of the protocol. -/
theorem padLen_le_instBound (c n : ℕ) : padLen n ≤ instBound c n := by
  refine Nat.pow_le_pow_right (by norm_num) ?_
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos c)

/-- The instance length of the protocol exceeds `n`. -/
private theorem lt_instBound (c n : ℕ) : n < instBound c n :=
  (lt_padLen n).trans_le (padLen_le_instBound c n)

/-- On `n ≥ 2` the largest advice is `instBound c n`. -/
theorem advBound_of_two_le (hn : 2 ≤ n) : advBound c n = instBound c n := by
  simp [advBound, not_lt.mpr hn]

/-- The largest advice is at least `n`. -/
theorem le_advBound (c n : ℕ) : n ≤ advBound c n := by
  unfold advBound
  split_ifs with h
  · exact le_rfl
  · exact (lt_instBound c n).le

/-- The proofs are longer than the instances of the protocol. -/
theorem instBound_le_proofLen (hn : 2 ≤ n) : instBound c n ≤ proofLen c n := by
  have h1 := one_le_lg n
  have hn' : ¬ n < 2 := not_lt.mpr hn
  simp only [proofLen, hn', ↓reduceIte]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  unfold proofExp
  have h24 : (Nat.log 2 n + 1) ^ 2 ≤ (Nat.log 2 n + 1) ^ 4 :=
    Nat.pow_le_pow_right h1 (by norm_num)
  have h3 : (c + 1) * (Nat.log 2 n + 1) ^ 4 ≤ (c + 2) ^ 2 * (Nat.log 2 n + 1) ^ 4 :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have h4 := Nat.mul_le_mul_left (c + 1) h24
  omega

/-- The value of the circuit bound at `n ≥ 2`. -/
private theorem gateBound_eq (hn : 2 ≤ n) :
    gateBound c n = 2 ^ (((c + 1) * (Nat.log 2 n + 1) ^ 2 + 1) ^ 2) + 2 := by
  rw [gateBound, advBound_of_two_le hn, padLen, instBound,
    Nat.log_pow (by norm_num : 1 < 2)]

/-- **The framed code of the circuit fits in the proof.** A circuit with at most `gateBound c n`
gates and at most `instBound c n` inputs has a framed code, of length at most
`124 * (size + 1) * (⌊log₂ (a + size + 1)⌋ + 1)`, below `proofLen c n`. -/
theorem length_evalPrefix_le_proofLen (hn : 2 ≤ n) {a size : ℕ} (ha : a ≤ instBound c n)
    (hs : size ≤ gateBound c n) :
    124 * (size + 1) * (Nat.log 2 (a + size + 1) + 1) ≤ proofLen c n := by
  set t := (Nat.log 2 n + 1) ^ 2 with ht
  have ht1 : 1 ≤ t := Nat.one_le_pow _ _ (one_le_lg n)
  set u := (c + 2) ^ 2 * t ^ 2 with hu
  have hexp : proofExp c n = 2 * u + 12 := by
    rw [proofExp, hu, ht, ← pow_mul]
  have hu1 : ((c + 1) * t + 1) ^ 2 ≤ u := by
    rw [hu, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) 2
  have hu2 : (c + 1) * t ≤ u := by
    have : (c + 1) * t ≤ ((c + 1) * t + 1) ^ 2 := by nlinarith
    exact this.trans hu1
  have hu3 : 1 ≤ u := le_trans (by nlinarith) hu2
  have hg : gateBound c n ≤ 2 ^ u + 2 := by
    rw [gateBound_eq hn]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hu1) 2
  have h2u : 2 ≤ 2 ^ u := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu3
  have ha' : a ≤ 2 ^ u :=
    ha.trans (Nat.pow_le_pow_right (by norm_num) hu2)
  have hs' : size ≤ 2 * 2 ^ u := by omega
  have hX : a + size + 1 < 2 ^ (u + 3) := by
    rw [pow_add]
    omega
  have hlog : Nat.log 2 (a + size + 1) + 1 ≤ u + 3 := by
    have := Nat.log_lt_of_lt_pow (by omega) hX
    omega
  have hsz : size + 1 ≤ 2 ^ (u + 2) := by
    rw [pow_add]
    omega
  have hu3' : u + 3 ≤ 2 ^ (u + 3) := (Nat.lt_two_pow_self).le
  have hn' : ¬ n < 2 := not_lt.mpr hn
  rw [proofLen]
  simp only [hn', ↓reduceIte]
  rw [hexp]
  calc 124 * (size + 1) * (Nat.log 2 (a + size + 1) + 1)
      ≤ 2 ^ 7 * 2 ^ (u + 2) * 2 ^ (u + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hsz) (hlog.trans hu3')
    _ = 2 ^ (2 * u + 12) := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- The exponents of the proof and of the coins are below `B * L ^ 4`. -/
private theorem exps_le (c d n : ℕ) :
    proofExp c n ≤ (qpmaExp c d - 5) * (Nat.log 2 n + 1) ^ 4 ∧
    coinExp c d n ≤ (qpmaExp c d - 5) * (Nat.log 2 n + 1) ^ 4 := by
  have h1 := one_le_lg n
  have hB : qpmaExp c d - 5 = 2 * (c + 2) ^ 2 + d * (c + 3) + 12 := by
    unfold qpmaExp; omega
  rw [hB]
  unfold proofExp coinExp
  generalize Nat.log 2 n + 1 = L at *
  have hL2 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
  have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ h1
  constructor
  · nlinarith [Nat.mul_le_mul_left 12 hL4, Nat.zero_le (d * (c + 3) * L ^ 4)]
  · nlinarith [Nat.mul_le_mul_left (d * (c + 1)) hL2, Nat.mul_le_mul_left (2 * d) hL4,
      Nat.zero_le (2 * (c + 2) ^ 2 * L ^ 4), Nat.zero_le (12 * L ^ 4)]

/-- The arithmetic behind the quasi-polynomial bounds: `B * L ^ 4 + 1 ≤ L ^ (B + 5)` for
`L ≥ 2`. -/
private theorem mul_pow_four_succ_le (B : ℕ) {L : ℕ} (hL2 : 2 ≤ L) :
    B * L ^ 4 + 1 ≤ L ^ (B + 5) := by
  have h3 : B + 2 ≤ 2 ^ (B + 1) := Nat.lt_two_pow_self
  have h4 : 2 ^ (B + 1) ≤ L ^ (B + 1) := Nat.pow_le_pow_left hL2 _
  have h5 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc B * L ^ 4 + 1 ≤ (B + 2) * L ^ 4 := by nlinarith
    _ ≤ L ^ (B + 1) * L ^ 4 := Nat.mul_le_mul_right _ (h3.trans h4)
    _ = L ^ (B + 5) := by rw [← pow_add]

/-- **The proofs and the coins together have quasi-polynomial length**
`2 ^ (⌊log₂ n⌋ + 1) ^ k`, for `k = qpmaExp c d`. -/
theorem proofLen_add_coinLen_le (c d n : ℕ) :
    proofLen c n + coinLen c d n ≤ 2 ^ (Nat.log 2 n + 1) ^ qpmaExp c d := by
  by_cases hn : n < 2
  · simp [proofLen, coinLen, hn]
  have hn2 : 2 ≤ n := not_lt.mp hn
  have hL2 := two_le_lg hn2
  obtain ⟨h1, h2⟩ := exps_le c d n
  set L := Nat.log 2 n + 1 with hL
  set B := qpmaExp c d - 5 with hB
  have hk : qpmaExp c d = B + 5 := by unfold qpmaExp at *; omega
  have hpow : B * L ^ 4 + 1 ≤ L ^ (B + 5) := mul_pow_four_succ_le B hL2
  rw [hk]
  simp only [proofLen, coinLen, hn, ↓reduceIte]
  calc 2 ^ proofExp c n + 2 ^ coinExp c d n
      ≤ 2 ^ (B * L ^ 4) + 2 ^ (B * L ^ 4) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) h1)
          (Nat.pow_le_pow_right (by norm_num) h2)
    _ = 2 ^ (B * L ^ 4 + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ L ^ (B + 5) := Nat.pow_le_pow_right (by norm_num) hpow

/-- The largest advice is at most `2 ^ (⌊log₂ n⌋ + 1) ^ k`, for `k = qpmaExp c d`. -/
theorem advBound_le (c d n : ℕ) : advBound c n ≤ 2 ^ (Nat.log 2 n + 1) ^ qpmaExp c d := by
  by_cases hn : n < 2
  · have hlog : Nat.log 2 n = 0 := Nat.log_of_lt hn
    simp only [advBound, hn, ↓reduceIte, hlog, zero_add, one_pow]
    omega
  · simp only [advBound, hn, ↓reduceIte]
    exact (instBound_le_proofLen (not_lt.mp hn)).trans
      ((Nat.le_add_right _ _).trans (proofLen_add_coinLen_le c d n))

/-- The advice, a number of at most `advBound c n`, has `O((log n) ^ k)` bits. -/
theorem length_bits_le (hn : 2 ≤ n) {a : ℕ} (ha : a ≤ instBound c n) :
    a.bits.length ≤ (Nat.log 2 n + 1) ^ qpmaExp c d := by
  have hL2 := two_le_lg hn
  set L := Nat.log 2 n + 1 with hL
  set B := qpmaExp c d - 5 with hB
  have hk : qpmaExp c d = B + 5 := by unfold qpmaExp at *; omega
  have hsize : a.bits.length ≤ (c + 1) * L ^ 2 + 1 := by
    rw [show a.bits.length = a.size from Nat.size_eq_bits_len a]
    refine Nat.size_le.mpr (lt_of_le_of_lt ha ?_)
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hpow : B * L ^ 4 + 1 ≤ L ^ (B + 5) := mul_pow_four_succ_le B hL2
  have hB' : c + 2 ≤ B := by
    have e : B + 5 = 2 * (c + 2) ^ 2 + d * (c + 3) + 12 + 5 := by rw [← hk]; rfl
    have h6 : c + 2 ≤ (c + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    nlinarith [Nat.zero_le (d * (c + 3))]
  have hL4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [hk]
  have hL1 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega)
  have : (c + 1) * L ^ 2 + 1 ≤ B * L ^ 4 + 1 := by
    have : (c + 1) * L ^ 2 ≤ B * L ^ 4 :=
      calc (c + 1) * L ^ 2 ≤ B * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ B * L ^ 4 := Nat.mul_le_mul_left _ hL4
    omega
  omega

/-- **The padded reduction fits in the instance.** If `f` has output length at most
`C₀ * (|w| + 1) ^ D₀`, then at `c = C₀ + 2 * D₀` the reduction of a word padded to length
`n + padLen n` has length at most `instBound c n`. -/
theorem length_le_instBound {C₀ D₀ n : ℕ} {m : ℕ} (hm : m = n + padLen n)
    {ℓ : ℕ} (hℓ : ℓ ≤ C₀ * (m + 1) ^ D₀) : ℓ ≤ instBound (C₀ + 2 * D₀) n := by
  set L := Nat.log 2 n + 1 with hL
  have hL1 : 1 ≤ L := one_le_lg n
  have hlt := lt_padLen n
  have hm1 : m + 1 ≤ 2 ^ (L ^ 2 + 1) := by
    rw [hm, pow_succ]
    have : padLen n = 2 ^ (L ^ 2) := rfl
    omega
  have hC : C₀ ≤ 2 ^ C₀ := Nat.lt_two_pow_self.le
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
  calc ℓ ≤ C₀ * (m + 1) ^ D₀ := hℓ
    _ ≤ 2 ^ C₀ * (2 ^ (L ^ 2 + 1)) ^ D₀ :=
        Nat.mul_le_mul hC (Nat.pow_le_pow_left hm1 _)
    _ = 2 ^ (C₀ + (L ^ 2 + 1) * D₀) := by rw [← pow_mul, ← pow_add]
    _ ≤ instBound (C₀ + 2 * D₀) n := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        change C₀ + (L ^ 2 + 1) * D₀ ≤ (C₀ + 2 * D₀ + 1) * L ^ 2
        nlinarith [Nat.zero_le D₀, Nat.zero_le C₀]

/-- The coin string is long enough for the coins of the checker on an instance of length at
most `instBound c n`, when the checker's coin polynomial satisfies
`q x ≤ 2 ^ d * (x + 1) ^ d`. -/
theorem eval_le_coinLen (q : Polynomial ℕ) (hq : ∀ x, q.eval x ≤ 2 ^ d * (x + 1) ^ d)
    (hn : 2 ≤ n) {y : ℕ} (hy : y ≤ instBound c n) : q.eval y ≤ coinLen c d n := by
  have hn' : ¬ n < 2 := not_lt.mpr hn
  simp only [coinLen, hn', ↓reduceIte, coinExp]
  have hS1 : 1 ≤ instBound c n := Nat.one_le_two_pow
  calc q.eval y ≤ 2 ^ d * (y + 1) ^ d := hq y
    _ ≤ 2 ^ d * (2 * instBound c n) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = 2 ^ (d * ((c + 1) * (Nat.log 2 n + 1) ^ 2 + 2)) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, instBound, ← pow_mul, ← pow_add]
        congr 1
        ring

/-- `padLen` is monotone. -/
private theorem padLen_mono : Monotone padLen := by
  intro x y h
  unfold padLen
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) 2)

/-- **The hypothesis `hs₁` of `eventually_poly_lt_or_lt`**: the circuit bound dominates every
`d * (m + padLen m + 4) ^ d` at all large `m`. -/
theorem eventually_mul_pow_le_gateBound (c d : ℕ) :
    ∀ᶠ m in atTop, d * (m + padLen m + 4) ^ d ≤ gateBound c m := by
  have hT : Tendsto padLen atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_padLen n).le) tendsto_id
  filter_upwards [hT.eventually (eventually_mul_pow_le_padLen (d * 3 ^ d) d),
    eventually_ge_atTop 2] with m hm hm2
  have hlt := lt_padLen m
  calc d * (m + padLen m + 4) ^ d ≤ d * (3 * (padLen m + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = d * 3 ^ d * (padLen m + 1) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ padLen (padLen m) := hm
    _ ≤ padLen (instBound c m) := padLen_mono (padLen_le_instBound c m)
    _ ≤ gateBound c m := by
        rw [gateBound, advBound_of_two_le hm2]
        omega

end arithmetic

end Cslib.Complexity.EasyWitness.QuasiPoly.Protocol
