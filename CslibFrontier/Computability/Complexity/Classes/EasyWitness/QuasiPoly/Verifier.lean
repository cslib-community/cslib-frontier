/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime

/-!
# Verifiers with quasi-polynomially long witnesses: membership in `NQuasiP`

A verifier for a language in `NQuasiP = ⋃ₖ NTIME (2 ^ (log₂ n + 1) ^ k)`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`) is a verifier with witnesses of an exact
computable length (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) whose witness length is at
most `2 ^ O((log |x|) ^ k)` and which runs in time `2 ^ O((log |x|) ^ k)` on witnesses of the
right length. Its language is in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`). This is the
quasi-polynomial analogue of `Cslib.Complexity.EasyWitness.NEVerifier` [MurrayWilliams2018].

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPolyVerifier`: a verifier with its bounds.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`: the language
  is in `NQuasiP`.
* `Cslib.Complexity.EasyWitness.time_le_of_polyTime`: a polynomial time bound is quasi-polynomial
  on witnesses of quasi-polynomial length.
* `Cslib.Complexity.EasyWitness.mem_NQuasiP_of_polyTime`: a polynomial-time check of witnesses
  of a polynomial-time computable, quasi-polynomially bounded length defines a language in
  `NQuasiP`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

/-- **A verifier for a language in `NQuasiP`.** A verifier with witnesses of an exact computable
length, with `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B` for some `B` and
`time (x, y) ≤ C 2 ^ (log₂ |x| + 1) ^ k` on the witnesses `y` of length `witnessLen x`, for some `C`
and `k`. -/
structure QuasiPolyVerifier extends ExactLengthVerifier where
  /-- The witnesses are quasi-polynomially long. -/
  witnessLen_lt : ∃ B, ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B
  /-- The verifier runs in quasi-polynomial time on witnesses of the right length. -/
  time_le : ∃ C k, ∀ x y, y.length = witnessLen x →
    time (x, y) ≤ C * 2 ^ (Nat.log 2 x.length + 1) ^ k

namespace QuasiPolyVerifier

variable (V : QuasiPolyVerifier)

/-- **Guess and verify in time `2 ^ O((log n) ^ k)`**: the language of a verifier is in
`NQuasiP`. -/
theorem language_mem_NQuasiP : V.language ∈ NQuasiP encBits := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨C₂, k₂, hT⟩ := V.time_le
  obtain ⟨dC, hNTIME⟩ := V.exists_language_mem_NTIME
  refine mem_NQuasiP_iff.mpr ⟨dC + B + k₂ + 1, hNTIME _ (2 + 2 ^ dC + C₂) fun w c hc => ?_⟩
  set n := w.length with hn
  set L := Nat.log 2 n + 1 with hL
  set P := 2 ^ L ^ (dC + B + k₂ + 1) with hP
  have hL1 : 0 < L := Nat.succ_pos _
  have hk : ∀ e, e ≤ dC + B + k₂ + 1 → 2 ^ L ^ e ≤ P := fun e he =>
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hL1 he)
  have e1 : n ≤ P :=
    calc n ≤ 2 ^ L := (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
      _ = 2 ^ L ^ 1 := by rw [pow_one]
      _ ≤ P := hk 1 (by omega)
  have e2 : (n + 1) ^ dC ≤ 2 ^ dC * P :=
    (pow_succ_le_mul_two_pow_log dC n).trans
      (Nat.mul_le_mul_left _ (hk (dC + 1) (by omega)))
  have e3 : V.witnessLen w ≤ P := by
    have hBw : V.witnessLen w + 1 ≤ 2 ^ L ^ B := hB w
    have := hk B (by omega)
    omega
  have e4 : V.time (w, c) ≤ C₂ * P :=
    (hT w c hc).trans (Nat.mul_le_mul_left _ (hk k₂ (by omega)))
  change n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c) ≤
    (2 + 2 ^ dC + C₂) * P + (2 + 2 ^ dC + C₂)
  clear_value P
  calc n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c)
      ≤ P + (2 ^ dC * P + P) + C₂ * P := by omega
    _ = (2 + 2 ^ dC + C₂) * P := by ring
    _ ≤ _ := Nat.le_add_right _ _

end QuasiPolyVerifier

/-- `d L ^ m ≤ L ^ (m + d) + d` for `L ≥ 1`: a constant factor in an exponent `L ^ m` costs a
larger exponent and a constant factor in front. -/
private theorem mul_pow_le_pow_add {L : ℕ} (hL : 1 ≤ L) (d m : ℕ) :
    d * L ^ m ≤ L ^ (m + d) + d := by
  rcases hL.eq_or_lt with rfl | hL
  · simp
  · have : d ≤ L ^ d := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL d)
    rw [pow_add]
    nlinarith [Nat.one_le_pow m L (by omega)]

/-- **A polynomial time bound is quasi-polynomial on quasi-polynomially long witnesses.** If
`T (x, y) ≤ C (|⟨x, y⟩| + 1) ^ d` and `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B`, then
`T (x, y) ≤ C 6 ^ d 2 ^ (log₂ |x| + 1) ^ (B + 1 + d)` on the witnesses `y` of length
`witnessLen x`. -/
theorem time_le_of_polyTime {witnessLen : List Bool → ℕ} {B : ℕ}
    (hB : ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B)
    {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encProd encBits encBits a).length + 1) ^ d) {x y : List Bool}
    (hy : y.length = witnessLen x) :
    T (x, y) ≤ C * 6 ^ d * 2 ^ (Nat.log 2 x.length + 1) ^ (B + 1 + d) := by
  set L := Nat.log 2 x.length + 1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  set M := 2 ^ L ^ (B + 1)
  have hx : x.length + 1 ≤ M :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two _).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) L))
  have hy' : y.length + 1 ≤ M := by
    rw [hy]
    exact (hB x).trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right hL (by omega)))
  have hlen : (encProd encBits encBits (x, y)).length + 1 ≤ 3 * M := by
    rw [length_encProd]
    simp only [encBits_apply]
    omega
  have hM : M ^ d ≤ 2 ^ d * 2 ^ L ^ (B + 1 + d) := by
    rw [← pow_mul, ← pow_add, mul_comm]
    exact Nat.pow_le_pow_right two_pos ((mul_pow_le_pow_add hL d _).trans (by omega))
  calc T (x, y) ≤ C * ((encProd encBits encBits (x, y)).length + 1) ^ d := hT _
    _ ≤ C * (3 * M) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen d)
    _ = C * 3 ^ d * M ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ C * 3 ^ d * (2 ^ d * 2 ^ L ^ (B + 1 + d)) := Nat.mul_le_mul_left _ hM
    _ = C * 6 ^ d * 2 ^ L ^ (B + 1 + d) := by
        rw [show (6 : ℕ) = 3 * 2 by rfl, mul_pow]
        ring

/-- **Polynomial-time checks of quasi-polynomially long witnesses.** The words `x` with a witness
of length `witnessLen x` accepted by `verify` form a language in `NQuasiP` when `witnessLen` and
`verify` are polynomial-time and `witnessLen x < 2 ^ (log₂ |x| + 1) ^ B` for some `B`. -/
theorem mem_NQuasiP_of_polyTime {witnessLen : List Bool → ℕ}
    {verify : List Bool × List Bool → Bool} (hℓ : ComputableInPolyTime witnessLen encBits encNat)
    (hv : ComputableInPolyTime verify (encProd encBits encBits) encBool) {B : ℕ}
    (hB : ∀ x, witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B) :
    {x | ∃ y : List Bool, y.length = witnessLen x ∧ verify (x, y) = true} ∈ NQuasiP encBits := by
  obtain ⟨T, S, hTp, -, hO⟩ := hv.exists_computableInO
  obtain ⟨C, d, hT⟩ := hTp.exists_le
  let V : QuasiPolyVerifier :=
    ⟨⟨witnessLen, verify, T, S, hℓ, hO⟩, ⟨B, hB⟩, C * 6 ^ d, B + 1 + d,
      fun _ _ => time_le_of_polyTime hB hT⟩
  convert V.language_mem_NQuasiP using 1
  ext x
  exact (V.mem_language_iff x).symm

end Cslib.Complexity.EasyWitness
