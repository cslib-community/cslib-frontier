/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Lonely
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Crypto.Computational.Factoring
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Modular Square Roots of `-1` and Special-Form Integer Factoring in `PPA`

This module formalizes the reduction of integer factoring to nontrivial modular square congruences
and Buresh-Oppenheim's placement in `PPA` of finding either a square root of `-1` modulo `N` or a
proper factor of `N` for integers `N ≡ 1 [MOD 4]` ([BureshOppenheim2006]; [Jerabek2016], Section 1,
p. 380):

* **Factoring from square congruences** (`factorFromSqCongruence`, `NontrivialFactorRel`,
  `SqCongruenceRel`, `exists_nontrivial_sqCongruence_of_odd_composite`,
  `NontrivialFactorRel_searchReducible_SqCongruenceRel`): `gcd(N, x + N - y)` recovers a proper
  factor in polynomial time from any `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]`, every odd
  non-prime-power `N > 1` admits such a congruence via the Chinese remainder theorem, and
  `NontrivialFactorRel` Levin-reduces to `SqCongruenceRel`.
* **Square roots of `-1` or factoring in `PPA`** (`SqrtNegOneOrFactor`,
  `SqrtNegOneOrFactor_mem_PPA`;
  [BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380): on inputs `N ≡ 1 [MOD 4]` with `N > 1`,
  the involution pairing `x ∈ {1, …, (N - 1)/2}` with the half-range representative of `-x⁻¹ mod N`
  (when `gcd(x, N) = 1`, fixing `x` when `gcd(x, N) > 1` or `x ^ 2 ≡ -1 [MOD N]`) leaves `0` as a
  distinguished fixed point among the even-sized ambient domain `{0, 1}^{|N| + 1}`, so every other
  fixed point yields either a proper factor of `N` or `x < N` with `(x ^ 2 + 1) % N = 0` via
  `mem_PPA_iff_lonely`.
* **Prime and composite consequences** (`SqrtNegOneOrFactor_sqrtNegOne_of_prime`,
  `exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one`,
  `SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one`,
  `SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three`, `SqrtNegOneOrFactor_factor_of_blum`):
  when `N = p ≡ 1 [MOD 4]` is prime, every witness is a square root of `-1 mod p` (recovering
  existence of `x < p` with `p ∣ x ^ 2 + 1` from `PPA` totality); when `N ≡ 1 [MOD 4]` is "good" in
  Buresh-Oppenheim's sense (`-1` is not a square in `ZMod N`, in particular whenever a prime
  `q ≡ 3 [MOD 4]` divides `N`), every `PPA` witness is a proper factor of `N`, and for any Blum
  modulus `N = p * q` (`p, q` prime, `p ≡ q ≡ 3 [MOD 4]`) every `PPA` witness encodes `p` or `q`.

*Scope relative to [Jerabek2016]*: this module formalizes the deterministic `a = -1`,
`N ≡ 1 [MOD 4]`
theorem of [BureshOppenheim2006] (summarized in [Jerabek2016], Section 1, p. 380), which is the
special case `a = -1` of Jeřábek's general problem `FSR ∈ PPA` for arbitrary odd `N` and `a` with
Jacobi symbol `(a / N) = 1` ([Jerabek2016], Section 3, Theorem 3.6) and its randomized
polynomial-time reduction from general integer factoring.

## Main definitions

* `Cslib.Complexity.factorFromSqCongruence`: `Nat.gcd N (x + N - y)`, extracting a proper divisor
  from a nontrivial modular square congruence.
* `Cslib.Complexity.NontrivialFactorRel`, `Cslib.Complexity.SqCongruenceRel`: `FNP` search relations
  for proper divisors of `N` and nontrivial square congruences modulo `N`.
* `Cslib.Complexity.SqrtNegOneOrFactor`: total search relation returning either a proper divisor of
  `N` or a square root of `-1` modulo `N` when `N ≡ 1 [MOD 4]` and `1 < N` (and `[]` otherwise).

## Main statements

* `Cslib.Complexity.NontrivialFactorRel_searchReducible_SqCongruenceRel`: many-one (Levin) search
  reduction from `NontrivialFactorRel` to `SqCongruenceRel`.
* `Cslib.Complexity.SqrtNegOneOrFactor_mem_PPA`: `SqrtNegOneOrFactor ∈ PPA encNat`
  ([BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380).
* `Cslib.Complexity.exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one`: every prime
  `p ≡ 1 [MOD 4]` admits `x < p` with `(x ^ 2 + 1) % p = 0`, deduced from `PPA` totality.
* `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one`,
  `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three`,
  `Cslib.Complexity.SqrtNegOneOrFactor_factor_of_blum`: deterministic `PPA` factoring of integers
  `N ≡ 1 [MOD 4]` for which `-1` is a quadratic nonresidue modulo `N`, including integers with a
  prime factor `q ≡ 3 [MOD 4]` and Blum semiprimes ([BureshOppenheim2006];
  [Jerabek2016], Section 1).

## References

* [J. Buresh-Oppenheim, *On the TFNP Complexity of Factoring*][BureshOppenheim2006]
* [E. Jeřábek, *Integer Factoring and Modular Square Roots*][Jerabek2016]
* [C. H. Papadimitriou, *On the Complexity of the Parity Argument and Other Inefficient Proofs of
  Existence*][Papadimitriou1994PPAD]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private theorem computableInPolyTime_enc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => enc a) enc encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_bitsLen {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => (f a).bits.length) encIn encUnary :=
  ComputableInPolyTime.length_bits.comp
    ((ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hf)

private theorem computableInPolyTime_binaryWord {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {val : α → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hval : ComputableInPolyTime val encIn encNat) :
    ComputableInPolyTime (fun a => binaryWord (w a) (val a)) encIn encBits := by
  have hbits : ComputableInPolyTime (fun a => (val a).bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hval
  have hpad : ComputableInPolyTime (fun a => w a - (val a).bits.length) encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp (hw.prod (ComputableInPolyTime.length_bits.comp hbits))
  simpa only [binaryWord, Function.comp_def] using
    ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hpad)
      (ComputableInPolyTime.bitsReverse.comp hbits)

private theorem binaryValue_zeroVertex (k : ℕ) : binaryValue (zeroVertex k) = 0 := by
  simpa [zeroVertex, binaryValue] using binaryValue_replicate_false_append k []

/-! ### : Modular square congruences and integer factoring -/

section SquareCongruence

/-- Extract a candidate divisor `gcd(x + y, N)` from a modular square congruence
`x ^ 2 ≡ y ^ 2 [MOD N]`. -/
def factorFromSqCongruence (N x y : ℕ) : ℕ :=
  Nat.gcd (x + y) N

/-- Any nontrivial modular square congruence `x ^ 2 ≡ y ^ 2 [MOD N]` with `x ≢ ±y [MOD N]` yields
a proper factor `1 < d < N`, `d ∣ N`. -/
theorem factorFromSqCongruence_proper {N x y : ℕ} (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬ x ≡ y [MOD N]) (hadd : ¬ x + y ≡ 0 [MOD N]) :
    1 < factorFromSqCongruence N x y ∧ factorFromSqCongruence N x y < N ∧
      factorFromSqCongruence N x y ∣ N :=
  let ⟨h1, h2⟩ := Cslib.Crypto.gcd_add_proper_of_sq_modEq hsq hsub hadd
  ⟨h1, h2, Nat.gcd_dvd_right (x + y) N⟩

/-- `ZMod N` formulation of square-congruence factoring: if `x ^ 2 = y ^ 2` with `x ≠ y` and
`x ≠ -y` in `ZMod N`, then `gcd(x.val + y.val, N)` is a proper factor of `N`. -/
theorem factorFromSqCongruence_zmod {N : ℕ} {x y : ZMod N}
    (hsq : x ^ 2 = y ^ 2) (hsub : x ≠ y) (hadd : x ≠ -y) :
    1 < factorFromSqCongruence N x.val y.val ∧ factorFromSqCongruence N x.val y.val < N ∧
      factorFromSqCongruence N x.val y.val ∣ N := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    have hmul : (x - y) * (x + y) = 0 := by
      calc (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hsub (sub_eq_zero.mp h1)
    · exact hadd (eq_neg_of_add_eq_zero_left h2)
  have : NeZero N := ⟨hN0⟩
  have hsq' : x.val ^ 2 ≡ y.val ^ 2 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hsq
  have hsub' : ¬ x.val ≡ y.val [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [ZMod.natCast_zmod_val] using hsub
  have hadd' : ¬ x.val + y.val ≡ 0 [MOD N] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    intro h
    exact hadd (eq_neg_of_add_eq_zero_left h)
  exact factorFromSqCongruence_proper hsq' hsub' hadd'

/-- `ZMod N` formulation for a nontrivial square root of unity: if `x ^ 2 = 1`, `x ≠ 1`, and
`x ≠ -1` in `ZMod N`, then `gcd(x.val + 1, N)` is a proper factor of `N`. -/
theorem factorFromSqrtOne_zmod {N : ℕ} {x : ZMod N}
    (hsq : x ^ 2 = 1) (hone : x ≠ 1) (hneg : x ≠ -1) :
    1 < Nat.gcd (x.val + 1) N ∧ Nat.gcd (x.val + 1) N < N ∧ Nat.gcd (x.val + 1) N ∣ N := by
  have hN1 : 1 < N := by
    by_cases hN0 : N = 0
    · subst hN0
      have : (x - 1) * (x + 1) = 0 := by
        calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hsq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact (hone (sub_eq_zero.mp h1)).elim
      · exact (hneg (eq_neg_of_add_eq_zero_left h2)).elim
    · by_cases hN1' : N = 1
      · subst hN1'
        exact (hone (Subsingleton.elim x 1)).elim
      · omega
  have : NeZero N := ⟨by omega⟩
  have h1val : (1 : ZMod N).val = 1 := ZMod.val_one_eq_one_mod N ▸ Nat.mod_eq_of_lt hN1
  simpa only [factorFromSqCongruence, h1val] using
    factorFromSqCongruence_zmod (y := (1 : ZMod N)) (by simpa using hsq) hone hneg

/-- For a semiprime `N = p * q`, a nontrivial square congruence recovers one of the prime factors
`p` or `q`. -/
theorem factorFromSqCongruence_semiprime {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD p * q]) (hsub : ¬ x ≡ y [MOD p * q])
    (hadd : ¬ x + y ≡ 0 [MOD p * q]) :
    factorFromSqCongruence (p * q) x y = p ∨ factorFromSqCongruence (p * q) x y = q := by
  obtain ⟨h1, hlt, hdvd⟩ := factorFromSqCongruence_proper hsq hsub hadd
  set d := factorFromSqCongruence (p * q) x y
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by
    by_contra hk_le
    have hk_eq : k = 0 ∨ k = 1 := by omega
    rcases hk_eq with rfl | rfl
    · have : 0 < p * q := Nat.mul_pos hp.pos hq.pos
      omega
    · rw [mul_one] at hk
      omega
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq h1 hk1 hk.symm with ⟨hdp, _⟩ | ⟨hdq, _⟩
  · exact Or.inl hdp
  · exact Or.inr hdq

/-- Extracting `factorFromSqCongruence` is polynomial-time on binary naturals. -/
theorem computableInPolyTime_factorFromSqCongruence {α : Type} {encIn : α ↪ List Bool}
    {N x y : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat) :
    ComputableInPolyTime (fun a => factorFromSqCongruence (N a) (x a) (y a)) encIn encNat := by
  unfold factorFromSqCongruence
  exact binary_gcd' (binary_add' hx hy) hN

/-- Every odd composite integer `N` has a nontrivial modular square congruence
`x ^ 2 ≡ y ^ 2 [MOD N]` with `x < N`, `y < N`, `x ≠ y`, and `(x + y) % N ≠ 0`. -/
theorem exists_nontrivial_sqCongruence_of_odd_composite {N : ℕ}
    (hN1 : 1 < N) (hodd : N % 2 = 1) (hcomp : ¬ N.Prime) :
    ∃ x y, x < N ∧ y < N ∧ x ^ 2 % N = y ^ 2 % N ∧ x ≠ y ∧ (x + y) % N ≠ 0 := by
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_lt : p < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) fun h =>
    hcomp (h ▸ hp)
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h2N : 2 ∣ N := dvd_trans h2p hp_dvd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set k := N.factorization p
  have hk_pos : 1 ≤ k := by
    have hmem : p ∈ N.factorization.support := by
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hp, hp_dvd, by omega⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  have hpk_dvd : p ^ k ∣ N := Nat.ordProj_dvd N p
  set m := N / p ^ k
  have hmul : p ^ k * m = N := Nat.mul_div_cancel' hpk_dvd
  have hcop : Nat.Coprime (p ^ k) m := by
    have hndvd : ¬ p ∣ m := by
      intro hpm
      have hsucc : p ^ (k + 1) ∣ N := by
        rw [pow_succ, ← hmul]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hsucc
      omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  by_cases hm1 : m = 1
  · have hN_eq : N = p ^ k := by rw [← hmul, hm1, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hN_eq
      exact hcomp (hN_eq ▸ hp)
    refine ⟨0, p ^ (k - 1), by omega, ?_, ?_, ?_, ?_⟩
    · rw [hN_eq]
      exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    · have hdvd_sq : N ∣ (p ^ (k - 1)) ^ 2 := by
        rw [hN_eq, ← pow_mul]
        exact Nat.pow_dvd_pow p (by omega)
      simp [Nat.dvd_iff_mod_eq_zero.mp hdvd_sq]
    · exact (pow_pos hp.pos (k - 1)).ne
    · have hlt : p ^ (k - 1) < N := hN_eq ▸ Nat.pow_lt_pow_right hp.one_lt (by omega)
      rw [zero_add, Nat.mod_eq_of_lt hlt]
      exact (pow_pos hp.pos (k - 1)).ne'
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
    have hm1_lt : 1 < m := by omega
    have hm_odd : m % 2 = 1 := by
      by_contra h
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h2N : 2 ∣ N := hmul ▸ dvd_mul_of_dvd_right h2m (p ^ k)
      omega
    have hm3 : 3 ≤ m := by omega
    have hpk3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
    obtain ⟨x₀, hx_pk, hx_m⟩ := Nat.chineseRemainder hcop 1 (m - 1)
    set x := x₀ % N
    have hx_lt : x < N := Nat.mod_lt x₀ (by omega)
    have hx_pk' : x ≡ 1 [MOD p ^ k] :=
      ((Nat.mod_modEq x₀ N).of_dvd hpk_dvd).trans hx_pk
    have hx_m' : x ≡ m - 1 [MOD m] :=
      ((Nat.mod_modEq x₀ N).of_dvd ⟨p ^ k, by rw [mul_comm, hmul]⟩).trans hx_m
    have hsq_pk : x ^ 2 ≡ 1 ^ 2 [MOD p ^ k] := hx_pk'.pow 2
    have hsq_m : x ^ 2 ≡ 1 ^ 2 [MOD m] := by
      have h1 : x ^ 2 ≡ (m - 1) ^ 2 [MOD m] := hx_m'.pow 2
      have h2 : (m - 1) ^ 2 ≡ 1 [MOD m] := by
        have hid : (m - 1) ^ 2 = m * (m - 2) + 1 := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
          ring
        rw [hid, Nat.ModEq, Nat.mul_add_mod]
      exact h1.trans (by simpa using h2)
    have hsq_N : x ^ 2 ≡ 1 ^ 2 [MOD N] := by
      rw [← hmul]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hsq_pk, hsq_m⟩
    have hx_ne_1 : x ≠ 1 := by
      intro hx1
      rw [hx1] at hx_m'
      have h1m : 1 % m = 1 := Nat.mod_eq_of_lt hm1_lt
      have hm1' : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.ModEq, h1m, hm1'] at hx_m'
      omega
    have hadd_ne : (x + 1) % N ≠ 0 := by
      intro h0
      have hdvdN : N ∣ x + 1 := Nat.dvd_of_mod_eq_zero h0
      have hdvdpk : p ^ k ∣ x + 1 := dvd_trans hpk_dvd hdvdN
      have h2 : x + 1 ≡ 2 [MOD p ^ k] := hx_pk'.add_right 1
      have h0' : x + 1 ≡ 0 [MOD p ^ k] := Nat.modEq_zero_iff_dvd.2 hdvdpk
      have h20 : 2 ≡ 0 [MOD p ^ k] := h2.symm.trans h0'
      have : p ^ k ∣ 2 := Nat.modEq_zero_iff_dvd.1 h20
      have : p ^ k ≤ 2 := Nat.le_of_dvd (by decide) this
      omega
    exact ⟨x, 1, hx_lt, hN1, hsq_N, hx_ne_1, hadd_ne⟩

/-- **Nontrivial integer factoring** (`FNP` search relation on binary `N`): a bit string `w` is a
solution if `w = encNat d` for a proper factor `1 < d < N`, `d ∣ N`. -/
def NontrivialFactorRel (N : ℕ) (w : List Bool) : Prop :=
  ∃ d : ℕ, w = encNat d ∧ 1 < d ∧ d < N ∧ d ∣ N

/-- **Nontrivial modular square congruence** (`FNP` search relation on binary `N`): a bit string
`w` is a solution if `w = encProd encNat encNat (x, y)` with `x < N`, `y < N`,
`x ^ 2 % N = y ^ 2 % N`, `x ≠ y`, and `(x + y) % N ≠ 0`. -/
def SqCongruenceRel (N : ℕ) (w : List Bool) : Prop :=
  ∃ x y : ℕ, w = encProd encNat encNat (x, y) ∧ x < N ∧ y < N ∧
    x ^ 2 % N = y ^ 2 % N ∧ x ≠ y ∧ (x + y) % N ≠ 0

private theorem length_encNat_le_of_lt {a b : ℕ} (h : a < b) :
    (encNat a).length ≤ (encNat b).length := by
  exact length_encNat_mono h.le

/-- `NontrivialFactorRel` belongs to `FNP encNat`. -/
theorem NontrivialFactorRel_mem_FNP : NontrivialFactorRel ∈ FNP encNat := by
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun N w h => ?_⟩,
    fun p =>
      let d := Decoder.nat.decode p.2
      decide (encNat d = p.2) && decide (1 < d) && decide (d < p.1) && decide (p.1 % d = 0),
    ?_, fun N w => ?_⟩
  · rcases h with ⟨d, rfl, -, hlt, -⟩
    simpa only [Polynomial.eval_X] using length_encNat_le_of_lt hlt
  · have hN := fst encNat encBits
    have hd := Decoder.nat.computableInPolyTime.comp (snd encNat encBits)
    have h1 := decide_eq' ((computableInPolyTime_enc encNat).comp hd) (snd encNat encBits)
    have h2 := binary_lt' (const 1) hd
    have h3 := binary_lt' hd hN
    have h4 := decide_eq' (binary_mod' hN hd) (const 0)
    exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4
  · constructor
    · rintro ⟨d, rfl, h1, hlt, hdvd⟩
      dsimp only
      rw [Decoder.nat.decode_enc]
      simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨heq, h1⟩, hlt⟩, hmod⟩ := h
      exact ⟨Decoder.nat.decode w, heq.symm, h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩

/-- `SqCongruenceRel` belongs to `FNP encNat`. -/
theorem SqCongruenceRel_mem_FNP : SqCongruenceRel ∈ FNP encNat := by
  let D := Decoder.pair Decoder.nat Decoder.nat
  refine mem_FNP.mpr ⟨⟨Polynomial.C 3 * Polynomial.X + Polynomial.C 1, fun N w h => ?_⟩,
    fun p =>
      let xy := D.decode p.2
      decide ((encProd encNat encNat) xy = p.2) && decide (xy.1 < p.1) && decide (xy.2 < p.1) &&
        decide (xy.1 * xy.1 % p.1 = xy.2 * xy.2 % p.1) && decide (xy.1 ≠ xy.2) &&
        decide ((xy.1 + xy.2) % p.1 ≠ 0),
    ?_, fun N w => ?_⟩
  · rcases h with ⟨x, y, rfl, hx, hy, -, -, -⟩
    have hx' := length_encNat_le_of_lt hx
    have hy' := length_encNat_le_of_lt hy
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    enc_len
  · have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hD : ComputableInPolyTime (fun p : ℕ × List Bool => D.decode p.2)
        (encProd encNat encBits) (encProd encNat encNat) := D.computableInPolyTime.comp hw
    have hx := hD.fst'
    have hy := hD.snd'
    have henc : ComputableInPolyTime (fun p : ℕ × List Bool => encProd encNat encNat (D.decode p.2))
        (encProd encNat encBits) encBits :=
      (computableInPolyTime_enc (encProd encNat encNat)).comp hD
    have hc1 := decide_eq' henc hw
    have hc2 := binary_lt' hx hN
    have hc3 := binary_lt' hy hN
    have hc4 := decide_eq' (binary_mod' (binary_mul' hx hx) hN) (binary_mod' (binary_mul' hy hy) hN)
    have hc5 : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide ((D.decode p.2).1 ≠ (D.decode p.2).2))
        (encProd encNat encBits) encBool :=
      (bool_not.comp (decide_eq' hx hy)).of_enc_eq fun p => by
        by_cases h : (D.decode p.2).1 = (D.decode p.2).2 <;> simp [h]
    have hc6 : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (((D.decode p.2).1 + (D.decode p.2).2) % p.1 ≠ 0))
        (encProd encNat encBits) encBool :=
      (bool_not.comp (decide_eq' (binary_mod' (binary_add' hx hy) hN) (const 0))).of_enc_eq
        fun p => by
          by_cases h : ((D.decode p.2).1 + (D.decode p.2).2) % p.1 = 0 <;> simp [h]
    exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5) hc6
  · constructor
    · rintro ⟨x, y, rfl, hx, hy, hsq, hne, hadd⟩
      dsimp only
      rw [show (encProd encNat encNat) (x, y) = encProd encNat encNat (x, y) from rfl, D.decode_enc]
      simp [← sq, hx, hy, hsq, hne, hadd]
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨heq, hx⟩, hy⟩, hsq⟩, hne⟩, hadd⟩ := h
      exact ⟨(D.decode w).1, (D.decode w).2, heq.symm, hx, hy,
        by simpa only [sq] using hsq, hne, hadd⟩

/-- **Integer factoring reduces to nontrivial modular square congruences** in polynomial time
under `SearchReducible` on all natural numbers `N : ℕ`. -/
theorem NontrivialFactorRel_searchReducible_SqCongruenceRel :
    SearchReducible encNat encNat NontrivialFactorRel SqCongruenceRel := by
  let D := Decoder.pair Decoder.nat Decoder.nat
  let f : ℕ → ℕ := fun N => if N % 2 = 0 ∧ 2 < N then 9 else N
  let g : ℕ × List Bool → List Bool := fun p =>
    if p.1 % 2 = 0 ∧ 2 < p.1 then encNat 2
    else
      let xy := D.decode p.2
      encNat (factorFromSqCongruence p.1 xy.1 xy.2)
  have hf : ComputableInPolyTime f encNat encNat := by
    unfold f
    have hcond : ComputableInPolyTime (fun N : ℕ => decide (N % 2 = 0 ∧ 2 < N)) encNat encBool :=
      (bool_and' (decide_eq' (binary_mod' id' (const 2)) (const 0))
        (binary_lt' (const 2) id')).of_enc_eq fun N => by
          by_cases h1 : N % 2 = 0 <;> by_cases h2 : 2 < N <;> simp [h1, h2]
    exact hcond.ite_decide (const 9) id'
  have hg : ComputableInPolyTime g (encProd encNat encBits) encBits := by
    unfold g
    have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (p.1 % 2 = 0 ∧ 2 < p.1))
        (encProd encNat encBits) encBool :=
      (bool_and' (decide_eq' (binary_mod' hN (const 2)) (const 0))
        (binary_lt' (const 2) hN)).of_enc_eq fun p => by
          by_cases h1 : p.1 % 2 = 0 <;> by_cases h2 : 2 < p.1 <;> simp [h1, h2]
    have hD : ComputableInPolyTime (fun p : ℕ × List Bool => D.decode p.2)
        (encProd encNat encBits) (encProd encNat encNat) := D.computableInPolyTime.comp hw
    have hfac : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          encNat (factorFromSqCongruence p.1 (D.decode p.2).1 (D.decode p.2).2))
        (encProd encNat encBits) encBits :=
      (computableInPolyTime_enc encNat).comp
        (computableInPolyTime_factorFromSqCongruence hN hD.fst' hD.snd')
    exact hcond.ite_decide (const (encNat 2)) hfac
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · rintro N ⟨w, d, rfl, hd1, hdN, hdvd⟩
    by_cases heven : N % 2 = 0 ∧ 2 < N
    · refine ⟨(encProd encNat encNat) (0, 3), 0, 3, rfl, ?_⟩
      simp [f, heven]
    · have hN1 : 1 < N := lt_trans hd1 hdN
      have hodd : N % 2 = 1 := by
        by_contra ho
        have h2 : N % 2 = 0 := by omega
        have : N = 2 := by omega
        subst this
        omega
      have hcomp : ¬ N.Prime := fun hp => by
        rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl <;> omega
      obtain ⟨x, y, hx, hy, hsq, hne, hadd⟩ :=
        exists_nontrivial_sqCongruence_of_odd_composite hN1 hodd hcomp
      exact ⟨encProd encNat encNat (x, y), x, y, rfl,
        by simpa [f, heven] using ⟨hx, hy, hsq, hne, hadd⟩⟩
  · intro N w hw
    by_cases heven : N % 2 = 0 ∧ 2 < N
    · refine ⟨2, by simp [g, heven], by decide, heven.2, Nat.dvd_of_mod_eq_zero heven.1⟩
    · simp only [f, heven, ↓reduceIte] at hw
      obtain ⟨x, y, rfl, hx, hy, hsq, hne, hadd⟩ := hw
      have hsub : ¬ x ≡ y [MOD N] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
        exact hne
      have hadd' : ¬ x + y ≡ 0 [MOD N] := by
        rw [Nat.ModEq, Nat.zero_mod]
        exact hadd
      obtain ⟨h1, hlt, hdvd⟩ := factorFromSqCongruence_proper hsq hsub hadd'
      refine ⟨factorFromSqCongruence N x y, ?_, h1, hlt, hdvd⟩
      simp only [g, heven, ↓reduceIte]
      rw [show (encProd encNat encNat) (x, y) = encProd encNat encNat (x, y) from rfl, D.decode_enc]

end SquareCongruence

/-! ### : Modular square roots of `-1` and Blum factoring in `PPA` -/

section SqrtNegOnePPA

/-- Canonical half-space representative in `{0, …, (N - 1) / 2}` modulo `N`:
maps `x` to `min x (N - x)` when `x ≤ N`. -/
private def halfRep (N x : ℕ) : ℕ :=
  if x ≤ (N - 1) / 2 then x else N - x

/-- Underlying involution on `ℕ` for `N ≡ 1 [MOD 4]`, `1 < N`:
on `v < (N - 1) / 2`, identifies `v` with `x = v + 1 ∈ {1, …, (N - 1) / 2}`, mapping units `x` to
`halfRep N (modInv x N) - 1` and fixing non-units; above `(N - 1) / 2` (which is even), pairs
adjacent even/odd integers `(2k) ↔ (2k + 1)`. -/
private def sqrtNegOneInvVal (N v : ℕ) : ℕ :=
  if v < (N - 1) / 2 then
    if Nat.gcd (v + 1) N = 1 then
      halfRep N (BinaryGcd.modInv (v + 1) N) - 1
    else
      v
  else
    if v % 2 = 0 then v + 1 else v - 1

/-- Bit-width `N.bits.length + 1` for the `PPA` involution associated with `N`. -/
private def sqrtNegOneWidth (N : ℕ) : ℕ :=
  N.bits.length + 1

/-- Width-preserving involution map on `{0, 1} ^ (sqrtNegOneWidth N)` encoding
`sqrtNegOneInvVal`. -/
private def sqrtNegOneInvMap (p : ℕ × List Bool) : List Bool :=
  if p.1 % 4 = 1 ∧ 1 < p.1 then
    binaryWord (sqrtNegOneWidth p.1) (sqrtNegOneInvVal p.1 (binaryValue p.2))
  else
    p.2

/-- Total search problem `SqrtNegOneOrFactor`: for `N ≡ 1 [MOD 4]` with `1 < N`, find a binary
natural `x` that is either a proper factor of `N` (`1 < x < N ∧ x ∣ N`) or a square root of `-1`
modulo `N` (`x < N ∧ (x ^ 2 + 1) % N = 0`); for all other `N`, accept `[]`. -/
def SqrtNegOneOrFactor (N : ℕ) (w : List Bool) : Prop :=
  if N % 4 = 1 ∧ 1 < N then
    ∃ x : ℕ, w = encNat x ∧ ((1 < x ∧ x < N ∧ x ∣ N) ∨ (x < N ∧ (x ^ 2 + 1) % N = 0))
  else
    w = []

private theorem modInv_pos_of_coprime {N x : ℕ} (hN : 1 < N) (hcop : Nat.Coprime x N) :
    0 < BinaryGcd.modInv x N := by
  by_contra h0
  have heq : BinaryGcd.modInv x N = 0 := by omega
  have h1 := BinaryGcd.mul_modInv_modEq_one (by omega : 0 < N) hcop
  rw [heq, mul_zero, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hN] at h1
  exact zero_ne_one h1

private theorem halfRep_range {N y : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N)
    (hy0 : 0 < y) (hyN : y < N) :
    1 ≤ halfRep N y ∧ halfRep N y ≤ (N - 1) / 2 := by
  unfold halfRep
  split_ifs with h <;> omega

private theorem sqrtNegOneInvVal_lt {N v : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N)
    (hv : v < 2 ^ sqrtNegOneWidth N) :
    sqrtNegOneInvVal N v < 2 ^ sqrtNegOneWidth N := by
  have hN_lt : N < 2 ^ sqrtNegOneWidth N := by
    have h1 : N < 2 ^ N.bits.length := by
      rw [Nat.size_eq_bits_len]
      exact Nat.lt_size_self N
    calc N < 2 ^ N.bits.length := h1
      _ < 2 ^ (N.bits.length + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hpow_even : 2 ∣ 2 ^ sqrtNegOneWidth N := by
    unfold sqrtNegOneWidth
    rw [pow_succ]
    exact dvd_mul_left 2 _
  unfold sqrtNegOneInvVal
  split_ifs with h1 h2 h3
  · have hcop : Nat.Coprime (v + 1) N := h2
    have hy0 := modInv_pos_of_coprime hN1 hcop
    have hyN := BinaryGcd.modInv_lt (a := v + 1) (by omega : 0 < N)
    have hr := halfRep_range hN4 hN1 hy0 hyN
    omega
  · exact hv
  · rcases hpow_even with ⟨L, hL⟩
    omega
  · omega

private theorem sqrtNegOneInvVal_zero {N : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N) :
    sqrtNegOneInvVal N 0 = 0 := by
  have hH : 0 < (N - 1) / 2 := by omega
  have h1 : BinaryGcd.modInv 1 N = 1 := by
    have hmod := BinaryGcd.mul_modInv_modEq_one (by omega : 0 < N) (Nat.coprime_one_left N)
    have hlt := BinaryGcd.modInv_lt (a := 1) (by omega : 0 < N)
    rw [one_mul, Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hN1] at hmod
    exact hmod
  simp [sqrtNegOneInvVal, hH, h1, halfRep, show 1 ≤ (N - 1) / 2 by omega]

private theorem sqrtNegOneInvVal_invol {N v : ℕ} (hN4 : N % 4 = 1) (hN1 : 1 < N) :
    sqrtNegOneInvVal N (sqrtNegOneInvVal N v) = v := by
  have hH_even : (N - 1) / 2 % 2 = 0 := by omega
  unfold sqrtNegOneInvVal
  by_cases hvH : v < (N - 1) / 2
  · simp only [hvH, ↓reduceIte]
    by_cases hgcd : Nat.gcd (v + 1) N = 1
    · simp only [hgcd, ↓reduceIte]
      have hcop : Nat.Coprime (v + 1) N := hgcd
      set x := v + 1
      set y := BinaryGcd.modInv x N
      have hy0 : 0 < y := modInv_pos_of_coprime hN1 hcop
      have hyN : y < N := BinaryGcd.modInv_lt (a := x) (by omega)
      have hxy : x * y ≡ 1 [MOD N] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
      set z := halfRep N y
      have hz_rng := halfRep_range hN4 hN1 hy0 hyN
      have hz_lt : z - 1 < (N - 1) / 2 := by omega
      have hz_add : z - 1 + 1 = z := Nat.sub_add_cancel hz_rng.1
      have : NeZero N := ⟨by omega⟩
      have hxyZ : (x : ZMod N) * (y : ZMod N) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff (x * y) 1 N).2 hxy
        simpa using this
      have hy_cop : Nat.Coprime y N := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hdvd1 : Nat.gcd y N ∣ 1 := by
          have h1 : Nat.gcd y N ∣ x * y := dvd_mul_of_dvd_right (Nat.gcd_dvd_left y N) x
          have h2 : Nat.gcd y N ∣ N := Nat.gcd_dvd_right y N
          have hmod : x * y ≡ 1 [MOD Nat.gcd y N] := hxy.of_dvd h2
          rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.1 h1] at hmod
          exact Nat.dvd_of_mod_eq_zero hmod.symm
        exact Nat.eq_one_of_dvd_one hdvd1
      have hz_cop : Nat.Coprime z N := by
        unfold z halfRep
        split_ifs
        · exact hy_cop
        · rw [Nat.coprime_iff_gcd_eq_one]
          apply Nat.eq_one_of_dvd_one
          have h1 := Nat.gcd_dvd_left (N - y) N
          have h2 := Nat.gcd_dvd_right (N - y) N
          have hsub : Nat.gcd (N - y) N ∣ y := by
            have := Nat.dvd_sub h2 h1
            rwa [Nat.sub_sub_self hyN.le] at this
          rw [← hy_cop.gcd_eq_one]
          exact Nat.dvd_gcd hsub h2
      simp only [hz_lt, ↓reduceIte, hz_add, hz_cop.gcd_eq_one]
      set w := BinaryGcd.modInv z N
      have hw0 : 0 < w := modInv_pos_of_coprime hN1 hz_cop
      have hwN : w < N := BinaryGcd.modInv_lt (a := z) (by omega)
      have hzwZ : (z : ZMod N) * (w : ZMod N) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff (z * w) 1 N).2
          (BinaryGcd.mul_modInv_modEq_one (by omega) hz_cop)
        simpa using this
      have hxN : x < N := by omega
      have hw_eq : halfRep N w = x := by
        by_cases hyH : y ≤ (N - 1) / 2
        · have hz_eq : z = y := by simp [z, halfRep, hyH]
          rw [hz_eq] at hzwZ
          have hwxZ : (w : ZMod N) = (x : ZMod N) := by
            calc (w : ZMod N) = 1 * (w : ZMod N) := (one_mul _).symm
              _ = ((x : ZMod N) * (y : ZMod N)) * (w : ZMod N) := by rw [hxyZ]
              _ = (x : ZMod N) * ((y : ZMod N) * (w : ZMod N)) := by ring
              _ = (x : ZMod N) * 1 := by rw [hzwZ]
              _ = (x : ZMod N) := mul_one _
          have hwx : w = x := by
            have := (ZMod.natCast_eq_natCast_iff w x N).1 hwxZ
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hwN, Nat.mod_eq_of_lt hxN] at this
          simp [hwx, halfRep, show x ≤ (N - 1) / 2 by omega]
        · have hz_eq : z = N - y := by simp [z, halfRep, hyH]
          have hzZ : (z : ZMod N) = -(y : ZMod N) := by
            rw [hz_eq, Nat.cast_sub hyN.le, ZMod.natCast_self, zero_sub]
          rw [hzZ] at hzwZ
          have hwxZ : (w : ZMod N) = ((N - x : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hxN.le, ZMod.natCast_self, zero_sub]
            calc (w : ZMod N) = 1 * (w : ZMod N) := (one_mul _).symm
              _ = ((x : ZMod N) * (y : ZMod N)) * (w : ZMod N) := by rw [hxyZ]
              _ = -(x : ZMod N) * (-(y : ZMod N) * (w : ZMod N)) := by ring
              _ = -(x : ZMod N) * 1 := by rw [hzwZ]
              _ = -(x : ZMod N) := mul_one _
          have hwx : w = N - x := by
            have := (ZMod.natCast_eq_natCast_iff w (N - x) N).1 hwxZ
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hwN, Nat.mod_eq_of_lt (by omega : N - x < N)] at this
          have hgt : ¬ N - x ≤ (N - 1) / 2 := by omega
          simp [hwx, halfRep, hgt, Nat.sub_sub_self hxN.le]
      rw [hw_eq]
      omega
    · simp [hvH, hgcd]
  · simp only [hvH, ↓reduceIte]
    by_cases hv2 : v % 2 = 0
    · have h1 : ¬ v + 1 < (N - 1) / 2 := by omega
      have h2 : (v + 1) % 2 ≠ 0 := by omega
      simp [hv2, h1, h2]
    · have h1 : ¬ v - 1 < (N - 1) / 2 := by omega
      have h2 : (v - 1) % 2 = 0 := by omega
      simp [hv2, h1, h2]
      omega

/-- Recovery map extracting a proper factor or a square root of `-1` from a `lonelyRel` witness of
`sqrtNegOneInvMap`. -/
private def sqrtNegOneRecover (p : ℕ × List Bool) : List Bool :=
  let N := p.1
  if N % 4 = 1 ∧ 1 < N then
    let x := binaryValue p.2 + 1
    let g := Nat.gcd x N
    if g ≠ 1 then
      encNat g
    else if BinaryGcd.modInv x N = x then
      encNat (Nat.gcd (x + 1) N)
    else
      encNat x
  else
    []

private theorem length_sqrtNegOneInvMap {N : ℕ} {u : List Bool}
    (hu : u.length = sqrtNegOneWidth N) :
    (sqrtNegOneInvMap (N, u)).length = sqrtNegOneWidth N := by
  unfold sqrtNegOneInvMap
  split_ifs with h
  · exact length_binaryWord (sqrtNegOneInvVal_lt h.1 h.2 (hu ▸ binaryValue_lt_two_pow u))
  · exact hu

/-- Soundness of the `PPA` involution reduction for `SqrtNegOneOrFactor`. -/
private theorem sqrtNegOneOrFactor_of_lonelyRel {N : ℕ} {u : List Bool}
    (hu : lonelyRel sqrtNegOneWidth sqrtNegOneInvMap N u) :
    SqrtNegOneOrFactor N (sqrtNegOneRecover (N, u)) := by
  unfold SqrtNegOneOrFactor sqrtNegOneRecover
  by_cases hN : N % 4 = 1 ∧ 1 < N
  · simp only [hN]
    obtain ⟨hulen, hlon⟩ := hu
    set v := binaryValue u
    have hv_lt : v < 2 ^ sqrtNegOneWidth N := hulen ▸ binaryValue_lt_two_pow u
    have hmap_eq (w : List Bool) (hw : w.length = sqrtNegOneWidth N) :
        sqrtNegOneInvMap (N, w) =
          binaryWord (sqrtNegOneWidth N) (sqrtNegOneInvVal N (binaryValue w)) := by
      simp [sqrtNegOneInvMap, hN]
    have hmap_zero : sqrtNegOneInvMap (N, zeroVertex (sqrtNegOneWidth N)) =
        zeroVertex (sqrtNegOneWidth N) := by
      rw [hmap_eq _ (length_zeroVertex _)]
      have hzv := binaryValue_zeroVertex (sqrtNegOneWidth N)
      rw [hzv, sqrtNegOneInvVal_zero hN.1 hN.2]
      exact binaryValue_injective_of_length_eq
        ((length_binaryWord (Nat.two_pow_pos _)).trans (length_zeroVertex _).symm)
        (by rw [binaryValue_binaryWord, hzv])
    have hu_ne_zero : u ≠ zeroVertex (sqrtNegOneWidth N) := by
      rintro rfl
      simp [isLonelyPartner, hmap_zero] at hlon
    have hv_ne_zero : v ≠ 0 := fun hv0 => hu_ne_zero <|
      binaryValue_injective_of_length_eq (hulen.trans (length_zeroVertex _).symm)
        (by rw [binaryValue_zeroVertex]; exact hv0)
    have hmap_invol : sqrtNegOneInvMap (N, sqrtNegOneInvMap (N, u)) = u := by
      rw [hmap_eq _ (length_sqrtNegOneInvMap hulen), hmap_eq _ hulen, binaryValue_binaryWord,
        sqrtNegOneInvVal_invol hN.1 hN.2]
      exact binaryValue_injective_of_length_eq
        ((length_binaryWord hv_lt).trans hulen.symm) (by rw [binaryValue_binaryWord])
    have hu_fix : sqrtNegOneInvMap (N, u) = u := by
      have hnp : isLonelyPartner sqrtNegOneInvMap N u = false := by simpa [hu_ne_zero] using hlon
      simp only [isLonelyPartner, decide_eq_false_iff_not, not_and_or, not_not] at hnp
      exact hnp.resolve_right (not_not.mpr hmap_invol)
    have hv_fix : sqrtNegOneInvVal N v = v := by
      have h := congrArg binaryValue (hmap_eq u hulen ▸ hu_fix)
      simpa only [binaryValue_binaryWord] using h
    have hv_lt_H : v < (N - 1) / 2 := by
      by_contra hge
      unfold sqrtNegOneInvVal at hv_fix
      simp only [hge, ↓reduceIte] at hv_fix
      split_ifs at hv_fix <;> omega
    set x := v + 1
    have hxN : x < N := by omega
    by_cases hgcd : Nat.gcd x N ≠ 1
    · rw [ite_eq_left hgcd]
      have hpos : 0 < Nat.gcd x N := Nat.gcd_pos_of_pos_left N (by omega)
      have hle : Nat.gcd x N ≤ x := Nat.gcd_le_left N (by omega)
      exact ⟨Nat.gcd x N, rfl, Or.inl ⟨by omega, lt_of_le_of_lt hle hxN, Nat.gcd_dvd_right x N⟩⟩
    · rw [ite_eq_right hgcd]
      have hcop : Nat.Coprime x N := not_not.mp hgcd
      set y := BinaryGcd.modInv x N
      have hy0 : 0 < y := modInv_pos_of_coprime hN.2 hcop
      have hyN : y < N := BinaryGcd.modInv_lt (a := x) (by omega)
      have hxy : x * y ≡ 1 [MOD N] := BinaryGcd.mul_modInv_modEq_one (by omega) hcop
      have hhalf_eq : halfRep N y = x := by
        unfold sqrtNegOneInvVal at hv_fix
        rw [ite_eq_left hv_lt_H, ite_eq_left hcop.gcd_eq_one] at hv_fix
        have hr := halfRep_range hN.1 hN.2 hy0 hyN
        change halfRep N y - 1 = v at hv_fix
        omega
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]
        rw [hyx, ← sq] at hxy
        have hone : ¬ x ≡ 1 [MOD N] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hN.2]
          omega
        have hneg : ¬ x + 1 ≡ 0 [MOD N] := by
          rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : x + 1 < N)]
          omega
        obtain ⟨h1, hlt⟩ := Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one hxy hone hneg
        exact ⟨Nat.gcd (x + 1) N, rfl, Or.inl ⟨h1, hlt, Nat.gcd_dvd_right (x + 1) N⟩⟩
      · rw [ite_eq_right hyx]
        have hy_gt : ¬ y ≤ (N - 1) / 2 := fun hle => hyx (by simpa [halfRep, hle] using hhalf_eq)
        have hy_val : y = N - x := by
          simp only [halfRep, hy_gt, ↓reduceIte] at hhalf_eq
          omega
        have hsq_neg : (x ^ 2 + 1) % N = 0 := by
          have : NeZero N := ⟨by omega⟩
          have hxyZ : (x : ZMod N) * -(x : ZMod N) = 1 := by
            have h := (ZMod.natCast_eq_natCast_iff (x * y) 1 N).2 hxy
            simpa [hy_val, Nat.cast_sub hxN.le] using h
          have hzero : ((x ^ 2 + 1 : ℕ) : ZMod N) = 0 := by
            push_cast
            calc (x : ZMod N) ^ 2 + 1 = -((x : ZMod N) * -(x : ZMod N)) + 1 := by ring
              _ = 0 := by rw [hxyZ]; ring
          exact Nat.dvd_iff_mod_eq_zero.1 ((ZMod.natCast_eq_zero_iff (x ^ 2 + 1) N).1 hzero)
        exact ⟨x, rfl, Or.inr ⟨hxN, hsq_neg⟩⟩
  · simp [hN]

private theorem computableInPolyTime_decide_mod4_one_gt_one :
    ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.1 % 4 = 1 ∧ 1 < p.1))
      (encProd encNat encBits) encBool :=
  let hN := fst encNat encBits
  (bool_and' (decide_eq' (binary_mod' hN (const 4)) (const 1))
    (binary_lt' (const 1) hN)).of_enc_eq fun p => by
      by_cases h1 : p.1 % 4 = 1 <;> by_cases h2 : 1 < p.1 <;> simp [h1, h2]

/-- `SqrtNegOneOrFactor` belongs to `FNP encNat`. -/
theorem SqrtNegOneOrFactor_mem_FNP : SqrtNegOneOrFactor ∈ FNP encNat := by
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun N w h => ?_⟩,
    fun p =>
      if p.1 % 4 = 1 ∧ 1 < p.1 then
        let x := Decoder.nat.decode p.2
        decide (encNat x = p.2) &&
          ((decide (1 < x) && decide (x < p.1) && decide (p.1 % x = 0)) ||
            (decide (x < p.1) && decide ((x * x + 1) % p.1 = 0)))
      else
        decide (p.2 = []),
    ?_, fun N w => ?_⟩
  · unfold SqrtNegOneOrFactor at h
    split_ifs at h with hN
    · rcases h with ⟨x, rfl, ⟨-, hlt, -⟩ | ⟨hlt, -⟩⟩ <;>
        simpa only [Polynomial.eval_X] using length_encNat_le_of_lt hlt
    · simp [h]
  · have hN := fst encNat encBits
    have hw := snd encNat encBits
    have hcond := computableInPolyTime_decide_mod4_one_gt_one
    have hx : ComputableInPolyTime (fun p : ℕ × List Bool => Decoder.nat.decode p.2)
        (encProd encNat encBits) encNat := Decoder.nat.computableInPolyTime.comp hw
    have henc : ComputableInPolyTime (fun p : ℕ × List Bool => encNat (Decoder.nat.decode p.2))
        (encProd encNat encBits) encBits := (computableInPolyTime_enc encNat).comp hx
    have hbranch1 : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          decide (encNat (Decoder.nat.decode p.2) = p.2) &&
            ((decide (1 < Decoder.nat.decode p.2) && decide (Decoder.nat.decode p.2 < p.1) &&
                decide (p.1 % Decoder.nat.decode p.2 = 0)) ||
              (decide (Decoder.nat.decode p.2 < p.1) &&
                decide ((Decoder.nat.decode p.2 * Decoder.nat.decode p.2 + 1) % p.1 = 0))))
        (encProd encNat encBits) encBool :=
      bool_and' (decide_eq' henc hw)
        (bool_or'
          (bool_and' (bool_and' (binary_lt' (const 1) hx) (binary_lt' hx hN))
            (decide_eq' (binary_mod' hN hx) (const 0)))
          (bool_and' (binary_lt' hx hN)
            (decide_eq' (binary_mod' (binary_add' (binary_mul' hx hx) (const 1)) hN) (const 0))))
    exact hcond.ite_decide hbranch1 (decide_eq' hw (const []))
  · dsimp only
    by_cases hN : N % 4 = 1 ∧ 1 < N
    · rw [SqrtNegOneOrFactor, ite_eq_left hN, ite_eq_left hN]
      constructor
      · rintro ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | ⟨hlt, hsq⟩⟩
        · rw [Decoder.nat.decode_enc]
          simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
        · rw [Decoder.nat.decode_enc]
          simp [← sq, hlt, hsq]
      · intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨heq, ⟨⟨h1, hlt⟩, hmod⟩ | ⟨hlt, hsq⟩⟩ := h
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inl ⟨h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩⟩
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inr ⟨hlt, by simpa only [sq] using hsq⟩⟩
    · rw [SqrtNegOneOrFactor, ite_eq_right hN, ite_eq_right hN]
      simp

/-- **`SqrtNegOneOrFactor ∈ PPA`**: finding either a proper factor of `N` or a square root of `-1`
modulo `N` (for `N ≡ 1 [MOD 4]`) belongs to `PPA` via the half-space modular-inverse involution. -/
theorem SqrtNegOneOrFactor_mem_PPA : SqrtNegOneOrFactor ∈ PPA encNat := by
  have hw_pt : ComputableInPolyTime sqrtNegOneWidth encNat encUnary := by
    unfold sqrtNegOneWidth
    exact unary_add' (computableInPolyTime_bitsLen id') (const 1)
  have hfst := fst encNat encBits
  have hsnd := snd encNat encBits
  have hv : ComputableInPolyTime (fun p : ℕ × List Bool => binaryValue p.2)
      (encProd encNat encBits) encNat := bitsBinaryValue.comp hsnd
  have hH : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1 - 1) / 2)
      (encProd encNat encBits) encNat := binary_div' (binary_sub' hfst (const 1)) (const 2)
  have hval_pt :
      ComputableInPolyTime (fun p : ℕ × List Bool => sqrtNegOneInvVal p.1 (binaryValue p.2))
        (encProd encNat encBits) encNat := by
    unfold sqrtNegOneInvVal halfRep
    have hv1 := binary_add' hv (const 1)
    have hinv := binary_modInv' hv1 hfst
    have hhalf := (binary_le' hinv hH).ite_decide hinv (binary_sub' hfst hinv)
    have hbranch1 := (decide_eq' (binary_gcd' hv1 hfst) (const 1)).ite_decide
      (binary_sub' hhalf (const 1)) hv
    have hbranch2 := (decide_eq' (binary_mod' hv (const 2)) (const 0)).ite_decide
      hv1 (binary_sub' hv (const 1))
    exact (binary_lt' hv hH).ite_decide hbranch1 hbranch2
  have hcond := computableInPolyTime_decide_mod4_one_gt_one
  have hmap_pt : ComputableInPolyTime sqrtNegOneInvMap (encProd encNat encBits) encBits := by
    unfold sqrtNegOneInvMap
    exact hcond.ite_decide
      (computableInPolyTime_binaryWord (hw_pt.comp hfst) hval_pt) hsnd
  have hrec_pt : ComputableInPolyTime sqrtNegOneRecover (encProd encNat encBits) encBits := by
    unfold sqrtNegOneRecover
    have hx := binary_add' hv (const 1)
    have hg := binary_gcd' hx hfst
    have hne1 : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide (Nat.gcd (binaryValue p.2 + 1) p.1 ≠ 1))
        (encProd encNat encBits) encBool :=
      (bool_not.comp (decide_eq' hg (const 1))).of_enc_eq fun p => by
        by_cases h : Nat.gcd (binaryValue p.2 + 1) p.1 = 1 <;> simp [h]
    have hinv_eq := decide_eq' (binary_modInv' hx hfst) hx
    have henc_g := (computableInPolyTime_enc encNat).comp hg
    have henc_x1 :=
      (computableInPolyTime_enc encNat).comp (binary_gcd' (binary_add' hx (const 1)) hfst)
    have henc_x := (computableInPolyTime_enc encNat).comp hx
    exact hcond.ite_decide (hne1.ite_decide henc_g (hinv_eq.ite_decide henc_x1 henc_x)) (const [])
  have hpos : ∀ N, 1 ≤ sqrtNegOneWidth N := fun _ => Nat.succ_pos _
  have hlen : PreservesWidth sqrtNegOneWidth sqrtNegOneInvMap :=
    fun _ _ hu => length_sqrtNegOneInvMap hu
  have hred : SearchReducible encNat encNat SqrtNegOneOrFactor
      (lonelyRel sqrtNegOneWidth sqrtNegOneInvMap) :=
    .of_isTotalSearch (isTotalSearch_lonelyRel hpos hlen) id' hrec_pt
      fun _ _ hu => sqrtNegOneOrFactor_of_lonelyRel hu
  exact mem_PPA_iff_lonely.mpr
    ⟨SqrtNegOneOrFactor_mem_FNP, sqrtNegOneWidth, sqrtNegOneInvMap,
      hw_pt, hmap_pt, hpos, hlen, hred⟩

/-- For any prime `p ≡ 1 [MOD 4]`, every solution of `SqrtNegOneOrFactor p` is a square root of
`-1` modulo `p`. -/
theorem SqrtNegOneOrFactor_sqrtNegOne_of_prime {p : ℕ} {w : List Bool}
    (hp : p.Prime) (hp1 : p % 4 = 1) (hw : SqrtNegOneOrFactor p w) :
    ∃ x : ℕ, w = encNat x ∧ x < p ∧ (x ^ 2 + 1) % p = 0 := by
  have hcond : p % 4 = 1 ∧ 1 < p := ⟨hp1, hp.one_lt⟩
  simp only [SqrtNegOneOrFactor, hcond] at hw
  obtain ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | hsq⟩ := hw
  · rcases (Nat.dvd_prime hp).1 hdvd with rfl | rfl <;> omega
  · exact ⟨x, rfl, hsq⟩

/-- Every prime `p ≡ 1 [MOD 4]` has a square root of `-1` modulo `p`, witnessed directly by the
totality of `SqrtNegOneOrFactor ∈ PPA`. -/
theorem exists_sq_add_one_mod_eq_zero_of_prime_mod_four_eq_one {p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ x : ℕ, x < p ∧ (x ^ 2 + 1) % p = 0 := by
  obtain ⟨w, hw⟩ := (PPA_subset_TFNP SqrtNegOneOrFactor_mem_PPA).2 p
  obtain ⟨x, -, hx⟩ := SqrtNegOneOrFactor_sqrtNegOne_of_prime hp hp1 hw
  exact ⟨x, hx⟩

/-- For any "good" integer `N ≡ 1 [MOD 4]` with `1 < N` and `-1` not a square in `ZMod N`
([BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380), every solution of the `PPA` problem
`SqrtNegOneOrFactor N` is a proper factor of `N`. -/
theorem SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one {N : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hN1 : 1 < N) (hnsq : ¬ IsSquare (-1 : ZMod N))
    (hw : SqrtNegOneOrFactor N w) : NontrivialFactorRel N w := by
  simp only [SqrtNegOneOrFactor, hN4, hN1, and_self, ↓reduceIte] at hw
  obtain ⟨x, rfl, hfac | ⟨-, hsq⟩⟩ := hw
  · exact ⟨x, rfl, hfac⟩
  · exfalso
    have h0 : ((x ^ 2 + 1 : ℕ) : ZMod N) = 0 :=
      (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) N).2 (Nat.dvd_of_mod_eq_zero hsq)
    push_cast at h0
    exact hnsq ⟨(x : ZMod N), by rw [← sq, eq_neg_of_add_eq_zero_left h0]⟩

/-- If `N ≡ 1 [MOD 4]` is divisible by a prime `q ≡ 3 [MOD 4]`, then `-1` has no square root modulo
`N`, so every solution of the `PPA` problem `SqrtNegOneOrFactor N` is a proper factor of `N`. -/
theorem SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three {N q : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hN1 : 1 < N) (hq : q.Prime) (hq3 : q % 4 = 3) (hqN : q ∣ N)
    (hw : SqrtNegOneOrFactor N w) : NontrivialFactorRel N w := by
  refine SqrtNegOneOrFactor_factor_of_not_isSquare_neg_one hN4 hN1 (fun ⟨r, hr⟩ => ?_) hw
  have : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare (-1 : ZMod q) :=
    ⟨ZMod.castHom hqN (ZMod q) r,
      by simpa [map_neg, map_one, map_mul] using (congrArg (ZMod.castHom hqN (ZMod q)) hr)⟩
  exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 hsq hq3

/-- **Deterministic `PPA` witness for Blum integer factoring**: for any Blum modulus `N = p * q`
(`p, q` primes with `p ≡ q ≡ 3 [MOD 4]`), every solution of `SqrtNegOneOrFactor (p * q)` encodes
either `p` or `q`. -/
theorem SqrtNegOneOrFactor_factor_of_blum {p q : ℕ} {w : List Bool}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hw : SqrtNegOneOrFactor (p * q) w) : w = encNat p ∨ w = encNat q := by
  have hN4 : p * q % 4 = 1 := by
    rw [Nat.mul_mod, hp3, hq3]
  have hN1 : 1 < p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  obtain ⟨d, rfl, hd1, hdN, hdvd⟩ :=
    SqrtNegOneOrFactor_factor_of_dvd_prime_mod_four_eq_three hN4 hN1 hp hp3 (dvd_mul_right p q) hw
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by
    by_contra hk_le
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · rw [mul_one] at hk; omega
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq hd1 hk1 hk.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end SqrtNegOnePPA

/-! ### : Modular exponentiation collisions, order halving, and factoring in `PPP` -/

end Cslib.Complexity
