/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.DamgardJurik.Algebra
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# Damgård–Jurik encryption on binary words

This module instantiates the Damgård–Jurik public-key encryption scheme (Damgård and Jurik,
PKC 2001) on binary words for any fixed expansion parameter `s ≥ 1`, over a balanced-modulus
generator `gen : ℕ → ProbComp BalancedModulus.Desc`:

* `keyGen gen` draws `(p, q) ← gen n` and outputs public key `N = p * q` and secret key
  `⟨N, φ(N)⟩` with `φ(N) = (p - 1) * (q - 1)`.
* `encrypt s n pk m` draws `r < N` from `n + |N|` fair coins via `ProbComp.sampleModNat`, replaces
  a non-unit by `1` (`unitOrOne`), and outputs `(1 + N) ^ m * r ^ (N ^ s) mod N ^ (s + 1)`.
* `decrypt s sk ct` raises `ct` to `φ(N)` modulo `N ^ (s + 1)`, runs the `s`-step iterative
  extraction algorithm using elementary natural-number arithmetic and Euler-totient modular
  inverses (`powMod`), and multiplies by `φ(N)⁻¹ mod N ^ s`.
* `addCiphertexts s pk ct₁ ct₂` multiplies two ciphertexts modulo `N ^ (s + 1)`.

## Main definitions

* `Cslib.Crypto.DamgardJurik.ciphertext`, `Cslib.Crypto.DamgardJurik.decryptNat`: elementary
  natural-number encryption and decryption arithmetic.
* `Cslib.Crypto.DamgardJurik.keyGen`, `Cslib.Crypto.DamgardJurik.encrypt`,
  `Cslib.Crypto.DamgardJurik.decrypt`, `Cslib.Crypto.DamgardJurik.addCiphertexts`: the word-level
  Damgård–Jurik scheme.

## Main results

* `Cslib.Crypto.DamgardJurik.isPPTOn_keyGen`, `Cslib.Crypto.DamgardJurik.isPPTOn_encrypt`,
  `Cslib.Crypto.DamgardJurik.computableInPolyTime_decrypt`,
  `Cslib.Crypto.DamgardJurik.computableInPolyTime_addCiphertexts`: strict-PPT and polynomial-time
  certificates for every fixed `s`.
* `Cslib.Crypto.DamgardJurik.decrypt_encrypt`: perfect correctness for `1 ≤ s < minFac N` and
  `m < N ^ s`.
* `Cslib.Crypto.DamgardJurik.decrypt_addCiphertexts`: additive homomorphism modulo `N ^ s` under
  decryption.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001.
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Probability Turing.MultiTapeTM BalancedModulus

/-! ### Arithmetic on natural numbers -/

/-- Damgård–Jurik ciphertext `(1 + N) ^ m * r ^ (N ^ s) mod N ^ (s + 1)`. -/
@[expose] def ciphertext (s N m r : ℕ) : ℕ :=
  powMod (N ^ (s + 1)) (1 + N) m * powMod (N ^ (s + 1)) r (N ^ s) % N ^ (s + 1)

/-- Inner sum of the `k`-th extraction step modulo `N ^ (k + 1)`, using Euler's theorem
`a ^ (N ^ k * t - 1) mod N ^ (k + 1)` to invert `(j + 2)!`. -/
@[expose] def extractSum (N t k iprev : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let M := N ^ (k + 1)
    (extractSum N t k iprev j +
      iprev.descFactorial (j + 2) % M *
        powMod M (j + 2).factorial (N ^ k * t - 1) % M *
        (N ^ (j + 1) % M)) % M

/-- One natural-number extraction step computing `i mod N ^ (k + 1)` from `iprev = i mod N ^ k`. -/
@[expose] def extractStepNat (N t u k iprev : ℕ) : ℕ :=
  let M := N ^ (k + 1)
  (levelL N (k + 1) u % M + M - extractSum N t k iprev k % M) % M

/-- Natural-number iterative extraction after `k` steps. -/
@[expose] def extractNatAlg (N t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => extractStepNat N t u k (extractNatAlg N t u k)

/-- Natural-number Damgård–Jurik decryption with modulus `N`, totient `t`, and expansion
parameter `s`. -/
@[expose] def decryptNat (s N t c : ℕ) : ℕ :=
  extractNatAlg N t (powMod (N ^ (s + 1)) c t) s *
    powMod (N ^ s) t (N ^ (s - 1) * t - 1) % N ^ s

/-- Casting `ciphertext s N m r` to `ZMod (N ^ (s + 1))` gives `(1 + N) ^ m * r ^ (N ^ s)`. -/
theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (s m r : ℕ) :
    (ciphertext s N m r : ZMod (N ^ (s + 1))) =
      (1 + N) ^ m * (r : ZMod (N ^ (s + 1))) ^ N ^ s := by
  have hM : N ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hN
  simp only [ciphertext, powMod_of_ne_zero hM, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]

/-- Euler's theorem gives the modular inverse in `ZMod M` via `powMod M a (φ(M) - 1)`. -/
private theorem natCast_powMod_totient_sub_one {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M) :
    ((powMod M a (M.totient - 1) : ℕ) : ZMod M) = (a : ZMod M)⁻¹ := by
  have : NeZero M := ⟨hM.ne'⟩
  have heuler : (a : ZMod M) ^ M.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime a ha))
  have hmul : (a : ZMod M) * (a : ZMod M) ^ (M.totient - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.mpr hM), heuler]
  rw [powMod_of_ne_zero hM.ne', ZMod.natCast_mod, Nat.cast_pow]
  calc (a : ZMod M) ^ (M.totient - 1)
      = (a : ZMod M)⁻¹ * ((a : ZMod M) * (a : ZMod M) ^ (M.totient - 1)) := by
        rw [← mul_assoc, mul_comm (a : ZMod M)⁻¹, ZMod.coe_mul_inv_eq_one _ ha, one_mul]
    _ = (a : ZMod M)⁻¹ := by rw [hmul, mul_one]

/-- `extractSum` computes the exact correction sum of `extractStep` in `ZMod (N ^ (k + 1))`. -/
private theorem natCast_extractSum {N s k iprev : ℕ} (hn : 1 < N) (hs : s < N.minFac)
    (hk : k < s) : ∀ r ≤ k,
    ((extractSum N N.totient k iprev r : ℕ) : ZMod (N ^ (k + 1))) =
      ∑ j ∈ Finset.range r, (iprev.descFactorial (j + 2) : ZMod (N ^ (k + 1))) *
        ((j + 2).factorial : ZMod (N ^ (k + 1)))⁻¹ * (N : ZMod (N ^ (k + 1))) ^ (j + 1)
  | 0, _ => by simp [extractSum]
  | j + 1, hj => by
    have hMpos : 0 < N ^ (k + 1) := pow_pos (by omega) _
    have hcop : (j + 2).factorial.Coprime (N ^ (k + 1)) :=
      (((Nat.coprime_factorial_iff (by omega)).mpr (by omega)).symm).pow_right _
    have htot : (N ^ (k + 1)).totient = N ^ k * N.totient := totient_pow_succ N k
    have hinv : ((powMod (N ^ (k + 1)) (j + 2).factorial (N ^ k * N.totient - 1) : ℕ) :
        ZMod (N ^ (k + 1))) = ((j + 2).factorial : ZMod (N ^ (k + 1)))⁻¹ := by
      rw [← htot]
      exact natCast_powMod_totient_sub_one hMpos hcop
    rw [extractSum, Finset.sum_range_succ, ← natCast_extractSum hn hs hk j (by omega)]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hinv]

/-- `extractStepNat` agrees with `extractStep` from `DamgardJurik.lean`. -/
private theorem extractStepNat_eq {N s u k iprev : ℕ} (hn : 1 < N) (hs : s < N.minFac)
    (hk : k < s) :
    extractStepNat N N.totient u k iprev = extractStep N u k iprev := by
  have hMpos : 0 < N ^ (k + 1) := pow_pos (by omega) _
  have : NeZero (N ^ (k + 1)) := ⟨hMpos.ne'⟩
  have hle : extractSum N N.totient k iprev k % N ^ (k + 1) ≤
      levelL N (k + 1) u % N ^ (k + 1) + N ^ (k + 1) :=
    (Nat.mod_lt _ hMpos).le.trans (Nat.le_add_left _ _)
  rw [extractStepNat, ← ZMod.val_natCast, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod, ZMod.natCast_mod, natCast_extractSum hn hs hk k le_rfl,
    extractStep]

/-- `extractNatAlg` agrees with `extractNat` for all `k ≤ s < minFac N`. -/
theorem extractNatAlg_eq_extractNat {N s u : ℕ} (hn : 1 < N) (hs : s < N.minFac) :
    ∀ k ≤ s, extractNatAlg N N.totient u k = extractNat N u k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [extractNatAlg, extractNat, extractNatAlg_eq_extractNat hn hs k (by omega),
      extractStepNat_eq hn hs (by omega)]

/-- **Correctness of natural-number Damgård–Jurik decryption**: if
`c ≡ (1 + N) ^ m * r ^ (N ^ s) (mod N ^ (s + 1))` with `r` coprime to `N`, `1 ≤ s < minFac N`,
and `gcd(N, φ(N)) = 1`, then `decryptNat s N φ(N) c = m mod N ^ s`. -/
theorem decryptNat_eq {s N c m r : ℕ} (hn : 1 < N) (hs1 : 1 ≤ s) (hs : s < N.minFac)
    (hcop : N.Coprime N.totient) (hr : r.Coprime N)
    (hc : (c : ZMod (N ^ (s + 1))) = (1 + N) ^ m * (r : ZMod (N ^ (s + 1))) ^ N ^ s) :
    decryptNat s N N.totient c = m % N ^ s := by
  have hN0 : N ≠ 0 := by omega
  have : NeZero N := ⟨hN0⟩
  have hNspos : 0 < N ^ s := pow_pos (by omega) s
  have : NeZero (N ^ s) := ⟨hNspos.ne'⟩
  have hM0 : N ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hN0
  have htot : (N ^ s).totient = N ^ (s - 1) * N.totient := by
    conv_lhs => rw [show s = s - 1 + 1 by omega]
    exact totient_pow_succ N (s - 1)
  have hinv : ((powMod (N ^ s) N.totient (N ^ (s - 1) * N.totient - 1) : ℕ) : ZMod (N ^ s)) =
      (N.totient : ZMod (N ^ s))⁻¹ := by
    rw [← htot]
    exact natCast_powMod_totient_sub_one hNspos (hcop.symm.pow_right s)
  have hpow : powMod (N ^ (s + 1)) c N.totient = ((c : ZMod (N ^ (s + 1))) ^ N.totient).val := by
    rw [powMod_of_ne_zero hM0, ← Nat.cast_pow, ZMod.val_natCast]
  have henc : (c : ZMod (N ^ (s + 1))) =
      enc (m : ZMod (N ^ s)) (ZMod.unitOfCoprime r (hr.pow_right (s + 1))) := by
    rw [hc, enc, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      ← pow_eq_pow_mod m (one_add_pow_pow_eq_one N s)]
  have hcast : ((decryptNat s N N.totient c : ℕ) : ZMod (N ^ s)) = (m : ZMod (N ^ s)) := by
    rw [decryptNat, ZMod.natCast_mod, Nat.cast_mul, hinv,
      extractNatAlg_eq_extractNat hn hs s le_rfl, hpow]
    change dec (n := N) (s := s) N.totient (c : ZMod (N ^ (s + 1))) = (m : ZMod (N ^ s))
    rw [henc, dec_enc hn hs dvd_rfl hcop.symm]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show decryptNat s N N.totient c < N ^ s from Nat.mod_lt _ hNspos)] at hval
  exact hval

/-! ### The scheme on binary words -/

/-- **Damgård–Jurik key generation** over a balanced-modulus generator `gen`: draw
`(p, q) ← gen n` and output public key `N = p * q` and secret key `⟨N, φ(N)⟩`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  do
  let d ← gen n
  return (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))

/-- **Damgård–Jurik encryption** of `m` under public key `pk = N` with expansion parameter `s`:
draw `r < N` from `n + |N|` fair coins, replace non-units by `1`, and output
`(1 + N) ^ m * r ^ (N ^ s) mod N ^ (s + 1)`. -/
@[expose] noncomputable def encrypt (s n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let r ← ProbComp.sampleModNat (n + (encNat (ofBits pk)).length) (ofBits pk)
  return encNat (ciphertext s (ofBits pk) m (unitOrOne (ofBits pk) r))

/-- **Damgård–Jurik decryption** of `ct` under secret key `sk = ⟨N, φ(N)⟩` with expansion
parameter `s`. -/
@[expose] def decrypt (s : ℕ) (sk ct : List Bool) : List Bool :=
  encNat (decryptNat s (ofBits (undelimit sk)) (ofBits (dropDelimited sk)) (ofBits ct))

/-- Homomorphic addition: multiply two ciphertexts modulo `N ^ (s + 1)`. -/
@[expose] def addCiphertexts (s : ℕ) (pk ct₁ ct₂ : List Bool) : List Bool :=
  encNat (ofBits ct₁ * ofBits ct₂ % ofBits pk ^ (s + 1))

/-! ### Polynomial-time and strict-PPT certificates -/

/-- Raising to any fixed constant exponent `k` is computable in polynomial time. -/
theorem computableInPolyTime_pow_const {α : Type} {input : α ↪ List Bool} {N : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) :
    ∀ k : ℕ, ComputableInPolyTime (fun a => N a ^ k) input encNat
  | 0 => by simpa only [pow_zero] using ComputableInPolyTime.const 1
  | k + 1 => by
    simpa only [pow_succ] using
      ComputableInPolyTime.binary_mul' (computableInPolyTime_pow_const hN k) hN

/-- Fixed-order falling factorial `x.descFactorial r` is computable in polynomial time. -/
private theorem computableInPolyTime_descFactorial_const {α : Type} {input : α ↪ List Bool}
    {x : α → ℕ} (hx : ComputableInPolyTime x input encNat) :
    ∀ r : ℕ, ComputableInPolyTime (fun a => (x a).descFactorial r) input encNat
  | 0 => by simpa only [Nat.descFactorial_zero] using ComputableInPolyTime.const 1
  | r + 1 => by
    simpa only [Nat.descFactorial_succ] using
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_sub' hx (.const r))
        (computableInPolyTime_descFactorial_const hx r)

/-- `ciphertext s` is computable in polynomial time for any fixed `s`. -/
theorem computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool} {N m r : α → ℕ}
    (s : ℕ) (hN : ComputableInPolyTime N input encNat)
    (hm : ComputableInPolyTime m input encNat) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => ciphertext s (N a) (m a) (r a)) input encNat := by
  unfold ciphertext
  have hMs := computableInPolyTime_pow_const hN s
  have hM := computableInPolyTime_pow_const hN (s + 1)
  exact .binary_mod' (.binary_mul'
    (computableInPolyTime_powMod hM (.binary_add' (.const 1) hN) hm)
    (computableInPolyTime_powMod hM hr hMs)) hM

/-- `extractSum` is computable in polynomial time for fixed `k` and `r`. -/
private theorem computableInPolyTime_extractSum {α : Type} {input : α ↪ List Bool}
    {N t iprev : α → ℕ} (k : ℕ) (hN : ComputableInPolyTime N input encNat)
    (ht : ComputableInPolyTime t input encNat)
    (hip : ComputableInPolyTime iprev input encNat) :
    ∀ r : ℕ, ComputableInPolyTime (fun a => extractSum (N a) (t a) k (iprev a) r) input encNat
  | 0 => by simpa only [extractSum] using ComputableInPolyTime.const 0
  | j + 1 => by
    have hM := computableInPolyTime_pow_const hN (k + 1)
    have hprev := computableInPolyTime_extractSum k hN ht hip j
    have hdesc := computableInPolyTime_descFactorial_const hip (j + 2)
    have hexp := ComputableInPolyTime.binary_sub'
      (.binary_mul' (computableInPolyTime_pow_const hN k) ht) (.const 1)
    have hinv := computableInPolyTime_powMod hM (.const (j + 2).factorial) hexp
    have hNj := computableInPolyTime_pow_const hN (j + 1)
    exact .binary_mod' (.binary_add' hprev
      (.binary_mul' (.binary_mod' (.binary_mul' (.binary_mod' hdesc hM) hinv) hM)
        (.binary_mod' hNj hM))) hM

/-- `extractNatAlg` is computable in polynomial time for any fixed `k`. -/
private theorem computableInPolyTime_extractNatAlg {α : Type} {input : α ↪ List Bool}
    {N t u : α → ℕ} (hN : ComputableInPolyTime N input encNat)
    (ht : ComputableInPolyTime t input encNat) (hu : ComputableInPolyTime u input encNat) :
    ∀ k : ℕ, ComputableInPolyTime (fun a => extractNatAlg (N a) (t a) (u a) k) input encNat
  | 0 => by simpa only [extractNatAlg] using ComputableInPolyTime.const 0
  | k + 1 => by
    have hprev := computableInPolyTime_extractNatAlg hN ht hu k
    have hM := computableInPolyTime_pow_const hN (k + 1)
    have hL : ComputableInPolyTime (fun a => levelL (N a) (k + 1) (u a)) input encNat :=
      .binary_div' (.binary_sub' (.binary_mod' hu (computableInPolyTime_pow_const hN (k + 2)))
        (.const 1)) hN
    have hS := computableInPolyTime_extractSum k hN ht hprev k
    simpa only [extractNatAlg, extractStepNat] using
      ComputableInPolyTime.binary_mod' (.binary_sub'
        (.binary_add' (.binary_mod' hL hM) hM) (.binary_mod' hS hM)) hM

/-- `decryptNat s` is computable in polynomial time for any fixed `s`. -/
theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool} {N t c : α → ℕ}
    (s : ℕ) (hN : ComputableInPolyTime N input encNat)
    (ht : ComputableInPolyTime t input encNat) (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => decryptNat s (N a) (t a) (c a)) input encNat := by
  unfold decryptNat
  have hM := computableInPolyTime_pow_const hN (s + 1)
  have hNs := computableInPolyTime_pow_const hN s
  have hu := computableInPolyTime_powMod hM hc ht
  have hext := computableInPolyTime_extractNatAlg hN ht hu s
  have hinv := computableInPolyTime_powMod hNs ht
    (.binary_sub' (.binary_mul' (computableInPolyTime_pow_const hN (s - 1)) ht) (.const 1))
  exact .binary_mod' (.binary_mul' hext hinv) hNs

private theorem computableInPolyTime_val :
    ComputableInPolyTime (Subtype.val : Desc → ℕ × ℕ) encDesc (encProd encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `keyGen gen` is uniform strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp Desc} (hgen : IsPPTOn encUnary encDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  unfold keyGen
  have hd := computableInPolyTime_val.comp (.snd encUnary encDesc)
  have hN : ComputableInPolyTime (fun x : ℕ × Desc => x.2.modulus) (encProd encUnary encDesc)
      encNat := .binary_mul' hd.fst' hd.snd'
  have ht : ComputableInPolyTime (fun x : ℕ × Desc => x.2.totient) (encProd encUnary encDesc)
      encNat := .binary_mul' (.binary_sub' hd.fst' (.const 1)) (.binary_sub' hd.snd' (.const 1))
  exact hgen.bind_with (hN.encoding_comp.prod (hN.prod ht).encoding_comp).isPPTOn

/-- `encrypt s` is uniform strict PPT for any fixed `s`. -/
theorem isPPTOn_encrypt (s : ℕ) :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt s n pk m) := by
  unfold encrypt
  let E := encProd encUnary (encProd encBits encNat)
  have hN : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ => ofBits x.2.1) E encNat :=
    ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.snd encUnary
      (encProd encBits encNat)).fst'
  have hwidth : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ =>
      x.1 + (encNat (ofBits x.2.1)).length) E encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encBits encNat)).unary_add'
      ((ComputableInPolyTime.encoding_length encNat).comp hN)
  have hN' := hN.comp' (ComputableInPolyTime.fst E encNat)
  have hm := (ComputableInPolyTime.snd encUnary (encProd encBits encNat)).snd'.comp'
    (ComputableInPolyTime.fst E encNat)
  have hr := ComputableInPolyTime.snd E encNat
  exact (isPPTOn_sampleModNat hwidth hN).bind_with
    (computableInPolyTime_ciphertext s hN' hm
      (computableInPolyTime_unitOrOne hN' hr)).encoding_comp.isPPTOn

/-- `decrypt s` is computable in polynomial time for any fixed `s`. -/
theorem computableInPolyTime_decrypt (s : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt s x.1 x.2)
      (encProd encBits encBits) encBits := by
  have hsk := ComputableInPolyTime.fst encBits encBits
  have hct := ComputableInPolyTime.snd encBits encBits
  unfold decrypt
  exact (computableInPolyTime_decryptNat s
    (ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.undelimit.comp' hsk))
    (ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.dropDelimited.comp' hsk))
    (ComputableInPolyTime.bitsToNat.comp' hct)).encoding_comp

/-- `addCiphertexts s` is computable in polynomial time for any fixed `s`. -/
theorem computableInPolyTime_addCiphertexts (s : ℕ) :
    ComputableInPolyTime
      (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts s pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  have hp := ComputableInPolyTime.id'
    (encIn := encProd encBits (encProd encBits encBits))
  have hN := ComputableInPolyTime.bitsToNat.comp hp.fst'
  have hx := ComputableInPolyTime.bitsToNat.comp hp.snd'.fst'
  have hy := ComputableInPolyTime.bitsToNat.comp hp.snd'.snd'
  simpa only [addCiphertexts, encNat_apply, Function.comp_def] using
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hx hy)
      (computableInPolyTime_pow_const hN (s + 1))).encoding_comp

/-! ### Correctness and additive homomorphism modulo `N ^ s` -/

/-- Key pairs in the support of `keyGen gen n` come from a valid balanced-modulus description. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d : Desc, keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  exact ⟨d, rfl⟩

/-- Ciphertexts in the support of `encrypt s n (encNat N) m` have the form
`encNat (ciphertext s N m r)` for some `r` coprime to `N`. -/
theorem exists_of_mem_support_encrypt {s n N m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt s n (encNat N) m)).support) :
    ∃ r : ℕ, r.Coprime N ∧ ct = encNat (ciphertext s N m r) := by
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  exact ⟨unitOrOne N r, coprime_unitOrOne N r, rfl⟩

private theorem decrypt_encProd (s : ℕ) (d : Desc) (c : ℕ) :
    decrypt s (encProd encNat encNat (d.modulus, d.totient)) (encNat c) =
      encNat (decryptNat s d.modulus d.modulus.totient c) := by
  rw [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat,
    ofBits_encNat, d.totient_eq]

/-- **Perfect correctness of word-level Damgård–Jurik encryption**: for every `1 ≤ s`, key pair
in the support of `keyGen gen n` with `s < minFac N`, message `m < N ^ s`, and ciphertext in the
support of `encrypt s n pk m`, decryption returns `encNat m`. -/
theorem decrypt_encrypt {gen : ℕ → ProbComp Desc} {s n : ℕ} (hs1 : 1 ≤ s)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (hs : s < (ofBits keys.1).minFac) {m : ℕ} (hm : m < ofBits keys.1 ^ s)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt s n keys.1 m)).support) :
    decrypt s keys.2 ct = encNat m := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hs hm hct ⊢
  obtain ⟨r, hr, hct_eq⟩ := exists_of_mem_support_encrypt hct
  rw [hct_eq, decrypt_encProd,
    decryptNat_eq d.one_lt_modulus hs1 hs d.coprime_totient hr
      (natCast_ciphertext (NeZero.ne _) s m r),
    Nat.mod_eq_of_lt hm]

/-- **Additive homomorphism modulo `N ^ s`**: multiplying two ciphertexts modulo `N ^ (s + 1)`
decrypts to `(m₁ + m₂) mod N ^ s`. -/
theorem decrypt_addCiphertexts {gen : ℕ → ProbComp Desc} {s n : ℕ} (hs1 : 1 ≤ s)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (hs : s < (ofBits keys.1).minFac) {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt s n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt s n keys.1 m₂)).support) :
    decrypt s keys.2 (addCiphertexts s keys.1 ct₁ ct₂) =
      encNat ((m₁ + m₂) % ofBits keys.1 ^ s) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hs hct₁ hct₂ ⊢
  obtain ⟨r₁, hr₁, hct₁_eq⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, hr₂, hct₂_eq⟩ := exists_of_mem_support_encrypt hct₂
  have hN : d.modulus ≠ 0 := NeZero.ne _
  simp only [hct₁_eq, hct₂_eq, addCiphertexts, ofBits_encNat]
  rw [decrypt_encProd, decryptNat_eq (m := m₁ + m₂) d.one_lt_modulus hs1 hs d.coprime_totient
    (Nat.Coprime.mul_left hr₁ hr₂)]
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_ciphertext hN, natCast_ciphertext hN]
  push_cast
  rw [pow_add, mul_pow]
  ring

end Cslib.Crypto.DamgardJurik
