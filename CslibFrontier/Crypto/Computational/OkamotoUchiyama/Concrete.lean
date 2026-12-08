/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Computational.OkamotoUchiyama
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.FieldTheory.Finite.Basic

/-!
# Word-level Okamoto–Uchiyama Encryption and 1-Query CCA Malleability and Factoring Attacks

This module wraps the algebraic Okamoto–Uchiyama scheme of
`CslibFrontier/Crypto/Computational/OkamotoUchiyama.lean` into a polynomial-time word-level
public-key encryption scheme `(keyGen gen, encrypt, decrypt)` over balanced modulus-and-base
descriptions `Desc` (reusing `BalancedModulus.Desc` and `OkamotoUchiyama.ValidKey`), and proves
two unconditional chosen-ciphertext breaks:

1. **1CCA / CCA malleability break (`Encryption.not_indcca2On_of_maulAdversary`):** multiplying a
   ciphertext by the public generator `g` modulo `n = p ^ 2 * q` adds `1 mod p` to the plaintext
   (`decrypt_maulCiphertext`), so the `1`-query adversary `incrementAdversary` achieves 1CCA
   advantage `1` under `validMessages` (`advantage_cca2GameOn_incrementAdversary`), refuting both
   `INDCCA2On` (`not_indcca2On_okamotoUchiyama`) and `INDCCA2InterleavedOn`
   (`not_indcca2InterleavedOn_okamotoUchiyama`).
2. **Key-generating `1`-query CCA factoring attack (`ccaFactorGame`, `ccaFactorAdversary`):**
   using only the public key `⟨n, ⟨g, h⟩⟩` and a single decryption query on `g ^ (2 ^ k) mod n`
   where `k = (n.size + 2) / 3 = p.size`, `ccaFactorAdversary` invokes `OkamotoUchiyama.ccaFactor`
   to recover a nontrivial factorization `(p, p * q)` of `n` with exact probability `1`
   (`succProbability_ccaFactorGame_ccaFactorAdversary_eq_one`).

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.Desc`, `Cslib.Crypto.OkamotoUchiyama.encDesc`: valid
  balanced-modulus parameter triples `(bp, gVal)` and their binary word encoding.
* `Cslib.Crypto.OkamotoUchiyama.keyGen`, `Cslib.Crypto.OkamotoUchiyama.encrypt`,
  `Cslib.Crypto.OkamotoUchiyama.decryptNat`, `Cslib.Crypto.OkamotoUchiyama.decrypt`,
  `Cslib.Crypto.OkamotoUchiyama.decryptOpt`, `Cslib.Crypto.OkamotoUchiyama.validMessages`: the
  word-level Okamoto–Uchiyama public-key encryption scheme and publicly checkable message guard.
* `Cslib.Crypto.OkamotoUchiyama.maulCiphertext`,
  `Cslib.Crypto.OkamotoUchiyama.incrementAdversary`: ciphertext increment map and `1`-query 1CCA
  malleability adversary (`Encryption.maulAdversary`).
* `Cslib.Crypto.OkamotoUchiyama.ccaFactorGame`,
  `Cslib.Crypto.OkamotoUchiyama.ccaFactorAdversary`: key-generating chosen-ciphertext factoring
  experiment and `1`-query strict oracle PPT factoring adversary.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.isPPTOn_keyGen`, `Cslib.Crypto.OkamotoUchiyama.isPPTOn_encrypt`,
  `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_decrypt`,
  `Cslib.Crypto.OkamotoUchiyama.computableInPolyTime_maulCiphertext`,
  `Cslib.Crypto.OkamotoUchiyama.isPPT_incrementAdversary`: uniform PPT and polynomial-time
  certificates for the scheme, malleability map, and 1CCA adversary.
* `Cslib.Crypto.OkamotoUchiyama.decrypt_encrypt`,
  `Cslib.Crypto.OkamotoUchiyama.decrypt_maulCiphertext`: decryption correctness for all
  `2 * m ^ 3 < n` and exact `+ 1 mod p` plaintext increment.
* `Cslib.Crypto.OkamotoUchiyama.advantage_cca2GameOn_incrementAdversary`,
  `Cslib.Crypto.OkamotoUchiyama.not_indcca2On_okamotoUchiyama`,
  `Cslib.Crypto.OkamotoUchiyama.not_indcca2InterleavedOn_okamotoUchiyama`: Okamoto–Uchiyama has
  1CCA advantage `1` and is neither 1CCA nor interleaved CCA secure.
* `Cslib.Crypto.OkamotoUchiyama.isOraclePPT_ccaFactorAdversary`,
  `Cslib.Crypto.OkamotoUchiyama.isQueryBounded_ccaFactorAdversary`,
  `Cslib.Crypto.OkamotoUchiyama.succProbability_ccaFactorGame_ccaFactorAdversary_eq_one`,
  `Cslib.Crypto.OkamotoUchiyama.not_ccaFactorHard_okamotoUchiyama`: the `1`-query strict oracle
  PPT factoring adversary succeeds with probability `1` in `ccaFactorGame`.

## References

* Tatsuaki Okamoto and Shigenori Uchiyama, *A new public-key cryptosystem as secure as
  factoring*, EUROCRYPT 1998 (textbook presentation; section and page numbers not consulted).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, Definitions 12.1–12.2,
  pp. 467–468) and Section 12.2.1 (pp. 469–470).
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open Probability Turing.MultiTapeTM Encryption BalancedModulus

/-! ### Valid balanced-modulus key descriptions -/

/-- Valid Okamoto–Uchiyama key descriptions: a balanced modulus pair `bp` together with a base
`gVal < bp.p ^ 2 * bp.q` satisfying `ValidKey bp.p bp.q gVal`. -/
structure Desc where
  /-- Balanced prime pair `(p, q)`. -/
  bp : BalancedModulus.Desc
  /-- Generator representative in `[0, p ^ 2 * q)`. -/
  gVal : ℕ
  /-- `gVal` lies strictly below the modulus `p ^ 2 * q`. -/
  g_lt : gVal < modulus bp.p bp.q
  /-- `ValidKey bp.p bp.q gVal` holds for decryption validity. -/
  validKey : ValidKey bp.p bp.q (gVal : ZMod (modulus bp.p bp.q))

/-- The first prime factor `p`. -/
abbrev Desc.p (d : Desc) : ℕ := d.bp.p

/-- The second prime factor `q`. -/
abbrev Desc.q (d : Desc) : ℕ := d.bp.q

/-- The modulus `n = p ^ 2 * q`. -/
abbrev Desc.modulus (d : Desc) : ℕ := OkamotoUchiyama.modulus d.p d.q

/-- The public key element `h = g ^ n mod n`. -/
@[expose] def Desc.publicH (d : Desc) : ℕ := powMod d.modulus d.gVal d.modulus

theorem Desc.toTuple_injective :
    Function.Injective (fun d : Desc => (d.bp.val, d.gVal)) := by
  rintro ⟨bp₁, g₁, _, _⟩ ⟨bp₂, g₂, _, _⟩ h
  have hbp : bp₁ = bp₂ := Subtype.ext (congrArg Prod.fst h)
  have hg : g₁ = g₂ := congrArg Prod.snd h
  subst hbp hg
  rfl

/-- Binary encoding of a valid description as `((p, q), g)`. -/
abbrev encDesc : Desc ↪ List Bool :=
  ⟨fun d => encProd (encProd encNat encNat) encNat (d.bp.val, d.gVal),
    (encProd (encProd encNat encNat) encNat).injective.comp Desc.toTuple_injective⟩

private theorem Desc.p_prime (d : Desc) : d.p.Prime := d.bp.prop.prime_fst

private theorem Desc.q_prime (d : Desc) : d.q.Prime := d.bp.prop.prime_snd

private theorem Desc.two_lt_p (d : Desc) : 2 < d.p := d.bp.prop.two_lt_fst

private theorem Desc.two_lt_q (d : Desc) : 2 < d.q := d.bp.prop.two_lt_snd

private theorem Desc.q_pos (d : Desc) : 0 < d.q := by
  have := d.two_lt_q
  omega

private theorem Desc.size_eq (d : Desc) : d.p.size = d.q.size := d.bp.prop.size_eq

private theorem Desc.modulus_pos (d : Desc) : 0 < d.modulus := by
  have hp := d.two_lt_p
  have hq := d.two_lt_q
  exact mul_pos (pow_pos (by omega) 2) (by omega)

private theorem Desc.modulus_ne_zero (d : Desc) : d.modulus ≠ 0 := d.modulus_pos.ne'

private theorem Desc.q_lt_two_mul_p (d : Desc) : d.q < 2 * d.p := by
  have hp : 0 < d.p.size := Nat.size_pos.mpr d.p_prime.pos
  have hlow : 2 ^ (d.p.size - 1) ≤ d.p := Nat.lt_size.mp (by omega)
  have hhigh : d.q < 2 ^ d.p.size := d.size_eq ▸ Nat.lt_size_self d.q
  have hpow : 2 ^ d.p.size = 2 * 2 ^ (d.p.size - 1) := by
    rw [← pow_succ']
    exact congrArg (2 ^ ·) (by omega)
  omega

private theorem Desc.lt_p_of_two_mul_cube_lt (d : Desc) {m : ℕ} (hm : 2 * m ^ 3 < d.modulus) :
    m < d.p := by
  have hlt : d.modulus < 2 * d.p ^ 3 := by
    calc d.modulus = d.p ^ 2 * d.q := rfl
      _ < d.p ^ 2 * (2 * d.p) :=
          Nat.mul_lt_mul_of_pos_left d.q_lt_two_mul_p (pow_pos d.p_prime.pos 2)
      _ = 2 * d.p ^ 3 := by ring
  have hcube : m ^ 3 < d.p ^ 3 := by omega
  by_contra hnot
  have hle : d.p ≤ m := Nat.le_of_not_lt hnot
  exact absurd (Nat.pow_le_pow_left hle 3) (Nat.not_le_of_lt hcube)

private theorem Desc.size_div_three (d : Desc) : (d.modulus.size + 2) / 3 = d.p.size := by
  set k := d.p.size
  have hk2 : 2 ≤ k := by
    have hp : 3 ≤ d.p := d.two_lt_p
    have h4 : 2 ^ 1 ≤ d.p := by omega
    have hlt := Nat.lt_size.mpr h4
    omega
  have two_pow_lt {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hrsize : r.size = k) :
      2 ^ (k - 1) < r := by
    have hle : 2 ^ (k - 1) ≤ r := Nat.lt_size.mp (by rw [hrsize]; omega)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have heven : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
      exact absurd ((hr.dvd_iff_eq (by omega)).mp (heq ▸ heven)) (by omega)
  have hplow : 2 ^ (k - 1) < d.p := two_pow_lt d.p_prime d.two_lt_p rfl
  have hqlow : 2 ^ (k - 1) < d.q := two_pow_lt d.q_prime d.two_lt_q d.size_eq.symm
  have hphigh : d.p < 2 ^ k := Nat.lt_size_self d.p
  have hqhigh : d.q < 2 ^ k := by simpa only [k, d.size_eq] using Nat.lt_size_self d.q
  have hpp_low : 2 ^ (k - 1) * 2 ^ (k - 1) < d.p * d.p :=
    Nat.mul_lt_mul'' hplow hplow
  have hmod_eq : d.p * d.p * d.q = d.modulus := by
    simp only [Desc.modulus, OkamotoUchiyama.modulus, sq]
  have hlowN : 2 ^ (3 * k - 3) < d.modulus := by
    calc 2 ^ (3 * k - 3) = (2 ^ (k - 1)) ^ 3 := by
          rw [← pow_mul, show (k - 1) * 3 = 3 * k - 3 by omega]
      _ = 2 ^ (k - 1) * 2 ^ (k - 1) * 2 ^ (k - 1) := by ring
      _ < d.p * d.p * d.q := Nat.mul_lt_mul'' hpp_low hqlow
      _ = d.modulus := hmod_eq
  have hpp_high : d.p * d.p < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hphigh hphigh
  have hhighN : d.modulus < 2 ^ (3 * k) := by
    calc d.modulus = d.p * d.p * d.q := hmod_eq.symm
      _ < 2 ^ k * 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' hpp_high hqhigh
      _ = 2 ^ (3 * k) := by rw [← pow_add, ← pow_add, show k + k + k = 3 * k by omega]
  have hs1 : 3 * k - 2 ≤ d.modulus.size := by
    have hlt := Nat.lt_size.mpr hlowN.le
    omega
  have hs2 : d.modulus.size ≤ 3 * k := Nat.size_le.mpr hhighN
  omega

private theorem Desc.two_pow_size_bounds (d : Desc) :
    d.p < 2 ^ d.p.size ∧ 2 ^ d.p.size < 2 * d.p := by
  have hkpos : 0 < d.p.size := Nat.size_pos.mpr d.p_prime.pos
  have hlow : 2 ^ (d.p.size - 1) ≤ d.p := Nat.lt_size.mp (by omega)
  have h2pow : 2 ^ d.p.size = 2 * 2 ^ (d.p.size - 1) := by
    rw [← pow_succ']
    exact congrArg (2 ^ ·) (by omega)
  rcases lt_or_eq_of_le hlow with hlt | heq
  · exact ⟨Nat.lt_size_self d.p, by omega⟩
  · exfalso
    have hk2 : 2 ≤ d.p.size := by
      have hp : 3 ≤ d.p := d.two_lt_p
      have hlt := Nat.lt_size.mpr (show 2 ^ 1 ≤ d.p by omega)
      omega
    have heven : 2 ∣ 2 ^ (d.p.size - 1) := dvd_pow_self 2 (by omega)
    exact absurd ((d.p_prime.dvd_iff_eq (by omega)).mp (heq ▸ heven))
      (by have := d.two_lt_p; omega)

/-! ### The scheme on binary words -/

/-- **Okamoto–Uchiyama key generation** over a modulus-and-base generator `gen`: draw
`d ← gen n` and output public key `⟨n, ⟨g, h⟩⟩` (`h = g ^ n mod n`) and secret key `⟨p, g⟩`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encProd encNat (encProd encNat encNat) (d.modulus, d.gVal, d.publicH),
    encProd encNat encNat (d.p, d.gVal))

/-- **Okamoto–Uchiyama encryption** of `m : ℕ` under public key `pk = ⟨n, ⟨g, h⟩⟩`: draw
`r < n` from `n + |n|` fair coins via `ProbComp.sampleModNat` and output `g ^ m * h ^ r mod n`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let N := ofBits (undelimit pk)
  let gh := dropDelimited pk
  let gVal := ofBits (undelimit gh)
  let hVal := ofBits (dropDelimited gh)
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (powMod N gVal m * powMod N hVal r % N)

/-- Numeric Okamoto–Uchiyama decryption of `c` under secret prime `p` and base `g`:
`L(c ^ (p - 1) mod p ^ 2) * L(g ^ (p - 1) mod p ^ 2) ^ (p - 2) mod p`. -/
@[expose] def decryptNat (p gVal c : ℕ) : ℕ :=
  let lg := (powMod (p ^ 2) gVal (p - 1) - 1) / p
  (powMod (p ^ 2) c (p - 1) - 1) / p * powMod p lg (p - 2) % p

/-- **Okamoto–Uchiyama decryption** of ciphertext word `ct` under secret key word `sk = ⟨p, g⟩`. -/
@[expose] def decrypt (sk ct : List Bool) : List Bool :=
  encNat (decryptNat (ofBits (undelimit sk)) (ofBits (dropDelimited sk)) (ofBits ct))

/-- Okamoto–Uchiyama decryption as the `Option`-valued decryptor of the CCA games: it never
rejects and returns `some (decrypt sk ct)`. -/
@[expose] def decryptOpt (_n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  some (decrypt sk ct)

/-- Publicly checkable challenge-pair admissibility: both messages satisfy `2 * m ^ 3 < n`, which
for balanced moduli `n = p ^ 2 * q < 2 * p ^ 3` guarantees `m < p`. -/
@[expose] def validMessages (_n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  let N := ofBits (undelimit pk)
  decide (2 * m₀ ^ 3 < N ∧ 2 * m₁ ^ 3 < N)

/-- Homomorphic ciphertext increment: multiply ciphertext `ct` by the public base `g` modulo `n`,
which adds `1 mod p` to the encrypted plaintext. -/
@[expose] def maulCiphertext (pk ct : List Bool) : List Bool :=
  let N := ofBits (undelimit pk)
  let gVal := ofBits (undelimit (dropDelimited pk))
  encNat (ofBits ct * gVal % N)

/-- **The 1CCA increment adversary against Okamoto–Uchiyama**: chooses `(0, 1)`, queries the
decryption oracle once on `maulCiphertext pk ct`, and tests whether the reply is
`some (encNat 2)`. -/
@[expose] def incrementAdversary : CCA2AdversaryOf ℕ :=
  maulAdversary (fun _ _ => 0) (fun _ _ => 1) (fun _ pk ct => maulCiphertext pk ct)
    (fun _ _ => encSilentOption encBits (some (encNat 2)))

/-! ### Efficiency certificates -/

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime (fun d : Desc => (d.bp.val, d.gVal))
      encDesc (encProd (encProd encNat encNat) encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_sq {α : Type} {input : α ↪ List Bool} {N : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) :
    ComputableInPolyTime (fun a => N a ^ 2) input encNat := by
  simpa only [sq] using ComputableInPolyTime.binary_mul' hN hN

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp Desc} (hgen : IsPPTOn encUnary encDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  unfold keyGen
  have hd := computableInPolyTime_toTuple.comp (ComputableInPolyTime.snd encUnary encDesc)
  have hp := hd.fst'.fst'
  have hq := hd.fst'.snd'
  have hg := hd.snd'
  have hN : ComputableInPolyTime (fun x : ℕ × Desc => x.2.modulus)
      (encProd encUnary encDesc) encNat :=
    ComputableInPolyTime.binary_mul' (computableInPolyTime_sq hp) hq
  have hh : ComputableInPolyTime (fun x : ℕ × Desc => x.2.publicH)
      (encProd encUnary encDesc) encNat :=
    computableInPolyTime_powMod hN hg hN
  have hpk := (hN.prod (hg.prod hh)).encoding_comp
  have hsk := (hp.prod hg).encoding_comp
  exact hgen.bind_with (hpk.prod hsk).isPPTOn

private theorem computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool}
    {N gVal hVal m r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat)
    (hg : ComputableInPolyTime gVal input encNat)
    (hh : ComputableInPolyTime hVal input encNat)
    (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => powMod (N a) (gVal a) (m a) * powMod (N a) (hVal a) (r a) % N a)
      input encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (computableInPolyTime_powMod hN hg hm)
      (computableInPolyTime_powMod hN hh hr))
    hN

/-- `encrypt` is uniformly strict PPT. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encKeyedInput encNat) encBits (fun (n, pk, m) => encrypt n pk m) := by
  unfold encrypt
  let E := encKeyedInput encNat
  have hpk := (ComputableInPolyTime.snd encUnary (encProd encBits encNat)).fst'
  have hN : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ => ofBits (undelimit x.2.1)) E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.undelimit.comp hpk)
  have hwidth : ComputableInPolyTime (fun x : ℕ × List Bool × ℕ =>
      x.1 + (encNat (ofBits (undelimit x.2.1))).length) E encUnary :=
    (ComputableInPolyTime.fst encUnary (encProd encBits encNat)).unary_add'
      ((ComputableInPolyTime.encoding_length encNat).comp hN)
  have hbase := ComputableInPolyTime.fst E encNat
  have hpk' := hpk.comp hbase
  have hN' := hN.comp hbase
  have hgh := ComputableInPolyTime.dropDelimited.comp hpk'
  have hg := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.undelimit.comp hgh)
  have hh := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.dropDelimited.comp hgh)
  have hm := ((ComputableInPolyTime.snd encUnary (encProd encBits encNat)).snd').comp hbase
  have hr := ComputableInPolyTime.snd E encNat
  exact (isPPTOn_sampleModNat hwidth hN).bind_with
    (computableInPolyTime_ciphertext hN' hg hh hm hr).encoding_comp.isPPTOn

private theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool}
    {p gVal c : α → ℕ}
    (hp : ComputableInPolyTime p input encNat)
    (hg : ComputableInPolyTime gVal input encNat)
    (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => decryptNat (p a) (gVal a) (c a)) input encNat := by
  unfold decryptNat
  have hp2 := computableInPolyTime_sq hp
  have hp1 := ComputableInPolyTime.binary_sub' hp (.const 1)
  have hp2sub := ComputableInPolyTime.binary_sub' hp (.const 2)
  have hlg := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' (computableInPolyTime_powMod hp2 hg hp1) (.const 1)) hp
  have hlc := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' (computableInPolyTime_powMod hp2 hc hp1) (.const 1)) hp
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' hlc (computableInPolyTime_powMod hp hlg hp2sub)) hp

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) encBits := by
  have hsk := ComputableInPolyTime.fst encBits encBits
  have hct := ComputableInPolyTime.snd encBits encBits
  unfold decrypt
  exact (computableInPolyTime_decryptNat
    (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.undelimit.comp hsk))
    (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.dropDelimited.comp hsk))
    (ComputableInPolyTime.bitsToNat.comp hct)).encoding_comp

/-- `maulCiphertext` is computable in polynomial time. -/
theorem computableInPolyTime_maulCiphertext :
    ComputableInPolyTime (fun (pk, ct) => maulCiphertext pk ct)
      (encProd encBits encBits) encBits := by
  have hpk := ComputableInPolyTime.fst encBits encBits
  have hct := ComputableInPolyTime.snd encBits encBits
  have hN := ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.undelimit.comp hpk)
  have hg := ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hpk))
  have hc := ComputableInPolyTime.bitsToNat.comp hct
  unfold maulCiphertext
  exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc hg) hN).encoding_comp

/-- `incrementAdversary` is strict oracle PPT. -/
theorem isPPT_incrementAdversary : incrementAdversary.IsPPT encNat :=
  isPPT_maulAdversary (.const 0) (.const 1)
    (computableInPolyTime_maulCiphertext.comp
      (ComputableInPolyTime.snd encUnary (encProd encBits encBits)))
    (ComputableInPolyTime.const _)

/-! ### Correctness, malleability, and 1CCA refutations -/

/-- Key pairs in the support of `keyGen gen n` come from a valid description `d`. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d : Desc,
      keys = (encProd encNat (encProd encNat encNat) (d.modulus, d.gVal, d.publicH),
        encProd encNat encNat (d.p, d.gVal)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  exact ⟨d, rfl⟩

/-- Ciphertexts in the support of `encrypt n ⟨N, ⟨g, h⟩⟩ m` have the form `g ^ m * h ^ r % N`. -/
theorem exists_of_mem_support_encrypt {n N gVal hVal m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (encrypt n (encProd encNat (encProd encNat encNat) (N, gVal, hVal)) m)).support) :
    ∃ r : ℕ, ct = encNat (powMod N gVal m * powMod N hVal r % N) := by
  simp only [encrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  exact ⟨r, rfl⟩

private theorem cast_powMod {M : ℕ} (hM : M ≠ 0) (x e : ℕ) :
    (powMod M x e : ZMod M) = (x : ZMod M) ^ e := by
  rw [powMod_of_ne_zero hM, ZMod.natCast_mod, Nat.cast_pow]

private theorem powMod_sub_one_eq_val {p q : ℕ} (hp : p.Prime) (hq0 : 0 < q) (x : ℕ) :
    powMod (p ^ 2) x (p - 1) =
      (reducePSq p q (x : ZMod (OkamotoUchiyama.modulus p q)) ^ (p - 1)).val := by
  have hp20 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have : NeZero (OkamotoUchiyama.modulus p q) := ⟨mul_ne_zero hp20 hq0.ne'⟩
  have : NeZero (p ^ 2) := ⟨hp20⟩
  have h : (reducePSq p q (x : ZMod (OkamotoUchiyama.modulus p q)) ^ (p - 1)).val =
      x ^ (p - 1) % p ^ 2 := by
    rw [reducePSq, map_natCast, ← Nat.cast_pow, ZMod.val_natCast]
  rw [powMod_of_ne_zero hp20, h]

private theorem decryptNat_eq {p q : ℕ} (hp : p.Prime) (hq0 : 0 < q) {gVal : ℕ}
    (hvalid : ValidKey p q (gVal : ZMod (OkamotoUchiyama.modulus p q))) (c : ℕ) :
    decryptNat p gVal c = (dec p q (gVal : ZMod (OkamotoUchiyama.modulus p q))
      (c : ZMod (OkamotoUchiyama.modulus p q))).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcast_eq : (decryptNat p gVal c : ZMod p) =
      dec p q (gVal : ZMod (OkamotoUchiyama.modulus p q))
        (c : ZMod (OkamotoUchiyama.modulus p q)) := by
    let lg : ZMod p := Paillier.logOneAdd p
      (reducePSq p q (gVal : ZMod (OkamotoUchiyama.modulus p q)) ^ (p - 1))
    have hlg_ne : lg ≠ 0 := hvalid.right
    have hinv : lg ^ (p - 2) = lg⁻¹ := by
      rcases eq_or_lt_of_le hp.two_le with hp2 | hpgt
      · subst hp2
        have hlg1 : lg = 1 := by
          have := ZMod.val_lt lg
          have hnz : lg.val ≠ 0 := fun hz => hlg_ne ((ZMod.val_eq_zero lg).mp hz)
          have hval1 : lg.val = 1 := by omega
          simpa only [hval1, Nat.cast_one] using (ZMod.natCast_zmod_val lg).symm
        simp [hlg1]
      · have hpow1 : lg ^ (p - 1) = 1 := by
          simpa only [ZMod.card] using ZMod.pow_card_sub_one_eq_one hlg_ne
        have hmul : lg ^ (p - 2) * lg = 1 := by
          rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, hpow1]
        exact eq_inv_of_mul_eq_one_left hmul
    rw [decryptNat, ZMod.natCast_mod, Nat.cast_mul, powMod_sub_one_eq_val hp hq0 gVal,
      powMod_sub_one_eq_val hp hq0 c, cast_powMod hp.ne_zero]
    change Paillier.logOneAdd p (reducePSq p q (c : ZMod _) ^ (p - 1)) * lg ^ (p - 2) =
      Paillier.logOneAdd p (reducePSq p q (c : ZMod _) ^ (p - 1)) * lg⁻¹
    rw [hinv]
  have hlt : decryptNat p gVal c < p := Nat.mod_lt _ hp.pos
  rw [← hcast_eq, ZMod.val_natCast_of_lt hlt]

private theorem eval_enc_nat_of_Desc (d : Desc) (m r : ℕ) :
    (powMod d.modulus d.gVal m * powMod d.modulus d.publicH r % d.modulus :
      ZMod d.modulus) =
      enc d.p d.q (d.gVal : ZMod d.modulus) (publicH d.p d.q (d.gVal : ZMod d.modulus)) m r := by
  have hN : d.modulus ≠ 0 := d.modulus_ne_zero
  have hpub : (d.publicH : ZMod d.modulus) = publicH d.p d.q (d.gVal : ZMod d.modulus) := by
    rw [Desc.publicH, cast_powMod hN, publicH]
  rw [ZMod.natCast_mod, Nat.cast_mul, cast_powMod hN, cast_powMod hN, hpub, enc]

private theorem decrypt_encProd (d : Desc) (c : ℕ) :
    decrypt (encProd encNat encNat (d.p, d.gVal)) (encNat c) =
      encNat (decryptNat d.p d.gVal c) := by
  rw [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat,
    ofBits_encNat]

/-- **Correctness of word-level Okamoto–Uchiyama decryption**: for every valid key pair in the
support of `keyGen gen n`, every message `m` satisfying `2 * m ^ 3 < n`, and every ciphertext `ct`
in the support of `encrypt n pk m`, decryption returns `encNat m`. -/
theorem decrypt_encrypt {gen : ℕ → ProbComp Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m : ℕ}
    (hm : 2 * m ^ 3 < ofBits (undelimit keys.1))
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = encNat m := by
  obtain ⟨d, rfl⟩ := exists_of_mem_support_keyGen hkeys
  dsimp only at hm hct ⊢
  rw [undelimit_encProd, ofBits_encNat] at hm
  obtain ⟨r, rfl⟩ := exists_of_mem_support_encrypt hct
  have : Fact d.p.Prime := ⟨d.p_prime⟩
  have : NeZero d.p := ⟨d.p_prime.ne_zero⟩
  have hm_lt : m < d.p := d.lt_p_of_two_mul_cube_lt hm
  rw [decrypt_encProd]
  apply congrArg encNat
  rw [decryptNat_eq d.p_prime d.q_pos d.validKey]
  rw [eval_enc_nat_of_Desc]
  rw [dec_enc d.q_pos d.validKey m r]
  rw [ZMod.val_natCast_of_lt hm_lt]

/-- **Homomorphic `+ 1 mod p` malleability**: multiplying any ciphertext in the support of
`encrypt n pk m` by `g` modulo `n` yields a ciphertext that decrypts to `(m + 1) mod p`. -/
theorem decrypt_maulCiphertext {gen : ℕ → ProbComp Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m : ℕ}
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 (maulCiphertext keys.1 ct) = encNat ((m + 1) % ofBits (undelimit keys.2)) := by
  obtain ⟨d, rfl⟩ := exists_of_mem_support_keyGen hkeys
  dsimp only at hct ⊢
  obtain ⟨r, rfl⟩ := exists_of_mem_support_encrypt hct
  have : Fact d.p.Prime := ⟨d.p_prime⟩
  have : NeZero d.p := ⟨d.p_prime.ne_zero⟩
  simp only [maulCiphertext, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]
  rw [decrypt_encProd]
  apply congrArg encNat
  rw [decryptNat_eq d.p_prime d.q_pos d.validKey, ZMod.natCast_mod,
    Nat.cast_mul, eval_enc_nat_of_Desc]
  have hprod : enc d.p d.q (d.gVal : ZMod d.modulus) (publicH d.p d.q (d.gVal : ZMod d.modulus))
      m r * (d.gVal : ZMod d.modulus) =
      enc d.p d.q (d.gVal : ZMod d.modulus) (publicH d.p d.q (d.gVal : ZMod d.modulus))
        (m + 1) r := by
    simp only [enc, pow_add, pow_one]
    ring
  rw [hprod, dec_enc d.q_pos d.validKey (m + 1) r, ZMod.val_natCast]

private theorem validMessages_keyGen {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    validMessages n keys.1 0 1 = true := by
  obtain ⟨d, rfl⟩ := exists_of_mem_support_keyGen hkeys
  have hm : 2 < d.modulus := by
    have hp := d.two_lt_p
    have hq := d.two_lt_q
    calc 2 < 3 ^ 2 * 3 := by norm_num
      _ ≤ d.p ^ 2 * d.q := Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) hq
  simp only [validMessages, undelimit_encProd, ofBits_encNat, decide_eq_true_eq]
  exact ⟨by have := d.modulus_pos; omega, by omega⟩

private theorem increment_conditions {gen : ℕ → ProbComp Desc} {n : ℕ} (bit : Bool)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 (if bit then 1 else 0))).support) :
    maulCiphertext keys.1 ct ≠ ct ∧
      (encSilentOption encBits (decryptOpt n keys.2 (maulCiphertext keys.1 ct)) =
        encSilentOption encBits (some (encNat 2)) ↔ bit = true) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  have hm₀ : 2 * 0 ^ 3 < d.modulus := by simpa using d.modulus_pos
  have hm₁ : 2 * 1 ^ 3 < d.modulus := by
    have hp := d.two_lt_p
    have hq := d.two_lt_q
    calc 2 * 1 ^ 3 = 2 := by norm_num
      _ < 3 ^ 2 * 3 := by norm_num
      _ ≤ d.p ^ 2 * d.q := Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) hq
  have hm : 2 * (if bit then 1 else 0) ^ 3 < ofBits (undelimit keys.1) := by
    rw [hk, undelimit_encProd, ofBits_encNat]
    cases bit
    · exact hm₀
    · exact hm₁
  have hdec0 := decrypt_encrypt hkeys hm hct
  have hdec1 := decrypt_maulCiphertext hkeys hct
  rw [hk] at hdec0 hdec1 ⊢
  dsimp only at hdec0 hdec1 ⊢
  simp only [undelimit_encProd, ofBits_encNat] at hdec1
  have hp2 : 2 < d.p := d.two_lt_p
  refine ⟨?_, ?_⟩
  · intro heq
    have hdeq : decrypt (encProd encNat encNat (d.p, d.gVal))
        (maulCiphertext
          (encProd encNat (encProd encNat encNat) (d.modulus, d.gVal, d.publicH)) ct) =
        decrypt (encProd encNat encNat (d.p, d.gVal)) ct := congrArg _ heq
    rw [hdec0, hdec1, encNat.injective.eq_iff] at hdeq
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < d.p)] at hdeq
      omega
    · simp only [↓reduceIte, Nat.reduceAdd, Nat.mod_eq_of_lt hp2] at hdeq
      omega
  · simp only [decryptOpt, hdec1, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq,
      encNat.injective.eq_iff]
    cases bit
    · simp [Nat.mod_eq_of_lt (by omega : 1 < d.p)]
    · simp [Nat.mod_eq_of_lt hp2]

/-- `incrementAdversary` has 1CCA advantage exactly `1` against Okamoto–Uchiyama under
`validMessages`. -/
theorem advantage_cca2GameOn_incrementAdversary (gen : ℕ → ProbComp Desc) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (cca2GameOn validMessages encBits (keyGen gen) encrypt decryptOpt
        incrementAdversary false n))
      (ProbComp.eval (cca2GameOn validMessages encBits (keyGen gen) encrypt decryptOpt
        incrementAdversary true n)) = 1 := by
  unfold incrementAdversary
  exact advantage_cca2GameOn_maulAdversary (fun _ hkeys => validMessages_keyGen hkeys)
    fun bit _ hkeys _ hct => increment_conditions bit hkeys hct

/-- **Okamoto–Uchiyama is not 1CCA secure** ([BonehShoup2023], Section 12.2.1, pp. 469–470): for
every balanced-modulus generator `gen`, the word-level scheme `(keyGen gen, encrypt, decryptOpt)`
fails `Encryption.INDCCA2On validMessages encNat encBits` with zero assumptions. -/
theorem not_indcca2On_okamotoUchiyama (gen : ℕ → ProbComp Desc) :
    ¬ INDCCA2On validMessages encNat encBits (keyGen gen) encrypt decryptOpt :=
  not_indcca2On_of_maulAdversary (msg₀ := fun _ _ => 0) (msg₁ := fun _ _ => 1)
    (maul := fun _ pk ct => maulCiphertext pk ct)
    (target := fun _ _ => encSilentOption encBits (some (encNat 2)))
    (.const 0) (.const 1)
    (computableInPolyTime_maulCiphertext.comp
      (ComputableInPolyTime.snd encUnary (encProd encBits encBits)))
    (ComputableInPolyTime.const _) (fun _ _ hkeys => validMessages_keyGen hkeys)
    fun _ bit _ hkeys _ hct => increment_conditions bit hkeys hct

/-- **Okamoto–Uchiyama is not CCA secure** in the interleaved multi-challenge sense of
[BonehShoup2023], Attack Game 12.1 and Definition 12.1 (pp. 467–468). -/
theorem not_indcca2InterleavedOn_okamotoUchiyama (gen : ℕ → ProbComp Desc) :
    ¬ INDCCA2InterleavedOn validMessages encNat encBits (keyGen gen) encrypt decryptOpt :=
  fun h => not_indcca2On_okamotoUchiyama gen h.indcca2On

/-! ### Key-generating 1-query CCA factoring attack -/

/-- Key-generating chosen-ciphertext factoring experiment: sample `(pk, sk) ← keyGen gen n`, run
`A n pk` with oracle access to `cca2Phase1Oracle encBits decryptOpt n sk`, and accept when `A`
outputs a nontrivial factorization `1 < a`, `1 < b`, `a * b = ofBits (undelimit pk)`. -/
@[expose] noncomputable def ccaFactorGame (gen : ℕ → ProbComp Desc)
    (A : ℕ → List Bool → WordOracleComp Unit (ℕ × ℕ)) (n : ℕ) : Game :=
  ProbComp.eval do
    let (pk, sk) ← keyGen gen n
    let ((a, b), _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encBits decryptOpt n sk))
      (A n pk)).run ()
    return decide (1 < a ∧ 1 < b ∧ a * b = ofBits (undelimit pk))

/-- **1-query CCA factoring adversary** around `OkamotoUchiyama.ccaFactor`: from `pk = ⟨n, ⟨g, h⟩⟩`,
choose `k = (n.size + 2) / 3` and `m = 2 ^ k`, query the decryption oracle once on `g ^ m mod n`
to obtain `m' = m mod p`, recover `p = Nat.gcd (m - m') n`, and return `(p, n / p)`. -/
@[expose] def ccaFactorAdversary : ℕ → List Bool → WordOracleComp Unit (ℕ × ℕ) :=
  fun _ pk => do
    let N := ofBits (undelimit pk)
    let gVal := ofBits (undelimit (dropDelimited pk))
    let k := (N.size + 2) / 3
    let m := 2 ^ k
    let reply ← List.take (pk.length + 1) <$>
      ProbOracleComp.query ((), encNat (powMod N gVal m))
    let m' := ofBits reply.tail
    let p := Nat.gcd (m - m') N
    return (p, N / p)

/-- `ccaFactorAdversary` is uniformly strict oracle PPT. -/
theorem isOraclePPT_ccaFactorAdversary :
    IsOraclePPT (Operation := Unit) (encProd encNat encNat) ccaFactorAdversary := by
  have hpk := ComputableInPolyTime.snd encUnary encBits
  have hN : ComputableInPolyTime (fun x : ℕ × List Bool => ofBits (undelimit x.2))
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.undelimit.comp hpk)
  have hg : ComputableInPolyTime
      (fun x : ℕ × List Bool => ofBits (undelimit (dropDelimited x.2)))
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hpk))
  have hk : ComputableInPolyTime
      (fun x : ℕ × List Bool => ((ofBits (undelimit x.2)).size + 2) / 3)
      (encProd encUnary encBits) encUnary :=
    (ComputableInPolyTime.unary_div_const 3).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hN) (.const 2))
  have hm : ComputableInPolyTime
      (fun x : ℕ × List Bool => 2 ^ (((ofBits (undelimit x.2)).size + 2) / 3))
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk
  have hreq := (computableInPolyTime_powMod hN hg hm).encoding_comp
  have hlim : ComputableInPolyTime (fun x : ℕ × List Bool => x.2.length + 1)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.encoding_length encBits).comp hpk)
      (.const 1)
  have hquery := IsOraclePPTOn.query_take () hreq hlim
  have htail : ComputableInPolyTime (List.tail : List Bool → List Bool) encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      ((ComputableInPolyTime.tail (encA := encBool)).comp ComputableInPolyTime.bitsToList)
  have hbase := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have hreply := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have hm' := ComputableInPolyTime.bitsToNat.comp (htail.comp hreply)
  have hN' := hN.comp hbase
  have hp := ComputableInPolyTime.binary_gcd'
    (ComputableInPolyTime.binary_sub' (hm.comp hbase) hm') hN'
  have hq := ComputableInPolyTime.binary_div' hN' hp
  exact (hquery.bind_with (hp.prod hq).isOraclePPTOn).isOraclePPT

/-- `ccaFactorAdversary` makes at most `1` decryption-oracle query. -/
theorem isQueryBounded_ccaFactorAdversary (n : ℕ) (pk : List Bool) :
    (ccaFactorAdversary n pk).IsQueryBounded 1 := by
  rw [ccaFactorAdversary]
  exact ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).bind fun _ => .pure _ 0

private theorem decryptNat_challenge_eq (d : Desc) [Fact d.p.Prime] :
    decryptNat d.p d.gVal (powMod d.modulus d.gVal (2 ^ d.p.size)) =
      (dec d.p d.q (d.gVal : ZMod d.modulus)
        ((d.gVal : ZMod d.modulus) ^ (2 ^ d.p.size))).val := by
  have : NeZero d.modulus := ⟨d.modulus_ne_zero⟩
  have : NeZero d.p := ⟨d.p_prime.ne_zero⟩
  rw [decryptNat_eq Fact.out d.q_pos d.validKey, cast_powMod d.modulus_ne_zero]

private theorem ccaFactorAdversary_reply_length_le (d : Desc) (n : ℕ) :
    (encSilentOption encBits
      (decryptOpt n (encProd encNat encNat (d.p, d.gVal))
        (encNat (powMod d.modulus d.gVal (2 ^ d.p.size))))).length ≤
      (encProd encNat (encProd encNat encNat) (d.modulus, d.gVal, d.publicH)).length + 1 := by
  have : Fact d.p.Prime := ⟨d.p_prime⟩
  have hdec := decryptNat_challenge_eq d
  have hmodlt : (dec d.p d.q (d.gVal : ZMod d.modulus)
      ((d.gVal : ZMod d.modulus) ^ (2 ^ d.p.size))).val < d.p := ZMod.val_lt _
  have hplt : d.p ≤ d.modulus := by
    have hq := d.two_lt_q
    have hp := d.two_lt_p
    nlinarith [show d.p ≤ d.p * d.p by nlinarith]
  have hm_lt : decryptNat d.p d.gVal (powMod d.modulus d.gVal (2 ^ d.p.size)) < d.modulus := by
    rw [hdec]
    exact hmodlt.trans_le hplt
  have hsz : (encNat (decryptNat d.p d.gVal (powMod d.modulus d.gVal (2 ^ d.p.size)))).length ≤
      (encNat d.modulus).length := by
    simp only [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hm_lt.le
  have hNlen : (encNat d.modulus).length ≤
      (encProd encNat (encProd encNat encNat) (d.modulus, d.gVal, d.publicH)).length := by
    enc_len
  simp only [decryptOpt, decrypt_encProd, encSilentOption_some, List.length_cons]
  exact Nat.succ_le_succ (hsz.trans hNlen)

private theorem ccaFactorAdversary_step_eval (d : Desc) (n : ℕ) :
    let pk := encProd encNat (encProd encNat encNat) (d.modulus, d.gVal, d.publicH)
    let sk := encProd encNat encNat (d.p, d.gVal)
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase1Oracle encBits decryptOpt n sk))
      (ccaFactorAdversary n pk)).run ())).bind
      (fun ((a, b), _) => PMF.pure (decide (1 < a ∧ 1 < b ∧
        a * b = ofBits (undelimit pk)))) = PMF.pure true := by
  intro pk sk
  dsimp only [pk, sk]
  have : Fact d.p.Prime := ⟨d.p_prime⟩
  have : Fact d.q.Prime := ⟨d.q_prime⟩
  have hdec := decryptNat_challenge_eq d
  have hlen := ccaFactorAdversary_reply_length_le d n
  have hdiv : 2 ^ d.p.size / d.p = 1 := by
    obtain ⟨hlow, hhigh⟩ := d.two_pow_size_bounds
    exact Nat.div_eq_of_lt_le (by simpa using hlow.le) hhigh
  have hgcd : Nat.gcd (2 ^ d.p.size -
      (dec d.p d.q (d.gVal : ZMod d.modulus) ((d.gVal : ZMod d.modulus) ^ (2 ^ d.p.size))).val)
      d.modulus = d.p := by
    have hpdiv : ¬ d.p ∣ 2 ^ d.p.size / d.p :=
      hdiv ▸ Nat.not_dvd_of_pos_of_lt Nat.one_pos d.p_prime.one_lt
    have hqdiv : ¬ d.q ∣ 2 ^ d.p.size / d.p :=
      hdiv ▸ Nat.not_dvd_of_pos_of_lt Nat.one_pos d.q_prime.one_lt
    simpa only [ccaFactor] using ccaFactor_eq_left d.validKey hpdiv hqdiv
  have hdivN : d.modulus / d.p = d.p * d.q := by
    simp only [Desc.modulus, OkamotoUchiyama.modulus]
    rw [show d.p ^ 2 * d.q = d.p * (d.p * d.q) by ring, Nat.mul_div_right _ d.p_prime.pos]
  have hp1 : 1 < d.p := d.p_prime.one_lt
  have hq1 : 1 < d.p * d.q := by
    have hp := d.two_lt_p
    have hq := d.two_lt_q
    calc 1 < 3 * 3 := by decide
      _ ≤ d.p * d.q := Nat.mul_le_mul (by omega) (by omega)
  have hmul : d.p * (d.p * d.q) = d.modulus := by
    simp only [Desc.modulus, OkamotoUchiyama.modulus]
    ring
  simp only [ccaFactorAdversary, runWith_norm, pmf_norm, undelimit_encProd, dropDelimited_encProd,
    ofBits_encNat, d.size_div_three, cca2Phase1Oracle, List.take_of_length_le hlen]
  simp only [decryptOpt, decrypt_encProd, encSilentOption_some, encBits_apply, ofBits_encNat,
    List.tail_cons, hdec, hgcd, hdivN, hp1, hq1, hmul, and_self, decide_true]

/-- **Exact probability-`1` key-generating 1-query CCA factoring attack**: for every generator `gen`
and security parameter `n`, `ccaFactorAdversary` factors `n = p * (p * q)` in `ccaFactorGame`
with probability `1`. -/
theorem succProbability_ccaFactorGame_ccaFactorAdversary_eq_one (gen : ℕ → ProbComp Desc)
    (n : ℕ) :
    Game.succProbability (ccaFactorGame gen ccaFactorAdversary n) = 1 := by
  have hworld : ccaFactorGame gen ccaFactorAdversary n = PMF.pure true := by
    simp only [ccaFactorGame, keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval (gen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure] using ccaFactorAdversary_step_eval d n
  rw [hworld]
  simp [Game.succProbability]

/-- **Okamoto–Uchiyama is not factoring-secure under 1-query chosen-ciphertext queries**: no
assumption is needed for `ccaFactorAdversary` to break factoring with non-negligible success. -/
theorem not_ccaFactorHard_okamotoUchiyama (gen : ℕ → ProbComp Desc) :
    ¬ ∀ A : ℕ → List Bool → WordOracleComp Unit (ℕ × ℕ),
      IsOraclePPT (Operation := Unit) (encProd encNat encNat) A →
      Negligible (fun n => Game.succProbability (ccaFactorGame gen A n)) := by
  intro h
  have hneg := h ccaFactorAdversary isOraclePPT_ccaFactorAdversary
  simp only [succProbability_ccaFactorGame_ccaFactorAdversary_eq_one] at hneg
  exact not_negligible_const one_ne_zero hneg

end Cslib.Crypto.OkamotoUchiyama
