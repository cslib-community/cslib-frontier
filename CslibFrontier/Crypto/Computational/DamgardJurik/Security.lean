/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DamgardJurik
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Languages.Probabilistic.BoundedUniform
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DamgardJurik.Concrete
import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-!
# Damgård–Jurik encryption on binary words and IND-CPA security under DCR

This module lifts the fixed-modulus algebraic Damgård–Jurik cryptosystem
(`CslibFrontier/Crypto/Computational/DamgardJurik.lean`, after Damgård and Jurik, PKC 2001 /
BRICS RS-00-45) to binary words over a balanced-modulus generator and proves asymptotic IND-CPA
security (`Encryption.INDCPAOn`) directly under the standard decisional composite residuosity
assumption `Cslib.Crypto.DCR` (for `s = 1`,
`CslibFrontier/Crypto/Computational/CompositeResiduosity.lean`),
for every polynomial-time unary-encoded expansion schedule `s : ℕ → ℕ` (including every constant
expansion parameter `s₀ : ℕ`).

Reusing `Paillier.keyGen` (which outputs public key `encNat d.modulus` and secret key
`encProd encNat encNat (d.modulus, d.totient)`), word-level Damgård–Jurik encryption `encrypt s`
draws randomness `r` via `ProbComp.sampleModNat (n + |N|) N`, replaces non-units modulo `N` by `1`
(`unitOrOne N r`), and outputs `(1 + N) ^ m * r ^ (N ^ s n) mod N ^ (s n + 1)`. Decryption
`decrypt` invokes `DamgardJurik.dec` on the least residue, giving perfect correctness whenever
`s n < (ofBits pk).minFac` and `m < (ofBits pk) ^ s n` (`decrypt_encrypt`).

The IND-CPA security proof composes two explicit uniform strict-PPT reductions:

1. **CPA to generalized `s`-DCR (`sdcrDistinguisher`):** on input `(1^n, (N, y))`, runs the
   chosen-message adversary on `encNat N` and, for an admissible pair `(m₀, m₁)` with
   `m₀, m₁ < N ^ s n`, answers with `(1 + N) ^ m_b * y mod N ^ (s n + 1)`. On every valid modulus
   `N` and unit `y : (ZMod (N ^ (s n + 1)))ˣ`, `sdcrDistinguisher` agrees as a program with the
   typed fixed-modulus reduction `djCpaToSDcr` of
   `CslibFrontier/Crypto/Computational/DamgardJurik/Concrete.lean`
   (`sdcrDistinguisher_eq_djCpaToSDcr`), so `eval_sDcrRandomGame_djCpaToSDcr` discharges the
   random-world hop directly. Since reduction modulo `N` pushes the uniform unit law on
   `(ZMod (N ^ (s n + 1)))ˣ` onto the uniform unit law on `(ZMod N)ˣ`, the real-world encryption
   hop incurs at most `5 / 2 ^ n` statistical distance when both prime factors have at least `n`
   bits (`advantage_gameOn_le_sDcrWord_of_closeTo`).
2. **Generalized `s`-DCR to standard `DCR` (`sdcrToDcr`):** using the group isomorphism
   `Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ` (valid for every balanced
   modulus `d : BalancedModulus.Desc` and every `s : ℕ`), interpolates base-`N` digits of the
   `1 + N` exponent through hybrids `H 0, …, H (s n)` from uniform `(ZMod (N ^ (s n + 1)))ˣ` to
   uniform `N ^ s n`-th residues. Drawing `j? ← ProbComp.sampleUniformInterval (s n) n` and
   `w ← ProbComp.sampleModNat (n + |K|) K` for `K = N ^ (s n - 1 - j)`, lifting a standard DCR
   challenge `y mod N ^ 2` to `y ^ (N ^ j) * (1 + N) ^ (w * N ^ (j + 1)) mod N ^ (s n + 1)` maps
   `dcrRandomGame` within `1 / 2 ^ n` of `H j` and `dcrRealGame` within `1 / 2 ^ n` of `H (j + 1)`,
   yielding `advantage_sDcrWord_le_dcr` via `Game.advantage_hybrid_interval_le`.

## Scope and honest caveats

* `DCR.indcpaOn_damgardJurik` is parameterized by an abstract balanced-modulus generator
  `gen : ℕ → ProbComp BalancedModulus.Desc` whose primes have at least `n` bits (`hsize`), matching
  `Paillier.DCR.indcpaOn_paillier`, and `DCR.indcpaOn_of_closeTo` transfers to any key generator
  whose public-key marginal is negligibly `CloseTo` such a setup law (such as
  `Paillier.nativeKeyGen` with `Paillier.balancedModulusSetup`).
* Encryption randomness uses dyadic `ProbComp.sampleModNat` + `unitOrOne` rather than exact uniform
  sampling from `ℤ_N^*`, which is why `hsize` is needed.
* Efficiency is certified for `encrypt`, `sdcrDistinguisher`, and `sdcrToDcr` (and `Paillier.keyGen`
  is certified by `Paillier.isPPTOn_keyGen`). Polynomial-time certification of `decrypt`
  (`djExtract`) and the converse direction (IND-CPA implies DCR) are not part of this module.

## Main definitions

* `Cslib.Crypto.DamgardJurik.validMessages`: message-pair admissibility
  `m₀ < (ofBits pk) ^ s n ∧ m₁ < (ofBits pk) ^ s n`.
* `Cslib.Crypto.DamgardJurik.ciphertext`, `Cslib.Crypto.DamgardJurik.encrypt`,
  `Cslib.Crypto.DamgardJurik.decrypt`: Damgård–Jurik encryption and decryption on binary words.
* `Cslib.Crypto.DamgardJurik.sDcrWordRealGame`, `Cslib.Crypto.DamgardJurik.sDcrWordRandomGame`:
  word-level generalized `s`-DCR games over a balanced-modulus setup law.
* `Cslib.Crypto.DamgardJurik.sdcrDistinguisher`: explicit uniform strict-PPT CPA-to-`s`-DCR
  reduction.
* `Cslib.Crypto.DamgardJurik.sdcrToDcr`: explicit uniform strict-PPT hybrid reduction from
  generalized `s`-DCR to standard `DCR`.

## Main results

* `Cslib.Crypto.DamgardJurik.isPPTOn_encrypt`,
  `Cslib.Crypto.DamgardJurik.isPPTOn_sdcrDistinguisher`,
  `Cslib.Crypto.DamgardJurik.isPPTOn_sdcrToDcr`: uniform strict-PPT certificates.
* `Cslib.Crypto.DamgardJurik.decrypt_encrypt`: perfect correctness of word-level Damgård–Jurik
  encryption and decryption.
* `Cslib.Crypto.DamgardJurik.advantage_sDcrWord_le_dcr`,
  `Cslib.Crypto.DamgardJurik.DCR.indistinguishable_sDcrWord`: concrete and asymptotic reduction from
  generalized `s`-DCR to standard `DCR`.
* `Cslib.Crypto.DamgardJurik.advantage_gameOn_le_sDcrWord_of_closeTo`,
  `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_of_closeTo`,
  `Cslib.Crypto.DamgardJurik.DCR.indcpaOn_damgardJurik`: concrete and asymptotic IND-CPA security
  of Damgård–Jurik encryption under `DCR`.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001 (BRICS Report RS-00-45).
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Word-level Damgård–Jurik scheme -/

/-- Admissible challenge pairs for expansion schedule `s`: both messages lie below `N ^ s n`,
where `N = ofBits pk`. -/
@[expose] def validMessages (s : ℕ → ℕ) (n : ℕ) (pk : List Bool) (m₀ m₁ : ℕ) : Bool :=
  decide (m₀ < ofBits pk ^ s n ∧ m₁ < ofBits pk ^ s n)

/-- The Damgård–Jurik ciphertext `(1 + N) ^ m * r ^ (N ^ s) mod N ^ (s + 1)` computed with
`powMod`. -/
@[expose] def ciphertext (N s m r : ℕ) : ℕ :=
  powMod (N ^ (s + 1)) (1 + N) m * powMod (N ^ (s + 1)) r (N ^ s) % N ^ (s + 1)

/-- **Damgård–Jurik encryption** on binary words for expansion schedule `s`: under public key
`pk = encNat N`, draw `r < N` from `n + |N|` fair coins, replace non-units modulo `N` by `1`, and
output `(1 + N) ^ m * r' ^ (N ^ s n) mod N ^ (s n + 1)`. -/
@[expose] noncomputable def encrypt (s : ℕ → ℕ) (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp (List Bool) := do
  let N := ofBits pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (ciphertext N (s n) m (unitOrOne N r))

/-- **Damgård–Jurik decryption** on binary words at expansion parameter `s`, under secret key
`sk = encProd encNat encNat (N, t)` produced by `Paillier.keyGen`. -/
@[expose] def decrypt (s : ℕ) (sk ct : List Bool) : List Bool :=
  let N := ofBits (undelimit sk)
  let t := ofBits (dropDelimited sk)
  encNat (dec (n := N) (s := s) t (ofBits ct : ZMod (N ^ (s + 1)))).val

/-! ### Efficiency and correctness of the word-level scheme -/

attribute [local fun_prop] computableInPolyTime_powMod isPPTOn_sampleModNat
  computableInPolyTime_unitOrOne

/-- `encrypt s` is uniformly strict PPT whenever the expansion schedule `s` is computable in
polynomial time in unary. -/
theorem isPPTOn_encrypt {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt s n pk m) := by
  have _ := hs
  realize_ppt [encrypt, ciphertext]

private theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (s m r : ℕ) :
    (ciphertext N s m r : ZMod (N ^ (s + 1))) =
      (1 + (N : ZMod (N ^ (s + 1)))) ^ m * (r : ZMod (N ^ (s + 1))) ^ N ^ s := by
  have hM : N ^ (s + 1) ≠ 0 := pow_ne_zero _ hN
  simp only [ciphertext, powMod_of_ne_zero hM, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]

private theorem decrypt_encProd (s : ℕ) (d : Desc) (c : ℕ) :
    decrypt s (encProd encNat encNat (d.modulus, d.totient)) (encNat c) =
      encNat (dec (n := d.modulus) (s := s) d.modulus.totient
        (c : ZMod (d.modulus ^ (s + 1)))).val := by
  unfold decrypt
  generalize h1 : ofBits (undelimit (encProd encNat encNat (d.modulus, d.totient))) = N
  have hN : N = d.modulus := by rw [← h1, undelimit_encProd, ofBits_encNat]
  subst hN
  rw [dropDelimited_encProd, ofBits_encNat, ofBits_encNat, d.totient_eq]

/-- **Perfect correctness of word-level Damgård–Jurik encryption**: for every key pair in the
support of `Paillier.keyGen gen n`, whenever `s n < (ofBits keys.1).minFac` and
`m < ofBits keys.1 ^ s n`, every ciphertext in the support of `encrypt s n keys.1 m` decrypts to
`encNat m`. -/
theorem decrypt_encrypt {s : ℕ → ℕ} {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support)
    (hs : s n < (ofBits keys.1).minFac)
    {m : ℕ} (hm : m < ofBits keys.1 ^ s n)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt s n keys.1 m)).support) :
    decrypt (s n) keys.2 ct = encNat m := by
  obtain ⟨d, hk⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hs hm hct ⊢
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  set r' := unitOrOne d.modulus r
  have hr' : r'.Coprime d.modulus := coprime_unitOrOne d.modulus r
  let rUnit : (ZMod (d.modulus ^ (s n + 1)))ˣ :=
    ZMod.unitOfCoprime r' (hr'.pow_right (s n + 1))
  have hm_val : ((m : ZMod (d.modulus ^ s n))).val = m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm]
  have hct_cast : (ciphertext d.modulus (s n) m r' : ZMod (d.modulus ^ (s n + 1))) =
      enc (n := d.modulus) (s := s n) (m : ZMod (d.modulus ^ s n)) rUnit := by
    rw [natCast_ciphertext (NeZero.ne _) (s n) m r', enc, hm_val,
      ZMod.coe_unitOfCoprime]
  rw [decrypt_encProd, hct_cast,
    dec_enc d.one_lt_modulus hs (dvd_refl _) d.coprime_totient.symm, hm_val]

/-! ### Word-level generalized `s`-DCR games and explicit PPT reductions -/

/-- The real game of the word-level generalized `s`-DCR problem over balanced-modulus law `setup`:
draw `d ← setup n`, sample a uniform unit `r : (ZMod (d.modulus ^ (s n + 1)))ˣ`, and give
`distinguisher` the modulus `d.modulus` and the least representative of `r ^ (d.modulus ^ s n)`. -/
@[expose] noncomputable def sDcrWordRealGame (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    haveI : NeZero (d.modulus ^ (s n + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
    do
      let r ← ProbComp.uniform (ZMod (d.modulus ^ (s n + 1)))ˣ
      distinguisher n (d.modulus,
        ((r ^ (d.modulus ^ s n) : (ZMod (d.modulus ^ (s n + 1)))ˣ) :
          ZMod (d.modulus ^ (s n + 1))).val)

/-- The random game of the word-level generalized `s`-DCR problem over balanced-modulus law
`setup`: draw `d ← setup n`, sample a uniform unit `y : (ZMod (d.modulus ^ (s n + 1)))ˣ`, and give
`distinguisher` the modulus `d.modulus` and the least representative of `y`. -/
@[expose] noncomputable def sDcrWordRandomGame (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (distinguisher : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    haveI : NeZero (d.modulus ^ (s n + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
    do
      let y ← ProbComp.uniform (ZMod (d.modulus ^ (s n + 1)))ˣ
      distinguisher n (d.modulus, (y : ZMod (d.modulus ^ (s n + 1))).val)

/-- Explicit uniform strict-PPT `s`-DCR distinguisher built from a Damgård–Jurik IND-CPA adversary
and a challenge bit `bit`: on `(N, y)`, runs the adversary on `encNat N` and, for an admissible
message pair below `N ^ s n`, answers with `(1 + N) ^ m_b * y mod N ^ (s n + 1)`. -/
@[expose] noncomputable def sdcrDistinguisher (s : ℕ → ℕ) (adversary : AdversaryOf ℕ)
    (bit : Bool) (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool := do
  let choice ← adversary.choose n (encNat input.1)
  if validMessages s n (encNat input.1) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let M := input.1 ^ (s n + 1)
    adversary.guess n (ChoiceOut.state choice)
      (encNat (powMod M (1 + input.1) m * input.2 % M))
  else
    return false

/-- `sdcrDistinguisher s adversary bit` is uniformly strict PPT whenever `s` is computable in
polynomial time in unary and `adversary` is uniformly strict PPT over `encNat`. -/
theorem isPPTOn_sdcrDistinguisher {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {adversary : AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => sdcrDistinguisher s adversary bit input.1 input.2) := by
  have _ := hs
  realize_ppt [sdcrDistinguisher, validMessages]

/-- Explicit uniform strict-PPT hybrid reduction from generalized `s`-DCR to standard `DCR`
(`s = 1`, after Damgård and Jurik, PKC 2001): draws a hybrid index
`j? ← ProbComp.sampleUniformInterval (s n) n` and random higher digits
`w ← ProbComp.sampleModNat (n + |N ^ (s n - (j + 1))|) (N ^ (s n - (j + 1)))`,
then lifts a standard DCR challenge `(N, y)` modulo `N ^ 2` to
`y ^ (N ^ j) * (1 + N) ^ (w * N ^ (j + 1)) mod N ^ (s n + 1)`. -/
@[expose] noncomputable def sdcrToDcr (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (s n) n
  if j?.isSome then
    let j := j?.getD 0
    let N := input.1
    let y := input.2
    let M := N ^ (s n + 1)
    let K := N ^ (s n - (j + 1))
    let w ← ProbComp.sampleModNat (n + (encNat K).length) K
    let z := powMod M y (N ^ j) * powMod M (1 + N) (w * N ^ (j + 1)) % M
    D n (N, z)
  else
    return false

/-- `sdcrToDcr s D` is uniformly strict PPT whenever `s` is computable in polynomial time in unary
and `D` is uniformly strict PPT on `encModulusChallengeInput`. -/
theorem isPPTOn_sdcrToDcr {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {D : ℕ → ℕ × ℕ → ProbComp Bool}
    (hD : IsPPTOn encModulusChallengeInput encBool (fun x => D x.1 x.2)) :
    IsPPTOn encModulusChallengeInput encBool (fun x => sdcrToDcr s D x.1 x.2) := by
  have _ := hs
  realize_ppt [sdcrToDcr]

/-! ### Group structure of `(ZMod (N ^ (s + 1)))ˣ` for balanced moduli -/

section Algebra

/-- A unit modulo `N`, lifted via its least representative to a unit modulo `N ^ (s + 1)`. -/
private def liftUnitS (N s : ℕ) (b : (ZMod N)ˣ) : (ZMod (N ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (b : ZMod N).val (Nat.Coprime.pow_right (s + 1) (ZMod.val_coe_unit_coprime b))

@[simp]
private theorem coe_liftUnitS (N s : ℕ) (b : (ZMod N)ˣ) :
    (liftUnitS N s b : ZMod (N ^ (s + 1))) = ((b : ZMod N).val : ZMod (N ^ (s + 1))) := rfl

/-- Two units modulo `N ^ (s + 1)` with the same reduction modulo `N` have equal `N ^ s`-th powers.
-/
private theorem pow_pow_eq_of_unitsMap_eq {N s : ℕ} [NeZero N] {x y : (ZMod (N ^ (s + 1)))ˣ}
    (h : ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) x =
      ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) y) :
    x ^ N ^ s = y ^ N ^ s := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have h1 : (x * y⁻¹) ^ N ^ s = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    refine pow_pow_eq_one_of_dvd N (natCast_dvd_sub_one N ?_)
    have hmap : ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) (x * y⁻¹) = 1 := by
      simp [h]
    have hval := congrArg Units.val hmap
    rwa [ZMod.unitsMap_val, Units.val_one, ← ZMod.castHom_apply] at hval
  rw [mul_pow, inv_pow, mul_inv_eq_one] at h1
  exact h1

/-- `b ↦ b ^ (N ^ s)` as a homomorphism `(ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ`. -/
private def powSelfHomS (N s : ℕ) [NeZero N] : (ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ where
  toFun b := liftUnitS N s b ^ N ^ s
  map_one' := by
    have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    refine (pow_pow_eq_of_unitsMap_eq (y := 1) (Units.ext ?_)).trans (one_pow _)
    rw [map_one, Units.val_one, ZMod.unitsMap_val, coe_liftUnitS,
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      map_natCast, Units.val_one, ZMod.natCast_zmod_val]
  map_mul' a b := by
    have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    rw [← mul_pow]
    refine pow_pow_eq_of_unitsMap_eq (Units.ext ?_)
    rw [map_mul, Units.val_mul, ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.unitsMap_val,
      coe_liftUnitS, coe_liftUnitS, coe_liftUnitS,
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
      map_natCast, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Units.val_mul]

@[simp]
private theorem powSelfHomS_apply (N s : ℕ) [NeZero N] (b : (ZMod N)ˣ) :
    powSelfHomS N s b = liftUnitS N s b ^ N ^ s := rfl

/-- The `N ^ s`-th power of a unit modulo `N ^ (s + 1)` depends only on its reduction modulo `N`. -/
private theorem powSelfHomS_unitsMap (N s : ℕ) [NeZero N] (u : (ZMod (N ^ (s + 1)))ˣ) :
    powSelfHomS N s (ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) u) = u ^ N ^ s := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  refine pow_pow_eq_of_unitsMap_eq (Units.ext ?_)
  rw [ZMod.unitsMap_val, coe_liftUnitS,
    ← ZMod.castHom_apply (h := dvd_pow_self N (Nat.succ_ne_zero s)),
    map_natCast, ZMod.natCast_zmod_val, ZMod.unitsMap_val]

/-- One lifting-the-exponent step for an odd prime `r`:
`(1 + a * r ^ e) ^ r = 1 + (a + c * r) * r ^ (e + 1)` for `e ≥ 1`. -/
private theorem one_add_mul_prime_pow_step {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) {e : ℕ}
    (he : 1 ≤ e) (a : ℕ) :
    ∃ c : ℕ, (1 + a * r ^ e) ^ r = 1 + (a + c * r) * r ^ (e + 1) := by
  have h1 : (1 + a * r ^ e) ^ r =
      ∑ j ∈ Finset.range (r + 1), (a * r ^ e) ^ j * r.choose j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hsplit : ∑ j ∈ Finset.range (r + 1), (a * r ^ e) ^ j * r.choose j =
      1 + a * r ^ (e + 1) +
        ∑ j ∈ Finset.range (r - 1), (a * r ^ e) ^ (j + 2) * r.choose (j + 2) := by
    rw [Finset.sum_range_succ', show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, mul_one, show r - 1 + 1 = r by omega]
    rw [Nat.choose_one_right, add_assoc, pow_succ]
    ring
  have hdvd : r ^ (e + 2) ∣
      ∑ j ∈ Finset.range (r - 1), (a * r ^ e) ^ (j + 2) * r.choose (j + 2) := by
    refine Finset.dvd_sum fun j _ => ?_
    rw [mul_pow, ← pow_mul]
    rcases j with _ | j
    · have hch : r ∣ r.choose 2 := hr.dvd_choose_self (by omega) hr2
      have hpow : r ^ (e + 1) ∣ r ^ (e * 2) := pow_dvd_pow r (by omega)
      have hmul : r ^ (e + 1) * r ∣ r ^ (e * 2) * r.choose 2 := mul_dvd_mul hpow hch
      rw [← pow_succ] at hmul
      exact hmul.trans (by rw [mul_assoc]; exact dvd_mul_left _ _)
    · have hpow : r ^ (e + 2) ∣ r ^ (e * (j + 1 + 2)) := pow_dvd_pow r (by nlinarith)
      exact hpow.trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, ?_⟩
  rw [h1, hsplit, hc]
  ring

/-- Iterated lifting-the-exponent identity for an odd prime `r`. -/
private theorem one_add_mul_prime_pow_prime_pow {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (m k : ℕ) :
    ∃ c : ℕ, (1 + m * r) ^ r ^ k = 1 + (m + c * r) * r ^ (k + 1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    rw [pow_succ, pow_mul, hc]
    obtain ⟨c', hc'⟩ := one_add_mul_prime_pow_step hr hr2 (Nat.succ_pos k) (m + c * r)
    exact ⟨c + c', by rw [hc']; simp only [Nat.succ_eq_add_one]; ring⟩

/-- First-order expansion of `(1 + a * r ^ (k + 1)) ^ t` modulo `r ^ (k + 2)`. -/
private theorem one_add_mul_pow_zmod (r k a t : ℕ) :
    ((1 + a * r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2))) ^ t =
      1 + ((t * a * r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2))) := by
  have hsq : ((r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2))) *
      ((r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2))) = 0 := by
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow r (by omega)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ _ t, ih]
    push_cast
    calc (1 + (t : ZMod (r ^ (k + 2))) * a * (r : ZMod (r ^ (k + 2))) ^ (k + 1)) *
            (1 + (a : ZMod (r ^ (k + 2))) * (r : ZMod (r ^ (k + 2))) ^ (k + 1))
        = 1 + ((t : ZMod (r ^ (k + 2))) + 1) * a * (r : ZMod (r ^ (k + 2))) ^ (k + 1) +
            (t : ZMod (r ^ (k + 2))) * a * a *
              (((r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2))) *
                ((r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2)))) := by
          push_cast; ring
      _ = 1 + ((t : ZMod (r ^ (k + 2))) + 1) * a * (r : ZMod (r ^ (k + 2))) ^ (k + 1) := by
          rw [hsq, mul_zero, add_zero]

/-- For an odd prime `r` not dividing `m`, `((1 + m * r) : ZMod (r ^ (s + 1))) ^ x = 1` implies
`r ^ s ∣ x`. -/
private theorem prime_pow_dvd_of_one_add_pow_eq_one {r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    {m : ℕ} (hm : ¬ r ∣ m) {s x : ℕ}
    (hx : ((1 + m * r : ℕ) : ZMod (r ^ (s + 1))) ^ x = 1) :
    r ^ s ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact dvd_zero _
  set k := x.factorization r
  have hk_dvd : r ^ k ∣ x := Nat.ordProj_dvd x r
  obtain ⟨t, ht⟩ := hk_dvd
  have hrt : ¬ r ∣ t := by
    have hcomp : t = x / r ^ k := by
      rw [ht, Nat.mul_div_cancel_left t (pow_pos hr.pos k)]
    rw [hcomp]
    exact Nat.not_dvd_ordCompl hr hx0
  by_contra hns
  have hks : k < s := by
    by_contra hge
    exact hns ((pow_dvd_pow r (Nat.le_of_not_lt hge)).trans ⟨t, ht⟩)
  obtain ⟨c, hc⟩ := one_add_mul_prime_pow_prime_pow hr hr2 m k
  have hcast : ((1 + m * r : ℕ) : ZMod (r ^ (k + 2))) ^ x = 1 := by
    have h := congrArg (ZMod.castHom (pow_dvd_pow r (by omega : k + 2 ≤ s + 1))
      (ZMod (r ^ (k + 2)))) hx
    simpa only [map_pow, map_natCast, map_one] using h
  rw [ht, pow_mul, ← Nat.cast_pow, hc, one_add_mul_pow_zmod] at hcast
  have hzero : ((t * (m + c * r) * r ^ (k + 1) : ℕ) : ZMod (r ^ (k + 2))) = 0 := by
    have h := congrArg (· - 1) hcast
    simpa only [add_sub_cancel_left, sub_self] using h
  rw [ZMod.natCast_eq_zero_iff] at hzero
  have hr_dvd : r ∣ t * (m + c * r) := by
    rw [show r ^ (k + 2) = r * r ^ (k + 1) by rw [pow_succ, mul_comm]] at hzero
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hr.pos (k + 1))).mp hzero
  rcases hr.dvd_mul.mp hr_dvd with h | h
  · exact hrt h
  · exact hm ((Nat.dvd_add_left (dvd_mul_left r c)).mp h)

/-- For every balanced modulus `d : Desc` and every `s : ℕ`, `oneAddPowHom d.modulus s` is
injective (with no `s < minFac` assumption). -/
private theorem oneAddPowHom_injective_desc (d : Desc) (s : ℕ) :
    Function.Injective (oneAddPowHom d.modulus s) := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  refine (injective_iff_map_eq_one _).mpr fun a ha => ?_
  have hval := congrArg Units.val ha
  rw [coe_oneAddPowHom, Units.val_one] at hval
  set x := (Multiplicative.toAdd a).val
  have hp_dvd : d.p ^ s ∣ x := by
    have h := congrArg (ZMod.castHom (pow_dvd_pow_of_dvd (dvd_mul_right d.p d.q) (s + 1))
      (ZMod (d.p ^ (s + 1)))) hval
    have h1 : ((1 + d.q * d.p : ℕ) : ZMod (d.p ^ (s + 1))) ^ x = 1 := by
      simpa only [map_pow, map_add, map_one, map_mul, map_natCast, Desc.modulus, mul_comm d.p d.q,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h
    have hpq : ¬ d.p ∣ d.q := fun hd =>
      d.property.fst_ne_snd ((Nat.prime_dvd_prime_iff_eq d.property.prime_fst
        d.property.prime_snd).mp hd)
    exact prime_pow_dvd_of_one_add_pow_eq_one d.property.prime_fst d.property.two_lt_fst hpq h1
  have hq_dvd : d.q ^ s ∣ x := by
    have h := congrArg (ZMod.castHom (pow_dvd_pow_of_dvd (dvd_mul_left d.q d.p) (s + 1))
      (ZMod (d.q ^ (s + 1)))) hval
    have h1 : ((1 + d.p * d.q : ℕ) : ZMod (d.q ^ (s + 1))) ^ x = 1 := by
      simpa only [map_pow, map_add, map_one, map_mul, map_natCast, Desc.modulus,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h
    have hqp : ¬ d.q ∣ d.p := fun hd =>
      d.property.fst_ne_snd ((Nat.prime_dvd_prime_iff_eq d.property.prime_snd
        d.property.prime_fst).mp hd).symm
    exact prime_pow_dvd_of_one_add_pow_eq_one d.property.prime_snd d.property.two_lt_snd hqp h1
  have hcop : (d.p ^ s).Coprime (d.q ^ s) :=
    ((Nat.coprime_primes d.property.prime_fst d.property.prime_snd).mpr
      d.property.fst_ne_snd).pow s s
  have hN_dvd : d.modulus ^ s ∣ x := by
    rw [Desc.modulus, mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt hN_dvd (ZMod.val_lt _)
  have ha0 : Multiplicative.toAdd a = 0 := (ZMod.val_eq_zero _).mp hx0
  simpa [ha0] using (ofAdd_toAdd a).symm

/-- For every balanced modulus `d : Desc` and `s : ℕ`,
`(a, b) ↦ (1 + N) ^ a * b ^ (N ^ s)` is a group isomorphism
`Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ`. -/
private noncomputable def unitsEquivS (d : Desc) (s : ℕ) :
    Multiplicative (ZMod (d.modulus ^ s)) × (ZMod d.modulus)ˣ ≃*
      (ZMod (d.modulus ^ (s + 1)))ˣ := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  refine MulEquiv.ofBijective ((oneAddPowHom d.modulus s).coprod (powSelfHomS d.modulus s)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    have hmap := congrArg (ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))) hab
    have hone : ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))
        (oneAddPowHom d.modulus s a) = 1 := Units.ext <| by
      rw [ZMod.unitsMap_val, coe_oneAddPowHom,
        ← ZMod.castHom_apply (h := dvd_pow_self d.modulus (Nat.succ_ne_zero s)),
        map_pow, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero, one_pow,
        Units.val_one]
    have hpow : ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))
        (powSelfHomS d.modulus s b) = b ^ d.modulus ^ s := Units.ext <| by
      simp only [ZMod.unitsMap_val, powSelfHomS_apply, Units.val_pow_eq_pow_val, coe_liftUnitS,
        map_pow, ZMod.cast_natCast (dvd_pow_self d.modulus (Nat.succ_ne_zero s)),
        ZMod.natCast_zmod_val]
    rw [MonoidHom.coprod_apply, map_mul, hone, hpow, one_mul, map_one] at hmap
    have hb1 : b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (d.coprime_totient.pow_left s) (orderOf_dvd_of_pow_eq_one hmap)
      (ZMod.card_units_eq_totient d.modulus ▸ orderOf_dvd_card))
    subst hb1
    simp only [MonoidHom.coprod_apply, map_one, mul_one] at hab
    have ha1 : a = 1 := oneAddPowHom_injective_desc d s (hab.trans (map_one _).symm)
    exact Prod.ext ha1 rfl
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      totient_pow_succ, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private theorem unitsEquivS_apply (d : Desc) (s : ℕ)
    (a : Multiplicative (ZMod (d.modulus ^ s))) (b : (ZMod d.modulus)ˣ) :
    unitsEquivS d s (a, b) = oneAddPowHom d.modulus s a * powSelfHomS d.modulus s b := rfl

/-- Raising to `d.modulus ^ k` is an automorphism of `(ZMod d.modulus)ˣ`, since
`gcd(N ^ k, φ(N)) = 1`. -/
private noncomputable def powUnitEquiv (d : Desc) (k : ℕ) :
    (ZMod d.modulus)ˣ ≃* (ZMod d.modulus)ˣ :=
  MulEquiv.ofBijective (powMonoidHom (d.modulus ^ k)) <|
    (Finite.injective_iff_bijective).mp <| (injective_iff_map_eq_one _).mpr fun _ hu =>
      orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (d.coprime_totient.pow_left k)
        (orderOf_dvd_of_pow_eq_one hu) (ZMod.card_units_eq_totient d.modulus ▸ orderOf_dvd_card)

@[simp]
private theorem powUnitEquiv_apply (d : Desc) (k : ℕ) (u : (ZMod d.modulus)ˣ) :
    powUnitEquiv d k u = u ^ d.modulus ^ k := rfl

/-- Base-`N` digit packing equivalence `ZMod N × ZMod (N ^ a) ≃ ZMod (N ^ (a + 1))`. -/
private def digitPackEquiv (N a : ℕ) [NeZero N] :
    ZMod N × ZMod (N ^ a) ≃ ZMod (N ^ (a + 1)) where
  toFun p := ((p.1.val + N * p.2.val : ℕ) : ZMod (N ^ (a + 1)))
  invFun x := ((x.val % N : ℕ), (x.val / N : ℕ))
  left_inv p := by
    have : NeZero (N ^ a) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have : NeZero (N ^ (a + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hlt : p.1.val + N * p.2.val < N ^ (a + 1) := by
      have h1 : p.1.val < N := ZMod.val_lt p.1
      have h2 : p.2.val + 1 ≤ N ^ a := ZMod.val_lt p.2
      rw [pow_succ']
      nlinarith
    have hval : ((p.1.val + N * p.2.val : ℕ) : ZMod (N ^ (a + 1))).val = p.1.val + N * p.2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
        ZMod.natCast_zmod_val]
    · dsimp only
      rw [hval, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add,
        ZMod.natCast_zmod_val]
  right_inv x := by
    have : NeZero (N ^ a) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have : NeZero (N ^ (a + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have h1 : x.val % N < N := Nat.mod_lt _ hN
    have h2 : x.val / N < N ^ a := by
      rw [Nat.div_lt_iff_lt_mul hN, mul_comm, ← pow_succ']
      exact ZMod.val_lt x
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_add_div,
      ZMod.natCast_zmod_val]

end Algebra

/-! ### Generalized `s`-DCR to standard `DCR` hybrid reduction -/

section SDcrToDcr

/-- The `j`-th hybrid distribution on `(ZMod (d.modulus ^ (s + 1)))ˣ`: random `(1 + N)` exponent
divisible by `N ^ j` paired with a uniform `N ^ s`-th residue. At `j = 0` this is uniform on
`(ZMod (N ^ (s + 1)))ˣ`; at `j = s` it is a uniform `N ^ s`-th residue. -/
private noncomputable def hybridUnitPMF (d : Desc) (s j : ℕ) :
    PMF (ZMod (d.modulus ^ (s + 1)))ˣ :=
  haveI : NeZero (d.modulus ^ (s - j)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - j)))).bind fun v =>
    (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
      unitsEquivS d s (Multiplicative.ofAdd ((v.val * d.modulus ^ j : ℕ) :
        ZMod (d.modulus ^ s)), u)

private theorem hybridUnitPMF_eq (d : Desc) {s j k : ℕ} (hk : s - j = k) :
    hybridUnitPMF d s j =
      haveI : NeZero (d.modulus ^ k) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
      (PMF.uniformOfFintype (ZMod (d.modulus ^ k))).bind fun v =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
          unitsEquivS d s (Multiplicative.ofAdd ((v.val * d.modulus ^ j : ℕ) :
            ZMod (d.modulus ^ s)), u) := by
  subst hk; rfl

private theorem hybridUnitPMF_zero (d : Desc) (s : ℕ) :
    hybridUnitPMF d s 0 = PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let e : ZMod (d.modulus ^ s) × (ZMod d.modulus)ˣ ≃ (ZMod (d.modulus ^ (s + 1)))ˣ :=
    (Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl _)).trans (unitsEquivS d s).toEquiv
  rw [← Probability.PMF.uniformOfFintype_map_equiv e, ← Probability.PMF.uniformOfFintype_prod]
  simp only [hybridUnitPMF, Nat.sub_zero, pow_zero, mul_one, ZMod.natCast_zmod_val,
    PMF.map_bind, PMF.map_comp, Function.comp_def, e, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply]
  rfl

private theorem hybridUnitPMF_self (d : Desc) (s : ℕ) :
    hybridUnitPMF d s s =
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ).map (fun r => r ^ d.modulus ^ s) := by
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have hpush : (PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ).map
      (fun r => r ^ d.modulus ^ s) =
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map (powSelfHomS d.modulus s) := by
    rw [← Probability.PMF.uniformOfFintype_map_monoidHom
      (ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))) (ZMod.unitsMap_surjective _),
      PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => (powSelfHomS_unitsMap d.modulus s r).symm)
  rw [hpush, hybridUnitPMF]
  have hconst : (fun v : ZMod (d.modulus ^ (s - s)) =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
        unitsEquivS d s (Multiplicative.ofAdd ((v.val * d.modulus ^ s : ℕ) :
          ZMod (d.modulus ^ s)), u)) =
      fun _ => (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map (powSelfHomS d.modulus s) := by
    funext v
    have hv0 : v.val = 0 := by
      have : v.val < d.modulus ^ (s - s) := ZMod.val_lt v
      simp only [Nat.sub_self, pow_zero] at this
      omega
    simp only [hv0, zero_mul, Nat.cast_zero, ofAdd_zero, unitsEquivS_apply, map_one, one_mul]
  rw [hconst, PMF.bind_const]

/-- Lift a unit `y : (ZMod (N ^ 2))ˣ` to `(ZMod (N ^ (s + 1)))ˣ` via its least representative. -/
private def liftMod2 (d : Desc) (s : ℕ) (y : (ZMod (d.modulus ^ 2))ˣ) :
    (ZMod (d.modulus ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (y : ZMod (d.modulus ^ 2)).val
    (Nat.Coprime.pow_right (s + 1)
      ((ZMod.val_coe_unit_coprime y).coprime_dvd_right (dvd_pow_self d.modulus two_ne_zero)))

@[simp]
private theorem coe_liftMod2 (d : Desc) (s : ℕ) (y : (ZMod (d.modulus ^ 2))ˣ) :
    (liftMod2 d s y : ZMod (d.modulus ^ (s + 1))) =
      ((y : ZMod (d.modulus ^ 2)).val : ZMod (d.modulus ^ (s + 1))) := rfl

/-- Reduction of `liftMod2 d s y` modulo `N ^ 2` recovers `y` when `1 ≤ s`. -/
private theorem unitsMap_liftMod2 (d : Desc) {s : ℕ} (hs : 1 ≤ s) (y : (ZMod (d.modulus ^ 2))ˣ) :
    ZMod.unitsMap (pow_dvd_pow d.modulus (by omega : 2 ≤ s + 1)) (liftMod2 d s y) = y := by
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  ext
  rw [ZMod.unitsMap_val, coe_liftMod2,
    ← ZMod.castHom_apply (h := pow_dvd_pow d.modulus (by omega : 2 ≤ s + 1)),
    map_natCast, ZMod.natCast_zmod_val]

/-- The coordinates `(a_s, b_s) = (unitsEquivS d s).symm (liftMod2 d s y)` project modulo `N ^ 2` to
the coordinates `(a_1, b_1) = (Paillier.unitsEquiv N _).symm y`. -/
private theorem symm_unitsEquivS_liftMod2 (d : Desc) {s : ℕ} (hs : 1 ≤ s)
    (y : (ZMod (d.modulus ^ 2))ˣ) :
    let p_s := (unitsEquivS d s).symm (liftMod2 d s y)
    let p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
    (Multiplicative.toAdd p_s.1).val % d.modulus = (Multiplicative.toAdd p_1.1).val ∧
      p_s.2 ^ d.modulus ^ (s - 1) = p_1.2 := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  set p_s := (unitsEquivS d s).symm (liftMod2 d s y)
  set p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
  have hdvd2 : d.modulus ^ 2 ∣ d.modulus ^ (s + 1) := pow_dvd_pow d.modulus (by omega)
  have h1 : ZMod.unitsMap hdvd2 (oneAddPowHom d.modulus s p_s.1) =
      Paillier.oneAddPowHom d.modulus
        (Multiplicative.ofAdd ((Multiplicative.toAdd p_s.1).val : ZMod d.modulus)) :=
    Units.ext <| by
    rw [ZMod.unitsMap_val, coe_oneAddPowHom, ← ZMod.castHom_apply (h := hdvd2), map_pow, map_add,
      map_one, map_natCast]
    simp only [Paillier.oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
      ← Paillier.oneAddUnit_pow_mod, Units.val_pow_eq_pow_val, Paillier.coe_oneAddUnit]
  have h2 : ZMod.unitsMap hdvd2 (powSelfHomS d.modulus s p_s.2) =
      Paillier.powSelfHom d.modulus (p_s.2 ^ d.modulus ^ (s - 1)) := Units.ext <| by
    have hs1 : s = (s - 1) + 1 := by omega
    rw [ZMod.unitsMap_val, powSelfHomS_apply, Units.val_pow_eq_pow_val, coe_liftUnitS,
      ← ZMod.castHom_apply (h := hdvd2), map_pow, map_natCast, map_pow, Units.val_pow_eq_pow_val,
      Paillier.powSelfHom_apply, Units.val_pow_eq_pow_val, Paillier.coe_liftUnit,
      ← pow_mul, ← pow_succ', ← hs1]
  have heq : Paillier.unitsEquiv d.modulus d.coprime_totient
      (Multiplicative.ofAdd ((Multiplicative.toAdd p_s.1).val : ZMod d.modulus),
        p_s.2 ^ d.modulus ^ (s - 1)) =
      Paillier.unitsEquiv d.modulus d.coprime_totient p_1 := by
    calc Paillier.unitsEquiv d.modulus d.coprime_totient
          (Multiplicative.ofAdd ((Multiplicative.toAdd p_s.1).val : ZMod d.modulus),
            p_s.2 ^ d.modulus ^ (s - 1))
        = Paillier.oneAddPowHom d.modulus
            (Multiplicative.ofAdd ((Multiplicative.toAdd p_s.1).val : ZMod d.modulus)) *
          Paillier.powSelfHom d.modulus (p_s.2 ^ d.modulus ^ (s - 1)) := rfl
      _ = ZMod.unitsMap hdvd2 (unitsEquivS d s p_s) := by
          rw [unitsEquivS_apply, map_mul, h1, h2]
      _ = ZMod.unitsMap hdvd2 (liftMod2 d s y) := by rw [MulEquiv.apply_symm_apply]
      _ = y := unitsMap_liftMod2 d hs y
      _ = Paillier.unitsEquiv d.modulus d.coprime_totient p_1 :=
          (MulEquiv.apply_symm_apply _ _).symm
  have hp := (Paillier.unitsEquiv d.modulus d.coprime_totient).injective heq
  refine ⟨?_, congrArg Prod.snd hp⟩
  have hf := congrArg (fun z => (Multiplicative.toAdd z.1).val) hp
  simpa only [toAdd_ofAdd, ZMod.val_natCast] using hf

/-- Exact unit-group lift corresponding to the arithmetic inside `sdcrToDcr`. -/
private def liftStep (d : Desc) (s j : ℕ)
    (y : (ZMod (d.modulus ^ 2))ˣ) (w : ZMod (d.modulus ^ (s - (j + 1)))) :
    (ZMod (d.modulus ^ (s + 1)))ˣ :=
  liftMod2 d s y ^ d.modulus ^ j *
    oneAddPowHom d.modulus s
      (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)))

/-- The `ℕ`-arithmetic of `sdcrToDcr` computes the least representative of `liftStep`. -/
private theorem sdcrToDcr_arith_eq_liftStep (d : Desc) (s j : ℕ)
    (y : (ZMod (d.modulus ^ 2))ˣ) (w : ZMod (d.modulus ^ (s - (j + 1)))) :
    powMod (d.modulus ^ (s + 1)) (y : ZMod (d.modulus ^ 2)).val (d.modulus ^ j) *
      powMod (d.modulus ^ (s + 1)) (1 + d.modulus) (w.val * d.modulus ^ (j + 1)) %
        d.modulus ^ (s + 1) =
      ((liftStep d s j y w : (ZMod (d.modulus ^ (s + 1)))ˣ) : ZMod (d.modulus ^ (s + 1))).val := by
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have hM : d.modulus ^ (s + 1) ≠ 0 := NeZero.ne _
  rw [← ZMod.val_natCast]
  congr 1
  rw [powMod_of_ne_zero hM, powMod_of_ne_zero hM, Nat.cast_mul,
    ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    liftStep, Units.val_mul, Units.val_pow_eq_pow_val, coe_liftMod2, coe_oneAddPowHom,
    toAdd_ofAdd, ZMod.val_natCast]
  congr 1
  exact pow_eq_pow_mod _ (one_add_pow_pow_eq_one d.modulus s)

/-- `liftStep` expressed in the `unitsEquivS d s` coordinates. -/
private theorem liftStep_eq_unitsEquivS (d : Desc) {s j : ℕ} (hj : j < s)
    (y : (ZMod (d.modulus ^ 2))ˣ) (w : ZMod (d.modulus ^ (s - (j + 1)))) :
    let p_s := (unitsEquivS d s).symm (liftMod2 d s y)
    let p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
    let q : ZMod (d.modulus ^ (s - (j + 1))) :=
      (((Multiplicative.toAdd p_s.1).val / d.modulus : ℕ) : ZMod (d.modulus ^ (s - (j + 1))))
    liftStep d s j y w = unitsEquivS d s
      (Multiplicative.ofAdd ((((Multiplicative.toAdd p_1.1).val +
        d.modulus * (q + w).val) * d.modulus ^ j : ℕ) : ZMod (d.modulus ^ s)),
        powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm p_1.2)) := by
  have hs : 1 ≤ s := by omega
  have : NeZero (d.modulus ^ s) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  set p_s := (unitsEquivS d s).symm (liftMod2 d s y)
  set p_1 := (Paillier.unitsEquiv d.modulus d.coprime_totient).symm y
  set a := (Multiplicative.toAdd p_s.1).val
  set b := a / d.modulus
  set q : ZMod (d.modulus ^ (s - (j + 1))) := (b : ZMod (d.modulus ^ (s - (j + 1))))
  obtain ⟨ha_mod, hb_pow⟩ := symm_unitsEquivS_liftMod2 d hs y
  have hb_eq : p_s.2 = (powUnitEquiv d (s - 1)).symm p_1.2 := by
    apply (powUnitEquiv d (s - 1)).injective
    simpa only [MulEquiv.apply_symm_apply, powUnitEquiv_apply] using hb_pow
  have hlift : liftMod2 d s y = unitsEquivS d s p_s := (MulEquiv.apply_symm_apply _ _).symm
  have hone : oneAddPowHom d.modulus s
      (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s))) =
      unitsEquivS d s (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) :
        ZMod (d.modulus ^ s)), 1) := by
    rw [unitsEquivS_apply, map_one, mul_one]
  have hfst_pow : (p_s ^ d.modulus ^ j).1 = p_s.1 ^ d.modulus ^ j :=
    map_pow (MonoidHom.fst _ _) p_s (d.modulus ^ j)
  have hsnd_pow : (p_s ^ d.modulus ^ j).2 = p_s.2 ^ d.modulus ^ j :=
    map_pow (MonoidHom.snd _ _) p_s (d.modulus ^ j)
  rw [liftStep, hlift, hone, ← map_pow, ← map_mul]
  congr 1
  refine Prod.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp only [Prod.fst_mul, hfst_pow, toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    have hmul_mod : (((q + w).val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) =
        (((b + w.val) * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) := by
      have hqw : (q + w).val = (b + w.val) % d.modulus ^ (s - (j + 1)) := by
        simp only [q, ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
      rw [hqw, ZMod.natCast_eq_natCast_iff]
      have hmul := (Nat.mod_modEq (b + w.val) (d.modulus ^ (s - (j + 1)))).mul_right'
        (d.modulus ^ (j + 1))
      rwa [← pow_add, show s - (j + 1) + (j + 1) = s by omega] at hmul
    have hdiv_add : a = (Multiplicative.toAdd p_1.1).val + d.modulus * b := by
      change a = (Multiplicative.toAdd p_1.1).val + d.modulus * (a / d.modulus)
      rw [← ha_mod, Nat.mod_add_div]
    calc ((d.modulus ^ j : ℕ) : ZMod (d.modulus ^ s)) * Multiplicative.toAdd p_s.1 +
            ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s))
        = (d.modulus ^ j : ZMod (d.modulus ^ s)) * (a : ZMod (d.modulus ^ s)) +
            ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) := by
          rw [Nat.cast_pow, ZMod.natCast_zmod_val]
      _ = ((((Multiplicative.toAdd p_1.1).val + d.modulus * b) * d.modulus ^ j +
            w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) := by
          rw [hdiv_add]; push_cast; ring
      _ = (((Multiplicative.toAdd p_1.1).val * d.modulus ^ j : ℕ) : ZMod (d.modulus ^ s)) +
            (((b + w.val) * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) := by
          rw [pow_succ']; push_cast; ring
      _ = (((Multiplicative.toAdd p_1.1).val * d.modulus ^ j : ℕ) : ZMod (d.modulus ^ s)) +
            (((q + w).val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)) := by
          rw [hmul_mod]
      _ = ((((Multiplicative.toAdd p_1.1).val + d.modulus * (q + w).val) * d.modulus ^ j : ℕ) :
            ZMod (d.modulus ^ s)) := by
          rw [pow_succ']; push_cast; ring
  · simp only [Prod.snd_mul, hsnd_pow, mul_one, powUnitEquiv_apply, hb_eq]

/-- The real DCR challenge distribution on `(ZMod (d.modulus ^ 2))ˣ`: `s ^ N` for uniform `s`. -/
private noncomputable def dcrRealUnitPMF (d : Desc) : PMF (ZMod (d.modulus ^ 2))ˣ :=
  (PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).map (· ^ d.modulus)

/-- In the real DCR world, `liftStep d s j y w` with uniform `w` has the exact law
`hybridUnitPMF d s (j + 1)`. -/
private theorem bind_dcrReal_liftStep (d : Desc) {s j : ℕ} (hj : j < s) :
    ((dcrRealUnitPMF d).bind fun y =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w => liftStep d s j y w) =
      hybridUnitPMF d s (j + 1) := by
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have hreal : dcrRealUnitPMF d =
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map (Paillier.powSelfHom d.modulus) := by
    rw [dcrRealUnitPMF, ← Probability.PMF.uniformOfFintype_map_monoidHom
      (ZMod.unitsMap (dvd_pow_self d.modulus two_ne_zero)) (ZMod.unitsMap_surjective _),
      PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => (Paillier.powSelfHom_unitsMap d.modulus r).symm)
  rw [hreal, PMF.bind_map]
  simp only [Function.comp_def]
  have hinner (r : (ZMod d.modulus)ˣ) :
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map
          (fun w => liftStep d s j (Paillier.powSelfHom d.modulus r) w) =
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w =>
          unitsEquivS d s
            (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)),
              powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm r)) := by
    have hp1 : (Paillier.unitsEquiv d.modulus d.coprime_totient).symm
        (Paillier.powSelfHom d.modulus r) = (1, r) := by
      apply (Paillier.unitsEquiv d.modulus d.coprime_totient).injective
      rw [MulEquiv.apply_symm_apply]
      change Paillier.powSelfHom d.modulus r =
        Paillier.oneAddPowHom d.modulus 1 * Paillier.powSelfHom d.modulus r
      rw [map_one, one_mul]
    set q : ZMod (d.modulus ^ (s - (j + 1))) :=
      (((Multiplicative.toAdd ((unitsEquivS d s).symm
        (liftMod2 d s (Paillier.powSelfHom d.modulus r))).1).val / d.modulus : ℕ) :
        ZMod (d.modulus ^ (s - (j + 1))))
    conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft q), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun w => ?_)
    rw [liftStep_eq_unitsEquivS d hj (Paillier.powSelfHom d.modulus r) w]
    simp only [hp1, toAdd_one, ZMod.val_zero, zero_add, Function.comp_apply, Equiv.coe_addLeft]
    have hmul : d.modulus * (q + w).val * d.modulus ^ j = (q + w).val * d.modulus ^ (j + 1) := by
      rw [pow_succ']; ring
    exact congrArg (fun k : ℕ => unitsEquivS d s
      (Multiplicative.ofAdd (k : ZMod (d.modulus ^ s)),
        powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm r))) hmul
  simp_rw [hinner]
  have hcomm : ((PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun r =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w =>
        unitsEquivS d s
          (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)),
            powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm r))) =
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).bind fun w =>
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun r =>
          unitsEquivS d s
            (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)),
              powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm r)) := by
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hcomm]
  have hrelabel (w : ZMod (d.modulus ^ (s - (j + 1)))) :
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map (fun r =>
          unitsEquivS d s
            (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)),
              powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm r))) =
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
          unitsEquivS d s
            (Multiplicative.ofAdd ((w.val * d.modulus ^ (j + 1) : ℕ) : ZMod (d.modulus ^ s)),
              u) := by
    let e := ((powUnitEquiv d (s - 1)).symm.trans (powUnitEquiv d j)).toEquiv
    conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    rfl
  simp_rw [hrelabel]
  rfl

/-- In the random DCR world, `liftStep d s j y w` with uniform `w` has the exact law
`hybridUnitPMF d s j`. -/
private theorem bind_dcrRandom_liftStep (d : Desc) {s j : ℕ} (hj : j < s) :
    ((PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ).bind fun y =>
      (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).map fun w => liftStep d s j y w) =
      hybridUnitPMF d s j := by
  have : NeZero (d.modulus ^ (s - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  have : NeZero (d.modulus ^ (s - (j + 1) + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let e1 : ZMod d.modulus × (ZMod d.modulus)ˣ ≃ (ZMod (d.modulus ^ 2))ˣ :=
    (Equiv.prodCongr Multiplicative.ofAdd (Equiv.refl _)).trans
      (Paillier.unitsEquiv d.modulus d.coprime_totient).toEquiv
  rw [← Probability.PMF.uniformOfFintype_map_equiv e1, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.bind_bind, ← PMF.bind_pure_comp, Function.comp_def, PMF.pure_bind]
  have hinner (a₀ : ZMod d.modulus) (b₁ : (ZMod d.modulus)ˣ) :
      ((PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).bind fun w =>
          PMF.pure (liftStep d s j (e1 (a₀, b₁)) w)) =
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).bind fun w =>
          PMF.pure (unitsEquivS d s
            (Multiplicative.ofAdd (((a₀.val + d.modulus * w.val) * d.modulus ^ j : ℕ) :
              ZMod (d.modulus ^ s)),
              powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm b₁))) := by
    have hp1 : (Paillier.unitsEquiv d.modulus d.coprime_totient).symm (e1 (a₀, b₁)) =
        (Multiplicative.ofAdd a₀, b₁) := by
      simp [e1]
    set q : ZMod (d.modulus ^ (s - (j + 1))) :=
      (((Multiplicative.toAdd ((unitsEquivS d s).symm
        (liftMod2 d s (e1 (a₀, b₁)))).1).val / d.modulus : ℕ) :
        ZMod (d.modulus ^ (s - (j + 1))))
    conv_rhs =>
      rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.addLeft q), PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun w => ?_)
    rw [liftStep_eq_unitsEquivS d hj (e1 (a₀, b₁)) w]
    simp only [hp1, toAdd_ofAdd, Function.comp_apply, Equiv.coe_addLeft]
    rfl
  simp_rw [hinner]
  have hstep1 : ((PMF.uniformOfFintype (ZMod d.modulus)).bind fun a₀ =>
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun b₁ =>
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).bind fun w =>
          PMF.pure (unitsEquivS d s
            (Multiplicative.ofAdd (((a₀.val + d.modulus * w.val) * d.modulus ^ j : ℕ) :
              ZMod (d.modulus ^ s)),
              powUnitEquiv d j ((powUnitEquiv d (s - 1)).symm b₁)))) =
      (PMF.uniformOfFintype (ZMod d.modulus)).bind fun a₀ =>
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s - (j + 1))))).bind fun w =>
          (PMF.uniformOfFintype (ZMod d.modulus)ˣ).map fun u =>
            unitsEquivS d s
              (Multiplicative.ofAdd (((a₀.val + d.modulus * w.val) * d.modulus ^ j : ℕ) :
                ZMod (d.modulus ^ s)), u) := by
    refine congrArg (PMF.bind _) (funext fun a₀ => ?_)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun w => ?_)
    let e := ((powUnitEquiv d (s - 1)).symm.trans (powUnitEquiv d j)).toEquiv
    conv_rhs =>
      rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [hstep1, hybridUnitPMF_eq d (k := s - (j + 1) + 1) (by omega)]
  rw [← Probability.PMF.uniformOfFintype_map_equiv (digitPackEquiv d.modulus (s - (j + 1))),
    PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a₀ => ?_)
  simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun w => ?_)
  have hlt : a₀.val + d.modulus * w.val < d.modulus ^ (s - (j + 1) + 1) := by
    have h1 : a₀.val < d.modulus := ZMod.val_lt a₀
    have h2 : w.val + 1 ≤ d.modulus ^ (s - (j + 1)) := ZMod.val_lt w
    rw [pow_succ']
    nlinarith
  have hval : (digitPackEquiv d.modulus (s - (j + 1)) (a₀, w)).val =
      a₀.val + d.modulus * w.val := by
    change ((a₀.val + d.modulus * w.val : ℕ) : ZMod (d.modulus ^ (s - (j + 1) + 1))).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [hval]

/-- Replacing `sampleModNat (n + |K|) K` by exact uniform `ZMod K` changes the advantage of any
continuation by at most `1 / 2 ^ n`. -/
private theorem advantage_sampleModNat_zmod_le (K n : ℕ) [NeZero K] (f : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat K).length) K)).bind f)
      ((PMF.uniformOfFintype (ZMod K)).bind fun w => f w.val) ≤
      1 / 2 ^ n := by
  have h1 := Game.advantage_bind_sampleModNat_fin_le (n + (encNat K).length) K f
  rw [Probability.PMF.uniformOfFintype_fin_bind] at h1
  refine h1.trans ?_
  rw [encNat_apply, Nat.size_eq_bits_len, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, pow_add, mul_comm ((2 : ℝ≥0) ^ n)]
  gcongr
  exact_mod_cast (Nat.lt_size_self K).le

/-- The `j`-th hybrid game over `setup` at fixed expansion value `s₀`. -/
private noncomputable def hybridGame (setup : ℕ → PMF Desc) (s₀ : ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n j : ℕ) : Game :=
  (setup n).bind fun d =>
    (hybridUnitPMF d s₀ j).bind fun u =>
      ProbComp.eval (D n (d.modulus, (u : ZMod (d.modulus ^ (s₀ + 1))).val))

private theorem hybridGame_zero (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) :
    hybridGame setup (s n) D n 0 = sDcrWordRandomGame setup s D n := by
  simp only [hybridGame, sDcrWordRandomGame, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  exact congrArg (PMF.bind _) (funext fun d => by rw [hybridUnitPMF_zero])

private theorem hybridGame_self (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) :
    hybridGame setup (s n) D n (s n) = sDcrWordRealGame setup s D n := by
  simp only [hybridGame, sDcrWordRealGame, Game.withSetup, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  rw [hybridUnitPMF_self, PMF.bind_map]
  rfl

/-- Shared world-comparison helper for `sdcrToDcr`: given any per-modulus unit law `unitLaw d`
whose lifted distribution under `liftStep d (s n) j` equals `hybridUnitPMF d (s n) (j + shift)`,
running `sdcrToDcr s D` on `unitLaw` is within `1 / 2 ^ n` of averaging `hybridGame ... (j + shift)`
over `sampleUniformInterval (s n) n`. -/
private theorem advantage_dcrWorld_sdcrToDcr_le (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n shift : ℕ)
    (unitLaw : (d : Desc) → PMF (ZMod (d.modulus ^ 2))ˣ)
    (hlift : ∀ (d : Desc) {j : ℕ}, j < s n →
      ((unitLaw d).bind fun y =>
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s n - (j + 1))))).map fun w =>
          liftStep d (s n) j y w) =
        hybridUnitPMF d (s n) (j + shift)) :
    Game.advantage
      ((setup n).bind fun d => (unitLaw d).bind fun y =>
        ProbComp.eval (sdcrToDcr s D n (d.modulus, (y : ZMod (d.modulus ^ 2)).val)))
      ((ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => hybridGame setup (s n) D n (j + shift)) ≤
      1 / 2 ^ n := by
  have hcomm : ((setup n).bind fun d => (unitLaw d).bind fun y =>
        ProbComp.eval (sdcrToDcr s D n (d.modulus, (y : ZMod (d.modulus ^ 2)).val))) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        if j?.isSome then
          let j := j?.getD 0
          (setup n).bind fun d =>
            (ProbComp.eval (ProbComp.sampleModNat
              (n + (encNat (d.modulus ^ (s n - (j + 1)))).length)
              (d.modulus ^ (s n - (j + 1))))).bind fun w =>
              (unitLaw d).bind fun y =>
                ProbComp.eval (D n (d.modulus,
                  powMod (d.modulus ^ (s n + 1)) (y : ZMod (d.modulus ^ 2)).val (d.modulus ^ j) *
                    powMod (d.modulus ^ (s n + 1)) (1 + d.modulus) (w * d.modulus ^ (j + 1)) %
                      d.modulus ^ (s n + 1)))
        else
          PMF.pure false := by
    have hinner (d : Desc) :
        ((unitLaw d).bind fun y =>
          ProbComp.eval (sdcrToDcr s D n (d.modulus, (y : ZMod (d.modulus ^ 2)).val))) =
        (ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
          if j?.isSome then
            let j := j?.getD 0
            (ProbComp.eval (ProbComp.sampleModNat
              (n + (encNat (d.modulus ^ (s n - (j + 1)))).length)
              (d.modulus ^ (s n - (j + 1))))).bind fun w =>
              (unitLaw d).bind fun y =>
                ProbComp.eval (D n (d.modulus,
                  powMod (d.modulus ^ (s n + 1)) (y : ZMod (d.modulus ^ 2)).val (d.modulus ^ j) *
                    powMod (d.modulus ^ (s n + 1)) (1 + d.modulus) (w * d.modulus ^ (j + 1)) %
                      d.modulus ^ (s n + 1)))
          else
            PMF.pure false := by
      unfold sdcrToDcr
      simp only [ProbComp.eval_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun j? => ?_)
      cases j? with
      | none => simp [PMF.bind_const]
      | some j =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, ProbComp.eval_bind]
        rw [PMF.bind_comm]
    simp_rw [hinner]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun j? => ?_)
    cases j? with
    | none => simp [PMF.bind_const]
    | some j => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
  rw [hcomm]
  refine Game.advantage_bind_le_of_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp
  | some j =>
    have hj : j < s n := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, Option.elim_some, hybridGame]
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    have : NeZero (d.modulus ^ (s n - (j + 1))) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
    rw [← hlift d hj, PMF.bind_bind]
    have hrew : ((unitLaw d).bind fun y =>
        ((PMF.uniformOfFintype (ZMod (d.modulus ^ (s n - (j + 1))))).map
          (fun w => liftStep d (s n) j y w)).bind fun u =>
          ProbComp.eval (D n (d.modulus, (u : ZMod (d.modulus ^ (s n + 1))).val))) =
        (PMF.uniformOfFintype (ZMod (d.modulus ^ (s n - (j + 1))))).bind fun w =>
          (unitLaw d).bind fun y =>
            ProbComp.eval (D n (d.modulus,
              powMod (d.modulus ^ (s n + 1)) (y : ZMod (d.modulus ^ 2)).val (d.modulus ^ j) *
                powMod (d.modulus ^ (s n + 1)) (1 + d.modulus) (w.val * d.modulus ^ (j + 1)) %
                  d.modulus ^ (s n + 1))) := by
      simp_rw [PMF.bind_map, Function.comp_def, ← sdcrToDcr_arith_eq_liftStep]
      exact PMF.bind_comm _ _ _
    rw [hrew]
    exact advantage_sampleModNat_zmod_le (d.modulus ^ (s n - (j + 1))) n _

private theorem advantage_four_nnreal {g0 g1 gReal gRand : Game} {e : ℝ≥0}
    (h0 : Game.advantage gRand g0 ≤ e) (h1 : Game.advantage gReal g1 ≤ e) :
    Game.advantage g0 g1 ≤ Game.advantage gReal gRand + 2 * e := by
  have ht1 := Game.advantage_triangle g0 gRand g1
  have ht2 := Game.advantage_triangle gRand gReal g1
  rw [Game.advantage_comm g0 gRand] at ht1
  rw [Game.advantage_comm gRand gReal] at ht2
  calc Game.advantage g0 g1
      ≤ Game.advantage gRand g0 + (Game.advantage gReal gRand + Game.advantage gReal g1) :=
        ht1.trans (add_le_add le_rfl ht2)
    _ ≤ e + (Game.advantage gReal gRand + e) := add_le_add h0 (add_le_add le_rfl h1)
    _ = Game.advantage gReal gRand + 2 * e := by ring

/-- Concrete hybrid bound reducing word-level generalized `s`-DCR to standard `DCR`:
the `s`-DCR advantage of `D` at parameter `n` is at most `s n` times the standard DCR advantage of
`sdcrToDcr s D`, plus `(2 * s n + 1) / 2 ^ n`. -/
theorem advantage_sDcrWord_le_dcr (setup : ℕ → PMF Desc) (s : ℕ → ℕ)
    (D : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) :
    Game.advantage (sDcrWordRealGame setup s D n) (sDcrWordRandomGame setup s D n) ≤
      (s n : ℝ≥0) * Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
        (dcrRandomGame setup (sdcrToDcr s D) n) +
      (2 * s n + 1 : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm, ← hybridGame_zero setup s D n, ← hybridGame_self setup s D n]
  have hhyb := Game.advantage_hybrid_interval_le (s n) n (hybridGame setup (s n) D n)
  have h0 : Game.advantage (dcrRandomGame setup (sdcrToDcr s D) n)
      ((ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (hybridGame setup (s n) D n)) ≤ 1 / 2 ^ n := by
    have h := advantage_dcrWorld_sdcrToDcr_le setup s D n 0
      (fun d => PMF.uniformOfFintype (ZMod (d.modulus ^ 2))ˣ)
      (fun d _ hj => by simpa only [Nat.add_zero] using bind_dcrRandom_liftStep d hj)
    simpa only [dcrRandomGame, Game.withSetup, dcrRandomExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform, Nat.add_zero] using h
  have h1 : Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
      ((ProbComp.eval (ProbComp.sampleUniformInterval (s n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => hybridGame setup (s n) D n (j + 1)) ≤ 1 / 2 ^ n := by
    have h := advantage_dcrWorld_sdcrToDcr_le setup s D n 1 dcrRealUnitPMF
      (fun d _ hj => bind_dcrReal_liftStep d hj)
    simpa only [dcrRealGame, Game.withSetup, dcrRealExperiment, dcrRealUnitPMF, PMF.bind_map,
      Function.comp_def, ProbComp.eval_bind, ProbComp.eval_uniform] using h
  have havg := advantage_four_nnreal h0 h1
  refine hhyb.trans ?_
  calc (s n : ℝ≥0) * Game.advantage _ _ + ((2 : ℝ≥0) ^ n)⁻¹
      ≤ (s n : ℝ≥0) * (Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
          (dcrRandomGame setup (sdcrToDcr s D) n) + 2 * (1 / 2 ^ n)) + ((2 : ℝ≥0) ^ n)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left havg zero_le) le_rfl
    _ = (s n : ℝ≥0) * Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
          (dcrRandomGame setup (sdcrToDcr s D) n) + (2 * s n + 1 : ℝ≥0) / 2 ^ n := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- **Standard `DCR` implies generalized `s`-DCR** (after Damgård and Jurik, PKC 2001): for every
polynomial-time unary expansion schedule `s : ℕ → ℕ`, if `DCR setup` holds, then `sDcrWordRealGame`
and `sDcrWordRandomGame` are indistinguishable against all uniform strict-PPT distinguishers. -/
theorem DCR.indistinguishable_sDcrWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) {setup : ℕ → PMF Desc} (hDCR : DCR setup) :
    Game.Indistinguishable (sDcrWordRealGame setup s) (sDcrWordRandomGame setup s)
      (fun D => IsPPTOn encModulusChallengeInput encBool (fun x => D x.1 x.2)) := by
  intro D hD
  have hpoly : PolynomiallyBounded s := by
    have h := hs.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at h
    exact h.polynomiallyBounded
  have hbase := hDCR (sdcrToDcr s D) (isPPTOn_sdcrToDcr hs hD)
  have hterm1 : Negligible fun n => (s n : ℝ≥0) *
      Game.advantage (dcrRealGame setup (sdcrToDcr s D) n)
        (dcrRandomGame setup (sdcrToDcr s D) n) :=
    hbase.polynomiallyBounded_mul hpoly
  have hpoly2 : PolynomiallyBounded fun n => 2 * s n + 1 :=
    (PolynomiallyBounded.const 2 |>.mul hpoly).add (PolynomiallyBounded.const 1)
  have hterm2 : Negligible fun n => (2 * s n + 1 : ℝ≥0) / 2 ^ n := by
    have hinv : Negligible fun n => ((2 : ℝ≥0) ^ n)⁻¹ := by
      simpa only [one_div] using negligible_one_div_two_pow
    simpa only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      hinv.polynomiallyBounded_mul hpoly2
  exact negligible_of_le (hterm1.add hterm2) (advantage_sDcrWord_le_dcr setup s D)

end SDcrToDcr

/-! ### Link to the typed fixed-modulus reduction `djCpaToSDcr` -/

private theorem powMod_mul_val_eq (N s : ℕ) [NeZero N] (m : ℕ) (r : (ZMod (N ^ (s + 1)))ˣ) :
    powMod (N ^ (s + 1)) (1 + N) m * (r : ZMod (N ^ (s + 1))).val % N ^ (s + 1) =
      ((oneAddPowHom N s (.ofAdd (m : ZMod (N ^ s))) * r :
        (ZMod (N ^ (s + 1)))ˣ) : ZMod (N ^ (s + 1))).val := by
  have : NeZero (N ^ s) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  rw [← ZMod.val_natCast]
  congr 1
  simp only [powMod_of_ne_zero (NeZero.ne (N ^ (s + 1))), ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, Units.val_mul,
    coe_oneAddPowHom, toAdd_ofAdd, ZMod.val_natCast]
  congr 1
  exact pow_eq_pow_mod m (one_add_pow_pow_eq_one N s)

private theorem powMod_mul_val_pow_eq_ciphertext (N s : ℕ) [NeZero N] (m : ℕ)
    (u : (ZMod (N ^ (s + 1)))ˣ) :
    powMod (N ^ (s + 1)) (1 + N) m *
        ((u ^ (N ^ s) : (ZMod (N ^ (s + 1)))ˣ) : ZMod (N ^ (s + 1))).val % N ^ (s + 1) =
      ciphertext N s m (unitOrOne N
        ((ZMod.unitsMap (dvd_pow_self N (Nat.succ_ne_zero s)) u : ZMod N)).val) := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have hM : N ^ (s + 1) ≠ 0 := NeZero.ne _
  rw [unitOrOne_val_coe_unit]
  refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hM)) ?_
  · rw [natCast_ciphertext (NeZero.ne N) s m, ← coe_liftUnitS N s, ← Units.val_pow_eq_pow_val,
      ← powSelfHomS_apply, powSelfHomS_unitsMap]
    simp only [powMod_of_ne_zero hM, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  · unfold ciphertext
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hM)

/-- The word adversary at parameter `n` viewed as a fixed-modulus `DjCpaAdversary` at modulus `N`
and expansion schedule `s`, running `adversary.restrict (validMessages s)` so inadmissible message
pairs return `false`. -/
private noncomputable def typedAdversary (s : ℕ → ℕ) (adversary : AdversaryOf ℕ) (n N : ℕ) :
    DjCpaAdversary (fun _ => N) s (List Bool) where
  choose k := (fun choice : ChoiceOut ℕ =>
      ⟨((ChoiceOut.msg₀ choice : ℕ) : ZMod (N ^ s k)),
       ((ChoiceOut.msg₁ choice : ℕ) : ZMod (N ^ s k)),
       ChoiceOut.state choice⟩) <$>
    (adversary.restrict (validMessages s)).choose n (encNat N)
  guess _ state c := (adversary.restrict (validMessages s)).guess n state (encNat c.val)

/-- **The certified distinguisher runs the typed reduction.** On every positive modulus `N` and
least representative of any unit `y : (ZMod (N ^ (s n + 1)))ˣ`, the word distinguisher
`sdcrDistinguisher s adversary bit n` is, as a program, `djCpaToSDcr (fun _ => N) s bit` on
`typedAdversary s adversary n N`. -/
private theorem sdcrDistinguisher_eq_djCpaToSDcr (s : ℕ → ℕ) (adversary : AdversaryOf ℕ)
    (bit : Bool) (n N : ℕ) [NeZero N] (y : (ZMod (N ^ (s n + 1)))ˣ) :
    sdcrDistinguisher s adversary bit n (N, (y : ZMod (N ^ (s n + 1))).val) =
      djCpaToSDcr (fun _ => N) s bit (typedAdversary s adversary n N) n y := by
  simp only [sdcrDistinguisher, djCpaToSDcr, typedAdversary, AdversaryOf.restrict,
    map_bind, map_pure, bind_assoc, pure_bind, ChoiceOut.state_mk, ChoiceOut.msg₀_mk,
    ChoiceOut.msg₁_mk, List.headD_cons, List.tail_cons]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : validMessages s n (encNat N) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
  · cases bit <;> simp only [hv, ↓reduceIte, Bool.false_eq_true, Bool.cond_false, Bool.cond_true,
      powMod_mul_val_eq]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-! ### IND-CPA hops and asymptotic security under `DCR` -/

private theorem advantage_encrypt_sDcrReal_le (d : Desc) (s n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (adversary : AdversaryOf ℕ) (state : List Bool)
    (m : ℕ) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        fun r => ProbComp.eval (adversary.guess n state
          (encNat (ciphertext d.modulus s m (unitOrOne d.modulus r)))))
      ((PMF.uniformOfFintype (ZMod (d.modulus ^ (s + 1)))ˣ).bind fun u =>
        ProbComp.eval (adversary.guess n state
          (encNat (powMod (d.modulus ^ (s + 1)) (1 + d.modulus) m *
            ((u ^ (d.modulus ^ s) : (ZMod (d.modulus ^ (s + 1)))ˣ) :
              ZMod (d.modulus ^ (s + 1))).val % d.modulus ^ (s + 1))))) ≤
      5 / 2 ^ n := by
  have : NeZero (d.modulus ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  let K : ℕ → Game := fun x => ProbComp.eval (adversary.guess n state
    (encNat (ciphertext d.modulus s m (unitOrOne d.modulus x))))
  convert Game.advantage_sampleModNat_units_le
    d.property.prime_fst d.property.prime_snd d.property.fst_ne_snd
    hsize.1 hsize.2 K using 2
  rw [← Probability.PMF.uniformOfFintype_map_monoidHom
    (ZMod.unitsMap (dvd_pow_self d.modulus (Nat.succ_ne_zero s))) (ZMod.unitsMap_surjective _),
    PMF.bind_map]
  exact congrArg _ (funext fun u => by
    simp only [Function.comp_apply, K, powMod_mul_val_pow_eq_ciphertext])

private theorem sDcrWordRandomGame_sdcrDistinguisher_false_eq_true (setup : ℕ → PMF Desc)
    (s : ℕ → ℕ) (adversary : AdversaryOf ℕ) (n : ℕ) :
    sDcrWordRandomGame setup s (sdcrDistinguisher s adversary false) n =
      sDcrWordRandomGame setup s (sdcrDistinguisher s adversary true) n := by
  simp only [sDcrWordRandomGame, Game.withSetup, sdcrDistinguisher_eq_djCpaToSDcr]
  exact congrArg _ (funext fun d =>
    eval_sDcrRandomGame_djCpaToSDcr (fun _ => d.modulus) s
      (typedAdversary s adversary n d.modulus) n)

private theorem advantage_publicKeyGameOn_sDcrWordRealGame_le {setup : ℕ → PMF Desc}
    {s : ℕ → ℕ} {n : ℕ}
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) (bit : Bool) :
    Game.advantage
      (publicKeyGameOn (validMessages s) ((setup n).map fun d => encNat d.modulus)
        (encrypt s) adversary bit n)
      (sDcrWordRealGame setup s (sdcrDistinguisher s adversary bit) n) ≤ 5 / 2 ^ n := by
  simp only [publicKeyGameOn, encrypt, sDcrWordRealGame, Game.withSetup, sdcrDistinguisher,
    ProbComp.eval_uniform, pmf_norm, apply_ite ProbComp.eval, ofBits_encNat,
    ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, ChoiceOut.state]
  peel_binds d choice
  by_cases hv : validMessages s n (encNat d.modulus) choice.fst.fst choice.fst.snd = true
  · simp only [hv, ↓reduceIte]
    exact advantage_encrypt_sDcrReal_le d (s n) n (hsize d d_mem) adversary choice.snd _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const, Game.advantage_self, zero_le]

/-- Concrete CPA-to-`s`-DCR transfer for any key generator whose public-key marginal is within `ε`
statistical distance (`CloseTo`) of `(setup n).map (fun d => encNat d.modulus)`, where all
`setup n` primes have at least `n` bits. -/
theorem advantage_gameOn_le_sDcrWord_of_closeTo
    {s : ℕ → ℕ} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {n : ℕ} {ε : ℝ≥0}
    (hclose : CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) ε)
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : AdversaryOf ℕ) :
    Encryption.advantage (gameOn (validMessages s) keyGen (encrypt s) adversary) n ≤
      Game.advantage (sDcrWordRealGame setup s (sdcrDistinguisher s adversary false) n)
        (sDcrWordRandomGame setup s (sdcrDistinguisher s adversary false) n) +
      Game.advantage (sDcrWordRealGame setup s (sdcrDistinguisher s adversary true) n)
        (sDcrWordRandomGame setup s (sdcrDistinguisher s adversary true) n) +
      (2 * ε + 10 / 2 ^ n) := by
  have hclose_hop (bit : Bool) :
      Game.advantage (ProbComp.eval (gameOn (validMessages s) keyGen (encrypt s) adversary bit n))
        (publicKeyGameOn (validMessages s) ((setup n).map fun d => encNat d.modulus)
          (encrypt s) adversary bit n) ≤ ε := by
    rw [eval_gameOn_eq_publicKeyGameOn]
    simp only [publicKeyGameOn, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    exact Game.advantage_bind_le_of_closeTo hclose _
  game_trans using [hclose_hop false,
    advantage_publicKeyGameOn_sDcrWordRealGame_le (s := s) hsize adversary false, le_rfl,
    sDcrWordRandomGame_sdcrDistinguisher_false_eq_true setup s adversary n, le_rfl,
    advantage_publicKeyGameOn_sDcrWordRealGame_le (s := s) hsize adversary true, hclose_hop true]

/-- **Step toward Damgård–Jurik IND-CPA security under `DCR` via `CloseTo`** (after Damgård and
Jurik, PKC 2001): for every polynomial-time unary expansion schedule `s : ℕ → ℕ`, if a key
generator's public-key marginal is within negligible statistical distance (`CloseTo`) of a
balanced-modulus law `setup` whose primes have at least `n` bits, and standard `DCR` holds relative
to `setup`, then `(keyGen, encrypt s)` satisfies `Encryption.INDCPAOn (validMessages s) encNat`. -/
theorem DCR.indcpaOn_of_closeTo
    {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {setup : ℕ → PMF Desc} {ε : ℕ → ℝ≥0}
    (hclose : ∀ n, CloseTo ((ProbComp.eval (keyGen n)).map Prod.fst)
      ((setup n).map fun d => encNat d.modulus) (ε n))
    (hneg : Negligible ε)
    (hsize : ∀ n, ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR setup) :
    INDCPAOn (validMessages s) encNat keyGen (encrypt s) := by
  have hsDCR := DCR.indistinguishable_sDcrWord hs hDCR
  intro adversary hA
  have hD (bit : Bool) :=
    hsDCR (sdcrDistinguisher s adversary bit) (isPPTOn_sdcrDistinguisher hs hA bit)
  negligible using fun n =>
    advantage_gameOn_le_sDcrWord_of_closeTo (hclose n) (hsize n) adversary

/-- **Damgård–Jurik encryption is IND-CPA secure under standard `DCR`** (after Damgård and Jurik,
PKC 2001): for every polynomial-time unary expansion schedule `s : ℕ → ℕ` (including every constant
`s₀ : ℕ` via `ComputableInPolyTime.const s₀`) and every balanced-modulus generator `gen` whose
primes have at least `n` bits (`hsize`), if `DCR` holds relative to `gen`, then
`(Paillier.keyGen gen, encrypt s)` satisfies `Encryption.INDCPAOn (validMessages s) encNat`. -/
theorem DCR.indcpaOn_damgardJurik
    {s : ℕ → ℕ} (hs : ComputableInPolyTime s encUnary encUnary)
    {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages s) encNat (Paillier.keyGen gen) (encrypt s) :=
  DCR.indcpaOn_of_closeTo hs (fun n => by
    have hpk : (ProbComp.eval (Paillier.keyGen gen n)).map Prod.fst =
        (ProbComp.eval (gen n)).map fun d => encNat d.modulus := by
      simp only [Paillier.keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact PMF.bind_pure_comp _ _
    rw [hpk]
    exact CloseTo.refl _) negligible_zero hsize hDCR

/-! ### Checked boundary and instantiation witnesses -/

/-- Boundary check for `validMessages` at `N = 35 = 5 * 7`, `s = 2` (`N ^ 2 = 1225`): messages
strictly below `1225` are admitted, while `1225` itself is rejected. -/
private example :
    validMessages (fun _ => 2) 0 (encNat 35) 42 1224 = true ∧
    validMessages (fun _ => 2) 0 (encNat 35) 1225 0 = false := by
  simp [validMessages]

/-- Non-vacuity witness for `decrypt_encrypt` at balanced modulus `5 * 7 = 35` and `s = 2`:
`s = 2 < minFac 35 = 5` and `m = 42 < 35 ^ 2 = 1225`. -/
private example (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (encrypt (fun _ => 2) 0 (encNat 35) 42)).support) :
    decrypt 2 (encProd encNat encNat (35, 24)) ct = encNat 42 := by
  let d : Desc := ⟨(5, 7), ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  have hkeys : (encNat 35, encProd encNat encNat (35, 24)) ∈
      (ProbComp.eval (Paillier.keyGen (fun _ => pure d) 0)).support := by
    simp [Paillier.keyGen, d, Desc.modulus, Desc.totient, Desc.p, Desc.q]
  have hmf : 2 < (35 : ℕ).minFac := by
    have hp : (35 : ℕ).minFac.Prime := Nat.minFac_prime (by decide)
    have hd : (35 : ℕ).minFac ∣ 35 := Nat.minFac_dvd 35
    have h2 : (35 : ℕ).minFac ≠ 2 := fun h => by rw [h] at hd; revert hd; decide
    have hge := hp.two_le
    omega
  exact decrypt_encrypt (s := fun _ => 2) (gen := fun _ => pure d) hkeys
    (by simpa only [ofBits_encNat] using hmf) (by simp only [ofBits_encNat]; decide)
    (by simpa [ofBits_encNat] using hct)

/-- Fixed-constant specialization of `DCR.indcpaOn_damgardJurik` for any constant `s₀ : ℕ`. -/
private example (s₀ : ℕ) {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages fun _ => s₀) encNat (Paillier.keyGen gen) (encrypt fun _ => s₀) :=
  DCR.indcpaOn_damgardJurik (ComputableInPolyTime.const s₀) hsize hDCR

end Cslib.Crypto.DamgardJurik
