/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# The derandomizing language of the easy-witness lemma

The derandomization step of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002], and of its
quasi-polynomial form [Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, guesses a truth
table and runs a Merlin–Arthur verifier against all seeds of the Nisan–Wigderson generator of the
table. A `Cslib.Complexity.EasyWitness.TableDerandomizer` holds what differs between the regimes:
the words that are read (`domain`), the number of bits of the guessed tables and their check, the
length of Merlin's proofs, Arthur's test of a proof on a coin string, the size of the tests that
the generator fools, the number of coins, and the number of seed bits enumerated. On a word `w` in
the domain, the language `Cslib.Complexity.EasyWitness.TableDerandomizer.language` asks for a
certificate made of

* a proof `π` of `proofLen w` bits, and
* a truth table `T` of `2 ^ tableBits w` bits that passes `check w`,

such that, for a strict majority of the seeds `σ` of `seedBits w` bits, Arthur's test accepts `π` on
the output of the generator of `T` on `σ` (`Cslib.Complexity.seedDecider`). The verifier first
checks the table, then enumerates the seeds.

There are two instances: `Cslib.Complexity.EasyWitness.derandomizer` checks the table with the
verifier of a language in `NE` and runs an exponential-time Merlin–Arthur verifier;
`Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` checks it with the verifier of a language in
`NQuasiP` and runs a quasi-polynomial protocol with advice.

This file defines the language, shows that its pieces are computable in polynomial time and
bounds the running time of its verifier.

## Main definitions

* `Cslib.Complexity.EasyWitness.TableDerandomizer`: the data of a derandomizing language.
* `Cslib.Complexity.EasyWitness.TableDerandomizer.language`: the language, with its verifier
  `Cslib.Complexity.EasyWitness.TableDerandomizer.accepts`.

## Main results

* `Cslib.Complexity.EasyWitness.TableDerandomizer.exists_computableInO_accepts`: the verifier
  runs in polynomial time plus `2 ^ O(seedBits)` times a polynomial, plus the time of the check.
* `Cslib.Complexity.EasyWitness.TableDerandomizer.exists_computableInO_check`: the check against a
  verifier runs in polynomial time plus the time of the verifier.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson

public section

namespace Cslib.Complexity.EasyWitness

/-- The encoding of a word and a certificate. -/
abbrev encWordCert : (List Bool × List Bool) ↪ List Bool := encProd encBits encBits

/-- The length of the encoding of a word and a certificate. -/
theorem length_encWordCert (w c : List Bool) :
    (encWordCert (w, c)).length = 2 * w.length + 1 + c.length := by
  simp only [encWordCert, length_encProd, encBits_apply]

/-- **The data of a derandomizing language.** Each field is read on the word `w` of the
language. -/
structure TableDerandomizer where
  /-- Whether the language may contain the word. -/
  domain : List Bool → Bool
  /-- The number of bits of the inputs of the guessed truth tables. -/
  tableBits : List Bool → ℕ
  /-- The check of a guessed truth table. -/
  check : List Bool → List Bool → Bool
  /-- The length of Merlin's proof. -/
  proofLen : List Bool → ℕ
  /-- Arthur's test on a proof and a coin string. -/
  test : List Bool → List Bool → List Bool → Bool
  /-- The number of gates of the tests that the generator has to fool. -/
  testSize : List Bool → ℕ
  /-- The number of coins of Arthur's test. -/
  coinLen : List Bool → ℕ
  /-- The number of seed bits enumerated. -/
  seedBits : List Bool → ℕ

namespace TableDerandomizer

variable (A : TableDerandomizer)

/-- The length of a certificate: a proof of `proofLen w` bits and a table of `2 ^ tableBits w`
bits on the words in the domain, and zero on the other words. -/
@[expose] def certLength (w : List Bool) : ℕ :=
  if A.domain w then A.proofLen w + 2 ^ A.tableBits w else 0

/-- The table in a certificate: the bits after the proof. -/
@[expose] def table (w c : List Bool) : List Bool := c.drop (A.proofLen w)

/-- Arthur's test on the proof in the certificate `c` and the coin string `r`. -/
@[expose] def arthurOnCert (w c r : List Bool) : Bool := A.test w (c.take (A.proofLen w)) r

/-- The generator of the table in the certificate `c`. -/
@[expose] def generator (w c σ : List Bool) : List Bool :=
  tableGeneratorList (A.testSize w) (A.coinLen w) (A.table w c) σ

/-- **The verifier of the derandomizing language.** On a word in the domain and a certificate
whose table passes the check, a strict majority of the `2 ^ seedBits w` seeds give an accepted run
of Arthur's test on the output of the generator of the table. -/
@[expose] def accepts (w c : List Bool) : Bool :=
  if A.domain w && A.check w (A.table w c) then
    seedDecider (Function.uncurry (Function.uncurry A.arthurOnCert))
      (Function.uncurry A.generator) (fun a => A.seedBits a.1) (w, c)
  else false

/-- **The derandomizing language**: the words with a certificate of length `certLength` that the
verifier accepts. -/
@[expose] def language : Set (List Bool) :=
  {w | ∃ c : List Bool, c.length = A.certLength w ∧ A.accepts w c = true}

/-- A certificate of the right length carries a table of `2 ^ tableBits` bits. -/
theorem length_table {w c : List Bool} (hok : A.domain w = true)
    (hc : c.length = A.certLength w) : (A.table w c).length = 2 ^ A.tableBits w := by
  unfold certLength at hc
  simp only [hok, ↓reduceIte] at hc
  unfold table
  rw [List.length_drop, hc, Nat.add_sub_cancel_left]

/-! ### Polynomial time -/

/-- The length of a certificate is computable in polynomial time, in binary, when the domain is,
the proof length is (in binary) and the number of table bits is (in unary). -/
theorem computableInPolyTime_certLength (hok : ComputableInPolyTime A.domain encBits encBool)
    (hp : ComputableInPolyTime A.proofLen encBits encNat)
    (hb : ComputableInPolyTime A.tableBits encBits encUnary) :
    ComputableInPolyTime A.certLength encBits encNat :=
  ComputableInPolyTime.ite' hok
    (ComputableInPolyTime.binary_add' hp (ComputableInPolyTime.binary_two_pow.comp hb))
    (ComputableInPolyTime.const 0)

/-- **The table in a certificate is computable in polynomial time** when the proof length is, in
binary. -/
theorem computableInPolyTime_table (hp : ComputableInPolyTime A.proofLen encBits encNat) :
    ComputableInPolyTime (fun a : List Bool × List Bool => A.table a.1 a.2) encWordCert
      encBits := by
  have hc : ComputableInPolyTime (fun a : List Bool × List Bool => a.2) encWordCert encBits :=
    ComputableInPolyTime.snd _ _
  have h := ComputableInPolyTime.bitsDropWithInput hc
    (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp hc)
      (hp.comp (ComputableInPolyTime.fst _ _)))
  have heq : (fun a : List Bool × List Bool => A.table a.1 a.2) =
      fun a => a.2.drop (min a.2.length (A.proofLen a.1)) := by
    funext a
    rw [table, List.drop_eq_drop_min, min_comm]
  rw [heq]
  exact h

/-- **Arthur's test is computable in polynomial time** in the word, the certificate and the coin
string, when the proof length is (in binary) and the test is. -/
theorem computableInPolyTime_arthurOnCert (hp : ComputableInPolyTime A.proofLen encBits encNat)
    (htest : ComputableInPolyTime (fun a : List Bool × List Bool × List Bool =>
      A.test a.1 a.2.1 a.2.2) (encProd encBits (encProd encBits encBits)) encBool) :
    ComputableInPolyTime
      (fun a : (List Bool × List Bool) × List Bool => A.arthurOnCert a.1.1 a.1.2 a.2)
      (encProd encWordCert encBits) encBool := by
  have hw : ComputableInPolyTime (fun a : (List Bool × List Bool) × List Bool => a.1.1)
      (encProd encWordCert encBits) encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun a : (List Bool × List Bool) × List Bool => a.1.2)
      (encProd encWordCert encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have htake := ComputableInPolyTime.bitsTakeWithInput hc
    (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp hc)
      (hp.comp hw))
  have h := htest.comp (hw.prod (htake.prod (ComputableInPolyTime.snd _ _)))
  have heq : (fun a : (List Bool × List Bool) × List Bool => A.arthurOnCert a.1.1 a.1.2 a.2) =
      fun a => A.test a.1.1 (a.1.2.take (min a.1.2.length (A.proofLen a.1.1))) a.2 := by
    funext a
    rw [arthurOnCert, List.take_eq_take_min, min_comm]
  rw [heq]
  exact h

/-- **The check against a verifier.** If the check of a table is a verifier `V` on the instance
`undelimit w` and the first `ℓ (undelimit w)` bits of the table, with `ℓ` computable in polynomial
time in binary and `V` computable within time `T`, then the check of the table in a certificate is
computable within time polynomial in the encoded input plus `T` on that instance and those bits. -/
theorem exists_computableInO_check {ℓ : List Bool → ℕ} {V : List Bool × List Bool → Bool}
    {T S : List Bool × List Bool → ℕ}
    (hcheck : ∀ w t, A.check w t = V (undelimit w, t.take (ℓ (undelimit w))))
    (hp : ComputableInPolyTime A.proofLen encBits encNat)
    (hℓ : ComputableInPolyTime ℓ encBits encNat)
    (hV : ComputableInO V (encProd encBits encBits) encBool T S) :
    ∃ (TG SG : List Bool × List Bool → ℕ) (C d : ℕ),
      ComputableInO (fun a : List Bool × List Bool => A.check a.1 (A.table a.1 a.2)) encWordCert
        encBool (fun a => TG a + T (undelimit a.1, (A.table a.1 a.2).take (ℓ (undelimit a.1))))
        (fun a => SG a + S (undelimit a.1, (A.table a.1 a.2).take (ℓ (undelimit a.1)))) ∧
      ∀ a, TG a ≤ C * ((encWordCert a).length + 1) ^ d := by
  have hx : ComputableInPolyTime (fun a : List Bool × List Bool => undelimit a.1) encWordCert
      encBits := ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.fst _ _)
  have htab := A.computableInPolyTime_table hp
  have htake := ComputableInPolyTime.bitsTakeWithInput htab
    (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp htab)
      (hℓ.comp hx))
  have htake' : ComputableInPolyTime (fun a : List Bool × List Bool =>
      (A.table a.1 a.2).take (ℓ (undelimit a.1))) encWordCert encBits := by
    have heq : (fun a : List Bool × List Bool => (A.table a.1 a.2).take (ℓ (undelimit a.1))) =
        fun a => (A.table a.1 a.2).take (min (A.table a.1 a.2).length (ℓ (undelimit a.1))) := by
      funext a
      rw [List.take_eq_take_min, min_comm]
    rw [heq]
    exact htake
  obtain ⟨TG, SG, hTG, -, hGO⟩ := (hx.prod htake').exists_computableInO
  obtain ⟨C, d, hTGle⟩ := hTG.exists_le
  have hfun : (fun a : List Bool × List Bool => A.check a.1 (A.table a.1 a.2)) =
      fun a => V (undelimit a.1, (A.table a.1 a.2).take (ℓ (undelimit a.1))) :=
    funext fun a => hcheck _ _
  rw [hfun]
  exact ⟨TG, SG, C, d, ComputableInO.comp hV hGO, hTGle⟩

/-! ### The running time of the verifier -/

/-- **The running time of the verifier.** If the domain, Arthur's test and the number of seed bits
are computable in polynomial time, the generator agrees on the words padded by `2 ^ seedBits` with
a polynomial-time map `gen'`, and the check of the table in a certificate is computable within time
`Tc`, then the verifier is computable within time polynomial in the encoded input plus, on the
words in the domain, `Tc` and `2 ^ O(seedBits)` times a polynomial. -/
theorem exists_computableInO_accepts {Tc Sc : List Bool × List Bool → ℕ}
    (hok : ComputableInPolyTime A.domain encBits encBool)
    (hcheck : ComputableInO (fun a : List Bool × List Bool => A.check a.1 (A.table a.1 a.2))
      encWordCert encBool Tc Sc)
    (harthur : ComputableInPolyTime
      (fun a : (List Bool × List Bool) × List Bool => A.arthurOnCert a.1.1 a.1.2 a.2)
      (encProd encWordCert encBits) encBool)
    (gen' : (List Bool × List Bool) × ℕ → List Bool → List Bool)
    (hgen : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool =>
      gen' r.1 r.2) (encProd (encProd encWordCert encUnary) encBits) encBits)
    (hgen' : ∀ (a : List Bool × List Bool) (z : List Bool), z.length = A.seedBits a.1 →
      gen' (a, 2 ^ A.seedBits a.1) z = A.generator a.1 a.2 z)
    (hseed : ComputableInPolyTime A.seedBits encBits encUnary) :
    ∃ (T S' : List Bool × List Bool → ℕ) (C d Cs Ds : ℕ),
      ComputableInO (fun a : List Bool × List Bool => A.accepts a.1 a.2) encWordCert encBool
        T S' ∧
      ∀ w c : List Bool, T (w, c) ≤ C * ((encWordCert (w, c)).length + 1) ^ d +
        if A.domain w = true then Tc (w, c) + Cs * 2 ^ (Ds * A.seedBits w) *
          ((encWordCert (w, c)).length + 1) ^ Ds else 0 := by
  have hw : ComputableInPolyTime (fun a : List Bool × List Bool => a.1) encWordCert encBits :=
    ComputableInPolyTime.fst _ _
  obtain ⟨TO, SO, hTO, -, hOO⟩ := (hok.comp hw).exists_computableInO
  obtain ⟨CO, dO, hTOle⟩ := hTO.exists_le
  have h0 : ComputableInPolyTime (fun _ : List Bool × List Bool => false) encWordCert encBool :=
    ComputableInPolyTime.const false
  obtain ⟨T0, S0, hT0, -, h0O⟩ := h0.exists_computableInO
  obtain ⟨C0, d0, hT0le⟩ := hT0.exists_le
  obtain ⟨Cs, Ds, hSD⟩ := exists_computableInO_seedDecider (α := List Bool × List Bool)
    (enc := encWordCert) (V := Function.uncurry (Function.uncurry A.arthurOnCert))
    (gen := Function.uncurry A.generator) (seed := fun a => A.seedBits a.1) gen' harthur hgen
    hgen' (hseed.comp hw)
  have hIte := ComputableInO.ite (ComputableInO.ite hOO hcheck h0O) hSD h0O
  have hacc : (fun a : List Bool × List Bool => A.accepts a.1 a.2) = fun a =>
      if (if A.domain a.1 = true then A.check a.1 (A.table a.1 a.2) else false) = true then
        seedDecider (Function.uncurry (Function.uncurry A.arthurOnCert))
          (Function.uncurry A.generator) (fun a => A.seedBits a.1) a
      else false := by
    funext a
    unfold accepts
    cases A.domain a.1 <;> rfl
  rw [hacc]
  refine ⟨_, _, CO + 2 * C0, max dO d0, Cs, Ds, hIte, fun w c => ?_⟩
  have h3 := hTOle (w, c)
  have h4 := hT0le (w, c)
  simp only [Function.comp_apply]
  generalize hX : (encWordCert (w, c)).length + 1 = X at h3 h4 ⊢
  have hX1 : 1 ≤ X := by omega
  have h1 : CO * X ^ dO ≤ CO * X ^ max dO d0 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (le_max_left _ _))
  have h2 : C0 * X ^ d0 ≤ C0 * X ^ max dO d0 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (le_max_right _ _))
  have h5 : (CO + 2 * C0) * X ^ max dO d0 =
      CO * X ^ max dO d0 + 2 * (C0 * X ^ max dO d0) := by ring
  by_cases hok' : A.domain w = true
  · by_cases hch : A.check w (A.table w c) = true
    · simp only [hok', hch, ↓reduceIte]
      omega
    · simp only [hok', hch, Bool.false_eq_true, ↓reduceIte]
      omega
  · simp only [hok', Bool.false_eq_true, ↓reduceIte]
    omega

end TableDerandomizer

end Cslib.Complexity.EasyWitness
