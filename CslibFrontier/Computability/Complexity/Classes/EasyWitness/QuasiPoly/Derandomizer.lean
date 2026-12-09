/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# The quasi-polynomial derandomizing language

The derandomization step of the easy-witness lemma for `NQuasiP` [Murray and Williams,
2018][MurrayWilliams2018], Lemma 4.1, in the form of
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Let `V` be a
verifier of a language in `NQuasiP` with witnesses of length `ℓ x`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), and `M` a Merlin–Arthur protocol with advice
(`QPMA`). On the words `delimit x ++ (delimit a ++ z)` with `|x| + 2 ≤ |z|`, the language of the
derandomizer `Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` asks for

* a proof `π` of length `M.proofLen |z|`, and
* a truth table `T` of `2 ^ b` bits, `b = ⌈log₂ (ℓ x)⌉`, whose first `ℓ x` bits are a witness for
  `x` that `V` accepts,

such that a strict majority of the seeds `σ` of the Nisan–Wigderson generator of `T` (for tests of
at most `2 ^ g |z|` gates on `M.coinLen |z|` bits) give an accepted run of Arthur on
`(z, a, π, G_T σ)`. The seeds are enumerated on `Λ |z|` bits, and the generator ignores the bits
after its own seed length.

This file defines the derandomizer and shows that its pieces are computable in polynomial time.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer`: the derandomizer.
* `Cslib.Complexity.EasyWitness.QuasiPoly.Derandomizer.word`: the words of its language.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson Cslib.Complexity

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

namespace Derandomizer

/-- The word `delimit x ++ (delimit a ++ z)` of an instance `z`, with advice `a` and an instance
`x` of the verifier. -/
def word (x a z : List Bool) : List Bool := delimit x ++ (delimit a ++ z)

/-- The advice in a word. -/
def adviceOf (w : List Bool) : List Bool := undelimit (dropDelimited w)

/-- The instance in a word. -/
def instOf (w : List Bool) : List Bool := dropDelimited (dropDelimited w)

/-- The instance of the verifier in a word. -/
@[simp]
theorem undelimit_word (x a z : List Bool) : undelimit (word x a z) = x := by
  simp [word]

/-- The advice in a word. -/
@[simp]
theorem adviceOf_word (x a z : List Bool) : adviceOf (word x a z) = a := by
  simp [word, adviceOf]

/-- The instance in a word. -/
@[simp]
theorem instOf_word (x a z : List Bool) : instOf (word x a z) = z := by
  simp [word, instOf]

/-- Whether `|x| + 2 ≤ |z|` for the parts `x` and `z` of a word: the words on which the language
is not empty. -/
def lengthOk (w : List Bool) : Bool :=
  decide ((undelimit w).length + 2 ≤ (instOf w).length)

end Derandomizer

open Derandomizer

/-- **The quasi-polynomial derandomizer.** On a word `w = delimit x ++ (delimit a ++ z)` with
`|x| + 2 ≤ |z|`, the tables have `2 ^ ⌈log₂ (ℓ x)⌉` bits, `ℓ = V.witnessLen`, and their first `ℓ x`
bits must be accepted by `V` as a witness for `x`; Merlin sends a proof of `M.proofLen |z|` bits,
and Arthur runs `M.arthur` on `z`, the advice `a`, the proof and `M.coinLen |z|` coins. The
generator fools tests of `2 ^ g |z|` gates, and `Λ |z|` seed bits are enumerated. -/
def derandomizer (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ) : TableDerandomizer where
  domain := lengthOk
  tableBits w := Nat.clog 2 (V.witnessLen (undelimit w))
  check w T := V.verify (undelimit w, T.take (V.witnessLen (undelimit w)))
  proofLen w := M.proofLen (instOf w).length
  test w π r := M.arthur ⟨instOf w, adviceOf w, π, r⟩
  testSize w := 2 ^ g (instOf w).length
  coinLen w := M.coinLen (instOf w).length
  seedBits w := Λ (instOf w).length

namespace Derandomizer

variable (M : QPMA) (V : QuasiPolyVerifier) (g Λ : ℕ → ℕ)

/-! ### Polynomial time -/

/-- The instance in a word is computable in polynomial time. -/
private theorem computableInPolyTime_instOf : ComputableInPolyTime instOf encBits encBits :=
  ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited

/-- The advice in a word is computable in polynomial time. -/
private theorem computableInPolyTime_adviceOf : ComputableInPolyTime adviceOf encBits encBits :=
  ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited

/-- The length of the instance in a word is computable in unary in polynomial time. -/
private theorem computableInPolyTime_length_instOf :
    ComputableInPolyTime (fun w : List Bool => (instOf w).length) encBits encUnary :=
  ComputableInPolyTime.length_bits.comp computableInPolyTime_instOf

/-- The length test on the words is computable in polynomial time. -/
theorem computableInPolyTime_lengthOk : ComputableInPolyTime lengthOk encBits encBool := by
  have hx : ComputableInPolyTime (fun w : List Bool => (undelimit w).length) encBits encUnary :=
    ComputableInPolyTime.length_bits.comp ComputableInPolyTime.undelimit
  have hz := computableInPolyTime_length_instOf
  unfold lengthOk
  fun_prop

/-- The proof length is computable in polynomial time, in binary. -/
theorem computableInPolyTime_proofLen :
    ComputableInPolyTime (derandomizer M V g Λ).proofLen encBits encNat :=
  M.proofLen_polyTime.comp computableInPolyTime_length_instOf

/-- The number of bits of the tables is computable in unary in polynomial time. -/
theorem computableInPolyTime_tableBits :
    ComputableInPolyTime (derandomizer M V g Λ).tableBits encBits encUnary :=
  ComputableInPolyTime.binary_clog_two.comp
    (V.witnessLen_polyTime.comp ComputableInPolyTime.undelimit)

/-- Arthur's test is polynomial-time in the word, the proof and the coins. -/
theorem computableInPolyTime_test :
    ComputableInPolyTime (fun a : List Bool × List Bool × List Bool =>
      (derandomizer M V g Λ).test a.1 a.2.1 a.2.2) (encProd encBits (encProd encBits encBits))
      encBool := by
  refine M.arthur_polyTime.comp (encInp_mk_polyTime ?_ ?_ ?_ ?_)
  · exact computableInPolyTime_instOf.comp (by polytime)
  · exact computableInPolyTime_adviceOf.comp (by polytime)
  · polytime
  · polytime

/-- The generator, on the instance padded by a unary number `N`: polynomial-time in the instance,
the certificate, the padding and the seed. It reads the test size and the number of coins through
their minimum with `N`, which is the identity when `N` is large. -/
theorem computableInPolyTime_generator (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × ℕ) × List Bool =>
        tableGeneratorList (min r.1.2 (2 ^ g (instOf r.1.1.1).length))
          (min r.1.2 (M.coinLen (instOf r.1.1.1).length))
          ((derandomizer M V g Λ).table r.1.1.1 r.1.1.2) r.2)
      (encProd (encProd encWordCert encUnary) encBits) encBits := by
  have hw : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool => r.1.1)
      (encProd (encProd encWordCert encUnary) encBits) encWordCert := by polytime
  have hN : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool => r.1.2)
      (encProd (encProd encWordCert encUnary) encBits) encUnary := by polytime
  have hz : ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × ℕ) × List Bool => (instOf r.1.1.1).length)
      (encProd (encProd encWordCert encUnary) encBits) encUnary :=
    computableInPolyTime_length_instOf.comp (by polytime)
  have htable := ((derandomizer M V g Λ).computableInPolyTime_table
    (computableInPolyTime_proofLen M V g Λ)).comp hw
  refine computableInPolyTime_tableGeneratorList
    (ComputableInPolyTime.binary_min_unary' hN
      (ComputableInPolyTime.binary_two_pow.comp (hg.comp hz)))
    (ComputableInPolyTime.binary_min_unary' hN (M.coinLen_polyTime.comp hz))
    htable ?_
  polytime

/-- The number of seed bits is computable in unary in polynomial time. -/
theorem computableInPolyTime_seedBits (hΛ : ComputableInPolyTime Λ encUnary encUnary) :
    ComputableInPolyTime (derandomizer M V g Λ).seedBits encBits encUnary :=
  hΛ.comp computableInPolyTime_length_instOf

end Derandomizer

end Cslib.Complexity.EasyWitness.QuasiPoly
