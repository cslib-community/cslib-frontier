/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme
import CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for word-level Boneh–Franklin `BasicIdent` scheme and selective-ID ROM security

An ordinary `module` client of `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme` and
`CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security`:

1. **Concrete pairing fixture & `TargetMembership`:** instantiates `primePairing` over
   `CslibFrontierTests.Crypto.PrimeFieldGroups` together with a polynomial-time canonical
   target-group membership predicate `primeTargetMembership` (`ofBits w < p ∧ (ofBits w).bits = w`),
   verified by `decide` on canonical residues, out-of-range residues, and non-canonical leading-zero
   words.
2. **Concrete `ZMod 7` execution:** checks `subGT`, `extractFromPoint`, exhaustive round-trip
   decryption (`decryptWord`), and wrong-key decryption failure over `ZMod 7`.
3. **Efficiency & security API instantiation:** instantiates `isPPTOn_setup`,
   `computableInPolyTime_extractFromPoint`, `isPPTOn_encryptToPoint`,
   `computableInPolyTime_decryptWord`, `decryptWord_encryptToPoint`, `isPPT_bfDBDHDistinguisher`,
   and `DecisionBDH.bfSelectiveROMSecure`.
4. **Axiom audit:** `#guard_msgs in #print axioms` confirms all headline theorems depend only on
   `[propext, Classical.choice, Quot.sound]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehFranklinIBESecurity

open Cslib Cslib.Crypto Cslib.Crypto.BonehFranklinIBE Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Probability Turing.MultiTapeTM CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Encoded field multiplication modulo `p` on binary residues. -/
private def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric `ZMod p` pairing fixture for nonvacuity and executable scheme checks. -/
private abbrev primePairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, self])
    primePairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [primePairEncoded, primeFields, self, ofBits_bits, ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Canonical `ZMod p` target-group word membership predicate for `primePairing`. -/
private def primeTargetMembership : TargetMembership primePairing where
  isElemT p w := decide (ofBits w < p.val) && decide ((ofBits w).bits = w)
  isElemT_iff p w := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlt, hbits⟩
      refine ⟨(ofBits w : ZMod p.val), ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, hbits]
    · rintro ⟨x, rfl⟩
      rw [ofBits_bits]
      exact ⟨x.val_lt, rfl⟩
  computableInPolyTime_isElemT := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encPrime encBits)
    have hval := computableInPolyTime_val.comp hp.fst'
    have hdec := Decoder.nat.computableInPolyTime.comp hp.snd'
    have hlt := ComputableInPolyTime.binary_lt' hdec hval
    have hcan : ComputableInPolyTime (fun x : PrimeDesc × List Bool =>
        decide ((ofBits x.2).bits = x.2)) (encProd encPrime encBits) encBool :=
      ComputableInPolyTime.decide_eq' hdec.encoding_comp hp.snd'
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hcan)

private abbrev d7 : PrimeDesc := ⟨7, by norm_num⟩

/-- Executable `TargetMembership` acceptance of canonical residues and rejection of out-of-range
and non-canonical leading-zero bitstrings over `ZMod 7`. -/
example :
    (∀ m : ZMod 7, primeTargetMembership.isElemT d7 (primePairing.GT.encode d7 m) = true) ∧
      primeTargetMembership.isElemT d7 (Nat.bits 7) = false ∧
      primeTargetMembership.isElemT d7 [false] = false := by
  decide

/-- General symbolic evaluation of `decryptWord` on a ciphertext encrypted under `s` and decrypted
with an arbitrary extracted key `skS • Q`. -/
private theorem decryptWord_eval (P : PairingGroupFamily) (d : P.G₀.Desc) (s skS r : ℕ)
    (Q : P.G₁.Carrier d) (M : P.GT.Carrier d) :
    let pk := P.G₀.encode d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d)
    let sk := extractFromPoint P d skS (P.G₁.encode d Q)
    let u := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    let mask := P.GT.smul (d, r, P.pairEncoded (d, pk, P.G₁.encode d Q))
    let ct := encProd encBits encBits (u, P.GT.add (d, P.GT.encode d M, mask))
    decryptWord P d sk ct =
      P.GT.encode d (M + (r : ZMod (P.G₀.order d)) •
        P.pair d ((s : ZMod (P.G₀.order d)) • P.G₀.generator d) Q -
        P.pair d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)
          ((skS : ZMod (P.G₀.order d)) • Q)) := by
  dsimp only [decryptWord]
  rw [undelimit_encProd, dropDelimited_encProd, encBits_apply, encBits_apply,
    P.G₀.smul_encode, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
    extractFromPoint_encode, P.pairEncoded_encode, subGT_encode]
  rfl

/-- Executable word-level `subGT`, `extractFromPoint`, exhaustive round-trip `decryptWord`, and
wrong-key failure over `ZMod 7`. -/
example :
    subGT primePairing d7 (primePairing.GT.encode d7 (2 : ZMod 7))
        (primePairing.GT.encode d7 (5 : ZMod 7)) =
      primePairing.GT.encode d7 (4 : ZMod 7) ∧
      extractFromPoint primePairing d7 2 (primePairing.G₁.encode d7 (4 : ZMod 7)) =
        primePairing.G₁.encode d7 (1 : ZMod 7) ∧
      (∀ s qid r m : ZMod 7,
        let pk := primePairing.G₀.encode d7 ((s.val : ZMod 7) • primePairing.G₀.generator d7)
        let sk := extractFromPoint primePairing d7 s.val (primePairing.G₁.encode d7 qid)
        let u := primePairing.G₀.smul (d7, r.val, primePairing.G₀.encode d7
          (primePairing.G₀.generator d7))
        let mask := primePairing.GT.smul (d7, r.val, primePairing.pairEncoded
          (d7, pk, primePairing.G₁.encode d7 qid))
        let ct := encProd encBits encBits
          (u, primePairing.GT.add (d7, primePairing.GT.encode d7 m, mask))
        decryptWord primePairing d7 sk ct = primePairing.GT.encode d7 m) ∧
      (let pk := primePairing.G₀.encode d7 (((2 : ℕ) : ZMod 7) • primePairing.G₀.generator d7)
       let wrongSk := extractFromPoint primePairing d7 3 (primePairing.G₁.encode d7 (4 : ZMod 7))
       let u := primePairing.G₀.smul (d7, 5, primePairing.G₀.encode d7
         (primePairing.G₀.generator d7))
       let mask := primePairing.GT.smul (d7, 5, primePairing.pairEncoded
         (d7, pk, primePairing.G₁.encode d7 (4 : ZMod 7)))
       let ct := encProd encBits encBits
         (u, primePairing.GT.add (d7, primePairing.GT.encode d7 (3 : ZMod 7), mask))
       decryptWord primePairing d7 wrongSk ct ≠ primePairing.GT.encode d7 (3 : ZMod 7)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [subGT_encode primePairing d7 2 5]
    decide
  · rw [extractFromPoint_encode primePairing d7 2 4]
    decide
  · intro s qid r m
    dsimp only
    rw [decryptWord_eval primePairing d7 s.val s.val r.val qid m]
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    revert s qid r m
    decide
  · dsimp only
    rw [decryptWord_eval primePairing d7 2 3 5 4 3]
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
    decide

/-- Constant group-parameter generator selecting `d7`. -/
private def constSetupGen : ℕ → ProbComp PrimeDesc :=
  fun _ => pure d7

private theorem isPPTOn_constSetupGen : IsPPTOn encUnary encPrime constSetupGen :=
  (ComputableInPolyTime.const (encIn := encUnary) (encOut := encPrime) d7).isPPTOn

/-- Trivial selective-ID ROM adversary committing to `[]` and outputting constant messages/bit. -/
private def constAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([], [])
  choose _ _ _ := pure (([], []), [])
  guess _ _ _ := pure false

private theorem isPPT_constAdversary : constAdversary.IsPPT where
  target := (ComputableInPolyTime.const (encIn := encUnary) (encOut := encProd encBits encBits)
    ([], [])).isPPTOn
  choose := ((ComputableInPolyTime.const (([], []), [])).isPPTOn).isOraclePPTOn
  guess := ((ComputableInPolyTime.const false).isPPTOn).isOraclePPTOn

/-- Efficiency certificates, correctness, and `DecisionBDH.bfSelectiveROMSecure` instantiation. -/
example :
    IsPPTOn encUnary (encProd encBits encBits) (setup primePairing constSetupGen) ∧
      (bfDBDHDistinguisher primePairing primeTargetMembership constAdversary false).IsPPT :=
  ⟨isPPTOn_setup primePairing isPPTOn_constSetupGen,
    isPPT_bfDBDHDistinguisher primePairing primeTargetMembership isPPT_constAdversary false⟩

example (P : PairingGroupFamily) (tm : TargetMembership P) (setupGen : ℕ → ProbComp P.G₀.Desc)
    (hdesc : ∃ cd kd, ∀ n, ∀ d ∈ (ProbComp.eval (setupGen n)).support,
      (P.G₀.encDesc d).length ≤ cd * (n + 1) ^ kd)
    (hDBDH : P.DecisionBDH fun n => ProbComp.eval (setupGen n)) :
    BFSelectiveROMSecure P tm setupGen :=
  DecisionBDH.bfSelectiveROMSecure P tm hdesc hDBDH

/-! ### Axiom guards -/

/--
info: 'Cslib.Crypto.BonehFranklinIBE.subGT_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subGT_encode

/--
info: 'Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_subGT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms computableInPolyTime_subGT

/--
info: 'Cslib.Crypto.BonehFranklinIBE.isPPTOn_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_setup

/--
info: 'Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_extractFromPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms computableInPolyTime_extractFromPoint

/--
info: 'Cslib.Crypto.BonehFranklinIBE.isPPTOn_encryptToPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPTOn_encryptToPoint

/--
info: 'Cslib.Crypto.BonehFranklinIBE.computableInPolyTime_decryptWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms computableInPolyTime_decryptWord

/--
info: 'Cslib.Crypto.BonehFranklinIBE.decryptWord_encryptToPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decryptWord_encryptToPoint

/--
info: 'Cslib.Crypto.BonehFranklinIBE.isPPT_bfDBDHDistinguisher' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isPPT_bfDBDHDistinguisher

/--
info: 'Cslib.Crypto.BonehFranklinIBE.DecisionBDH.bfSelectiveROMSecure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DecisionBDH.bfSelectiveROMSecure

end CslibFrontierTests.Crypto.BonehFranklinIBESecurity
