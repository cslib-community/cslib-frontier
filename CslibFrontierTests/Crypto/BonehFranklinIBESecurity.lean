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
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for word-level Boneh–Franklin `BasicIdent` scheme and selective-ID ROM security

An ordinary private `module` client of `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Scheme`
and `CslibFrontier.Crypto.Computational.BonehFranklinIBE.Security`:

1. **Concrete pairing fixture & `TargetMembership`:** instantiates `primePairing` over
   `CslibFrontierTests.Crypto.PrimeFieldGroups` together with a polynomial-time canonical
   target-group membership predicate `primeTargetMembership` (`ofBits w < p ∧ (ofBits w).bits = w`),
   verified by `decide` on canonical residues, out-of-range residues, and non-canonical leading-zero
   words.
2. **Concrete `ZMod 7` execution:** checks `extractFromPoint`, direct `decryptWord` subtraction,
   exhaustive round-trip decryption (`decryptWord`), and wrong-key decryption failure over `ZMod 7`.
3. **Efficiency, game-boundary & concrete-break tests:** instantiates `isPPTOn_setup` and
   `isPPT_bfDBDHDistinguisher` on an input-reading, oracle-querying key-recovery adversary
   `breakAdversary`, verifies all `bfSelectiveROMGame` acceptance/voiding boundaries (`Extract(id*)`
   in `choose` and `guess`, `H₁(id*)`, `Extract(id' ≠ id*)`, and inadmissible messages), and
   proves `¬ BFSelectiveROMSecure primePairing primeTargetMembership constSetupGen`.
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
    extractFromPoint_encode, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode,
    ZMod.natCast_self_sub_one (P.G₀.order d), neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- Executable word-level `extractFromPoint`, direct `decryptWord`, exhaustive round-trip
`decryptWord`, and wrong-key failure over `ZMod 7`. -/
example :
    decryptWord primePairing d7 (primePairing.G₁.encode d7 (2 : ZMod 7))
        (encProd encBits encBits (primePairing.G₀.encode d7 (1 : ZMod 7),
          primePairing.GT.encode d7 (5 : ZMod 7))) =
      primePairing.GT.encode d7 (3 : ZMod 7) ∧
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
  · unfold decryptWord
    rw [undelimit_encProd, dropDelimited_encProd, encBits_apply, encBits_apply]
    change primePairing.GT.add (d7, primePairing.GT.encode d7 (5 : ZMod 7),
        primePairing.GT.smul (d7, primePairing.G₀.order d7 - 1,
          primePairing.pairEncoded (d7, primePairing.G₀.encode d7 (1 : ZMod 7),
            primePairing.G₁.encode d7 (2 : ZMod 7)))) =
      primePairing.GT.encode d7 (3 : ZMod 7)
    rw [primePairing.pairEncoded_encode, primePairing.GT.smul_encode, primePairing.GT.add_encode,
      ZMod.natCast_self_sub_one (primePairing.G₀.order d7), neg_one_smul, ← sub_eq_add_neg]
    simp only [primePairing, PairingGroupFamily.ofSmulGenerator, bilinearOfSmulGenerator_apply]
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

/-- Recover the master secret exponent in `{0, …, 6}` matching a `d7` master public key. -/
private def findSecretMod7 (mpk : List Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6].find? fun i => encProd encPrime encBits (d7, encNat i) == mpk).getD 0

private theorem findSecretMod7_encode (s : ℕ) (hs : s < 7) :
    findSecretMod7
      (encProd encPrime encBits
        (d7, primePairing.G₀.encode d7 ((s : ZMod 7) • primePairing.G₀.generator d7))) = s := by
  have hs0 : ((s : ZMod 7) • primePairing.G₀.generator d7) = (s : ZMod 7) := by
    simp [primePairing, primeFields]
  have hs1 : primePairing.G₀.encode d7 (s : ZMod 7) = encNat s := by
    simp [ZMod.val_natCast_of_lt hs]
  rw [hs0, hs1]
  unfold findSecretMod7
  interval_cases s <;> decide

/-- Selective-ID ROM adversary breaking `BasicIdent` over `primePairing` (`ZMod 7`): queries
`H₁(id*)`, recovers the small-order master secret `s < 7` from `mpk`, derives `sk = s • H₁(id*)`,
and decrypts the challenge ciphertext in `guess`. -/
private def breakAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([true], [])
  choose _ _ mpk := do
    let qStar ← List.take 3 <$> ProbOracleComp.query
      (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
    let s := findSecretMod7 mpk
    let sk := extractFromPoint primePairing d7 s qStar
    return ((primePairing.GT.encode d7 (0 : ZMod 7), primePairing.GT.encode d7 (1 : ZMod 7)), sk)
  guess _ sk ct :=
    pure (decryptWord primePairing d7 sk ct == primePairing.GT.encode d7 (1 : ZMod 7))

private theorem computableInPolyTime_findSecretMod7 :
    ComputableInPolyTime findSecretMod7 encBits encNat := by
  unfold findSecretMod7
  have henc : ComputableInPolyTime
      (fun x : List Bool × ℕ => encProd encPrime encBits (d7, encNat x.2))
      (encProd encBits encNat) encBits :=
    ((ComputableInPolyTime.const d7).prod
      (ComputableInPolyTime.encoding_comp (by fun_prop))).encoding_comp
  have hbeq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
    simp [beq_eq_decide]
  simp only [hbeq]
  realize_ppt

private theorem isPPT_breakAdversary : breakAdversary.IsPPT where
  target := by dsimp only [breakAdversary]; realize_ppt
  choose := by
    dsimp only [breakAdversary]
    have hsec : ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List Bool => findSecretMod7 x.1.2.2)
        (encProd (encProd encUnary (encProd encBits encBits)) encBits) encNat :=
      computableInPolyTime_findSecretMod7.comp (by fun_prop)
    have hext : ComputableInPolyTime
        (fun x : (ℕ × List Bool × List Bool) × List Bool =>
          extractFromPoint primePairing d7 (findSecretMod7 x.1.2.2) x.2)
        (encProd (encProd encUnary (encProd encBits encBits)) encBits) encBits :=
      (computableInPolyTime_extractFromPoint primePairing).comp
        ((ComputableInPolyTime.const d7).prod (hsec.prod (by fun_prop)))
    realize_ppt
  guess := by
    dsimp only [breakAdversary]
    have hd : ComputableInPolyTime (fun _ : ℕ × List Bool × List Bool => d7)
        Encryption.encGuessInput encPrime := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    have hsk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        Encryption.encGuessInput encBits := by
      dsimp only [Encryption.encGuessInput]; fun_prop
    have hdec : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => decryptWord primePairing d7 x.2.1 x.2.2)
        Encryption.encGuessInput encBits :=
      (computableInPolyTime_decryptWord primePairing).comp (hd.prod (hsk.prod hct))
    have hbeq : ∀ a b : List Bool, (a == b) = decide (a = b) := fun a b => by
      simp [beq_eq_decide]
    simp only [hbeq]
    dsimp only [Encryption.encGuessInput] at hdec ⊢
    realize_ppt

/-- Boundary tests on `bfSelectiveROMGame` and instantiation of `isPPTOn_setup` and
`isPPT_bfDBDHDistinguisher` with `breakAdversary`. -/
example :
    IsPPTOn encUnary (encProd encBits encBits) (setup primePairing constSetupGen) ∧
      (bfDBDHDistinguisher primePairing primeTargetMembership breakAdversary false).IsPPT :=
  ⟨isPPTOn_setup primePairing isPPTOn_constSetupGen,
    isPPT_bfDBDHDistinguisher primePairing primeTargetMembership isPPT_breakAdversary false⟩

private def extractInChooseAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    return ((primePairing.GT.encode d7 (0 : ZMod 7), primePairing.GT.encode d7 (1 : ZMod 7)), [])
  guess _ _ _ := pure true

private def extractInGuessAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([true], [])
  choose _ _ _ :=
    pure ((primePairing.GT.encode d7 (0 : ZMod 7), primePairing.GT.encode d7 (1 : ZMod 7)), [])
  guess _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [true])
    return true

private def h1TargetAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
    return ((primePairing.GT.encode d7 (0 : ZMod 7), primePairing.GT.encode d7 (1 : ZMod 7)), [])
  guess _ _ _ := pure true

private def extractOtherIdAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([true], [])
  choose _ _ _ := do
    let _ ← ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, [false])
    return ((primePairing.GT.encode d7 (0 : ZMod 7), primePairing.GT.encode d7 (1 : ZMod 7)), [])
  guess _ _ _ := pure true

private def invalidChallengeAdversary : SelectiveROMIBEAdversary where
  target _ := pure ([true], [])
  choose _ _ _ :=
    pure ((Nat.bits 7, primePairing.GT.encode d7 (1 : ZMod 7)), [])
  guess _ _ _ := pure true

/-- `Extract(id*)` voids in both `choose` and `guess`; `H₁(id*)` and `Extract(id' ≠ id*)` do not
void; and an inadmissible challenge message `Nat.bits 7` voids. -/
example (n : ℕ) (bit : Bool) :
    bfSelectiveROMGame primePairing primeTargetMembership constSetupGen
        extractInChooseAdversary bit n = PMF.pure false ∧
      bfSelectiveROMGame primePairing primeTargetMembership constSetupGen
        extractInGuessAdversary bit n = PMF.pure false ∧
      bfSelectiveROMGame primePairing primeTargetMembership constSetupGen
        h1TargetAdversary true n = PMF.pure true ∧
      bfSelectiveROMGame primePairing primeTargetMembership constSetupGen
        extractOtherIdAdversary true n = PMF.pure true ∧
      bfSelectiveROMGame primePairing primeTargetMembership constSetupGen
        invalidChallengeAdversary bit n = PMF.pure false := by
  have hvalid01 : primeTargetMembership.isElemT d7 (ZMod.val (0 : ZMod 7)).bits = true ∧
      primeTargetMembership.isElemT d7 (ZMod.val (1 : ZMod 7)).bits = true := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold bfSelectiveROMGame extractInChooseAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, lookupOrSampleG₁, ↓reduceIte, beq_self_eq_true, hvalid01.1,
      hvalid01.2, Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_or, PMF.pure_bind,
      PMF.bind_map, PMF.pure_map, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  · unfold bfSelectiveROMGame extractInGuessAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, lookupOrSampleG₁, ↓reduceIte, beq_self_eq_true, hvalid01.1,
      hvalid01.2, Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_or,
      Function.update_self, PMF.pure_bind, PMF.bind_map, PMF.pure_map, Function.comp_def,
      PMF.bind_const]
  · unfold bfSelectiveROMGame h1TargetAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, lookupOrSampleG₁, ↓reduceIte, Bool.false_eq_true, hvalid01.1,
      hvalid01.2, Bool.and_self, Bool.not_false, PMF.pure_bind, PMF.bind_map, PMF.pure_map,
      PMF.bind_bind, Function.comp_def, PMF.bind_const]
  · unfold bfSelectiveROMGame extractOtherIdAdversary constSetupGen realROMOracle
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, lookupOrSampleG₁, ↓reduceIte, hvalid01.1, hvalid01.2,
      Bool.and_self, Bool.false_or, (by decide : ([false] == [true]) = false), Bool.not_false,
      PMF.pure_bind, PMF.bind_map, PMF.pure_map, PMF.bind_bind, Function.comp_def,
      PMF.bind_const]
  · unfold bfSelectiveROMGame invalidChallengeAdversary constSetupGen
    have hbad : primeTargetMembership.isElemT d7 (Nat.bits 7) = false := by decide
    simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, hbad, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_const]

/-- Concrete security break: `BFSelectiveROMSecure` fails for the small-order `ZMod 7` fixture
`primePairing`. -/
example : ¬ BFSelectiveROMSecure primePairing primeTargetMembership constSetupGen := by
  intro hsec
  have hneg := hsec breakAdversary isPPT_breakAdversary
  have htake3 : ∀ γ : ZMod 7,
      List.take 3 (ZMod.val (γ • (1 : ZMod 7))).bits =
        (ZMod.val (γ • (1 : ZMod 7))).bits := fun γ => by
    revert γ; decide
  have hvalid01 : primeTargetMembership.isElemT d7 (primePairing.GT.encode d7 (0 : ZMod 7)) = true ∧
      primeTargetMembership.isElemT d7 (primePairing.GT.encode d7 (1 : ZMod 7)) = true := by
    decide
  have hgame : ∀ (b : Bool) (n : ℕ),
      bfSelectiveROMGame primePairing primeTargetMembership constSetupGen breakAdversary b n =
        PMF.pure b := by
    intro b n
    unfold bfSelectiveROMGame breakAdversary constSetupGen
    simp only [ProbComp.eval_pure, PMF.pure_bind]
    have hbind_eq : ∀ (s : ℕ), s ∈ (ProbComp.eval (primePairing.G₀.sampleExp n d7)).support →
        ((ProbOracleComp.runWith (realROMOracle primePairing d7 (s : ZMod 7) [true])
            (do
              let qStar ← List.take 3 <$> ProbOracleComp.query
                (spec := fun _ : Bool × List Bool => List Bool) (false, [true])
              let s_1 := findSecretMod7 (encProd encPrime encBits
                (d7, primePairing.G₀.smul (d7, s, primePairing.G₀.encode d7
                  (primePairing.G₀.generator d7))))
              return ((primePairing.GT.encode d7 (0 : ZMod 7),
                primePairing.GT.encode d7 (1 : ZMod 7)),
                extractFromPoint primePairing d7 s_1 qStar))
            (fun _ => none, false)).bind fun x =>
          if primeTargetMembership.isElemT d7 x.1.1.1 &&
              primeTargetMembership.isElemT d7 x.1.1.2 then
            (lookupOrSampleG₁ primePairing d7 [true] x.2.1).bind fun qStar =>
              (ProbComp.eval (encryptToPoint primePairing n d7
                (primePairing.G₀.smul (d7, s, primePairing.G₀.encode d7
                  (primePairing.G₀.generator d7)))
                (primePairing.G₁.encode d7 qStar.1)
                (if b then x.1.1.2 else x.1.1.1))).bind fun ct =>
                (ProbOracleComp.runWith (realROMOracle primePairing d7 (s : ZMod 7) [true])
                  (pure (decryptWord primePairing d7 x.1.2 ct ==
                    primePairing.GT.encode d7 (1 : ZMod 7))) (qStar.2, x.2.2)).map fun y =>
                  y.1 && !y.2.2
          else PMF.pure false) = PMF.pure b := by
      intro s hs
      have hs_lt : s < 7 := by
        simp only [PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat,
          PMF.mem_support_map_iff] at hs
        obtain ⟨r, _, rfl⟩ := hs
        exact Nat.mod_lt _ (primePairing.G₀.prime_order d7).pos
      rw [primePairing.G₀.smul_encode, findSecretMod7_encode s hs_lt]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, realROMOracle, lookupOrSampleG₁,
        ↓reduceIte, Bool.false_eq_true, Prod.map, id_eq, Function.comp_def, htake3,
        Function.update_self, hvalid01.1, hvalid01.2, Bool.and_self, PMF.pure_bind, PMF.bind_map,
        PMF.pure_map, PMF.bind_bind]
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
      intro γ _
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b), PMF.bind_const]
      intro ct hct
      have hct' : ct ∈ (ProbComp.eval (encryptToPoint primePairing n d7
          (primePairing.G₀.encode d7 ((s : ZMod 7) • primePairing.G₀.generator d7))
          (primePairing.G₁.encode d7 (γ • primePairing.G₁.generator d7))
          (primePairing.GT.encode d7 (if b then (1 : ZMod 7) else 0)))).support := by
        cases b <;> simpa using hct
      have hdec := decryptWord_encryptToPoint primePairing n d7 s
        (γ • primePairing.G₁.generator d7) (if b then (1 : ZMod 7) else 0) hct'
      change decryptWord primePairing d7
        (extractFromPoint primePairing d7 s (ZMod.val (γ • (1 : ZMod 7))).bits) ct =
        (if b = true then (1 : ZMod 7) else 0).val.bits at hdec
      rw [hdec]
      cases b <;> exact congrArg PMF.pure (by decide)
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure b) hbind_eq,
      PMF.bind_const]
  have hadv : ∀ n, Game.advantage
      (bfSelectiveROMGame primePairing primeTargetMembership constSetupGen breakAdversary false n)
      (bfSelectiveROMGame primePairing primeTargetMembership constSetupGen breakAdversary true n)
      = 1 := fun n => by
    rw [hgame false n, hgame true n]
    simp [Game.advantage, Game.succProbability]
  exact not_negligible_const one_ne_zero (by simpa only [hadv] using hneg)

end CslibFrontierTests.Crypto.BonehFranklinIBESecurity
