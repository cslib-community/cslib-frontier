/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.TripartiteDH
import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for Joux One-Round Tripartite Diffie–Hellman Key Exchange

Tests for `CslibFrontier.Crypto.Protocols.TripartiteDH` over the shared `ZMod p` pairing fixture
(`CslibFrontierTests.Crypto.PrimeFieldGroups`):

* Non-vacuity and uniform strict PPT execution (`isPPTOn_jouxExecutionProb`) and three-party
  agreement (`jouxKeyExchangeProb_correct` and concrete `ZMod 7` calculations).
* Active man-in-the-middle support witness: a concrete `ZMod 7` execution in
  `jouxMitmExecution` where Alice and Carol derive `3`, Bob derives `2 ≠ 3`, and the attacker
  recovers both keys.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.TripartiteDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TripartiteDH Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups

/-- Symmetric modular-multiplication pairing function on encoded bitstrings for `testPairing`. -/
private def testPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric `ZMod p` pairing family over `primeFields` for testing non-vacuity and concrete
executions. -/
private abbrev testPairing : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeFields primeFields.self primeFields.self
    (fun _ u v => u * v)
    (fun _ α β => by simp [primeFields, PrimeOrderGroupFamily.self])
    testPairEncoded
    (fun p u v => by
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      simp only [testPairEncoded, primeFields, PrimeOrderGroupFamily.self, ofBits_bits,
        ZMod.val_mul])
    (by
      have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
      exact (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_mul'
          (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
          (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
        (computableInPolyTime_val.comp hp.fst')).encoding_comp)

/-- Prime order `7` parameters in `testPairing`. -/
private abbrev d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Constant setup selecting `ZMod 7`. -/
private noncomputable def setup7 (_n : ℕ) : PMF primeFields.Desc := PMF.pure d7

/-- Concrete `ZMod 7` three-party agreement matching `testPairing`, together with PPT and
correctness witnesses for `jouxKeyExchangeProb`. -/
private theorem joux_zmod7_agreement_and_ppt :
    ((3 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
        ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      ((4 : ZMod 7) • testPairing.pair d7 ((3 : ZMod 7) • testPairing.G₀.generator d7)
        ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      ((5 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
        ((3 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7)) ∧
      (jouxKeyExchangeProb testPairing setup7).Correct ∧
      IsPPTOn encUnary (encJouxOutcome testPairing)
        (fun n => jouxExecutionProb testPairing n d7) := by
  have hA : (3 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hB : (4 : ZMod 7) • testPairing.pair d7 ((3 : ZMod 7) • testPairing.G₀.generator d7)
      ((5 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hC : (5 : ZMod 7) • testPairing.pair d7 ((4 : ZMod 7) • testPairing.G₀.generator d7)
      ((3 : ZMod 7) • testPairing.G₁.generator d7) = (4 : ZMod 7) := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    decide
  have hppt : IsPPTOn encUnary (encJouxOutcome testPairing)
      (fun n => jouxExecutionProb testPairing n d7) :=
    isPPTOn_jouxExecutionProb testPairing (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const d7)
  exact ⟨hA, hB, hC, jouxKeyExchangeProb_correct testPairing setup7, hppt⟩

/-- Concrete `ZMod 7` active MitM execution witness in `jouxMitmExecution testPairing d7`:
at exponents `(α, β, γ, α', β') = (2, 5, 3, 2, 4)`, Alice and Carol share transcript `acT` and
key `3`, honest Bob sees transcript `bobT` and key `2 ≠ 3`, and the attacker recovers both
keys. -/
private theorem joux_mitm_support_witness :
    let acT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (4 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let bobT : JouxTranscript testPairing :=
      ⟨d7, (2 : ZMod 7) • testPairing.G₀.generator d7,
        (2 : ZMod 7) • testPairing.G₁.generator d7,
        (5 : ZMod 7) • testPairing.G₀.generator d7,
        (3 : ZMod 7) • testPairing.G₁.generator d7⟩
    let outcome : JouxMitmOutcome testPairing :=
      { aliceView := ⟨acT, (3 : ZMod 7)⟩
        bobView := ⟨bobT, (2 : ZMod 7)⟩
        carolView := ⟨acT, (3 : ZMod 7)⟩
        adversaryACKey := (3 : ZMod 7)
        adversaryBobKey := (2 : ZMod 7) }
    outcome ∈ (jouxMitmExecution testPairing d7).support ∧
      outcome.aliceView.key = (3 : ZMod 7) ∧
      outcome.bobView.key = (2 : ZMod 7) ∧
      outcome.carolView.key = (3 : ZMod 7) ∧
      outcome.adversaryACKey = outcome.aliceView.key ∧
      outcome.adversaryBobKey = outcome.bobView.key ∧
      outcome.aliceView.key ≠ outcome.bobView.key := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, by decide⟩
  simp only [jouxMitmExecution, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff,
    PMF.mem_support_uniformOfFintype, true_and]
  refine ⟨2, 5, 3, 2, 4, ?_⟩
  have hKey (a b c r : ZMod 7) (hr : a * b * c = r) :
      a • testPairing.pair d7 (b • testPairing.G₀.generator d7)
          (c • testPairing.G₁.generator d7) = r := by
    rw [testPairing.pair_smul_generator_smul_generator, smul_smul]
    change (a * (b * c)) • (1 : ZMod 7) = r
    rw [smul_eq_mul, mul_one, ← mul_assoc]
    exact hr
  rw [hKey 2 4 3 3 (by decide), hKey 5 2 3 2 (by decide), hKey 3 4 2 3 (by decide),
    hKey 4 2 3 3 (by decide), hKey 2 5 3 2 (by decide)]

end CslibFrontierTests.Crypto.TripartiteDH
