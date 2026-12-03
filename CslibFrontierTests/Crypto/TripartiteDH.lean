/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.TripartiteDH
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Joux One-Round Tripartite Diffie–Hellman Key Exchange

Tests for `CslibFrontier.Crypto.Protocols.TripartiteDH` over the shared `ZMod p` pairing fixture
(`CslibFrontierTests.Crypto.PrimeFieldGroups`):

* Non-vacuity and uniform strict PPT execution (`isPPTOn_jouxExecutionProb`) and three-party
  agreement (`jouxKeyExchangeProb_correct`, `map_carolView_jouxExecution`, and concrete `ZMod 7`
  calculations).
* Active man-in-the-middle vulnerability (`jouxMitmExecution_keys`, marginal honest views
  `map_{alice,bob,carol}View_jouxMitmExecution`, and a `ZMod 7` key-split witness).
* Symmetric prime-order pairings: why symmetric pairings still preserve correctness while violating
  DDH (`PairingGroupFamily.not_ddh_of_symmetric`), alongside the concrete `6 / 2 ^ n` DBDH bound.
-/

public section

namespace CslibFrontierTests.Crypto.TripartiteDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.TripartiteDH Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-- Symmetric modular-multiplication pairing function on encoded bitstrings for `testPairing`. -/
@[expose] def testPairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric `ZMod p` pairing family over `primeFields` for testing non-vacuity and concrete
executions. -/
abbrev testPairing : PairingGroupFamily :=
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
abbrev d7 : primeFields.Desc := ⟨7, by decide⟩

/-- Constant setup selecting `ZMod 7`. -/
@[expose] noncomputable def setup7 (_n : ℕ) : PMF primeFields.Desc := PMF.pure d7

/-- Concrete `ZMod 7` three-party agreement matching `testPairing`, together with PPT and
correctness witnesses for `jouxKeyExchangeProb`. -/
theorem joux_zmod7_agreement_and_ppt :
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

/-- Active man-in-the-middle boundary: over `d7`, `β' = 4 ≠ 5` gives Alice/Carol and the attacker
key `3` while honest Bob derives `2` (`3 ≠ 2`), Bob's marginal view matches honest execution, and
symmetric `testPairing` breaks DDH (`¬ testPairing.G₀.DDH setup7`). -/
theorem joux_mitm_and_symmetric_boundary
    (adversary : KeyExchange.Eavesdropper (JouxTranscript testPairing) (JouxKey testPairing))
    (n : ℕ) :
    ((2 : ZMod 7) * 4 * 3 : ZMod 7) = 3 ∧
      ((5 : ZMod 7) * 2 * 3 : ZMod 7) = 2 ∧
      ((3 : ZMod 7) ≠ 2) ∧
      (∀ outcome ∈ (jouxMitmExecution testPairing d7).support,
        ∃ α β γ α' β' : ZMod (testPairing.G₀.order d7),
          let acTranscript : JouxTranscript testPairing :=
            ⟨d7, α • testPairing.G₀.generator d7, α • testPairing.G₁.generator d7,
              β' • testPairing.G₀.generator d7, γ • testPairing.G₁.generator d7⟩
          let bobTranscript : JouxTranscript testPairing :=
            ⟨d7, α' • testPairing.G₀.generator d7, α' • testPairing.G₁.generator d7,
              β • testPairing.G₀.generator d7, γ • testPairing.G₁.generator d7⟩
          outcome = {
            aliceView := ⟨acTranscript, (α * β' * γ) • testPairing.GT.generator d7⟩
            bobView := ⟨bobTranscript, (α' * β * γ) • testPairing.GT.generator d7⟩
            carolView := ⟨acTranscript, (α * β' * γ) • testPairing.GT.generator d7⟩
            adversaryACKey := (α * β' * γ) • testPairing.GT.generator d7
            adversaryBobKey := (α' * β * γ) • testPairing.GT.generator d7 }) ∧
      (jouxMitmExecution testPairing d7).map JouxMitmOutcome.bobView =
        KeyExchange.realView
          ((jouxExecution testPairing d7).map JouxOutcome.toKeyExchangeOutcome) ∧
      ¬ testPairing.G₀.DDH setup7 ∧
      Game.advantage ((jouxKeyExchangeProb testPairing setup7).realGame adversary n)
          ((jouxKeyExchangeProb testPairing setup7).idealGame (fun _ => jouxIdealKey testPairing)
            adversary n) ≤
        Game.advantage
          (testPairing.dbdhRealGame setup7 (jouxEavToDBDH testPairing adversary) n)
          (testPairing.dbdhRandomGame setup7 (jouxEavToDBDH testPairing adversary) n) +
          6 / 2 ^ n :=
  ⟨by decide, by decide, by decide, jouxMitmExecution_keys testPairing d7,
    map_bobView_jouxMitmExecution testPairing d7,
    testPairing.not_ddh_of_symmetric rfl setup7,
    advantage_eavGame_jouxKeyExchangeProb_le testPairing setup7 adversary n⟩

end CslibFrontierTests.Crypto.TripartiteDH
