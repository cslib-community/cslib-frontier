/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
import CslibFrontier.Crypto.Computational.Encryption.CCA.Sloppy
import CslibFrontier.Crypto.Game.Concrete

/-!
# Regression checks for CCA adversary query bounds and interleaved clamping

Private standalone tests exercising:
* `CCA2AdversaryOf.IsQueryBounded.mono`, `MultiCCA2AdversaryOf.IsQueryBounded.mono`, and
  `InterleavedCCA2AdversaryOf.IsQueryBounded.mono`.
* `CCA2AdversaryOf.IsQueryBounded.toInterleaved`, `isQueryBounded_maulAdversary`, and
  `isQueryBounded_sloppyAdversary`, together with pure query-bounded (non-PPT)
  `Game.IndistinguishableWithin.not_of_lt` refutations on `echoEncrypt` and `sloppyEncrypt`.
* `isQueryBounded_interleavedToSingle` (including arbitrary `state` words via `remRounds ≤ Q n`
  clamping) and `eval_cca2GameOn_interleavedToSingle` on
  `constKeyGen`/`constEncrypt`/`constDecrypt`.
-/

-- Private test module validating imports without exporting test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteEncryptionCcaMulti

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Turing.MultiTapeTM
open scoped NNReal

/-- Trivial constant-key generator. -/
private def constKeyGen (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([], [])

/-- Trivial constant-ciphertext encryption. -/
private def constEncrypt (_ : ℕ) (_ : List Bool) (_ : Bool) : ProbComp (List Bool) := pure []

/-- Trivial rejecting decryption. -/
private def constDecrypt (_ : ℕ) (_ : List Bool) (_ : List Bool) : Option Bool := none

/-- Bit-echo cipher sending `false` to `[]` and `true` to `[true]`. -/
private def echoEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ m => pure (if m then [true] else [])

/-- Matching decryption for `echoEncrypt`. -/
private def echoDecrypt : ℕ → List Bool → List Bool → Option Bool := fun _ _ ct =>
  match ct with
  | [] => some false
  | [true] => some true
  | _ => none

private theorem echo_correct (n : ℕ) :
    PKE.Correct
      { keyGen := constKeyGen n, encrypt := echoEncrypt n, decrypt := echoDecrypt n } := by
  intro kp _ m ct hct
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  cases m <;> rfl

/-- Malleability transform swapping `[]` and `[true]`. -/
private def maulFlip : ℕ → List Bool → List Bool → List Bool :=
  fun _ _ ct => if ct.isEmpty then [true] else []

/-- Target encoded reply matching `echoDecrypt` of `maulFlip` when the challenge bit is `true`. -/
private def maulTarget : ℕ → List Bool → List Bool :=
  fun _ _ => encSilentOption encBool (some false)

private theorem maulFlip_conditions (bit : Bool) (kp : List Bool × List Bool)
    (_ : kp ∈ (ProbComp.eval (constKeyGen 0)).support) (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval
      (echoEncrypt 0 kp.1 (if bit then true else false))).support) :
    maulFlip 0 kp.1 ct ≠ ct ∧
      (encSilentOption encBool (echoDecrypt 0 kp.2 (maulFlip 0 kp.1 ct)) = maulTarget 0 kp.1 ↔
        bit = true) := by
  simp only [echoEncrypt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  cases bit <;> simp [maulFlip, echoDecrypt, maulTarget, encSilentOption]

/-- Checks `isQueryBounded_maulAdversary`, `isQueryBounded_sloppyAdversary`, `.toInterleaved`, and
all three `.IsQueryBounded.mono` lemmas together with pure query-bounded
`Game.IndistinguishableWithin.not_of_lt` refutations on `echoEncrypt` and `sloppyEncrypt`. -/
private theorem cca_queryBounded_and_refutation_checks :
    (maulAdversary (fun _ _ => false) (fun _ _ => true) maulFlip maulTarget).IsQueryBounded
      (fun _ => 2) (fun _ => 3) ∧
    (maulAdversary (fun _ _ => false) (fun _ _ => true) maulFlip
      maulTarget).toMulti.IsQueryBounded (fun _ => 2) (fun _ => 3) ∧
    (maulAdversary (fun _ _ => false) (fun _ _ => true) maulFlip
      maulTarget).toInterleaved.IsQueryBounded (fun _ => 2) (fun _ => 1) (fun _ => 3) ∧
    (sloppyAdversary encBool (fun _ _ => false) (fun _ _ => true)).IsQueryBounded
      (fun _ => 0) (fun _ => 1) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv false k))
      (fun adv k => ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv true k))
      (fun _ (_ : Unit) adv => adv.IsQueryBounded (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv false k))
      (fun adv k => ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv true k))
      (fun _ (_ : Unit) adv => adv.IsQueryBounded (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
      (fun adv k => ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adv false k))
      (fun adv k => ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) adv true k))
      (fun _ (_ : Unit) adv => adv.IsQueryBounded (fun _ => 0) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  let adv := maulAdversary (fun _ _ => false) (fun _ _ => true) maulFlip maulTarget
  let sadv := sloppyAdversary encBool (fun _ _ => false) (fun _ _ => true)
  have hq : adv.IsQueryBounded (fun _ => 0) (fun _ => 1) :=
    isQueryBounded_maulAdversary _ _ _ _
  have hsq : sadv.IsQueryBounded (fun _ => 0) (fun _ => 1) :=
    isQueryBounded_sloppyAdversary encBool _ _
  have hmaulAdv : Game.advantage
      (ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv false 0))
      (ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv true 0)) = 1 :=
    advantage_cca2GameOn_maulAdversary (fun _ _ => rfl) maulFlip_conditions
  have hintAdv : Game.advantage
      (ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv.toInterleaved false 0))
      (ProbComp.eval (interleavedCca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen echoEncrypt echoDecrypt adv.toInterleaved true 0)) = 1 := by
    rw [eval_interleavedCca2GameOn_toInterleaved, eval_interleavedCca2GameOn_toInterleaved]
    exact hmaulAdv
  have hslopAdv : Game.advantage
      (ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) sadv false 0))
      (ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool
        constKeyGen (sloppyEncrypt echoEncrypt) (sloppyDecrypt echoDecrypt) sadv true 0)) = 1 :=
    advantage_cca2GameOn_sloppyAdversary (echo_correct 0) (fun _ _ => rfl) (fun _ _ => by decide)
  refine ⟨hq.mono (fun _ => by omega) (fun _ => by omega),
    (CCA2AdversaryOf.isQueryBounded_toMulti hq).mono (fun _ => by omega) (fun _ => by omega),
    hq.toInterleaved.mono
      (fun _ => by omega) (fun _ => by omega) (fun _ => by omega),
    hsq, ?_, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 () adv hq ?_
    rw [hmaulAdv]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 () adv.toInterleaved hq.toInterleaved ?_
    rw [hintAdv]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 () sadv hsq ?_
    rw [hslopAdv]
    norm_num

/-- Concrete `2`-round interleaved adversary making at most `1` decryption query per step and `0`
finalization queries. -/
private def twoRoundInterleavedAdv : InterleavedCCA2Adversary where
  numRounds _ := 2
  step _ _ _ _ := do
    let _ ← ProbOracleComp.query ((), [])
    return (.challenge false true, [])
  finish _ _ _ _ := pure false

/-- Checks `isQueryBounded_interleavedToSingle` (including arbitrary `state` words handled by
in-place `remRounds ≤ Q n` clamping) and `eval_cca2GameOn_interleavedToSingle` on
`twoRoundInterleavedAdv`. -/
private theorem interleavedToSingle_queryBounded_checks :
    (interleavedToSingle (fun _ _ _ _ => true) constEncrypt (fun _ _ => 1) (fun _ => 2)
      twoRoundInterleavedAdv).IsQueryBounded (fun _ => 2 * (1 + 1)) (fun _ => 2 * (1 + 1) + 0) ∧
    ((interleavedToSingle (fun _ _ _ _ => true) constEncrypt (fun _ _ => 1) (fun _ => 2)
      twoRoundInterleavedAdv).guess 0 (List.replicate 64 true) []).IsQueryBounded 4 ∧
    ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt constDecrypt
      (interleavedToSingle (fun _ _ _ _ => true) constEncrypt (fun _ _ => 1) (fun _ => 2)
        twoRoundInterleavedAdv) false 0) =
      (PMF.uniformOfFintype (Fin (dyadicSize 2))).bind (fun i =>
        ProbComp.eval (cca2GameOn (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
          constDecrypt (interleavedToSingleAt (fun _ _ _ _ => true) constEncrypt (fun _ _ => 1)
            twoRoundInterleavedAdv i.val) false 0)) := by
  have hQ : twoRoundInterleavedAdv.IsQueryBounded (fun _ => 2) (fun _ => 1) (fun _ => 0) := by
    refine ⟨fun _ => le_rfl, fun _ _ _ _ => ?_, fun _ _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩
    exact (ProbOracleComp.IsQueryBounded.query ((), [])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have hred := isQueryBounded_interleavedToSingle (fun _ _ _ _ => true) constEncrypt
    (fun _ _ => 1) (fun _ => 2) hQ
  refine ⟨hred, hred.2 0 (List.replicate 64 true) [], ?_⟩
  exact eval_cca2GameOn_interleavedToSingle (fun _ _ _ _ => true) encBool constKeyGen constEncrypt
    constDecrypt (fun _ _ => 1) (fun _ => 2) twoRoundInterleavedAdv false 0 le_rfl

end CslibFrontierTests.Crypto.ConcreteEncryptionCcaMulti
