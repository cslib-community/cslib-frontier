/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.MasseyOmura.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.ZMod.NatCast

/-!
# Tests for word-level Massey–Omura scheme and encodings

Concrete checked witnesses over `schnorrGroups` `(p = 23, q = 11, g = 2)` and framing-preservation
checks for the `enc_structure` encodings in `CslibFrontier.Crypto.Computational.MasseyOmura.Scheme`:

1. Framing-preservation checks confirming that `encMOKeyPair`, `encMOKeyPairs`, `encMOTranscript`,
   `encMOExecOutput`, and `encMOMitMReply` match their canonical right-nested `encProd` bit layouts.
2. Key-pair derivation (`masseyOmuraKeyPair`), unit clamping of `r = 0`, word-level three-pass
   round-trip decryption, wrong-key rejection, identity fixed point (`m = 0`), non-identity pass-1
   separation (`m ≠ 0`), randomized execution completeness, and active MitM plaintext recovery on
   `d23`.
-/

public section

namespace CslibFrontierTests.Crypto.MasseyOmuraScheme

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript)

/-! ### Framing-preservation checks for `enc_structure` records -/

example (kp : MasseyOmuraKeyPair) :
    encMOKeyPair kp = encProd encNat encNat (kp.encExp, kp.decExp) :=
  rfl

example (kps : MasseyOmuraKeyPairs) :
    encMOKeyPairs kps = encProd encMOKeyPair encMOKeyPair (kps.alice, kps.bob) :=
  rfl

example (t : Transcript (List Bool)) :
    encMOTranscript t = encProd encBits (encProd encBits encBits) (t.pass1, t.pass2, t.pass3) :=
  rfl

example (out : MasseyOmuraExecOutput) :
    encMOExecOutput out = encProd encMOTranscript encBits (out.transcript, out.plaintext) :=
  rfl

example (r : MasseyOmuraMitMReply) :
    encMOMitMReply r = encProd encBits encNat (r.pass2, r.decExp) :=
  rfl

/-! ### Concrete Schnorr-group checks (`p = 23, q = 11, g = 2`) -/

/-- Valid Schnorr group parameters `(p = 23, q = 11, g = 2)`. -/
@[expose] def d23 : schnorrGroups.Desc :=
  (⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩ : SchnorrGroup.Desc)

/-- Encoded non-identity message `2^2 = 4` (`[false, false, true]` in LSB binary). -/
@[expose] def msgWord4 : List Bool := [false, false, true]

/-- Encoded identity element `1` (`[true]` in LSB binary). -/
@[expose] def idWord : List Bool := [true]

theorem keyPair_d23_examples :
    schnorrGroups.masseyOmuraKeyPair d23 0 = ⟨1, 1⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 3 = ⟨3, 4⟩ ∧
      schnorrGroups.masseyOmuraKeyPair d23 5 = ⟨5, 9⟩ := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  have hu0 : unitOrOne 11 0 = 1 := by decide
  have hu3 : unitOrOne 11 3 = 3 := by decide
  have hu5 : unitOrOne 11 5 = 5 := by decide
  have h34 : (3 : ZMod 11) * 4 = 1 := by decide
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have h59 : (5 : ZMod 11) * 9 = 1 := by decide
  have h5ne : (5 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hi1 : (1 : ZMod 11)⁻¹ = 1 := by simp
  have hi3 : (3 : ZMod 11)⁻¹ = 4 := by
    calc (3 : ZMod 11)⁻¹ = (3 : ZMod 11)⁻¹ * (3 * 4) := by rw [h34, mul_one]
      _ = 4 := inv_mul_cancel_left₀ h3ne 4
  have hi5 : (5 : ZMod 11)⁻¹ = 9 := by
    calc (5 : ZMod 11)⁻¹ = (5 : ZMod 11)⁻¹ * (5 * 9) := by rw [h59, mul_one]
      _ = 9 := inv_mul_cancel_left₀ h5ne 9
  simp only [masseyOmuraKeyPair, hord, hu0, hu3, hu5]
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide)]
  norm_cast
  rw [hi1, hi3, hi5]
  exact ⟨rfl, rfl, rfl⟩

theorem run_decrypt_d23_roundTrip :
    let t := schnorrGroups.masseyOmuraRun d23 3 5 4 msgWord4
    t.pass1 ≠ msgWord4 ∧
      schnorrGroups.masseyOmuraDecrypt d23 9 t = msgWord4 ∧
      schnorrGroups.masseyOmuraDecrypt d23 2 t ≠ msgWord4 := by
  decide

theorem run_d23_identity_fixed :
    schnorrGroups.masseyOmuraRun d23 3 5 4 idWord = ⟨idWord, idWord, idWord⟩ := by
  decide

theorem mitm_d23_recovers :
    let c₁ := schnorrGroups.masseyOmuraPass1 d23 3 msgWord4
    let c₂' := schnorrGroups.masseyOmuraPass2 d23 7 c₁
    let c₃' := schnorrGroups.masseyOmuraPass3 d23 4 c₂'
    schnorrGroups.masseyOmuraMitMRecover d23 8 c₃' = msgWord4 := by
  decide

private noncomputable def msgElem4 : schnorrGroups.Carrier d23 :=
  (2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23

private lemma encode_msgElem4 : schnorrGroups.encode d23 msgElem4 = msgWord4 := by
  dsimp only [msgElem4]
  rw [← Nat.cast_ofNat (R := ZMod (schnorrGroups.order d23)), ← schnorrGroups.smul_encode]
  decide

private lemma msgElem4_ne_zero : msgElem4 ≠ 0 := by
  have h2 : (2 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    change (2 : ZMod 11) ≠ 0
    decide
  exact smul_eq_zero.not.mpr (not_or.mpr ⟨h2, schnorrGroups.generator_ne_zero d23⟩)

theorem d23_exec_complete_msg4 (n : ℕ) {out : MasseyOmuraExecOutput}
    (hout : out ∈ (ProbComp.eval (schnorrGroups.masseyOmuraExec n d23 msgWord4)).support) :
    out.plaintext = msgWord4 := by
  rw [← encode_msgElem4] at hout ⊢
  exact schnorrGroups.masseyOmuraExec_complete n d23 msgElem4 hout

theorem d23_pass1_ne_zero_msg4 (n : ℕ) {t : Transcript (List Bool)}
    (ht : t ∈ (ProbComp.eval (schnorrGroups.masseyOmuraTranscript n d23 msgWord4)).support) :
    t.pass1 ≠ idWord := by
  rw [← encode_msgElem4] at ht
  have hid : idWord = schnorrGroups.encode d23 0 := by
    rw [← zero_smul (ZMod (schnorrGroups.order d23)) (schnorrGroups.generator d23),
      ← Nat.cast_zero, ← schnorrGroups.smul_encode]
    decide
  rw [hid]
  exact schnorrGroups.masseyOmuraTranscript_pass1_ne_zero n d23 msgElem4_ne_zero ht

theorem d23_mitm_recovers_msg4 (n : ℕ) :
    ProbComp.eval (schnorrGroups.masseyOmuraMitM n d23 3 4 msgWord4) = PMF.pure msgWord4 := by
  have hA : 3 * 4 ≡ 1 [MOD schnorrGroups.order d23] := by decide
  rw [← encode_msgElem4]
  exact schnorrGroups.masseyOmuraMitM_recovers_exact n d23 hA msgElem4

end CslibFrontierTests.Crypto.MasseyOmuraScheme
