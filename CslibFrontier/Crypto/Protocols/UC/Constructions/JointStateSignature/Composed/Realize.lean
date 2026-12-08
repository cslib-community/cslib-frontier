/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Simulator
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert

/-!
# End-to-end plain-model realization of `fsig.multiSession (Fin m)`

Chains `UCSignature.Realize` (`sig_dummy_witness`) with `JointStateSignature` (`jucSig_close`) via
`Computational.oneChildWitness` and `Computational.EmulatesOn.trans`. The intermediate middle
profile (`jucSigMidProfile`) and Step 1 packaging lemmas are kept `private` so only the user-facing
profile `jucSigPlainSource` and the two plain-model endpoints
(`jucSigPlain_emulatesOn_admissible_of_eufcma`, `jucSigPlain_dummy_witness`) are exported.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-- Library definition (no cited definition): source profile for `jucSigPlainProtocol m S` at
control port `control`. Adversaries satisfy `SteadyAdversaryAdmissible`; testers carry
`Computational.AdversaryCap` and a `Computational.ReplyCap` for `corruptRouter C (sigProtocol S)`
on `innerTester (jucSigHybrid m) C A Z` (discharging `sigSource`'s `Computational.ProtocolCap`).
`Computational.ParentCap` holds unconditionally (`jucSigHybrid_parentCap`) and is omitted. -/
@[expose] def jucSigPlainSource (m : ℕ) [NeZero m] (S : WordSignatureScheme) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R where
  network := jucSigPlainNetPort m
  adversary A := SteadyAdversaryAdmissible (jucSigPlainNetPort m) control A
  tester A C Z :=
    Computational.AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m) control A C Z ∧
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort C
      (Computational.innerTester (jucSigHybrid m) C A Z)

private def jucSigMidProfile (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) (Unit ⊕ RoutedNetR SigOutput SigBackR) Q R where
  network := jucRealNetPort m
  adversary B :=
    ∃ T : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
        (SubSessionBackdoor (Fin m) SigBackQ) SigBackR Q R,
      T.IsPPT (jucIdealNetPort m) control ∧
      ∀ C Z κ z,
        (exec (fsig.multiSession (Fin m)).toProtocol T C Z κ z).eval =
          (exec (fsig.multiSession (Fin m)).toProtocol (compSim (jucSigSim m) B) C Z κ z).eval
  tester _ _ _ := True

private theorem sig_dummy_adversaryCap (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) :
    Computational.AdversaryCap sigPartyPort sigRealNetPort sigRealNetPort
      (dummyAdversary 2 _ _) C Z := by
  change Computational.ReplyCap (fun k set => liftAdversary (dummyAdversary 2 _ _ k set))
    (WordInterface.exec sigPartyPort sigRealNetPort) sigPartyPort sigRealNetPort C Z
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))

private theorem jucSigPlain_step1_witness (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ) (Unit ⊕ RoutedNetR SigOutput Unit) Q R)
    (hA : (jucSigPlainSource m S control).Eligible control A) :
    Computational.Witness (jucPartyPort m) control
      (jucSigPlainSource m S control) (jucSigMidProfile m control)
      (jucSigPlainProtocol m S) (jucSigProtocol m) A (compSim (hybridSim (sigSim S)) A) := by
  apply Computational.oneChildWitness (jucSigHybrid m) (sigProtocol S) fsig.toProtocol (sigSim S)
    (jucPartyPort m) control sigPartyPort sigRealNetPort
    (jucSigPlainSource m S control) (jucSigMidProfile m control)
    (sigSource S sigRealNetPort) (sigTarget _ _) (sig_dummy_witness S hS) A
  · exact ⟨JucPlainInternal.compSim_hybridSim_sigSim_isPPT m S hA.1,
      ⟨compSim (jucSigPlainDummySim m S) A,
        JucPlainInternal.isPPT_compSim_plainDummySim m S hA.2,
        JucPlainInternal.eval_exec_compSim_plainDummySim_eq m S A⟩⟩
  · intro C Z hz
    refine ⟨Computational.innerTester_ppt_of_cuts (jucSigHybrid_isPPT m)
        (WordPort.computable_partyIndex (n := 2) (jucIOPort m)) hA.1 hz.1 hz.2.1
        (jucSigHybrid_parentCap m A C Z),
      sig_dummy_adversaryCap C _, ?_⟩
    dsimp only [Computational.ProtocolCap]
    simpa only [absorbAdversary_dummy] using hz.2.2
  · intro _ _ hz _; exact ⟨hz.1, trivial⟩

private theorem jucSigPlain_emulates_jucSig (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigPlainSource m S control) (jucSigMidProfile m control)
      (jucSigPlainProtocol m S) (jucSigProtocol m) :=
  fun A hA => ⟨_, jucSigPlain_step1_witness m S hS control A hA⟩

private theorem jucSig_emulatesOn_mid (m : ℕ) [NeZero m] {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigMidProfile m control) (jucSigTarget m Q R)
      (jucSigProtocol m) (fsig.multiSession (Fin m)).toProtocol := by
  rintro B ⟨_, T, hT, heq⟩
  refine ⟨T, ⟨hT, trivial⟩, fun _ _ hz => ⟨hz.1, trivial⟩, fun C Z _ => ?_⟩
  exact Game.Indistinguishable.trans (jucSig_close m B C Z)
    (Computational.Close.of_eval_eq fun κ z => (heq C Z κ z).symm)

/-- Library construction (not the cited theorems, which use interactive Turing machines without
`jucSigPlainSource`): for every fixed `m ≥ 1`, every `WordSignatureScheme S` satisfying `S.EUFCMA`
(with no assumptions on `S` beyond the fields of `WordSignatureScheme` and `S.EUFCMA`), and every
control port `control`, `jucSigPlainProtocol m S` emulates `(fsig.multiSession (Fin m)).toProtocol`
in the plain model (`∀ A, Eligible A → ∃ T, ∀ C Z ∀ draw`) on admissible adversaries
(`SteadyAdversaryAdmissible`) and testers carrying `Computational.AdversaryCap` and a
`Computational.ReplyCap` for `sigProtocol S` on `innerTester (jucSigHybrid m) C A Z`. The
simulator certificate bounds lowered steps with reply prefix and encoded starting state; this
theorem does not assert an unconditional raw ideal-side `ReplyCap` (`Computational.ExecCap` on
`jucSigTarget`), a whole-closed-execution `IsPPT` theorem (`Witness.isPPT_ideal_exec`), or
`jucSigPlainProtocol.IsPPT`. Inherits the `0 ∈ C` sealed-key boundary of `sigProtocol S`
(#8377, #5293, #6043). -/
theorem jucSigPlain_emulatesOn_admissible_of_eufcma (m : ℕ) [NeZero m]
    (S : WordSignatureScheme) (hS : S.EUFCMA) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (jucPartyPort m) control
      (jucSigPlainSource m S control) (jucSigTarget m Q R)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol :=
  (jucSigPlain_emulates_jucSig m S hS control).trans (jucSig_emulatesOn_mid m control)

/-- Library construction (not the cited theorems): designated plain-model witness for
`dummyAdversary` against `jucSigPlainProtocol m S` with simulator `jucSigPlainDummySim m S`,
uniformly over all `C : Finset (Fin 2)`, admitted testers `Z`, and strict-PPT samplers `draw`,
requiring no assumptions on `S` beyond the fields of `WordSignatureScheme` and `S.EUFCMA`.
The simulator certificate bounds lowered steps on word ports and does not establish an unconditional
raw ideal-side `ReplyCap` or whole-closed-execution `IsPPT` theorem. Inherits the `0 ∈ C`
sealed-key boundary of `sigProtocol S`. -/
theorem jucSigPlain_dummy_witness (m : ℕ) [NeZero m] (S : WordSignatureScheme) (hS : S.EUFCMA) :
    Computational.Witness (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainSource m S (jucSigPlainNetPort m)) (jucSigTarget m _ _)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol
      (dummyAdversary 2 _ _) (jucSigPlainDummySim m S) where
  eligible := ⟨JucPlainInternal.isPPT_jucSigPlainDummySim m S, trivial⟩
  carry _ _ hz := ⟨hz.1, trivial⟩
  close C Z hz := by
    have hstep1 := (jucSigPlain_step1_witness m S hS (jucSigPlainNetPort m)
      (dummyAdversary 2 _ _)
      ⟨Adversary.isPPT_dummyAdversary 2 _,
        steadyAdversaryAdmissible_dummy 2 (jucSigPlainNetPort m)⟩).close C Z hz
    have hstep2 := jucSig_close m (compSim (hybridSim (sigSim S)) (dummyAdversary 2 _ _)) C Z
    refine Game.Indistinguishable.trans (Game.Indistinguishable.trans hstep1 hstep2)
      (Computational.Close.of_eval_eq fun κ z => ?_)
    rw [← JucPlainInternal.eval_exec_compSim_plainDummySim_eq, exec_compSim, absorbAdversary_dummy]

end Cslib.Crypto.Protocols.UC
