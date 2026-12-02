/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd
public import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import Mathlib.Tactic.DeriveFintype

/-!
# Uniform strict-PPT word simulator for receiver-output AND

Every activation decodes a finite request and the two optional stored bits, makes at most one
typed ideal query and computes a finite function of the reply. The certificate applies to
every polynomial-time-decodable word presentation of both network ports, including malformed
words with the selected decoders' default meanings.
-/

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

open Turing.MultiTapeTM Cslib.Probability

deriving instance Fintype for SFEInput
deriving instance Fintype for SFEOutput
deriving instance Fintype for OTMessages
deriving instance Fintype for OTInput
deriving instance Fintype for OTOutput
deriving instance Fintype for OTStatus
deriving instance Fintype for OTBackdoor
deriving instance Fintype for OTBackdoorReply
deriving instance Fintype for SimState

private abbrev IdealQ := RoutedNetQ 2 (SFEInput Bool) OTBackdoor
private abbrev IdealR := RoutedNetR (SFEOutput Bool) OTBackdoorReply

/-- Framed optional OT first entry followed by the optional receiver choice. -/
private enc_structure encState : SimState where
  firstEntry : (encOption encBool), choice : (encOption encBool)

private def decoder : Decoder encState :=
  (Decoder.pair (Decoder.option Decoder.bool) (Decoder.option Decoder.bool)).map
    (fun p => ⟨p.1, p.2⟩) (fun s => (s.firstEntry, s.choice)) (fun _ => rfl) (fun _ => rfl)

private theorem fits (s : SimState) : (encState s).length ≤ 7 := by
  change (encProd (encOption encBool) (encOption encBool) (s.firstEntry, s.choice)).length ≤ 7
  rcases s with ⟨_ | b, _ | c⟩ <;> simp

private theorem lowerStep (ideal : WordPort IdealQ IdealR) (real : WordPort NetQ NetR)
    (C : Finset (Fin 2)) (q : NetQ) (s : SimState) :
    IsOraclePPTOn (Operation := Unit) encUnary (encProd real.reply encState)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit
        (((simulator 0 C).handle q).run s)) := by
  let out := encProd real.reply encState
  have hpure (r : NetR × SimState) : IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net ideal) limit (pure r)) := by
    have h := (ComputableInPolyTime.const (encIn := encUnary) (encOut := out) r).isPPTOn
    exact (h.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => rfl
  have hcall (cmd : IdealQ) (f : IdealR → NetR × SimState) :
      IsOraclePPTOn (Operation := Unit) encUnary out (fun limit =>
        ProbOracleComp.lowerWith (WordInterface.net ideal) limit
          (do return f (← queryNet cmd))) := by
    have h := (IsOraclePPTOn.query_take ()
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) (ideal.query cmd))
      ComputableInPolyTime.id').map
        ((ComputableInPolyTime.of_finite (encIn := ideal.reply) (encOut := out) f).comp
          ideal.replyDecoder.computableInPolyTime)
    exact h.congr fun _ _ _ _ => rfl
  rcases q with ⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | cmd⟩⟩
  · exact hpure _
  · exact hpure _
  · fin_cases i <;> cases x <;> dsimp only [simulator, StateT.run] <;> split_ifs <;>
      first | exact hpure _ | exact hcall _ _
  · exact hcall _ _

/-- Uniform strict-PPT certificate for the actual AND simulator. The two optional bits fit in
seven encoded bits. Every well-formed word port supplies its own total polynomial-time decoder. -/
public def simulatorCertificate
    (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply)) (real : WordPort NetQ NetR) :
    PPTCertificate simulator (WordInterface.net ideal) (WordInterface.net real) :=
  PPTCertificate.ofFiniteNetwork ({} : SimState) (fun C q => (simulator 0 C).handle q)
    ideal real encState decoder 7 fits (lowerStep ideal real)

/-- For every strict-PPT real adversary, composition with the gate simulator gives a strict-PPT
ideal adversary with exactly equal executions, including environments of arbitrary running time.
The real and ideal network word encodings and the external control port may be chosen freely. -/
public theorem strictSimulation {Q R : Type}
    (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply)) (real : WordPort NetQ NetR)
    (ctl : WordPort Q R) {A : Adversary 2 Q R NetQ NetR} (hA : A.IsPPT real ctl) :
    (compSim simulator A).IsPPT ideal ctl ∧
      ∀ C (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) κ z,
        exec (compose inOT (fot Bool).toProtocol) A C Z κ z =
          exec functionality.toProtocol (compSim simulator A) C Z κ z := by
  constructor
  · obtain ⟨cert⟩ := hA
    let cap := Finset.univ.sup (fun r : NetR => (real.reply r).length)
    have bounded : Machine.IsReplyBounded simulator
        (WordInterface.net ideal) (WordInterface.net real) := by
      refine ⟨fun _ => cap, PolyBounded.const cap, fun _ _ _ r _ => ?_⟩
      exact Finset.le_sup (f := fun t : NetR => (real.reply t).length) (Finset.mem_univ r.1)
    apply cert.isPPT_comp_of_replyBounded_boundedState (simulatorCertificate ideal real) bounded
      (fun _ => 7) (PolyBounded.const 7)
    intro p _ _ y _
    exact (fits y.2).trans (le_max_left _ _)
  · intro C Z κ z
    rw [exec_eq_exec_dummy (compose inOT (fot Bool).toProtocol) A, exec_compSim]
    exact exec_inOT_eq C (absorbAdversary C A Z) κ z

end Cslib.Crypto.Protocols.UC.ReceiverAnd
