/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Tactic.PPT

/-!
# Tests for `hybridSim` Strict-PPT and Reply-Bound Closure

Strict private `module` client (0 public declarations) exercising
`Cslib.Crypto.Protocols.UC.PPTCertificate.hybridSim`, `Adversary.IsPPT.hybridSim`, and
`Machine.IsReplyBounded.hybridSim` via a stateful `Bool`-toggling subroutine simulator
`toggleSubSim` lifted through `hybridSim`, verifying strict PPT, global reply bounds, and
behavioral pass-through vs. subroutine routing.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPPTHybridSim

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM

/-! ### Shared word ports -/

private def msgPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def unitPort : WordPort Unit Unit :=
  ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def boolPort : WordPort Bool Bool :=
  ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def echoPartyPort : WordPort (Fin 2 × List Bool) (Option (List Bool)) :=
  WordPort.party msgPort

private def bitPartyPort : WordPort (Fin 2 × Bool) (Option Bool) :=
  WordPort.party boolPort

private def bitNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

/-! ### Stateful `hybridSim` simulator tests -/

/-- Stateful 1-bit subroutine simulator that flips its `Bool` state on every subroutine query and
answers `.inl (some s)`. -/
private def toggleSubSim :
    Adversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle _ s := pure (.inl (some s), !s) }

private theorem toggleSubSim_isPPT : toggleSubSim.IsPPT bitNetPort bitNetPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hst : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hrep : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      bitNetPort.reply (.inl (some (Decoder.bool.decode x.2.2)))) EArg encBits :=
    ((ComputableInPolyTime.sumInl bitPartyPort.reply unitPort.reply).comp
      ((ComputableInPolyTime.optionSome encBool).comp hst)).encoding_comp
  have hnext : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      encBool (!(Decoder.bool.decode x.2.2))) EArg encBits :=
    (ComputableInPolyTime.bool_not.comp hst).encoding_comp
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    handle := (hrep.prod hnext).isPPTOn.isOraclePPTOn.congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, toggleSubSim, WordInterface.net, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.sample_pure]
        exact (map_pure _ _).symm)
    normalize := (Decoder.bool.computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)).encoding_comp
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl _ }⟩

private theorem toggleSubSim_isReplyBounded :
    Machine.IsReplyBounded toggleSubSim (WordInterface.net bitNetPort)
      (WordInterface.net bitNetPort) :=
  ⟨fun _ => 3, PolyBounded.const 3, fun _ _ s x hx => by
    let s' : Bool := s
    simp only [toggleSubSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    change (bitNetPort.reply (.inl (some s'))).length ≤ 3
    dsimp only [bitNetPort, WordPort.sum, bitPartyPort, WordPort.party, boolPort]
    cases s' <;> decide⟩

/-- `Adversary.IsPPT.hybridSim` and `Machine.IsReplyBounded.hybridSim` certify `hybridSim
toggleSubSim` on the composed outer port, while pass-through queries preserve `toggleSubSim`'s
`Bool` state and subroutine queries flip it. -/
example :
    (hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim).IsPPT
      (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
      (outerNetPort echoPartyPort unitPort bitPartyPort unitPort) ∧
    Machine.IsReplyBounded
      (hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit) toggleSubSim)
      (WordInterface.net (outerNetPort echoPartyPort unitPort bitPartyPort unitPort))
      (WordInterface.net (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)) ∧
    (((hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim 0 ∅).handle (Sum.inr (Sum.inr (Sum.inr ())))).run false =
      pure (Sum.inr (Sum.inr (Sum.inl (some false))), true)) ∧
    (((hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim 0 ∅).handle (Sum.inr (Sum.inl ()))).run false =
      (fun r => (outerReply r, false)) <$> queryNet (Sum.inr (Sum.inl ()))) :=
  ⟨toggleSubSim_isPPT.hybridSim echoPartyPort unitPort,
   toggleSubSim_isReplyBounded.hybridSim echoPartyPort unitPort,
   rfl,
   (StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _))⟩

/-- Word-interface cap-boundary check for `subNetPortMap`: truncating a composed outer reply
before both `true` routing tags yields the default subroutine reply `.inl none`, while keeping both
tags exposes and decodes the inner payload cleanly. -/
example :
    let outerPort := outerNetPort echoPartyPort unitPort bitPartyPort unitPort
    let pm := subNetPortMap echoPartyPort unitPort bitPartyPort unitPort
    let payload := bitNetPort.reply (.inl (some true))
    let outerWord := outerPort.reply (.inr (.inr (.inl (some true))))
    pm.replyMap () (List.take 1 outerWord) = bitNetPort.reply (.inl none) ∧
    (WordInterface.net bitNetPort).decodeReply (.inr ())
        (pm.replyMap () (List.take 1 outerWord)) =
      .inl none ∧
    pm.replyMap () (List.take outerWord.length outerWord) = payload ∧
    (WordInterface.net bitNetPort).decodeReply (.inr ())
        (pm.replyMap () (List.take outerWord.length outerWord)) =
      .inl (some true) := by
  intro outerPort pm payload outerWord
  have hfull : List.take outerWord.length outerWord = outerWord :=
    List.take_of_length_le (Nat.le_refl _)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact bitNetPort.replyDecoder.decode_enc (.inl none)
  · rw [hfull]; rfl
  · rw [hfull]; exact bitNetPort.replyDecoder.decode_enc (.inl (some true))

end CslibFrontierTests.Crypto.UCPPTHybridSim
