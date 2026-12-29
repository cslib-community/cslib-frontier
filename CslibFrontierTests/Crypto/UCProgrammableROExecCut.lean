/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecCut
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Concrete `Profile.execCut` and Strict-PPT Checks for `ProgrammableRO`

Non-vacuous concrete checks exercising every exported declaration of
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecCut` and the
exposed `localProgROFront` surface of `ProgrammableROConcrete`:

* bit-level round-trips, injectivity, and malformed-input normalization on `progROBackPort`,
  `progROPartyPort`, `progRORoutedNetPort`, `progROBitsPort`, `progROGlobalInterface`, and
  `localProgROFront`;
* fixed finite dyadic (`X = Bool`, `Val = Bool`) `Profile.execCut` caps, `0`-error concrete and
  asymptotic realization, uniform strict-PPT certificates, `BoundedEmulation`, and closed real and
  ideal `IsPPT encBool` laws at both `C = ∅` and `C = {(0 : Fin 1)}`;
* non-dyadic (`Val = Fin 3`) dyadic-free caps/realization, sharp `1 / 3 < 1` concrete drift
  emulation, concrete `< 1 / 3` (`1 / 4`) and asymptotic/`BoundedEmulation` drift refutations, and
  all three dyadic sharpness converses;
* infinite-domain (`X = List Bool`, `Val = Bool`) arbitrary-`X` `Profile.execCut` realization
  contrasted with all three finite-domain sharpness converses;
* authenticated global-setup polytime batch writes (`computable_progRO_patch`,
  `computable_progRO_program`), `GlobalSetup.IsPPT` for `ProgrammableRO.resource`,
  `GlobalProtocol.IsPPT` for `progROReaderProto`/`progROReinstallProto`, and closed `GlobalExec`
  `IsPPT encBool` laws with an interactive global environment;
* `#10521` echo-doubling `Profile.execCut` separation at both `C = ∅` and `C = {(0 : Fin 1)}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCProgrammableROExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private noncomputable abbrev boolParty : WordPort (Fin 1 × Bool) (Option Bool) :=
  progROPartyPort Decoder.bool Decoder.bool

private noncomputable abbrev boolNet :
    WordPort (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) :=
  progRORoutedNetPort Decoder.bool Decoder.bool

private noncomputable abbrev fin3Party : WordPort (Fin 1 × Bool) (Option (Fin 3)) :=
  progROPartyPort Decoder.bool (Decoder.finite (Fin 3))

private noncomputable abbrev bitsParty : WordPort (Fin 1 × List Bool) (Option Bool) :=
  progROPartyPort Decoder.bits Decoder.bool

private noncomputable abbrev boolGlobalIface :
    WordInterface (Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool))) :=
  progROGlobalInterface 1 Decoder.bool Decoder.bool Decoder.bool

private theorem not_two_pow_three : ¬ ∃ k, Fintype.card (Fin 3) = 2 ^ k := by
  rintro ⟨k, hk⟩
  rw [Fintype.card_fin] at hk
  rcases k with _ | _ | k
  · omega
  · omega
  · have : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private theorem progRO_ports_and_globalInterface_roundtrip :
    let qRead : Caller (Position Bool 1) × Request Bool (fun _ : Bool => Bool) :=
      (.component ⟨true, some 0⟩, .read true false)
    let qProg : Caller (Position Bool 1) × Request Bool (fun _ : Bool => Bool) :=
      (.component ⟨true, none⟩, .program [⟨false, true⟩])
    progROBackPort.queryDecoder.decode (progROBackPort.query ()) = () ∧
      progROBackPort.replyDecoder.decode (progROBackPort.reply ()) = () ∧
      boolParty.queryDecoder.decode (boolParty.query ((0 : Fin 1), true)) = ((0 : Fin 1), true) ∧
      boolParty.query ((0 : Fin 1), false) ≠ boolParty.query ((0 : Fin 1), true) ∧
      boolParty.replyDecoder.decode (boolParty.reply (some false)) = some false ∧
      boolNet.queryDecoder.decode (boolNet.query (.inl ((0 : Fin 1), false))) =
        .inl ((0 : Fin 1), false) ∧
      boolNet.queryDecoder.decode (boolNet.query (.inr ())) = .inr () ∧
      progROBitsPort.queryDecoder.decode (progROBitsPort.query [true, false, true]) =
        [true, false, true] ∧
      boolGlobalIface.decodeQuery (boolGlobalIface.channel qRead)
        (boolGlobalIface.request qRead) = qRead ∧
      boolGlobalIface.decodeReply qRead (boolGlobalIface.reply qRead true) = true ∧
      boolGlobalIface.decodeQuery (boolGlobalIface.channel qProg)
        (boolGlobalIface.request qProg) = qProg ∧
      boolGlobalIface.decodeReply qProg (boolGlobalIface.reply qProg false) = false ∧
      boolGlobalIface.requestNormalize (boolGlobalIface.channel qRead) [] =
        boolGlobalIface.request
          (boolGlobalIface.decodeQuery (boolGlobalIface.channel qRead) []) ∧
      (localProgROFront Bool Bool).onBackdoor () () = pure ((), ()) := by
  intro qRead qProg
  refine ⟨progROBackPort.queryDecoder.decode_enc (), progROBackPort.replyDecoder.decode_enc (),
    boolParty.queryDecoder.decode_enc _,
    fun h => Bool.noConfusion (Prod.mk.inj (boolParty.query.injective h)).2,
    boolParty.replyDecoder.decode_enc _, boolNet.queryDecoder.decode_enc _,
    boolNet.queryDecoder.decode_enc _, progROBitsPort.queryDecoder.decode_enc _,
    boolGlobalIface.decodeQuery_request qRead, boolGlobalIface.decodeReply_reply qRead true,
    boolGlobalIface.decodeQuery_request qProg, boolGlobalIface.decodeReply_reply qProg false,
    (boolGlobalIface.request_decodeQuery (boolGlobalIface.channel qRead) []).2.symm, rfl⟩

private theorem progRO_dyadic_execCut_realization_and_ppt :
    let dAdv := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
    let env := localProgRODriftCheckEnv Bool Bool (AdvQ := RoutedNetQ 1 Bool Unit)
      (AdvR := RoutedNetR Bool Unit) true
    let minCap : ℕ → ℕ := fun κ => κ + 1
    (progROExecCutSource Bool Bool boolParty progROBackPort boolNet).Eligible boolNet dAdv ∧
      (progROExecCutSource Bool Bool boolParty progROBackPort boolNet).Tests boolParty boolNet
        dAdv ∅ env ∧
      Machine.IsReplyBounded (indepTypedROFunc Bool Bool).toProtocol WordInterface.empty
        (WordInterface.protocol boolParty progROBackPort) ∧
      Machine.IsReplyBounded (localProgROProto Bool Bool) WordInterface.empty
        (WordInterface.protocol boolParty progROBackPort) ∧
      Computational.ProtocolCap boolParty progROBackPort (indepTypedROFunc Bool Bool).toProtocol
        dAdv ∅ env ∧
      Computational.ProtocolCap boolParty progROBackPort (localProgROProto Bool Bool)
        dAdv {(0 : Fin 1)} env ∧
      ((progROExecCutTarget Bool Bool boolParty progROBackPort boolNet).Tests boolParty boolNet
          dAdv ∅ env ↔
        env.IsPPT boolParty boolNet ∧
          Computational.AdversaryCap boolParty boolNet boolNet dAdv ∅ env) ∧
      ((progROExecCutSource Bool Bool boolParty progROBackPort boolNet).Tests boolParty boolNet
          dAdv {(0 : Fin 1)} env ↔
        env.IsPPT boolParty boolNet ∧
          Computational.AdversaryCap boolParty boolNet boolNet dAdv {(0 : Fin 1)} env) ∧
      Computational.ExecCap boolParty progROBackPort boolNet
        (indepTypedROFunc Bool Bool).toProtocol dAdv ∅ env ∧
      Computational.ExecCap boolParty progROBackPort boolNet
        (localProgROProto Bool Bool) dAdv {(0 : Fin 1)} env ∧
      Nonempty (Computational.ConcreteWitness
        (progROExecCutRuntimeSource Bool Bool boolParty progROBackPort boolNet minCap)
        (progROExecCutRuntimeTarget Bool Bool boolParty progROBackPort boolNet minCap)
        (localProgROProto Bool Bool) (indepTypedROFunc Bool Bool).toProtocol dAdv dAdv
        (fun _ b => b) (fun _ _ => 0)) ∧
      Computational.ConcreteEmulates
        (progROExecCutRuntimeSource Bool Bool boolParty progROBackPort boolNet minCap)
        (progROExecCutRuntimeTarget Bool Bool boolParty progROBackPort boolNet minCap)
        (localProgROProto Bool Bool) (indepTypedROFunc Bool Bool).toProtocol
        (fun _ b => b) (fun _ _ => 0) ∧
      Nonempty (Computational.Witness boolParty boolNet
        (progROExecCutSource Bool Bool boolParty progROBackPort boolNet)
        (progROExecCutTarget Bool Bool boolParty progROBackPort boolNet)
        (localProgROProto Bool Bool) (indepTypedROFunc Bool Bool).toProtocol dAdv dAdv) ∧
      Computational.EmulatesOn boolParty boolNet
        (progROExecCutSource Bool Bool boolParty progROBackPort boolNet)
        (progROExecCutTarget Bool Bool boolParty progROBackPort boolNet)
        (localProgROProto Bool Bool) (indepTypedROFunc Bool Bool).toProtocol ∧
      (indepTypedROFunc Bool Bool).IsPPT boolParty progROBackPort ∧
      (localProgROProto Bool Bool).IsPPT boolParty progROBackPort ∧
      (localProgRODriftProto Bool Bool false false true).IsPPT boolParty progROBackPort ∧
      Nonempty (Computational.BoundedEmulation boolParty boolNet progROBackPort progROBackPort
        (localProgROProto Bool Bool) (indepTypedROFunc Bool Bool).toProtocol) ∧
      IsPPT encBool (fun κ z => exec (localProgROProto Bool Bool) dAdv ∅ env κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (indepTypedROFunc Bool Bool).toProtocol dAdv {(0 : Fin 1)} env κ z) := by
  intro dAdv env minCap
  have hdyad : ∃ k, Fintype.card Bool = 2 ^ k := ⟨1, by decide⟩
  have hElig := progROExecCutSource_eligible_dummy Bool Bool boolParty progROBackPort
  have hEnvPPT := localProgRODriftCheckEnv_isPPT Bool Bool true boolParty boolNet
  have hEnvCost := localProgRODriftCheckEnv_hasPolyRequestCost Bool Bool true boolParty boolNet
  have hTestsEmpty := progROExecCutSource_tests_dummy Bool Bool boolParty progROBackPort ∅ hEnvPPT
  have hTestsCor :
      (progROExecCutTarget Bool Bool boolParty progROBackPort boolNet).Tests boolParty boolNet
        dAdv {(0 : Fin 1)} env :=
    (tests_progROExecCutTarget_iff Bool Bool boolParty progROBackPort boolNet dAdv
      {(0 : Fin 1)} env).mpr
      ((tests_progROExecCutSource_iff Bool Bool boolParty progROBackPort boolNet dAdv
        {(0 : Fin 1)} env).mp
        (progROExecCutSource_tests_dummy Bool Bool boolParty progROBackPort {(0 : Fin 1)} hEnvPPT))
  exact ⟨hElig, hTestsEmpty,
    indepTypedROFunc_isReplyBounded Bool Bool boolParty progROBackPort,
    localProgROProto_isReplyBounded Bool Bool boolParty progROBackPort,
    protocolCap_indepTypedROFunc Bool Bool boolParty progROBackPort dAdv ∅ env,
    protocolCap_localProgROProto Bool Bool boolParty progROBackPort dAdv {(0 : Fin 1)} env,
    tests_progROExecCutTarget_iff Bool Bool boolParty progROBackPort boolNet dAdv ∅ env,
    tests_progROExecCutSource_iff Bool Bool boolParty progROBackPort boolNet dAdv {(0 : Fin 1)} env,
    execCap_indepTypedROFunc_of_cost Bool Bool boolParty progROBackPort boolNet hElig.1 ∅ hEnvCost,
    execCap_localProgROProto_of_cost Bool Bool boolParty progROBackPort boolNet hElig.1
      {(0 : Fin 1)} hEnvCost,
    ⟨localProgRO_execCut_concreteWitness Bool Bool boolParty progROBackPort boolNet minCap hElig⟩,
    localProgRO_execCut_concreteEmulates Bool Bool boolParty progROBackPort boolNet minCap,
    ⟨localProgRO_execCut_witness Bool Bool boolParty progROBackPort boolNet hElig⟩,
    localProgRO_execCut_emulatesOn Bool Bool boolParty progROBackPort boolNet,
    indepTypedROFunc_isPPT_of_fixedFinite Bool Bool boolParty progROBackPort hdyad,
    localProgROProto_isPPT_of_fixedFinite Bool Bool boolParty progROBackPort hdyad,
    localProgRODriftProto_isPPT_of_fixedFinite Bool Bool boolParty progROBackPort false false true
      hdyad,
    ⟨localProgRO_boundedEmulation_of_fixedFinite Bool Bool boolParty progROBackPort hdyad boolNet⟩,
    isPPT_real_exec_localProgRO_execCut Bool Bool boolParty progROBackPort hdyad boolNet hElig ∅
      hTestsEmpty,
    isPPT_ideal_exec_indepTypedRO_execCut Bool Bool boolParty progROBackPort hdyad boolNet hElig
      {(0 : Fin 1)} hTestsCor⟩

private theorem progRO_nonDyadic_fin3_caps_drift_and_sharpness :
    let dAdv := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR (Fin 3) Unit)
    let net := WordPort.sum fin3Party progROBackPort
    let env := localProgRODriftCheckEnv Bool (Fin 3) (AdvQ := RoutedNetQ 1 Bool Unit)
      (AdvR := RoutedNetR (Fin 3) Unit) false
    let minCap : ℕ → ℕ := fun κ => κ + 1
    Machine.IsReplyBounded (localProgRODriftProto Bool (Fin 3) false 0 1) WordInterface.empty
        (WordInterface.protocol fin3Party progROBackPort) ∧
      Computational.ProtocolCap fin3Party progROBackPort
        (localProgRODriftProto Bool (Fin 3) false 0 1) dAdv ∅ env ∧
      Computational.ExecCap fin3Party progROBackPort net
        (localProgRODriftProto Bool (Fin 3) false 0 1) dAdv ∅ env ∧
      Computational.ConcreteEmulates
        (progROExecCutRuntimeSource Bool (Fin 3) fin3Party progROBackPort net minCap)
        (progRODriftExecCutRuntimeTarget Bool (Fin 3) fin3Party progROBackPort net false 0 1 minCap)
        (localProgROProto Bool (Fin 3)) (localProgRODriftProto Bool (Fin 3) false 0 1)
        (fun _ b => b) (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ¬ Computational.ConcreteEmulates
            (progROExecCutRuntimeSource Bool (Fin 3) fin3Party progROBackPort net minCap)
            (progRODriftExecCutRuntimeTarget Bool (Fin 3) fin3Party progROBackPort net
              false 0 1 minCap)
            (localProgROProto Bool (Fin 3)) (localProgRODriftProto Bool (Fin 3) false 0 1)
            (fun _ b => b) (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      ¬ Computational.EmulatesOn fin3Party net
          (progROExecCutSource Bool (Fin 3) fin3Party progROBackPort net)
          (progRODriftExecCutTarget Bool (Fin 3) fin3Party progROBackPort net false 0 1)
          (localProgROProto Bool (Fin 3)) (localProgRODriftProto Bool (Fin 3) false 0 1) ∧
      ¬ Computational.BoundedEmulation fin3Party net progROBackPort progROBackPort
          (localProgROProto Bool (Fin 3)) (localProgRODriftProto Bool (Fin 3) false 0 1) ∧
      ¬ (indepTypedROFunc Bool (Fin 3)).IsPPT fin3Party progROBackPort ∧
      ¬ (localProgROProto Bool (Fin 3)).IsPPT fin3Party progROBackPort ∧
      ¬ (localProgRODriftProto Bool (Fin 3) false 0 1).IsPPT fin3Party progROBackPort := by
  intro dAdv net env minCap
  have hElig := progROExecCutSource_eligible_dummy Bool (Fin 3) fin3Party progROBackPort
  have hEnvCost := localProgRODriftCheckEnv_hasPolyRequestCost Bool (Fin 3) false fin3Party net
  have hcard : (Fintype.card (Fin 3) : ℝ≥0)⁻¹ = (1 / 3 : ℝ≥0) := by
    rw [Fintype.card_fin]
    norm_num
  have hpoly : PolynomiallyBounded minCap :=
    ⟨2, Filter.eventually_atTop.mpr ⟨2, fun κ hκ => by
      dsimp only [minCap]
      nlinarith⟩⟩
  obtain ⟨budget, hbud, href⟩ := exists_budget_not_localProgRO_drift_concreteEmulates Bool (Fin 3)
    false (0 : Fin 3) (1 : Fin 3) fin3Party progROBackPort net (by decide) minCap hpoly
  have hlt : (1 / 4 : ℝ≥0) < (Fintype.card (Fin 3) : ℝ≥0)⁻¹ := by
    rw [hcard]
    norm_num
  have hDrift := localProgRO_drift_execCut_concreteEmulates Bool (Fin 3) false (0 : Fin 3)
    (1 : Fin 3) fin3Party progROBackPort net minCap
  rw [hcard] at hDrift
  exact ⟨localProgRODriftProto_isReplyBounded Bool (Fin 3) fin3Party progROBackPort false 0 1,
    protocolCap_localProgRODriftProto Bool (Fin 3) fin3Party progROBackPort false 0 1 dAdv ∅ _,
    execCap_localProgRODriftProto_of_cost Bool (Fin 3) fin3Party progROBackPort net false 0 1
      hElig.1 ∅ hEnvCost,
    hDrift, ⟨budget, hbud, href _ (fun _ b => b) (fun _ _ => (1 / 4 : ℝ≥0)) 0 hlt⟩,
    not_localProgRO_drift_execCut_emulatesOn Bool (Fin 3) false 0 1 fin3Party progROBackPort net
      (by decide) _,
    not_localProgRO_drift_boundedEmulation Bool (Fin 3) false 0 1 fin3Party progROBackPort net
      (by decide),
    not_indepTypedROFunc_isPPT_of_not_dyadic Bool (Fin 3) fin3Party progROBackPort
      not_two_pow_three,
    not_localProgROProto_isPPT_of_not_dyadic Bool (Fin 3) fin3Party progROBackPort
      not_two_pow_three,
    not_localProgRODriftProto_isPPT_of_not_dyadic Bool (Fin 3) fin3Party progROBackPort false 0 1
      not_two_pow_three⟩

private theorem progRO_infiniteDomain_caps_and_sharpness :
    let net := WordPort.sum bitsParty progROBackPort
    Computational.EmulatesOn bitsParty net
        (progROExecCutSource (List Bool) Bool bitsParty progROBackPort net)
        (progROExecCutTarget (List Bool) Bool bitsParty progROBackPort net)
        (localProgROProto (List Bool) Bool) (indepTypedROFunc (List Bool) Bool).toProtocol ∧
      ¬ (indepTypedROFunc (List Bool) Bool).IsPPT bitsParty progROBackPort ∧
      ¬ (localProgROProto (List Bool) Bool).IsPPT bitsParty progROBackPort ∧
      ¬ (localProgRODriftProto (List Bool) Bool [] false true).IsPPT bitsParty progROBackPort :=
  ⟨localProgRO_execCut_emulatesOn (List Bool) Bool bitsParty progROBackPort _,
    not_indepTypedROFunc_isPPT_of_infinite (List Bool) Bool bitsParty progROBackPort,
    not_localProgROProto_isPPT_of_infinite (List Bool) Bool bitsParty progROBackPort,
    not_localProgRODriftProto_isPPT_of_infinite (List Bool) Bool bitsParty progROBackPort []
      false true⟩

private def boolGlobalEnv :
    GlobalEnvironment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      (Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool))) := fun _ _ => do
  let r ← ProbOracleComp.query (.inl (.inl ((0 : Fin 1), false)))
  return decide (r = some true)

private theorem boolGlobalEnv_isPPT :
    boolGlobalEnv.IsPPT boolParty boolNet boolGlobalIface := by
  let iAll := (WordInterface.exec boolParty boolNet).sum boolGlobalIface
  refine (iAll.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam =>
      (.inl (.inl ((0 : Fin 1), false)) :
        ((Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit) ⊕
          (Caller (Position Bool 1) × Request Bool (fun _ : Bool => Bool))))
    (k := fun _ w => pure (decide (boolParty.replyDecoder.decode w = some true)))
    (.const _) (.const _) (by realize_ppt)
    (iAll.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
      ((ComputableInPolyTime.of_finite fun r : Option Bool => decide (r = some true)).comp
        (boolParty.replyDecoder.computableInPolyTime.comp (.snd encEnvParam encBits))))).congr
    fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iAll _ m) _) ?_
  dsimp only [boolGlobalEnv]
  congr 1
  funext r
  change pure (decide (boolParty.replyDecoder.decode (boolParty.reply r) = some true)) = _
  rw [boolParty.replyDecoder.decode_enc]

private theorem progRO_authenticated_globalSetup_ppt :
    let D : Set (Position Bool 1) := Set.univ
    let ht_ctrl : (⟨true, none⟩ : Position Bool 1) ∈ D := trivial
    let ht_party : ∀ i : Fin 1, (⟨true, some i⟩ : Position Bool 1) ∈ D := fun _ => trivial
    let gAdv := gDummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
      (Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool)))
    patch (X := Bool) (V := fun _ => Bool) [⟨true, false⟩, ⟨true, true⟩] (fun _ => none) true =
        some false ∧
      (program (n := 1) (Sid := Bool) (X := Bool) (V := fun _ => Bool)
        (.component ⟨true, none⟩) [⟨false, true⟩] empty).1 = true ∧
      (program (n := 1) (Sid := Bool) (X := Bool) (V := fun _ => Bool)
        .adversary [⟨false, true⟩] empty).1 = false ∧
      ComputableInPolyTime
        (fun p : List (Bool × Bool) × (Bool → Option Bool) =>
          patch (X := Bool) (V := fun _ => Bool) (p.1.map fun q => ⟨q.1, q.2⟩) p.2)
        (encProd (encList (encProd encBool encBool)) (encFinite (Bool → Option Bool)))
        (encFinite (Bool → Option Bool)) ∧
      (∃ (_ : Finite (Caller (Position Bool 1)))
          (_ : Finite (State (X := Bool) Bool (fun _ => Bool))),
        ComputableInPolyTime
          (fun ⟨c, ls, s⟩ =>
            program (n := 1) (Sid := Bool) (X := Bool) (V := fun _ => Bool)
              c (ls.map fun q => ⟨q.1, q.2⟩) s)
          (encProd (encFinite (Caller (Position Bool 1)))
            (encProd (encList (encProd encBool encBool))
              (encFinite (State (X := Bool) Bool (fun _ => Bool)))))
          (encProd encBool (encFinite (State (X := Bool) Bool (fun _ => Bool))))) ∧
      Machine.IsReplyBounded (n := 0)
        (fun κ _ => resource 1 Bool (fun _ : Bool => Bool) κ) WordInterface.empty boolGlobalIface ∧
      (resource 1 Bool (fun _ : Bool => Bool)).IsPPT boolGlobalIface ∧
      Machine.IsReplyBounded
        (bindTarget (B := Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool)))
          (inside D) (progROReaderProto Bool Bool true D ht_party))
        boolGlobalIface (WordInterface.protocol boolParty progROBackPort) ∧
      Machine.IsReplyBounded
        (bindTarget (B := Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool)))
          (inside D) (progROReinstallProto Bool Bool true D ht_ctrl ht_party))
        boolGlobalIface (WordInterface.protocol boolParty progROBackPort) ∧
      (bindTarget (B := Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool)))
        (inside D) (progROReaderProto Bool Bool true D ht_party)).IsPPT
        boolParty progROBackPort boolGlobalIface ∧
      (bindTarget (B := Stamped (Position Bool 1) (Reply Bool (fun _ : Bool => Bool)))
        (inside D) (progROReinstallProto Bool Bool true D ht_ctrl ht_party)).IsPPT
        boolParty progROBackPort boolGlobalIface ∧
      IsPPT encBool (fun κ z => GlobalExec (resource 1 Bool (fun _ : Bool => Bool))
        (bindTarget (inside D) (progROReaderProto Bool Bool true D ht_party))
        gAdv ∅ boolGlobalEnv κ z) ∧
      IsPPT encBool (fun κ z => GlobalExec (resource 1 Bool (fun _ : Bool => Bool))
        (bindTarget (inside D) (progROReinstallProto Bool Bool true D ht_ctrl ht_party))
        gAdv {(0 : Fin 1)} boolGlobalEnv κ z) := by
  intro D ht_ctrl ht_party gAdv
  have hdyad : ∃ k, Fintype.card Bool = 2 ^ k := ⟨1, by decide⟩
  have hPfin : Finite (Position Bool 1) :=
    Finite.of_injective (fun p : Position Bool 1 => (p.sid, p.party))
      fun ⟨_, _⟩ ⟨_, _⟩ h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
  have hCfin : Finite (Caller (Position Bool 1)) :=
    Finite.of_injective (fun c : Caller (Position Bool 1) => match c with
      | .environment => Sum.inl false
      | .adversary => Sum.inl true
      | .component p => Sum.inr p) fun a b h => by
        cases a <;> cases b <;> simp_all
  have hSfin : Finite (State (X := Bool) Bool (fun _ => Bool)) :=
    Finite.of_injective (fun s : State (X := Bool) Bool (fun _ => Bool) => s.cells)
      fun ⟨_⟩ ⟨_⟩ h => congrArg State.mk h
  have hGA := GlobalAdversary.isPPT_gDummyAdversary 1 boolNet boolGlobalIface
  have hGAR := Machine.isReplyBounded_gDummyAdversary 1 boolNet boolGlobalIface
  exact ⟨by simp only [patch, List.foldr, Function.update_self], rfl, rfl,
    computable_progRO_patch (encX := encBool) (encVal := encBool),
    ⟨hCfin, hSfin, computable_progRO_program 1 (encC := encFinite _) (encX := encBool)
      (encVal := encBool)⟩,
    progROResource_isReplyBounded 1 Decoder.bool Decoder.bool Decoder.bool,
    progROResource_isPPT_of_fixedFinite 1 hdyad Decoder.bool Decoder.bool Decoder.bool,
    progROReaderProto_isReplyBounded true D Decoder.bool Decoder.bool Decoder.bool boolParty
      progROBackPort ht_party,
    progROReinstallProto_isReplyBounded true D Decoder.bool Decoder.bool Decoder.bool boolParty
      progROBackPort ht_ctrl ht_party,
    progROReaderProto_isPPT_of_fixedFinite true D Decoder.bool Decoder.bool Decoder.bool boolParty
      progROBackPort ht_party,
    progROReinstallProto_isPPT_of_fixedFinite true D Decoder.bool Decoder.bool Decoder.bool
      boolParty progROBackPort ht_ctrl ht_party,
    isPPT_globalExec_progROReader_of_fixedFinite true D Decoder.bool Decoder.bool Decoder.bool
      boolParty progROBackPort boolNet hdyad ht_party hGA hGAR boolGlobalEnv_isPPT ∅,
    isPPT_globalExec_progROReinstall_of_fixedFinite true D Decoder.bool Decoder.bool Decoder.bool
      boolParty progROBackPort boolNet hdyad ht_ctrl ht_party hGA hGAR boolGlobalEnv_isPPT
      {(0 : Fin 1)}⟩

private theorem progRO_echoDoubling_separation_check (C : Finset (Fin 1)) :
    (progRODoublingAdv Bool Bool 0 C).handle [true] .unit = pure ([true, true], .unit) ∧
      (progRODoublingAdv Bool Bool).IsPPT boolNet progROBitsPort ∧
      (progROFeedbackEnv Bool Bool).IsPPT boolParty progROBitsPort ∧
      ¬ Computational.AdversaryCap boolParty boolNet progROBitsPort
          (progRODoublingAdv Bool Bool) C (progROFeedbackEnv Bool Bool) ∧
      ((Computational.Profile.all (n := 1) (I := Bool) (O := Bool) (Q := List Bool) (R := List Bool)
          boolNet).Eligible progROBitsPort (progRODoublingAdv Bool Bool) ∧
        (Computational.Profile.all (n := 1) (I := Bool) (O := Bool) (Q := List Bool)
          (R := List Bool) boolNet).Tests boolParty progROBitsPort
          (progRODoublingAdv Bool Bool) C (progROFeedbackEnv Bool Bool) ∧
        Computational.ProtocolCap boolParty progROBackPort (localProgROProto Bool Bool)
          (progRODoublingAdv Bool Bool) C (progROFeedbackEnv Bool Bool) ∧
        Computational.ProtocolCap boolParty progROBackPort (indepTypedROFunc Bool Bool).toProtocol
          (progRODoublingAdv Bool Bool) C (progROFeedbackEnv Bool Bool) ∧
        ¬ (progROExecCutSource Bool Bool boolParty progROBackPort progROBitsPort).Tests boolParty
            progROBitsPort (progRODoublingAdv Bool Bool) C (progROFeedbackEnv Bool Bool) ∧
        ¬ (progROExecCutTarget Bool Bool boolParty progROBackPort progROBitsPort).Tests boolParty
            progROBitsPort (progRODoublingAdv Bool Bool) C (progROFeedbackEnv Bool Bool)) :=
  ⟨rfl, progRODoublingAdv_isPPT Bool Bool boolParty progROBackPort,
    progROFeedbackEnv_isPPT Bool Bool boolParty,
    not_adversaryCap_progRODoubling Bool Bool boolParty progROBackPort C,
    progRO_echoDoubling_separation Bool Bool boolParty progROBackPort C⟩

private theorem progRO_echoDoubling_both_corruptions :
    (¬ (progROExecCutTarget Bool Bool boolParty progROBackPort progROBitsPort).Tests boolParty
        progROBitsPort (progRODoublingAdv Bool Bool) ∅ (progROFeedbackEnv Bool Bool)) ∧
      (¬ (progROExecCutTarget Bool Bool boolParty progROBackPort progROBitsPort).Tests boolParty
        progROBitsPort (progRODoublingAdv Bool Bool) {(0 : Fin 1)}
        (progROFeedbackEnv Bool Bool)) := by
  obtain ⟨_, _, _, _, _, hEmpty⟩ :=
    progRO_echoDoubling_separation Bool Bool boolParty progROBackPort ∅
  obtain ⟨_, _, _, _, _, hCor⟩ :=
    progRO_echoDoubling_separation Bool Bool boolParty progROBackPort {(0 : Fin 1)}
  exact ⟨hEmpty, hCor⟩

end CslibFrontierTests.Crypto.UCProgrammableROExecCut
