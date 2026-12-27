/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ExecCut
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-! # Tests for the realization of the signature functionality

The statements of `UCSignature/Realize.lean` quantify over the tests that the profile `sigSource`
accepts. The test below exhibits an accepted test in which the signature protocol runs: both
parties are honest, the adversary is the dummy adversary, and the environment has the verifier
check a signature and outputs the verdict that the protocol returns. The conditions of an
accepted test hold for every signature scheme. For an unforgeable scheme the test then applies
`sig_dummy_witness`, `sig_witness` and the simulator that `sig_emulatesOn` gives for the dummy
adversary. The environment and the adversary are concrete; the scheme is arbitrary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.SignatureRealizeTests

open Turing.MultiTapeTM Cslib.Probability

/-- An accepted test in which the protocol runs, and the witnesses on it. Both parties are honest.
The environment sends `verify [] [] []` to the verifier `1`, has the adversary schedule the
verification (`tickVerify`), polls the verifier (`pollVerify`), and outputs `true` exactly when
the reply is the verdict `true`. Its output is thus the verdict that the protocol returns.

The conditions of an accepted test of `sigSource S` hold for every scheme `S`. The environment is
strict polynomial time: it makes three calls, reads each reply up to the reply bound, and
compares the last one. The replies of the dummy adversary are capped because it only forwards.
The replies of the protocol fit the constant cap `4` (`Computational.ProtocolCap`), whatever its
state: the encoded reply to the input has `0` bits, the one to the scheduling query has `1` bit,
and the one to the poll has `0` bits (no verdict) or `4` bits (a verdict).

For an unforgeable scheme, the execution of the signature protocol is therefore close to the
execution of `fsig` with the simulator `sigSim S` (`sig_dummy_witness`), with that simulator
composed with the dummy adversary (`sig_witness`), and with the simulator that `sig_emulatesOn`
gives for the dummy adversary, which is eligible for the profile of `fsig`. -/
example (S : WordSignatureScheme)
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (hZ : Z = fun _ _ => do
      let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify [] [] []))
      let _ ← ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify))
      let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
      return decide (r = some (SigOutput.verified true))) :
    (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort (dummyAdversary 2 _ _) ∅ Z ∧
      (S.EUFCMA →
        Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
            (exec fsig.toProtocol (sigSim S) ∅ Z) ∧
          Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
            (exec fsig.toProtocol (compSim (sigSim S) (dummyAdversary 2 _ _)) ∅ Z) ∧
          ∃ Sim, (sigTarget _ _).Eligible sigRealNetPort Sim ∧
            Computational.Close (exec (sigProtocol S) (dummyAdversary 2 _ _) ∅ Z)
              (exec fsig.toProtocol Sim ∅ Z)) := by
  have htest : (sigSource S sigRealNetPort).Tests sigPartyPort sigRealNetPort
      (dummyAdversary 2 _ _) ∅ Z := by
    subst hZ
    refine ⟨?_, ?_, ?_⟩
    · -- The environment is strict polynomial time: three lowered calls and one comparison.
      let get (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) (e : EnvParam) :=
        ProbOracleComp.lowerWith (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound
          (ProbOracleComp.query q)
      have hget (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) :
          IsOraclePPTOn (Operation := (WordInterface.exec sigPartyPort sigRealNetPort).Channel)
            encEnvParam ((WordInterface.exec sigPartyPort sigRealNetPort).reply q) (get q) :=
        IsOraclePPTOn.iff_encoded.mpr <|
          (WordInterface.exec sigPartyPort sigRealNetPort).isOraclePPTOn_lowerWith_query
            (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
            (by fun_prop)
      have hthen (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
          {rest : EnvParam →
            FunctionOracleComp (WordInterface.exec sigPartyPort sigRealNetPort).Channel Bool}
          (hrest : IsOraclePPTOn encEnvParam encBool rest) :
          IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
        (hget q).bind_with (second := fun e _ => rest e)
          (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
      have hpoll := (hget (Sum.inl (1, SigInput.pollVerify))).map
        (show ComputableInPolyTime (fun r => decide (r = some (SigOutput.verified true)))
          sigPartyPort.reply encBool from
          ComputableInPolyTime.id'.decide_eq' (.const (some (SigOutput.verified true))))
      refine (hthen (Sum.inl (1, SigInput.verify [] [] []))
        (hthen (Sum.inr (Sum.inr SigNetQ.tickVerify)) hpoll)).congr
          fun e State oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
      simp [get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]
    · -- The replies of the dummy adversary to the environment are capped.
      apply Computational.ReplyCap.of_global
      simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
        (Machine.isReplyBounded_id (n := 2) (WordInterface.exec sigPartyPort sigRealNetPort))
    · -- The replies of the routed protocol to the environment fit the cap `4`.
      dsimp only [Computational.ProtocolCap]
      rw [absorbAdversary_dummy]
      refine ⟨fun _ => 4, ComputableInPolyTime.const 4, fun e State oracle sO s0 _ => ?_⟩
      -- An activation that returns `r` without sampling replies with the encoding of `r`.
      have hdet (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
          (s : (corruptRouter ∅ (sigProtocol S e.secParam ∅)).State) (t : State)
          (h : ∃ r s', ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).handle q).run s =
              pure (r, s') ∧
            ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ 4) :
          ∀ x ∈ (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty
              e.replyBound (((corruptRouter ∅ (sigProtocol S e.secParam ∅)).handle q).run s))
              t).support,
            let (reply, _) := x.1
            ((WordInterface.exec sigPartyPort sigRealNetPort).reply q reply).length ≤ 4 := by
        obtain ⟨r, s', hrun, hlen⟩ := h
        intro x hx
        have hpure : ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty
            e.replyBound (pure (r, s'))) t = PMF.pure ((r, s'), t) :=
          ProbOracleComp.runWith_pure _ _ _
        rw [hrun, hpure] at hx
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
        exact hlen
      refine RepliesFitOn.query (hdet _ _ _ ?_) fun x _ =>
        RepliesFitOn.query (hdet _ _ _ ?_) fun y _ =>
          RepliesFitOn.query (hdet _ _ _ ?_) fun _ _ => .pure _ _ _
      · -- The input `verify [] [] []` to the honest verifier is stored; the reply is `none`.
        obtain ⟨_, ⟨_, _⟩, _⟩ := s0
        exact ⟨none, _, by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
          (Nat.zero_le 4 : 0 ≤ 4)⟩
      · -- The scheduling query runs the verification, if one is requested; the reply is `()`.
        obtain ⟨⟨_, ⟨_, _, _, pv, _⟩, _⟩, _⟩ := x
        rcases pv with _ | ⟨_, _, _⟩ <;> exact ⟨Sum.inr (), _, rfl, (by decide : 1 ≤ 4)⟩
      · -- The poll returns the stored verdict, if there is one.
        obtain ⟨⟨_, ⟨_, _, _, _, vo⟩, ⟨_, _⟩, _⟩, _⟩ := y
        rcases vo with _ | b
        · exact ⟨none, _,
            by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
            (Nat.zero_le 4 : 0 ≤ 4)⟩
        · exact ⟨some (.verified b), _,
            by rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]; rfl,
            (Nat.le_refl 4 : 4 ≤ 4)⟩
  refine ⟨htest, fun hS => ⟨(sig_dummy_witness S hS).close ∅ Z htest,
    (sig_witness S hS sigRealNetPort _
      ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩).close ∅ Z htest, ?_⟩⟩
  obtain ⟨Sim, w⟩ := sig_emulatesOn S hS sigRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 sigRealNetPort, trivial⟩
  exact ⟨Sim, w.eligible, w.close ∅ Z htest⟩

/-! ### `Profile.execCut` target hardening and separation tests (`#10521`) -/

/-- Interactive test environment for `sigExecCutSource`: submits a verification request to
party `1`, schedules verification via `tickVerify`, polls the verifier, and outputs whether the
returned verdict is `true`. -/
def sigExecCutEnv :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify [] [] []))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr SigNetQ.tickVerify))
    let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
    return decide (r = some (SigOutput.verified true))

private theorem sigExecCutEnv_isPPT : sigExecCutEnv.IsPPT sigPartyPort sigRealNetPort := by
  let get (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) (e : EnvParam) :=
    ProbOracleComp.lowerWith (WordInterface.exec sigPartyPort sigRealNetPort) e.replyBound
      (ProbOracleComp.query q)
  have hget (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ) :
      IsOraclePPTOn (Operation := (WordInterface.exec sigPartyPort sigRealNetPort).Channel)
        encEnvParam ((WordInterface.exec sigPartyPort sigRealNetPort).reply q) (get q) :=
    IsOraclePPTOn.iff_encoded.mpr <|
      (WordInterface.exec sigPartyPort sigRealNetPort).isOraclePPTOn_lowerWith_query
        (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _)
        (by fun_prop)
  have hthen (q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ)
      {rest : EnvParam →
        FunctionOracleComp (WordInterface.exec sigPartyPort sigRealNetPort).Channel Bool}
      (hrest : IsOraclePPTOn encEnvParam encBool rest) :
      IsOraclePPTOn encEnvParam encBool (fun e => get q e >>= fun _ => rest e) :=
    (hget q).bind_with (second := fun e _ => rest e)
      (hrest.preprocess (ComputableInPolyTime.fst encEnvParam _))
  have hpoll := (hget (Sum.inl (1, SigInput.pollVerify))).map
    (show ComputableInPolyTime (fun r => decide (r = some (SigOutput.verified true)))
      sigPartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (SigOutput.verified true))))
  refine (hthen (Sum.inl (1, SigInput.verify [] [] []))
    (hthen (Sum.inr (Sum.inr SigNetQ.tickVerify)) hpoll)).congr
      fun e _ oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  simp [sigExecCutEnv, get, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, map_eq_bind_pure_comp]

private theorem sigExecCutEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort sigRealNetPort).requestCost (sigExecCutEnv κ z)
        (B (κ, z)) := by
  let cost := (WordInterface.exec sigPartyPort sigRealNetPort).requestCost
  let B0 : ℕ :=
    cost (.inr (.inl (1, SigInput.verify [] [] []))) +
    cost (.inr (.inr (.inr SigNetQ.tickVerify))) +
    cost (.inr (.inl (1, SigInput.pollVerify)))
  refine ⟨fun _ => B0, .const B0, fun _ _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by dsimp only [B0, cost]; omega, fun _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by dsimp only [B0, cost]; omega, fun _ => ?_⟩
  exact OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨by dsimp only [B0, cost]; omega, fun _ => .pure _ _⟩

/-- Ideal-network companion test environment for instantiating `execCap_fsig_of_cost`: submits a
verification request to party `1`, delivers the verification verdict on the ideal backdoor port,
polls the verifier, and outputs whether the returned verdict is `true`. -/
def sigExecCutIdealEnv :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigBackQ)
      (RoutedNetR SigOutput SigBackR) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (1, SigInput.verify [] [] []))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (SigBackQ.deliverVerify true)))
    let r : Option SigOutput ← ProbOracleComp.query (Sum.inl (1, SigInput.pollVerify))
    return decide (r = some (SigOutput.verified true))

private theorem sigExecCutIdealEnv_cost :
    ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec sigPartyPort sigIdealNetPort).requestCost
        (sigExecCutIdealEnv κ z) (B (κ, z)) := by
  let cost := (WordInterface.exec sigPartyPort sigIdealNetPort).requestCost
  let B0 : ℕ :=
    cost (.inr (.inl (1, SigInput.verify [] [] []))) +
    cost (.inr (.inr (.inr (.deliverVerify true)))) +
    cost (.inr (.inl (1, SigInput.pollVerify)))
  refine ⟨fun _ => B0, .const B0, fun _ _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by dsimp only [B0, cost]; omega, fun _ => ?_⟩
  refine OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by dsimp only [B0, cost]; omega, fun _ => ?_⟩
  exact OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨by dsimp only [B0, cost]; omega, fun _ => .pure _ _⟩

private theorem dummyAdversary_ideal_cost :
    AdversaryRequestCostBounded sigIdealNetPort sigIdealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)) := by
  refine ⟨fun _ w => (sigIdealNetPort.query (sigIdealNetPort.queryDecoder.decode w)).length + 1,
    ?_, fun _ w s => ?_⟩
  · have hcomp : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          (sigIdealNetPort.query (sigIdealNetPort.queryDecoder.decode x.2)).length + 1)
        (encProd (encPPTParam 2) encBits) encUnary := by
      have _ := sigIdealNetPort.queryDecoder.computableInPolyTime.encoding_comp
      realize_ppt
    exact hcomp.polyBounded
  · exact ((OracleComp.IsCostBounded.query
      (Sum.inr (sigIdealNetPort.queryDecoder.decode w))).bind
      fun a => OracleComp.IsCostBounded.pure (a, s) 0).mono (Nat.add_zero _).le

/-- Positive non-vacuity (`#10521`): `sigExecCutSource` is inhabited for arbitrary static
corruption sets (including honest `C = ∅` and corrupted signer `C = {0}`) by `dummyAdversary` and
`sigExecCutEnv`, instantiating every `ExecCap` theorem (`execCap_fsig_of_cost`,
`execCap_fsig_sigSim_of_cost`, `execCap_fsig_compSim_sigSim_of_cost`,
`execCap_sigProtocol_of_cost`), the `Profile.execCut` witnesses, and closed `IsPPT` output
laws. -/
theorem sigExecCut_positive_nonvacuity (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)
    let D_ideal := dummyAdversary 2 (RoutedNetQ 2 SigInput SigBackQ) (RoutedNetR SigOutput SigBackR)
    (sigExecCutSource sigRealNetPort).Eligible sigRealNetPort D ∧
    (sigExecCutSource sigRealNetPort).Tests sigPartyPort sigRealNetPort D C sigExecCutEnv ∧
    Computational.ExecCap sigPartyPort sigBackPort sigIdealNetPort
      fsig.toProtocol D_ideal C sigExecCutIdealEnv ∧
    Computational.ExecCap sigPartyPort sigBackPort sigRealNetPort
      fsig.toProtocol (sigSim S) C sigExecCutEnv ∧
    Computational.ExecCap sigPartyPort sigBackPort sigRealNetPort
      fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv ∧
    Computational.ExecCap sigPartyPort sigTickPort sigRealNetPort
      (sigProtocol S) D C sigExecCutEnv ∧
    IsPPT encBool (fun κ z => exec fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv κ z) ∧
    IsPPT encBool (fun κ z => exec (sigProtocol S) D C sigExecCutEnv κ z) ∧
    (S.EUFCMA →
      Computational.Close (exec (sigProtocol S) D C sigExecCutEnv)
          (exec fsig.toProtocol (sigSim S) C sigExecCutEnv) ∧
        Computational.Close (exec (sigProtocol S) D C sigExecCutEnv)
          (exec fsig.toProtocol (compSim (sigSim S) D) C sigExecCutEnv) ∧
        ∃ Sim, (sigExecCutTarget sigRealNetPort).Eligible sigRealNetPort Sim ∧
          (sigExecCutTarget sigRealNetPort).Tests sigPartyPort sigRealNetPort Sim C sigExecCutEnv ∧
          Computational.Close (exec (sigProtocol S) D C sigExecCutEnv)
            (exec fsig.toProtocol Sim C sigExecCutEnv) ∧
          IsPPT encBool (fun κ z => exec fsig.toProtocol Sim C sigExecCutEnv κ z)) := by
  intro D D_ideal
  have hD : (sigExecCutSource sigRealNetPort).Eligible sigRealNetPort D :=
    sigExecCutSource_eligible_dummy
  have htest : (sigExecCutSource sigRealNetPort).Tests sigPartyPort sigRealNetPort D C
      sigExecCutEnv := ⟨sigExecCutEnv_isPPT, sigExecCutEnv_cost⟩
  refine ⟨hD, htest,
    execCap_fsig_of_cost (Adversary.isPPT_dummyAdversary 2 sigIdealNetPort)
      dummyAdversary_ideal_cost C sigExecCutIdealEnv sigExecCutIdealEnv_cost,
    execCap_fsig_sigSim_of_cost S C sigExecCutEnv sigExecCutEnv_cost,
    execCap_fsig_compSim_sigSim_of_cost S hD.1 hD.2 C sigExecCutEnv sigExecCutEnv_cost,
    execCap_sigProtocol_of_cost S hD.1 hD.2 C sigExecCutEnv sigExecCutEnv_cost,
    isPPT_ideal_exec_sig_execCut S sigRealNetPort hD C htest,
    isPPT_real_exec_sig_execCut S sigRealNetPort hD C htest, fun hS => ?_⟩
  obtain ⟨Sim, w⟩ := sig_emulatesOn_execCut S hS sigRealNetPort D hD
  exact ⟨(sig_execCut_dummy_witness S hS).close C sigExecCutEnv htest,
    (sig_execCut_witness S hS sigRealNetPort hD).close C sigExecCutEnv htest,
    Sim, w.eligible, w.carry C sigExecCutEnv htest, w.close C sigExecCutEnv htest,
    w.isPPT_ideal_exec rfl
      (fun h => ((Computational.Profile.tests_execCut_iff sigPartyPort sigBackPort sigRealNetPort
        fsig.toProtocol Sim C sigExecCutEnv).mp h).2)
      (WordPort.computable_partyIndex sigIOPort) fsig_isPPT.toProtocol htest⟩

-- Negative separation (#10521): `sigExecCutTarget` strictly strengthens `sigTarget`.
private def sigBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Stateless adversary issuing zero network queries and echoing every control word `w` as
`w ++ w`. -/
private def sigDoublingAdv :
    ExecAdversary 2 SigInput SigOutput SigNetQ Unit (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem sigDoublingAdv_isPPT : sigDoublingAdv.IsPPT sigRealNetPort sigBitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
      EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr
      fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx; exact le_rfl }⟩

private theorem sigDoublingAdv_cost :
    AdversaryRequestCostBounded sigRealNetPort sigBitsPort sigDoublingAdv :=
  ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds. -/
private def sigFeedbackEnv :
    Environment 2 SigInput SigOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem sigFeedbackEnv_isPPT : sigFeedbackEnv.IsPPT sigPartyPort sigBitsPort := by
  let iE := WordInterface.exec sigPartyPort sigBitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (ComputableInPolyTime.const [true])
    hstep (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [sigFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem sig_two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I}
    {M : Machine I (execSpec 2 SigInput SigOutput (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 SigInput SigOutput (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec sigPartyPort sigBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 SigInput SigOutput (List Bool) (List Bool)) (.inr u)) w >>= cont)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 SigInput SigOutput
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']; exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem sig_not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap sigPartyPort net sigBitsPort S C sigFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := sig_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Negative separation (#10521): `sigDoublingAdv` is eligible for `sigExecCutSource sigBitsPort`
-- and `sigTarget` accepts `(compSim (sigSim S) sigDoublingAdv, C, sigFeedbackEnv)`, whereas
-- `sigExecCutTarget sigBitsPort` rejects it (`¬ AdversaryCap`), hence `sigExecCutSource` rejects
-- `sigFeedbackEnv`. Also confirms that `fsig.toProtocol` is not globally `Machine.IsReplyBounded`
-- and that `sigSim S` is not globally `AdversaryRequestCostBounded` (motivating the reachable
-- invariant in `execCap_fsig_sigSim_of_cost`).
example (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    let Sim := compSim (sigSim S) sigDoublingAdv
    (sigExecCutSource sigBitsPort).Eligible sigBitsPort sigDoublingAdv ∧
    (sigTarget (List Bool) (List Bool)).Tests sigPartyPort sigBitsPort Sim C sigFeedbackEnv ∧
    ¬ (sigExecCutTarget sigBitsPort).Tests sigPartyPort sigBitsPort Sim C sigFeedbackEnv ∧
    ¬ (sigExecCutSource sigBitsPort).Tests sigPartyPort sigBitsPort sigDoublingAdv C
        sigFeedbackEnv ∧
    ¬ Machine.IsReplyBounded fsig.toProtocol WordInterface.empty
        (WordInterface.protocol sigPartyPort sigBackPort) ∧
    ¬ AdversaryRequestCostBounded sigIdealNetPort sigRealNetPort (sigSim S) := by
  intro Sim
  have hA : (sigExecCutSource sigBitsPort).Eligible sigBitsPort sigDoublingAdv :=
    ⟨sigDoublingAdv_isPPT, sigDoublingAdv_cost⟩
  have hrej : ¬ (sigExecCutTarget sigBitsPort).Tests sigPartyPort sigBitsPort Sim C
      sigFeedbackEnv := fun h =>
    sig_not_adversaryCap_feedbackEnv C (fun κ w s => ⟨s, by
      simp only [Sim, compSim, Machine.comp, sigDoublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]; rfl⟩)
      ((Computational.Profile.tests_execCut_iff sigPartyPort sigBackPort sigBitsPort
        fsig.toProtocol Sim C sigFeedbackEnv).mp h).2.1
  have hnoRB : ¬ Machine.IsReplyBounded fsig.toProtocol WordInterface.empty
      (WordInterface.protocol sigPartyPort sigBackPort) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let pk : List Bool := List.replicate (bound p + 1) false
    let st : SigState := { signerCorrupt := false, vk := some pk }
    let res : protocolSpec 2 SigInput SigOutput SigBackQ SigBackR (.inl (0, .pollKey)) ×
        (fsig.toProtocol 0 ∅).State := (some (.key pk), st)
    have hmem : res ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
        (((fsig.toProtocol 0 ∅).handle (.inl (0, .pollKey))).run st)) := by
      have hrun : ((fsig.toProtocol 0 ∅).handle (.inl (0, .pollKey))).run st = pure res := rfl
      rw [hrun, ProbOracleComp.lowerWith_pure]; simp [OracleComp.support]
    have hle := hbound p (.inl (0, .pollKey)) st res hmem
    change (sigPartyPort.reply (some (.key pk))).length ≤ bound p at hle
    have hlen : (sigPartyPort.reply (some (.key pk))).length = pk.length + 2 := rfl
    have hpk : pk.length = bound p + 1 := List.length_replicate
    omega
  have hnoCost : ¬ AdversaryRequestCostBounded sigIdealNetPort sigRealNetPort (sigSim S) := by
    rintro ⟨bound, _, hbound⟩
    let p : PPTParam 2 := ⟨0, 0, ∅⟩
    let qW : List Bool := sigRealNetPort.query (.inr .tickKeyGen)
    let pk : List Bool := List.replicate (bound p qW + 1) false
    have hc := hbound p qW (pk, [])
    rw [sigRealNetPort.queryDecoder.decode_enc] at hc
    simp only [sigSim, queryNet, StateT.run] at hc
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
    have hlen : (WordInterface.net sigIdealNetPort).requestCost
        (.inr (.inr (.deliverKeyGen pk))) = pk.length + 4 := rfl
    have hpk : pk.length = bound p qW + 1 := List.length_replicate
    omega
  exact ⟨hA, ⟨sigFeedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ⟨h.1, execCap_fsig_compSim_sigSim_of_cost S hA.1 hA.2 C sigFeedbackEnv h.2⟩,
    hnoRB, hnoCost⟩

end Cslib.Crypto.Protocols.UC.SignatureRealizeTests
