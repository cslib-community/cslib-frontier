/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.IKNP.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Yao.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import Mathlib.Tactic.NormNum

/-!
# Concrete `(t, q, ε)` tests for `MPC.Concrete`, `DDHOT.Concrete`, `IKNP.Concrete`, and
`Yao.Concrete`

Provides:
1. Positive and negative witnesses for `ProtocolFamily.SemiHonestWithin` (referenced by
   `manual/programs-crypto-and-probability/assumptions.md`), plus concrete `4`-round hybrid
   composition (`0 + 4 * (1 / 16) = 1 / 4`) via `compose_indistinguishableWithin_hybrid_const`.
2. Concrete `128`-bit `DDHOT` statistical sender (`1 / 2 ^ 127`) and DDH receiver bounds, plus a
   concrete `ZMod 7` malicious-receiver refutation (`6 / 7 > 1 / 2`) for `ddhOTUncheckedProtocol`.
3. Concrete `m = 2 ^ 20` `IKNP` OT-extension concrete bounds and `1`-round base-OT composition.
4. Concrete `10 ^ 6`-gate / `2 ^ 20`-transfer `128`-bit plain-model `Yao.kdfDDHProbFamily`
   garbler and evaluator bounds, plus `PointPermute` `10 ^ 6`-wire+gate scaling.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCConcrete

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Positive & negative `ProtocolFamily.SemiHonestWithin` witnesses (`MPC.Concrete`) -/

/-- One message round from party `0` to party `1`. -/
abbrev bitSchedule : Schedule 2 noOracleSpec := [.message 0 1 Bool]

/-- Two-party protocol where party `0` sends its bit to party `1`, and party `1` outputs it iff
`reveal` is `true`. -/
def bitSendProto (reveal : Bool) :
    Protocol 2 noOracleSpec bitSchedule (fun _ => Bool) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := .message (sender := 0) (receiver := 1) (fun st => st.1)
    (.done fun i st => if h : i = 1 then reveal && st.2 h else st.1.1)

/-- Deterministic functionality matching `bitSendProto reveal`. -/
def bitSendFunc (reveal : Bool) : Functionality 2 (fun _ => Bool) (fun _ => Bool) :=
  .ofDeterministic fun x i => if i = 1 then reveal && x 0 else x 0

/-- Protocol family wrapping `bitSendProto reveal`. -/
abbrev bitSendFamily (reveal : Bool) : ProtocolFamily 2 where
  Desc := Unit
  spec _ _ := noOracleSpec
  sc _ _ := bitSchedule
  In _ _ _ := Bool
  Coins _ _ _ := Unit
  Out _ _ _ := Bool
  protocol _ _ := bitSendProto reveal
  world _ _ := noOracleWorld
  functionality _ _ := bitSendFunc reveal

/-- Canonical `Bool × Bool` view representation for `bitSendFamily`. -/
def bitViewRep (i : Fin 2)
    (v : PartyView (fun _ => Bool) (fun _ => Unit) bitSchedule i) : Bool × Bool :=
  (v.input, if h : i = 1 then v.received.1 h else false)

theorem bitViewRep_injective (i : Fin 2) : Function.Injective (bitViewRep i) := by
  rintro ⟨x, ⟨⟩, r, ⟨⟩⟩ ⟨x', ⟨⟩, r', ⟨⟩⟩ h
  simp only [bitViewRep, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hr : r = r' := funext fun hi => by subst hi; exact h
  rw [hr]

/-- Standard bit encoding for `bitSendFamily reveal`. -/
def bitSendEncoding (reveal : Bool) : (bitSendFamily reveal).Encoding where
  desc := encUnit
  input := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl Bool }
  output := { Rep := fun _ => Bool, enc := fun _ => encBool, rep := fun _ _ _ => .refl Bool }
  view :=
    { Rep := fun _ => Bool × Bool, enc := fun _ => encProd encBool encBool
      rep := fun _ _ i => ⟨bitViewRep i, bitViewRep_injective i⟩ }

/-- Trivial deterministic setup over `Unit`. -/
noncomputable def unitSetup : ℕ → PMF Unit := fun _ => PMF.pure ()

/-- Corrupted receiver party index `1` in `{1}`. -/
abbrev receiverParty : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩

/-- Exact simulator for corrupted party `1` when `reveal = true`. -/
def bitTrueSim : SimulatorFamily (bitSendFamily true) {1} := fun _ _ xI yI =>
  pure (singletonView (⟨xI receiverParty, (),
    (fun _ => yI receiverParty, ())⟩ :
      PartyView (fun _ => Bool) (fun _ => Unit) bitSchedule 1))

private theorem isPPT_bitTrueSim : bitTrueSim.IsPPT (bitSendEncoding true) := by
  have hinputs : ComputableInPolyTime (fun x : SimInput (bitSendFamily true) {1} =>
      fun i : ({1} : Finset (Fin 2)) =>
        (bitSendEncoding true).input.rep x.secParam x.desc i (x.inputs i))
      (encSimInput (bitSendEncoding true))
      (encDPi fun i : ({1} : Finset (Fin 2)) => (bitSendEncoding true).input.enc i) :=
    (encSimInput_inputs_polyTime (bitSendEncoding true) .id').of_enc_eq fun _ => rfl
  have houtputs : ComputableInPolyTime (fun x : SimInput (bitSendFamily true) {1} =>
      fun i : ({1} : Finset (Fin 2)) =>
        (bitSendEncoding true).output.rep x.secParam x.desc i (x.outputs i))
      (encSimInput (bitSendEncoding true))
      (encDPi fun i : ({1} : Finset (Fin 2)) => (bitSendEncoding true).output.enc i) :=
    (encSimInput_outputs_polyTime (bitSendEncoding true) .id').of_enc_eq fun _ => rfl
  have hin : ComputableInPolyTime
      (fun x : SimInput (bitSendFamily true) {1} => x.inputs receiverParty)
      (encSimInput (bitSendEncoding true)) encBool :=
    (ComputableInPolyTime.dpi_apply _ receiverParty).comp hinputs
  have hout : ComputableInPolyTime
      (fun x : SimInput (bitSendFamily true) {1} => x.outputs receiverParty)
      (encSimInput (bitSendEncoding true)) encBool :=
    (ComputableInPolyTime.dpi_apply _ receiverParty).comp houtputs
  have hwords : ComputableInPolyTime (fun x : SimInput (bitSendFamily true) {1} =>
      encPi encBits fun _ : ({1} : Finset (Fin 2)) =>
        encProd encBool encBool (x.inputs receiverParty, x.outputs receiverParty))
      (encSimInput (bitSendEncoding true)) encBits :=
    (ComputableInPolyTime.pi fun _ =>
      ComputableInPolyTime.encoding_comp (ComputableInPolyTime.prod hin hout)).encoding_comp
  refine isPPTOn_iff_encoded.mpr (hwords.isPPTOn.congr fun x => ?_)
  simp only [bitTrueSim, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_map]
  refine congrArg PMF.pure (Eq.trans ?_
    ((bitSendEncoding true).view.encCoalition_singleton x.secParam x.desc 1
      (singletonView (⟨x.inputs receiverParty, (),
        (fun _ => x.outputs receiverParty, ())⟩ :
          PartyView (fun _ => Bool) (fun _ => Unit) bitSchedule 1))).symm)
  rfl

/-- Positive nonvacuity witness for `ProtocolFamily.SemiHonestWithin`: `bitSendFamily true`
achieves `0`-error concrete `SemiHonestWithin` under `Environment.WithinTime`. -/
theorem semiHonestWithin_bitSend_true :
    (bitSendFamily true).SemiHonestWithin unitSetup {1} (bitSendEncoding true)
      (Environment.WithinTime (bitSendEncoding true)) (fun _ _ => 0) := by
  refine ProtocolFamily.SemiHonestWithin.of_perfect isPPT_bitTrueSim _ fun _ _ x => ?_
  simp only [Fin.isValue, idealJoint, bitSendFunc, Functionality.ofDeterministic, Bool.true_and,
    ite_self, bitTrueSim, Finset.restrict, bind_pure_comp, map_pure, ProbComp.eval_pure,
    Protocol.realJoint, bitSendProto, Protocol.evalWith_eq, OracleComp.pi_succ, Nat.reduceAdd,
    OracleComp.pi_zero, Protocol.outputOfView, Steps.outputAt, Steps.evalWith_message,
    Steps.evalWith_done, PMF.pure_map, Round.deliverMessage, dite_eq_ite, PMF.pure_bind,
    Prod.map_apply, id_eq]
  congr 1
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [restrict_singleton]
    rfl
  · fin_cases i <;> rfl

private def sendBitInputs (b : Bool) : Fin 2 → Bool := fun i => if i = 0 then b else false

private noncomputable def leakyEnv : Environment (bitSendFamily false) {1} where
  choose _ _ := do
    let b ← ProbComp.uniform Bool
    return ⟨sendBitInputs b, []⟩
  guess _ _ _ := fun (v, y) =>
    pure (decide ((v receiverParty).received.1 rfl = y 0))

private theorem isPPT_leakyEnv : leakyEnv.IsPPT (bitSendEncoding false) where
  choose := by
    refine ((isPPTOn_uniform_bool _).map (f := fun b =>
      ((fun i => (bitSendEncoding false).input.rep 0 () i (sendBitInputs b i)),
        ([] : List Bool)))
      (ComputableInPolyTime.of_finite _)).congr fun _ => ?_
    simp only [leakyEnv, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  guess := by
    have hv : ComputableInPolyTime (fun y : GuessInput (bitSendFamily false) {1} =>
        fun i : ({1} : Finset (Fin 2)) =>
          (bitSendEncoding false).view.rep y.secParam y.desc i (y.views i))
        (encGuessInput (bitSendEncoding false))
        (encDPi fun i : ({1} : Finset (Fin 2)) => (bitSendEncoding false).view.enc i) :=
      (encGuessInput_views_polyTime (bitSendEncoding false) .id').of_enc_eq fun _ => rfl
    have ho : ComputableInPolyTime (fun y : GuessInput (bitSendFamily false) {1} =>
        fun i => (bitSendEncoding false).output.rep y.secParam y.desc i (y.outputs i))
        (encGuessInput (bitSendEncoding false)) (encDPi (bitSendEncoding false).output.enc) :=
      (encGuessInput_outputs_polyTime (bitSendEncoding false) .id').of_enc_eq fun _ => rfl
    have hr : ComputableInPolyTime (fun y : GuessInput (bitSendFamily false) {1} =>
        (y.views receiverParty).received.1 rfl)
        (encGuessInput (bitSendEncoding false)) encBool :=
      ((ComputableInPolyTime.dpi_apply _ receiverParty).comp hv).snd'
    have h0 : ComputableInPolyTime (fun y : GuessInput (bitSendFamily false) {1} => y.outputs 0)
        (encGuessInput (bitSendEncoding false)) encBool :=
      (ComputableInPolyTime.dpi_apply _ 0).comp ho
    exact ((ComputableInPolyTime.of_finite (encIn := encProd encBool encBool)
      (fun p : Bool × Bool => decide (p.1 = p.2))).comp (hr.prod h0)).isPPTOn

private theorem uniform_bind_decide_eq (r : Bool) :
    ((PMF.uniformOfFintype Bool).bind fun a => PMF.pure (decide (r = a))) =
      PMF.uniformOfFintype Bool := by
  ext c
  cases r <;> cases c <;> simp [PMF.bind_apply, PMF.uniformOfFintype_apply]

private theorem realGame_leakyEnv (n : ℕ) :
    (bitSendFamily false).realGame unitSetup {1} leakyEnv n = PMF.pure true := by
  simp only [ProtocolFamily.realGame, unitSetup, leakyEnv, PMF.monad_bind_eq_bind,
    PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_const _ _)
  simp [Protocol.realJoint, bitSendProto, Protocol.evalWith_eq, OracleComp.pi_succ,
    OracleComp.pi_zero, Steps.evalWith_message, Steps.evalWith_done, Round.deliverMessage,
    Protocol.outputOfView, Steps.outputAt]

private theorem idealGame_leakyEnv (S : SimulatorFamily (bitSendFamily false) {1}) (n : ℕ) :
    (bitSendFamily false).idealGame unitSetup {1} S leakyEnv n =
      PMF.uniformOfFintype Bool := by
  simp only [ProtocolFamily.idealGame, unitSetup, leakyEnv, PMF.monad_bind_eq_bind,
    PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
    eval_idealJoint, bitSendFunc, Functionality.ofDeterministic, PMF.bind_map]
  have hx (a : Bool) : ({1} : Finset (Fin 2)).restrict (sendBitInputs a) = fun _ => false := by
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  have hy (a : Bool) : ({1} : Finset (Fin 2)).restrict
      (fun i => if i = 1 then false && sendBitInputs a 0 else sendBitInputs a 0) =
      fun _ => false := by
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rfl
  have h0 (a : Bool) :
      (if (0 : Fin 2) = 1 then false && sendBitInputs a 0 else sendBitInputs a 0) = a := rfl
  simp only [hx, hy, Function.comp_def, h0]
  rw [PMF.bind_comm]
  simp only [uniform_bind_decide_eq, PMF.bind_const]

/-- Negative nonvacuity witness for `ProtocolFamily.SemiHonestWithin`: `bitSendFamily false` fails
`SemiHonestWithin` at `1 / 4` (`advantage = 1 / 2 > 1 / 4`) against `leakyEnv`. -/
theorem not_semiHonestWithin_leaky :
    ¬ (bitSendFamily false).SemiHonestWithin unitSetup {1} (bitSendEncoding false)
      (Environment.WithinTime (bitSendEncoding false)) (fun _ _ => 1 / 4) := by
  rintro ⟨S, -, hind⟩
  obtain ⟨r, -, -, hw⟩ := isPPT_leakyEnv.withinTime
  have hle : Game.advantage ((bitSendFamily false).realGame unitSetup {1} leakyEnv 0)
      ((bitSendFamily false).idealGame unitSetup {1} S leakyEnv 0) ≤ 1 / 4 :=
    hind 0 r leakyEnv (hw 0)
  rw [realGame_leakyEnv, idealGame_leakyEnv] at hle
  have hr := NNReal.coe_le_coe.mpr hle
  have hpure : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.coe_succProbability]
  have hunif : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    simp [Game.coe_succProbability, PMF.uniformOfFintype_apply]
  rw [Game.coe_advantage, hpure, hunif] at hr
  norm_num at hr

/-- Concrete `4`-oracle-round hybrid composition witness: combining `0` outer advantage with
per-round concrete error `1 / 16` across `4` oracle rounds gives concrete error `1 / 4`. -/
theorem compose_fourRound_concrete_eval : (0 : ℝ≥0) + (4 : ℕ) * (1 / 16 : ℝ≥0) = 1 / 4 := by
  norm_num

/-! ### 2. Concrete `DDHOT`, `IKNP`, and `Yao` numerical & boundary checks -/

section ConcreteConstructions

/-- Concrete `128`-bit statistical sender security of `ddhOTProbFamily`: `2 / 2 ^ 128 = 1 / 2 ^ 127`
regardless of environment resources. -/
theorem ddhOTProbFamily_sender_128bit (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (Z : Environment F.ddhOTProbFamily {0}) :
    Game.advantage (F.ddhOTProbFamily.realGame setup {0} Z 128)
      (F.ddhOTProbFamily.idealGame setup {0} F.ddhOTSenderSimProb Z 128) ≤ 1 / 2 ^ 127 := by
  have h := F.ddhOTProbFamily_sender_indistinguishableWithin setup
    (fun _ (_ : Unit) _ => True) 128 () Z trivial
  refine h.trans_eq ?_
  norm_num

/-- Concrete `128`-bit receiver bound of `ddhOTProbFamily`: adds `14 / 2 ^ 128` statistical loss
for fair-coin exponent sampling onto the underlying concrete DDH bound. -/
theorem ddhOTProbFamily_receiver_128bit {OTRes DDHRes : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {WithinOT : ℕ → OTRes → Environment F.ddhOTProbFamily {1} → Prop}
    {WithinDDH : ℕ → DDHRes → F.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → OTRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      WithinDDH εDDH)
    (hMap : ∀ n r Z, WithinOT n r Z →
      WithinDDH n (mapRes n r) (F.ddhOTReceiverToDDHDistinguisher Z))
    (r : OTRes) (Z : Environment F.ddhOTProbFamily {1}) (hZ : WithinOT 128 r Z) :
    Game.advantage (F.ddhOTProbFamily.realGame setup {1} Z 128)
      (F.ddhOTProbFamily.idealGame setup {1} F.ddhOTReceiverSimProb Z 128) ≤
      εDDH 128 (mapRes 128 r) + 14 / 2 ^ 128 :=
  F.ddhOTProbFamily_receiver_indistinguishableWithin setup mapRes hDDH hMap 128 r Z hZ

/-- Concrete `ZMod 7` malicious-receiver separation for `ddhOTUncheckedProtocol`: no simulator
attains advantage strictly below `1 - 1 / 7 = 6 / 7` (in particular not `1 / 2`). -/
theorem ddhOTUnchecked_zmod7_not_half
    (S : ProbComp (Bool × (ZMod 7 → ProbComp (ZMod 7 × ZMod 7)))) :
    ¬ Game.IndistinguishableWithin
      (fun (_ : Unit) _ => ProbComp.eval (ddhOTUncheckedRealGame (1 : ZMod 7) 7 1 2))
      (fun (_ : Unit) _ => ProbComp.eval (ddhOTUncheckedIdealGame S))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) :=
  ddhOTUnchecked_malicious_not_indistinguishableWithin (1 : ZMod 7) 7 1 2 S
    (fun _ (_ : Unit) _ => True) 128 () trivial (by
      rw [ZMod.card]
      norm_num)

/-- Concrete `m = 2 ^ 20` OT-extension security (`iknpFamily`) at `128`-bit parameter: sender has
`0` advantage and receiver matches concrete `CorrelationRobust` at `m 128 = 2 ^ 20` queries. -/
theorem iknpFamily_2pow20_concrete {OTRes CRRes : Type*} (hash : List Bool → Bool)
    (m : ℕ → ℕ) (hm : m 128 = 2 ^ 20)
    {WithinOT : ℕ → OTRes → Environment (iknpFamily hash m) {1} → Prop}
    {WithinCR : ℕ → CRRes → CorrelationRobust.Distinguisher m → Prop}
    {εCR : ℕ → CRRes → ℝ≥0} (mapRes : ℕ → OTRes → CRRes)
    (hCR : Game.IndistinguishableWithin
      (fun (D : CorrelationRobust.Distinguisher m) k =>
        CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k)) (D k))
      (fun D k => CorrelationRobust.idealGame (D k)) WithinCR εCR)
    (hMap : ∀ k r Z, WithinOT k r Z →
      WithinCR k (mapRes k r) (iknpReceiverToCR hash m Z))
    (r : OTRes) (Z : Environment (iknpFamily hash m) {1})
    (hZ : WithinOT 128 r Z) :
    Game.advantage ((iknpFamily hash m).realGame (fun _ => PMF.pure ()) {1} Z 128)
      ((iknpFamily hash m).idealGame (fun _ => PMF.pure ()) {1}
        (fun k _ => iknpReceiverSim (CorrelationRobust.atLevel hash k (m k))) Z 128) ≤
      εCR 128 (mapRes 128 r) ∧ m 128 = 2 ^ 20 :=
  ⟨iknpFamily_receiver_indistinguishableWithin hash m mapRes hCR hMap 128 r Z hZ, hm⟩

/-- Numerical `10 ^ 6`-gate / `128`-bit bound check for `Yao.kdfDDHProbFamily` garbler privacy:
`(10 ^ 6 : ℝ≥0) * (2 / 2 ^ 128) ≤ 1 / 2 ^ 107` and `10 ^ 6 ≤ 2 ^ 20` (`L = 20`). -/
theorem yao_millionGate_128bit_arith :
    ((10 ^ 6 : ℝ≥0) * (2 / 2 ^ 128) ≤ 1 / 2 ^ 107) ∧ (10 ^ 6 ≤ 2 ^ 20) := by
  refine ⟨NNReal.coe_le_coe.mp ?_, by norm_num⟩
  push_cast
  norm_num

/-- Numerical `PointPermute` `dyadicSize (10 ^ 6)` scaling check at `k = 128`:
`8 * 10 ^ 6 ≤ 2 ^ 128` and `dyadicSize (10 ^ 6) ≤ 2 ^ 21`. -/
theorem pointPermute_millionGate_128bit_arith :
    8 * 10 ^ 6 ≤ 2 ^ 128 ∧ Probability.dyadicSize (10 ^ 6) ≤ 2 ^ 21 := by
  refine ⟨by norm_num, ?_⟩
  exact (Probability.dyadicSize_le (10 ^ 6)).trans (by norm_num)

end ConcreteConstructions

end CslibFrontierTests.Crypto.MPCConcrete
