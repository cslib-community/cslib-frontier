/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TwoParty
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Set.Finite.List

/-!
# External-`module` tests for `RandSFE.TwoParty`

Exercises the complete public surface of
`CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TwoParty` across all three
two-party malicious GMW hybrids (`OfBitOT`, `OfHCom2`, and `OfHComAnd`) and all four static
corruption sets (`∅`, `{0}`, `{1}`, and `{0, 1}`):

* Positive tests on a growing randomized circuit family (`flipSwapFamily`, `wIn = wRand = wOut =
  κ + 1`) and the degenerate zero-width family (`zeroFam`): strict-PPT certificates, pointwise
  advantage bounds (general, `_of_exact`, `_of_iff`, and exact zero-error `eval_exec` equality for
  `OfHComAnd`), negligibility, concrete `RuntimeBudget` and call-indexed witnesses, asymptotic
  `EmulatesOn` (uncapped and `Profile.execCut`), real-side `ExecCap`, and closed strict-PPT output
  laws.
* Non-steady `AdversaryRequestCostBounded` adversary (`replyStashAdv`) rejected by all three steady
  sources yet accepted by all three `ExecCap` and closed output-law theorems.
* Negative test 1 (`Profile.execCut` echo-doubling separation): `echoDoubleAdv` with
  `echoFeedbackEnv` is accepted by all three uncapped profiles and rejected by
  `randSFEExecCutTarget` and all three `ExecCut` sources.
* Negative test 2 (hidden-randomness single-share witness): replacing `xorRandCircuit` by a circuit
  that reads only corrupted party `0`'s share yields distinguishing advantage at least `2⁻¹`
  against every simulator, whereas `randSFE2ProtocolOf{BitOT,HCom2,HComAnd}` achieve negligible
  error (and `0` on `∅` and `{0, 1}` for `OfHComAnd`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCRandSFETwoParty

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Shared circuit families, scaling environment, and ports -/

/-- Output wire map of `flipSwapFamily`: party `0` gets the tape, party `1` gets party `0`'s input.
-/
private def flipSwapWire (w u : ℕ) : ℕ :=
  if u < w then 2 * w + u else u - w

private theorem flipSwapWire_lt (w : ℕ) (u : Fin (2 * w)) : flipSwapWire w u.val < 2 * w + w := by
  dsimp only [flipSwapWire]
  split_ifs <;> omega

private abbrev wSucc (κ : ℕ) : ℕ := κ + 1

private def flipSwapFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * wSucc κ + wSucc κ) (2 * wSucc κ) :=
  Circuit.wiring _ fun u => ⟨flipSwapWire (wSucc κ) u.val, flipSwapWire_lt (wSucc κ) u⟩

private theorem computable_wSucc : ComputableInPolyTime wSucc encUnary encUnary := by
  realize_ppt

private theorem computable_flipSwapFamily_code :
    ComputableInPolyTime (fun κ => (flipSwapFamily κ).code) encUnary Boolean.encCode := by
  have h : ComputableInPolyTime (fun κ : ℕ => (([] : List (Boolean.Op × List ℕ)),
      (List.range (2 * (κ + 1))).map (flipSwapWire (κ + 1)))) encUnary Boolean.encCode := by
    unfold flipSwapWire
    realize_ppt
  exact h.of_enc_eq fun κ => congrArg Boolean.encCode (Circuit.code_wiring_eq_map fun _ => rfl)

private theorem polynomiallyBounded_flipSwapCap :
    PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => wSucc κ + wSucc κ) wSucc
      (xorRandCircuit 2 wSucc wSucc wSucc flipSwapFamily)) := by
  refine (show PolynomiallyBounded (fun κ =>
      2 * (2 * (wSucc κ + wSucc κ)) + 2 + 3 * (0 + (1 + 2 * (4 * wSucc κ))) +
        2 * wSucc κ) by fun_prop).mono_of_le fun κ => ?_
  rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, size_xorRandCircuit]
  exact le_rfl

private def zeroFam (_ : ℕ) : Circuit Boolean.signature (2 * 0 + 0) (2 * 0) :=
  Circuit.wiring _ id

private def wordPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private theorem computable_sfeInQ {γ : Type} {encIn : γ ↪ List Bool} (i : Fin 2)
    {v : γ → List Bool} (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun x => (sfeFamilyPartyPort 2).query (i, .input (v x)))
      encIn encBits := by
  have hi : ComputableInPolyTime (fun x => SFEInput.input (v x)) encIn sfeFamilyInputPort.query :=
    ((ComputableInPolyTime.optionSome encBits).comp hv).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.const i).prod hi).encoding_comp

/-- Four-query environment scaling with both `κ` and `z`. -/
private def scaleEnv {Q R : Type} (mkQ : ℕ → List Bool → Q) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((0 : Fin 2), .input (List.replicate (κ + 1) true)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((1 : Fin 2), .input (List.replicate κ true ++ z)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr (mkQ κ z))
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl ((0 : Fin 2), .query))
  pure o.isSome

private theorem scaleEnv_isPPT {Q R : Type} (ctl : WordPort Q R) {mkQ : ℕ → List Bool → Q}
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (scaleEnv mkQ).IsPPT (sfeFamilyPartyPort 2) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hv₀ : ComputableInPolyTime (fun e : EnvParam => List.replicate (e.secParam + 1) true)
      encEnvParam encBits := by realize_ppt
  have hv₁ : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true ++ e.aux)
      encEnvParam encBits := by realize_ppt
  have hpair : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux))
      encEnvParam (encProd encUnary encBits) := by realize_ppt
  have hq₀ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInQ 0 hv₀) hlim
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInQ 1 hv₁) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hmkQ.comp hpair) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query (0, .query))) hlim
  have hdec : ComputableInPolyTime (fun w : List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode w).isSome) encBits encBool := by
    have := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
    realize_ppt
  exact (hq₀.seq (hq₁.seq (hq₂.seq (hq₃.map hdec)))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      simp only [scaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        map_eq_bind_pure_comp, iE, WordInterface.exec, WordInterface.sum,
        WordInterface.net, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
      rfl)

private theorem scaleEnv_cost {Q R : Type} (ctl : WordPort Q R) {mkQ : ℕ → List Bool → Q}
    (hmkQ : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (mkQ p.1 p.2))
      (encProd encUnary encBits) encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort 2) ctl (scaleEnv (R := R) mkQ) := by
  have hv₀ : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate (p.1 + 1) true)
      (encProd encUnary encBits) encBits := by realize_ppt
  have hv₁ : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true ++ p.2)
      (encProd encUnary encBits) encBits := by realize_ppt
  have _ := computable_sfeInQ 0 hv₀
  have _ := computable_sfeInQ 1 hv₁
  let port := sfeFamilyPartyPort 2
  exact ⟨fun p =>
      ((port.query (0, .input (List.replicate (p.1 + 1) true))).length + 1) +
      (((port.query (1, .input (List.replicate p.1 true ++ p.2))).length + 1) +
      (((ctl.query (mkQ p.1 p.2)).length + 1) +
      (((port.query (0, .query)).length + 1) + 0))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem isQueryBounded_scaleEnv {Q R : Type} (mkQ : ℕ → List Bool → Q)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (scaleEnv (R := R) mkQ κ z) 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private def coinMsgQ (κ : ℕ) (_ : List Bool) : List Bool :=
  encProd encUnary encBits (κ, [])

private theorem computable_coinMsgQ :
    ComputableInPolyTime (fun p : ℕ × List Bool => wordPort.query (coinMsgQ p.1 p.2))
      (encProd encUnary encBits) encBits := by
  have : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, ([] : List Bool)))
      (encProd encUnary encBits) (encProd encUnary encBits) := by realize_ppt
  exact this.encoding_comp

/-! ### Positive tests: all three two-party endpoints -/

private abbrev BotQ := RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfBitOTNetQ
private abbrev BotR := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfBitOTNetR
private abbrev Hc2Q := RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ
private abbrev Hc2R := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHCom2NetR
private abbrev HcaQ := RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHComAndNetQ
private abbrev HcaR := RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHComAndNetR

/-- Bit-OT endpoint: covers all 25 exported declarations across every corruption set and both
`flipSwapFamily` and `zeroFam`. -/
private example {Q R : Type} (ctl : WordPort Q R) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let port := randSFE2OfBitOTRealNetPort
    let D := dummyAdversary 2 BotQ BotR
    let π := randSFE2ProtocolOfBitOT wSucc wSucc wSucc flipSwapFamily
    let S := randSFE2SimOfBitOT wSucc wSucc wSucc flipSwapFamily
    let F := (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) BotQ BotR :=
      scaleEnv fun _ _ => .inr (.inl ())
    π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort ∧
      S.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      advantage π F D (compSim S D) C Z κ z ≤
        randSFE2OfBitOTErr wSucc wSucc wSucc flipSwapFamily κ 4 ∧
      advantage π F D (compSim S D) {0} Z κ z ≤
        authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun κ => wSucc κ + wSucc κ) wSucc
          (xorRandCircuit 2 wSucc wSucc wSucc flipSwapFamily)) κ ∧
      advantage π F D (compSim S D) ∅ Z κ z ≤
        (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wSucc κ + wSucc κ) wSucc
          (xorRandCircuit 2 wSucc wSucc wSucc flipSwapFamily))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      Negligible (fun κ => randSFE2OfBitOTErr wSucc wSucc wSucc flipSwapFamily κ 4) ∧
      Computational.ConcreteEmulates (randSFE2OfBitOTCallSource ctl)
        (maliciousGMWCircuitFamilyCallTarget 2 ctl) π F (fun _ q => q)
        (randSFE2OfBitOTErr wSucc wSucc wSucc flipSwapFamily) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfBitOTSource ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort port
        π D C Z := by
  intro port D π S F Z
  have hw := computable_wSucc
  have hcode := computable_flipSwapFamily_code
  have hD : (randSFE2OfBitOTSource port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  have hcost := scaleEnv_cost (R := BotR) (mkQ := fun _ _ => .inr (.inl ())) port (.const _)
  have hZ := scaleEnv_isPPT (R := BotR) (mkQ := fun _ _ => .inr (.inl ())) port (.const _)
  have hcw := randSFE2OfBitOT_execCut_concreteWitness_of_syncBarrier flipSwapFamily hw hw hcode hD
  have _ : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R ℕ :=
    randSFE2ExecCutCallTarget wSucc wSucc wSucc flipSwapFamily ctl
  have _ := randSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier flipSwapFamily hw hw hcode
    (ctl := ctl)
  have _ := isPPT_real_exec_randSFE2OfBitOT_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hZ hcost
  have _ := isPPT_ideal_exec_randSFE2OfBitOT_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hZ hcost
  have htest : (randSFE2OfBitOTExecCutCallSource port).tester κ 4 D C Z
      (fun κ => pure (encUnary κ)) :=
    ⟨⟨hZ, hcost⟩, .inr fun z' _ => by
      rw [absorbAdversary_dummy]
      exact isQueryBounded_scaleEnv _ κ z'⟩
  have _ := hcw.carry κ 4 C Z (fun κ => pure (encUnary κ)) htest
  have _ := randSFE2OfBitOT_emulatesOn_execCut_of_syncBarrier zeroFam (.const 0) (.const 0)
    (.const (encOut := Boolean.encCode) (zeroFam 0).code) (ctl := ctl)
  exact ⟨randSFE2ProtocolOfBitOT_isPPT flipSwapFamily hw hw hcode,
    randSFE2SimOfBitOT_isPPT flipSwapFamily hw hw hcode,
    advantage_randSFE2OfBitOT_compSim_le wSucc wSucc wSucc flipSwapFamily D C Z κ 4 z (by
      rw [absorbAdversary_dummy]
      exact isQueryBounded_scaleEnv _ κ z),
    advantage_randSFE2OfBitOT_compSim_le_of_exact wSucc wSucc wSucc flipSwapFamily D
      (by decide) Z κ z,
    advantage_randSFE2OfBitOT_compSim_le_of_iff wSucc wSucc wSucc flipSwapFamily D
      (by decide) Z κ z,
    negligible_randSFE2OfBitOTErr flipSwapFamily polynomiallyBounded_flipSwapCap (.const 4),
    fun _ hA => ⟨_, randSFE2OfBitOT_concreteWitness_of_syncBarrier flipSwapFamily hw hw hcode hA⟩,
    randSFE2OfBitOT_emulatesOn_of_syncBarrier flipSwapFamily hw hw hcode,
    execCap_randSFE2ProtocolOfBitOT_of_cost flipSwapFamily hw hw hcode hD.1
      hD.2.requestCostBounded C hcost⟩

/-- `(fHCom2Word, fMulOTWord)` endpoint: covers all 22 exported declarations, explicit
`RuntimeBudget` non-vacuity, and zero-state `RuntimeBudget` rejection. -/
private example {Q R : Type} (ctl : WordPort Q R) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let port := randSFE2OfHCom2RealNetPort
    let D := dummyAdversary 2 Hc2Q Hc2R
    let π := randSFE2ProtocolOfHCom2 wSucc wSucc wSucc flipSwapFamily
    let S := randSFE2SimOfHCom2 wSucc wSucc wSucc flipSwapFamily
    let F := (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Hc2Q Hc2R :=
      scaleEnv fun _ _ => .inr (.inl ())
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort ∧
      S.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      advantage π F D (compSim S D) C Z κ z ≤
        randSFE2OfHCom2Err wSucc wSucc wSucc flipSwapFamily κ ∧
      advantage π F D (compSim S D) ∅ Z κ z ≤
        (mulExtCap (authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wSucc κ + wSucc κ) wSucc
          (xorRandCircuit 2 wSucc wSucc wSucc flipSwapFamily))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ ∧
      Negligible (randSFE2OfHCom2Err wSucc wSucc wSucc flipSwapFamily) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2Source ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHCom2ExecCutSource ctl)
        (randSFEExecCutTarget 2 wSucc wSucc wSucc flipSwapFamily ctl) π F ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ k, (randSFE2OfHCom2RuntimeSource port).tester k (budget k) D C Z draw ∧
          Game.advantage (Computational.sampled (exec π D C Z) draw k)
            (Computational.sampled (exec F (compSim S D) C Z) draw k) ≤
            randSFE2OfHCom2Err wSucc wSucc wSucc flipSwapFamily k) ∧
      ¬ (randSFE2OfHCom2RuntimeSource port).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw := by
  intro port D π S F Z draw
  have hw := computable_wSucc
  have hcode := computable_flipSwapFamily_code
  have hD : (randSFE2OfHCom2Source port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  have hcost := scaleEnv_cost (R := Hc2R) (mkQ := fun _ _ => .inr (.inl ())) port (.const _)
  have hZ := scaleEnv_isPPT (R := Hc2R) (mkQ := fun _ _ => .inr (.inl ())) port (.const _)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hwit := randSFE2OfHCom2_concreteWitness_of_syncBarrier flipSwapFamily hw hw hcode hD
  have hcut := randSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier flipSwapFamily hw hw hcode hD
  have _ := execCap_randSFE2ProtocolOfHCom2_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hcost
  have _ := isPPT_real_exec_randSFE2OfHCom2_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hZ hcost
  have _ := isPPT_ideal_exec_randSFE2OfHCom2_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hZ hcost
  have _ := hcut.carry 0 (budget 0) C Z draw ⟨hcost, Nat.zero_le _, hrun 0⟩
  have _ := randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier zeroFam (.const 0) (.const 0)
    (.const (encOut := Boolean.encCode) (zeroFam 0).code) (ctl := ctl)
  refine ⟨randSFE2ProtocolOfHCom2_isPPT flipSwapFamily hw hw hcode,
    randSFE2SimOfHCom2_isPPT flipSwapFamily hw hw hcode,
    advantage_randSFE2OfHCom2_compSim_le wSucc wSucc wSucc flipSwapFamily D C Z κ z,
    advantage_randSFE2OfHCom2_compSim_le_of_iff wSucc wSucc wSucc flipSwapFamily D
      (by decide) Z κ z,
    negligible_randSFE2OfHCom2Err flipSwapFamily polynomiallyBounded_flipSwapCap,
    randSFE2OfHCom2_emulatesOn_of_syncBarrier flipSwapFamily hw hw hcode,
    randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier flipSwapFamily hw hw hcode,
    ⟨budget, hpoly, fun k => ⟨⟨trivial, Nat.zero_le _, hrun k⟩,
      hwit.bound k (budget k) C Z draw ⟨trivial, Nat.zero_le _, hrun k⟩⟩⟩,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun⟩

/-- `(fHComAndWord, fMulOTWord)` endpoint: covers all 22 exported declarations, exact zero-error
equality at `∅` and `{0, 1}`, explicit `RuntimeBudget` non-vacuity, and zero-state rejection. -/
private example {Q R : Type} (ctl : WordPort Q R) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let port := randSFE2OfHComAndRealNetPort
    let D := dummyAdversary 2 HcaQ HcaR
    let π := randSFE2ProtocolOfHComAnd wSucc wSucc wSucc flipSwapFamily
    let S := randSFE2SimOfHComAnd wSucc wSucc wSucc flipSwapFamily
    let F := (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
    let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) HcaQ HcaR :=
      scaleEnv fun _ _ => .inr (.inl ())
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort ∧
      S.IsPPT (sfeFamilyIdealNetPort 2) port ∧
      (exec π D ∅ Z κ z).eval = (exec F (compSim S D) ∅ Z κ z).eval ∧
      (exec π D Finset.univ Z κ z).eval = (exec F (compSim S D) Finset.univ Z κ z).eval ∧
      advantage π F D (compSim S D) C Z κ z ≤
        randSFE2OfHComAndErr wSucc wSucc wSucc flipSwapFamily κ ∧
      Negligible (randSFE2OfHComAndErr wSucc wSucc wSucc flipSwapFamily) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndSource ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl (randSFE2OfHComAndExecCutSource ctl)
        (randSFEExecCutTarget 2 wSucc wSucc wSucc flipSwapFamily ctl) π F ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ k, (randSFE2OfHComAndRuntimeSource port).tester k (budget k) D C Z draw ∧
          Game.advantage (Computational.sampled (exec π D C Z) draw k)
            (Computational.sampled (exec F (compSim S D) C Z) draw k) ≤
            randSFE2OfHComAndErr wSucc wSucc wSucc flipSwapFamily k) ∧
      ¬ (randSFE2OfHComAndRuntimeSource port).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw := by
  intro port D π S F Z draw
  have hw := computable_wSucc
  have hcode := computable_flipSwapFamily_code
  have hD : (randSFE2OfHComAndSource port).Eligible port D :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  have hcost := scaleEnv_cost (R := HcaR) (mkQ := fun _ _ => .inr (.inl ())) port (.const _)
  have hZ := scaleEnv_isPPT (R := HcaR) (mkQ := fun _ _ => .inr (.inl ())) port (.const _)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.id' (encIn := encUnary)).encoding_comp.isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hwit := randSFE2OfHComAnd_concreteWitness_of_syncBarrier flipSwapFamily hw hw hcode hD
  have hcut := randSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier
    flipSwapFamily hw hw hcode hD
  have _ := execCap_randSFE2ProtocolOfHComAnd_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hcost
  have _ := isPPT_real_exec_randSFE2OfHComAnd_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hZ hcost
  have _ := isPPT_ideal_exec_randSFE2OfHComAnd_of_cost flipSwapFamily hw hw hcode hD.1
    hD.2.requestCostBounded C hZ hcost
  have _ := hcut.carry 0 (budget 0) C Z draw ⟨hcost, Nat.zero_le _, hrun 0⟩
  have _ := randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier zeroFam (.const 0) (.const 0)
    (.const (encOut := Boolean.encCode) (zeroFam 0).code) (ctl := ctl)
  refine ⟨randSFE2ProtocolOfHComAnd_isPPT flipSwapFamily hw hw hcode,
    randSFE2SimOfHComAnd_isPPT flipSwapFamily hw hw hcode,
    eval_exec_randSFE2OfHComAnd_compSim_eq wSucc wSucc wSucc flipSwapFamily D (by decide) Z κ z,
    eval_exec_randSFE2OfHComAnd_compSim_eq wSucc wSucc wSucc flipSwapFamily D (by decide) Z κ z,
    advantage_randSFE2OfHComAnd_compSim_le wSucc wSucc wSucc flipSwapFamily D C Z κ z,
    negligible_randSFE2OfHComAndErr flipSwapFamily polynomiallyBounded_flipSwapCap,
    randSFE2OfHComAnd_emulatesOn_of_syncBarrier flipSwapFamily hw hw hcode,
    randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier flipSwapFamily hw hw hcode,
    ⟨budget, hpoly, fun k => ⟨⟨trivial, Nat.zero_le _, hrun k⟩,
      hwit.bound k (budget k) C Z draw ⟨trivial, Nat.zero_le _, hrun k⟩⟩⟩,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun⟩

/-! ### Non-steady `AdversaryRequestCostBounded` adversary -/

/-- Retains the encoded network reply to a fixed query `q` across activations. -/
private def replyStashAdv {Q R : Type} (net : WordPort Q R) (q : Q) :
    Adversary 2 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => (fun r => (s, net.reply r)) <$> queryNet q }

private theorem replyStashAdv_isPPT {Q R : Type} (net : WordPort Q R) (q : Q) :
    (replyStashAdv net q).IsPPT net wordPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2)
    (encFinite (WordInterface.net wordPort).Channel) encBits
  obtain ⟨bound, hbound, hle⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq := iN.isOraclePPTOn_lowerWith_query (input := EArg) (query := fun _ => q)
    (limit := fun x => x.1.replyBound) (.const _) (.const _) (by
      unfold EArg encHandlerCall
      fun_prop)
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
            handle := (hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)).of_eq fun _ => by
              dsimp only [wordHandle, replyStashAdv, StateT.run]
              rw [ProbOracleComp.lowerWith_map, Functor.map_map, Functor.map_map]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hbound.comp
              (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
            preserve := fun p _ _ _ hy => by
              dsimp only [wordHandle, replyStashAdv, StateT.run] at hy
              rw [ProbOracleComp.lowerWith_map, Functor.map_map] at hy
              obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
              obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q hr
              have hb := hle p q u
              rw [List.take_of_length_le hu] at hb
              exact hb.trans (Nat.le_add_left _ _) }⟩

private theorem replyStashAdv_cost {Q R : Type} (net : WordPort Q R) (q : Q) :
    AdversaryRequestCostBounded net wordPort (replyStashAdv net q) :=
  ⟨fun _ _ => (net.query q).length + 1, .const _, fun _ _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)⟩

private theorem not_steady_replyStashAdv {Q R : Type} (net : WordPort Q R) (q : Q)
    {r : ℕ → R} (hr : Function.Injective r) :
    ¬ SteadyAdversaryAdmissible net wordPort (replyStashAdv net q) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s₀ : (replyStashAdv net q 0 ∅).State := ([] : List Bool)
  let req : (WordInterface.net wordPort).Channel × List Bool := ((), [])
  refine Set.infinite_of_injective_forall_mem (f := fun k => (cert.codec 0 ∅).enc (net.reply (r k)))
    (fun _ _ h => hr (net.reply.injective ((cert.codec 0 ∅).enc.injective h))) (fun k => ?_)
    (List.finite_length_le Bool (((cert.codec 0 ∅).enc s₀).length + cert.growth ⟨0, 0, ∅⟩ []))
  let lim := (net.reply (r k)).length
  have hmem : (encBits [], (cert.codec 0 ∅).enc (net.reply (r k))) ∈ OracleComp.support
      (wordHandle (replyStashAdv net q) (WordInterface.net net) (WordInterface.net wordPort)
        cert.codec ⟨0, lim, ∅⟩ req ((cert.codec 0 ∅).enc s₀)) := by
    rw [wordHandle, WordCodec.decode_enc]
    dsimp only [replyStashAdv, StateT.run]
    rw [ProbOracleComp.lowerWith_map, Functor.map_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨r k,
      (WordInterface.net net).mem_support_lowerWith_query q (r k) lim le_rfl, rfl⟩
  exact (cert.preserve ⟨0, lim, ∅⟩ req s₀ _ hmem).trans
    (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ lim []) _)

/-- `replyStashAdv` is rejected by all three steady sources yet accepted by all three `ExecCap`
and closed output-law theorems. -/
private example (C : Finset (Fin 2)) :
    let Ab := replyStashAdv randSFE2OfBitOTRealNetPort (.inl ((1 : Fin 2), SFEInput.query))
    let A2 := replyStashAdv randSFE2OfHCom2RealNetPort (.inl ((1 : Fin 2), SFEInput.query))
    let Aa := replyStashAdv randSFE2OfHComAndRealNetPort (.inl ((1 : Fin 2), SFEInput.query))
    let Z := scaleEnv (R := List Bool) coinMsgQ
    ¬ (randSFE2OfBitOTSource wordPort).Eligible wordPort Ab ∧
      ¬ (randSFE2OfHCom2Source wordPort).Eligible wordPort A2 ∧
      ¬ (randSFE2OfHComAndSource wordPort).Eligible wordPort Aa ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort wordPort
        (randSFE2ProtocolOfBitOT wSucc wSucc wSucc flipSwapFamily) Ab C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort wordPort
        (randSFE2ProtocolOfHCom2 wSucc wSucc wSucc flipSwapFamily) A2 C Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort wordPort
        (randSFE2ProtocolOfHComAnd wSucc wSucc wSucc flipSwapFamily) Aa C Z ∧
      IsPPT encBool (fun κ z => exec
        (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
        (compSim (randSFE2SimOfBitOT wSucc wSucc wSucc flipSwapFamily) Ab) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec
        (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
        (compSim (randSFE2SimOfHCom2 wSucc wSucc wSucc flipSwapFamily) A2) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec
        (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
        (compSim (randSFE2SimOfHComAnd wSucc wSucc wSucc flipSwapFamily) Aa) C Z κ z) := by
  intro Ab A2 Aa Z
  have hw := computable_wSucc
  have hcode := computable_flipSwapFamily_code
  have hinj {R' : Type} : Function.Injective
      (fun k : ℕ => (.inl (some (.output (encUnary k))) : Option (SFEOutput (List Bool)) ⊕ R')) :=
    fun _ _ h => encUnary.injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj h)))
  have hZ := scaleEnv_isPPT wordPort computable_coinMsgQ
  have hcost := scaleEnv_cost wordPort computable_coinMsgQ
  exact ⟨fun h => not_steady_replyStashAdv _ _ hinj h.2,
    fun h => not_steady_replyStashAdv _ _ hinj h.2,
    fun h => not_steady_replyStashAdv _ _ hinj h.2,
    execCap_randSFE2ProtocolOfBitOT_of_cost flipSwapFamily hw hw hcode
      (replyStashAdv_isPPT _ _) (replyStashAdv_cost _ _) C hcost,
    execCap_randSFE2ProtocolOfHCom2_of_cost flipSwapFamily hw hw hcode
      (replyStashAdv_isPPT _ _) (replyStashAdv_cost _ _) C hcost,
    execCap_randSFE2ProtocolOfHComAnd_of_cost flipSwapFamily hw hw hcode
      (replyStashAdv_isPPT _ _) (replyStashAdv_cost _ _) C hcost,
    isPPT_ideal_exec_randSFE2OfBitOT_of_cost flipSwapFamily hw hw hcode
      (replyStashAdv_isPPT _ _) (replyStashAdv_cost _ _) C hZ hcost,
    isPPT_ideal_exec_randSFE2OfHCom2_of_cost flipSwapFamily hw hw hcode
      (replyStashAdv_isPPT _ _) (replyStashAdv_cost _ _) C hZ hcost,
    isPPT_ideal_exec_randSFE2OfHComAnd_of_cost flipSwapFamily hw hw hcode
      (replyStashAdv_isPPT _ _) (replyStashAdv_cost _ _) C hZ hcost⟩

/-! ### Negative test 1: `Profile.execCut` echo-doubling separation (`#10521`) -/

/-- Stateless adversary answering every control word `w` with `w ++ w`. -/
private def echoDoubleAdv (Q R : Type) : Adversary 2 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem echoDoubleAdv_isPPT {Q R : Type} (net : WordPort Q R) :
    (echoDoubleAdv Q R).IsPPT net wordPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
      EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{ codec := fun _ _ => punitWordCodec
           init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
           handle := (((hreq.bitsAppend hreq).prod (.const ([] : List Bool))).isOraclePPTOn).congr
             fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
           normalize := .const []
           growth := fun _ _ => 0
           growth_poly := .const 0
           preserve := fun _ _ _ _ hx => by
             obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
             exact le_rfl }⟩

private theorem echoDoubleAdv_steady {Q R : Type} (net : WordPort Q R) :
    SteadyAdversaryAdmissible net wordPort (echoDoubleAdv Q R) where
  steady := by
    obtain ⟨a⟩ := echoDoubleAdv_isPPT net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private abbrev EchoSpec :=
  execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool)

/-- Environment feeding each control reply back as the next control request for `κ + 1` rounds. -/
private def echoFeedbackEnv :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := EchoSpec) (.inr w)) [true]
    pure true

private theorem echoFeedbackEnv_isPPT :
    echoFeedbackEnv.IsPPT (sfeFamilyPartyPort 2) wordPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) wordPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (step := step) (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ _ hn => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hn
      simpa only [encBits_apply] using
        (List.length_take_le e.replyBound u).trans (Nat.le_add_left _ _))
  refine (hloop.map (.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [echoFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem isQueryBounded_echoFeedbackEnv (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (echoFeedbackEnv κ z) (κ + 1) := by
  have hiter (k : ℕ) (w : List Bool) : OracleComp.IsQueryBounded
      (OracleComp.iterate k (fun u => ProbOracleComp.query (spec := EchoSpec) (.inr u)) w) k := by
    induction k generalizing w with
    | zero => exact OracleComp.IsCostBounded.pure _ 0
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind]
      exact ((OracleComp.IsCostBounded.query _).bind ih).mono (by omega)
  exact (hiter (κ + 1) [true]).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem two_pow_le_of_echoFit {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I EchoSpec}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfeFamilyPartyPort 2) wordPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query (spec := EchoSpec) (.inr u)) w >>=
        fun _ => pure true) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := EchoSpec) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_advCap_echoFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) net wordPort S C echoFeedbackEnv := by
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
  have h := two_pow_le_of_echoFit (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-- All three endpoints exhibit the `#10521` echo-doubling separation across every corruption set.
-/
private example (C : Finset (Fin 2)) :
    let Ab := echoDoubleAdv BotQ BotR
    let A2 := echoDoubleAdv Hc2Q Hc2R
    let Aa := echoDoubleAdv HcaQ HcaR
    let Sb := compSim (randSFE2SimOfBitOT wSucc wSucc wSucc flipSwapFamily) Ab
    let S2 := compSim (randSFE2SimOfHCom2 wSucc wSucc wSucc flipSwapFamily) A2
    let Sa := compSim (randSFE2SimOfHComAnd wSucc wSucc wSucc flipSwapFamily) Aa
    let tgt := randSFEExecCutTarget 2 wSucc wSucc wSucc flipSwapFamily wordPort
    let F := (fsfeRandCircuitFamily 2 wSucc wSucc wSucc flipSwapFamily).toProtocol
    (randSFE2OfBitOTSource wordPort).Tests (sfeFamilyPartyPort 2) wordPort Ab C echoFeedbackEnv ∧
      (randSFE2OfHCom2Source wordPort).Tests (sfeFamilyPartyPort 2) wordPort A2 C echoFeedbackEnv ∧
      (randSFE2OfHComAndSource wordPort).Tests (sfeFamilyPartyPort 2) wordPort Aa C
        echoFeedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) wordPort Sb C echoFeedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) wordPort S2 C echoFeedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) wordPort Sa C echoFeedbackEnv ∧
      ¬ (randSFE2OfBitOTExecCutSource wordPort).Tests (sfeFamilyPartyPort 2) wordPort
        Ab C echoFeedbackEnv ∧
      ¬ (randSFE2OfHCom2ExecCutSource wordPort).Tests (sfeFamilyPartyPort 2) wordPort
        A2 C echoFeedbackEnv ∧
      ¬ (randSFE2OfHComAndExecCutSource wordPort).Tests (sfeFamilyPartyPort 2) wordPort
        Aa C echoFeedbackEnv ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 2) wordPort (randSFE2OfBitOTSource wordPort) tgt
        (randSFE2ProtocolOfBitOT wSucc wSucc wSucc flipSwapFamily) F Ab Sb := by
  intro Ab A2 Aa Sb S2 Sa tgt F
  have hw := computable_wSucc
  have hcode := computable_flipSwapFamily_code
  have hno {S₀ : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (SFEBackdoor 2) (SFEBackdoorReply 2) (List Bool) (List Bool)}
      (h : ∀ κ w s, ∃ s', ((S₀ κ C).handle w).run s = pure (w ++ w, s'))
      (ht : tgt.Tests (sfeFamilyPartyPort 2) wordPort S₀ C echoFeedbackEnv) : False :=
    not_advCap_echoFeedbackEnv (net := (sfeFamilyPartyPort 2).sum (sfeBackPort 2)) C h ht.2.1
  have hnoB : ¬ tgt.Tests (sfeFamilyPartyPort 2) wordPort Sb C echoFeedbackEnv :=
    hno (fun _ _ s => ⟨s, by
      simp [Sb, Ab, compSim, Machine.comp, echoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩)
  have hno2 : ¬ tgt.Tests (sfeFamilyPartyPort 2) wordPort S2 C echoFeedbackEnv :=
    hno (fun _ _ s => ⟨s, by
      simp [S2, A2, compSim, Machine.comp, echoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩)
  have hnoA : ¬ tgt.Tests (sfeFamilyPartyPort 2) wordPort Sa C echoFeedbackEnv :=
    hno (fun _ _ s => ⟨s, by
      simp [Sa, Aa, compSim, Machine.comp, echoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩)
  have hAb : (randSFE2OfBitOTExecCutSource wordPort).Eligible wordPort Ab :=
    ⟨echoDoubleAdv_isPPT _, echoDoubleAdv_steady _⟩
  have hA2 : (randSFE2OfHCom2ExecCutSource wordPort).Eligible wordPort A2 :=
    ⟨echoDoubleAdv_isPPT _, echoDoubleAdv_steady _⟩
  have hAa : (randSFE2OfHComAndExecCutSource wordPort).Eligible wordPort Aa :=
    ⟨echoDoubleAdv_isPPT _, echoDoubleAdv_steady _⟩
  have hqb (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary C Ab echoFeedbackEnv κ z) (2 * κ + 3) := by
    have hM : (liftAdversary (n := 2) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (Ab κ C)).IsBounded 1 :=
      ⟨.pure _ _, fun q s => by
        rcases q with q | w
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)⟩
    have h := Machine.isQueryBounded_link hM (isQueryBounded_echoFeedbackEnv κ z)
    have h2 : OracleComp.IsQueryBounded (absorbAdversary C Ab echoFeedbackEnv κ z) (2 * κ + 3) :=
      h.mono (by omega)
    exact h2.of_le fun s => by cases s <;> simp
  have hbitTest : (randSFE2OfBitOTSource wordPort).Tests (sfeFamilyPartyPort 2) wordPort
      Ab C echoFeedbackEnv :=
    ⟨echoFeedbackEnv_isPPT, .inr ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 3, fun κ z => by
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        using hqb κ z⟩⟩
  exact ⟨hbitTest, ⟨echoFeedbackEnv_isPPT, trivial⟩, ⟨echoFeedbackEnv_isPPT, trivial⟩,
    hnoB, hno2, hnoA,
    fun h => hnoB ⟨h.1, execCap_fsfeRandCircuitFamily_of_cost flipSwapFamily
      (computable_wOut_of_code 2 hcode).polynomiallyBounded
      (hAb.2.isPPT_compSim (randSFE2SimOfBitOT_isPPT flipSwapFamily hw hw hcode)) C h.2⟩,
    fun h => hno2 ⟨h.1, execCap_fsfeRandCircuitFamily_of_cost flipSwapFamily
      (computable_wOut_of_code 2 hcode).polynomiallyBounded
      (hA2.2.isPPT_compSim (randSFE2SimOfHCom2_isPPT flipSwapFamily hw hw hcode)) C h.2⟩,
    fun h => hnoA ⟨h.1, execCap_fsfeRandCircuitFamily_of_cost flipSwapFamily
      (computable_wOut_of_code 2 hcode).polynomiallyBounded
      (hAa.2.isPPT_compSim (randSFE2SimOfHComAnd_isPPT flipSwapFamily hw hw hcode)) C h.2⟩,
    fun h => hnoB (h.carry C echoFeedbackEnv hbitTest)⟩

/-! ### Negative test 2: hidden-randomness single-share witness -/

private def coinFlipFam (_ : ℕ) : Circuit Boolean.signature (2 * 0 + 1) (2 * 1) :=
  Circuit.wiring _ fun _ => 0

private def oneShareFam (_ : ℕ) : Circuit Boolean.signature (2 * (0 + 1)) (2 * 1) :=
  Circuit.wiring _ fun _ => 0

private def oneShareProt : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) :=
  compose (randSFEHybrid 2 fun _ => 1)
    (fsfeCircuitFamily 2 (fun _ => 0 + 1) (fun _ => 1) oneShareFam).toProtocol

private abbrev flipIdeal :=
  (fsfeRandCircuitFamily 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam).toProtocol

private def isZeroOut : Option (SFEOutput (List Bool)) → Bool
  | some (.output [false]) => true
  | _ => false

private def oneShareSetup :
    ProbOracleComp (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RandSFERealQ 2) (RandSFERealR 2)) Unit := do
  let _ ← ProbOracleComp.query (.inl ((1 : Fin 2), .input []))
  let _ ← ProbOracleComp.query (.inr (.inr (.inr (.inl ((0 : Fin 2), .input [false])))))
  let _ ← ProbOracleComp.query (.inr (.inr (.inr (.inr (.deliver 1)))))
  pure ()

private def oneShareEnv : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RandSFERealQ 2) (RandSFERealR 2) := fun _ _ => do
  let _ ← oneShareSetup
  let o ← ProbOracleComp.query (.inl ((1 : Fin 2), .query))
  pure (isZeroOut o)

private def coinInv (κ : ℕ) (s : RandSFEFamilyState 2) : Prop :=
  s.tape.length = 1 ∧ s.base.Valid (fun _ => 0) κ

private noncomputable def coinVal (s : RandSFEFamilyState 2) : PMF Bool :=
  if s.base.sfe.allSubmitted then PMF.pure (decide (s.tape = [false]))
  else (BitString.uniformList 1).map fun r => decide (r = [false])

private theorem coinVal_input (κ : ℕ) (i : Fin 2) (x : SFEInput (List Bool))
    {s : RandSFEFamilyState 2} (hs : coinInv κ s) :
    ((RandSFEFamilyState.input (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam i x s).eval.bind
      fun y => coinVal y.2) = coinVal s ∧
    ∀ y ∈ (RandSFEFamilyState.input (fun _ => 0) (fun _ => 1) (fun _ => 1)
      coinFlipFam i x s).eval.support, coinInv κ y.2 := by
  cases x with
  | query => exact ⟨PMF.pure_bind _ _, fun y hy => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs⟩
  | input v =>
    let b := s.base.submit (fun _ => 0) i v
    have hI t (ht : t.length = 1) : coinInv κ ⟨b, t⟩ := ⟨ht, hs.2.inputWith _ i (.input v)⟩
    dsimp only [RandSFEFamilyState.input]
    split_ifs with h
    · rw [ProbComp.eval_map, BitString.eval_uniformBits, hs.1]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨by
          have hb : (b.sfe.inputs 0).isSome = true ∧ (b.sfe.inputs 1).isSome = true := by
            simpa only [SFEState.allSubmitted_eq_true, Fin.forall_fin_two] using h.2
          simp [coinVal, h.1, b, hb, PMF.map, Function.comp_def],
        fun y hy => by
          obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
          exact hI r (BitString.length_of_mem_support_uniformList hr)⟩
    · have hall : b.sfe.allSubmitted = s.base.sfe.allSubmitted := by
        cases hs0 : s.base.sfe.allSubmitted
        · simpa only [hs0, Bool.not_false, Bool.true_and, Bool.not_eq_true] using h
        · simp only [b, SFEFamilyState.submit, SFEFamilyState.inputWith, SFEState.input]
          split_ifs <;> first | exact hs0 | fin_cases i <;> simp_all [SFEState.allSubmitted_eq_true]
      exact ⟨by
          rw [ProbComp.eval_pure, PMF.pure_bind]
          change coinVal ⟨b, s.tape⟩ = coinVal s
          simp only [coinVal, hall],
        fun y hy => by
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
          exact hI s.tape hs.1⟩

private theorem coinVal_eq_of_isZero {κ : ℕ} {s : RandSFEFamilyState 2} (hs : coinInv κ s)
    (h : isZeroOut (s.base.sfe.partyOutput
      (randCircuitEval 2 0 1 1 (coinFlipFam s.base.secParam) s.tape) 1) = true) :
    coinVal s = PMF.pure true := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hs.1
  by_cases hall : ∀ i : Fin 2, (s.base.sfe.inputs i).isSome
  · simp only [SFEState.partyOutput, SFEState.eval?, dite_eq_left hall,
      show (fun i => (s.base.sfe.inputs i).get (hall i)) = fun _ => []
        from funext fun i => List.length_eq_zero_iff.mp (hs.2.inputs_length i _ (by simp)), hb,
      show randCircuitEval 2 0 1 1 (coinFlipFam s.base.secParam) [b] (fun _ => []) 1 = [b]
        from by cases b <;> rfl,
      Option.map_some, coinVal, ite_eq_left ((SFEState.allSubmitted_eq_true _).mpr hall)] at h ⊢
    cases b <;> first | rfl | (split_ifs at h <;> simp [isZeroOut] at h)
  · cases s.base.sfe.delivered 1 <;>
      simp [SFEState.partyOutput, SFEState.eval?, hall, isZeroOut] at h

private theorem coinRun_preserves {ιE : Type} {E : ιE → Type} (P : Machine OracleSpec.empty E)
    {Inv : P.State → Prop} {K : P.State → PMF Bool}
    (hP : ∀ q s, Inv s →
      ((Machine.closeEval ((P.handle q).run s)).bind fun y => K y.2) = K s ∧
      ∀ y ∈ (Machine.closeEval ((P.handle q).run s)).support, Inv y.2)
    {α : Type} (prog : ProbOracleComp E α) (s : P.State) (hs : Inv s) :
    ((Machine.closeEval (P.runFrom prog s)).bind fun y => K y.2) = K s ∧
    ∀ y ∈ (Machine.closeEval (P.runFrom prog s)).support, Inv y.2 := by
  induction prog using OracleComp.induction generalizing s with
  | pure _ => exact ⟨PMF.pure_bind _ _, fun y hy => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hs⟩
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind, Machine.runFrom_call,
      Machine.closeEval_bind]
    have hstep : ((Machine.closeEval ((P.handler q).run s)).bind fun y => K y.2) = K s ∧
        ∀ y ∈ (Machine.closeEval ((P.handler q).run s)).support, Inv y.2 := by
      rcases q with k | q
      · rw [Machine.closeEval_handler_coin]
        exact ⟨by simp, fun y hy => by
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
          obtain ⟨_, _, rfl⟩ := hy
          exact hs⟩
      · exact hP q s hs
    exact ⟨by
        rw [PMF.bind_bind, ← hstep.1]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy => (ih y.1 y.2 (hstep.2 y hy)).1,
      fun y' hy' => by
        obtain ⟨y, hy, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy'
        exact (ih y.1 y.2 (hstep.2 y hy)).2 y' hy'⟩

private theorem eval_oneShare_real (κ : ℕ) (z : List Bool) :
    (exec oneShareProt (dummyAdversary 2 _ _) {0} oneShareEnv κ z).eval = PMF.pure true := by
  let M := corruptRouter {0} (oneShareProt κ {0})
  let s₀ : M.State := (PUnit.unit, { secParam := κ })
  let st r := SFEFamilyState.input (fun _ => 0 + 1) (fun _ => 1) oneShareFam 1
    (.input ([] ++ r)) { secParam := κ }
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    show M.init.eval = PMF.pure s₀ from rfl, PMF.pure_bind,
    show oneShareEnv κ z = ProbOracleComp.query (.inl (1, .input [])) >>= _ from rfl,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    show (M.handle (.inl (1, .input []))).run s₀ =
      ProbOracleComp.sample (BitString.uniformBits 1) >>= fun r =>
        pure (((st r).1, (PUnit.unit, (st r).2)) : _ × M.State) from rfl]
  simp only [Machine.closeEval_bind, Machine.closeEval_sample, BitString.eval_uniformBits,
    Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hr)
  cases b <;> exact PMF.pure_map (Prod.fst : Bool × (PUnit × SFEFamilyState 2) → Bool) (true, _)

private theorem eval_oneShare_ideal_le
    (S : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))) (κ : ℕ) (z : List Bool) :
    (exec flipIdeal S {0} oneShareEnv κ z).eval true ≤ 2⁻¹ := by
  have hp {α : Type} {P : α → Prop} {a : α} {K : α → PMF Bool} (ha : P a) :
      ((PMF.pure a).bind K) = K a ∧ ∀ y ∈ (PMF.pure a).support, P y :=
    ⟨PMF.pure_bind _ _, fun y hy => (PMF.mem_support_pure_iff _ _).mp hy ▸ ha⟩
  have hm {α β : Type} {μ : PMF α} {g : α → β} {P : β → Prop} {K : β → PMF Bool} {v : PMF Bool}
      (h : (μ.bind (K ∘ g)) = v ∧ ∀ y ∈ μ.support, P (g y)) :
      ((μ.map g).bind K) = v ∧ ∀ y ∈ (μ.map g).support, P y :=
    ⟨(PMF.bind_map _ _ _).trans h.1, fun y hy => by
      obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact h.2 y' hy'⟩
  have hrouter (q : Fin 2 × SFEInput (List Bool) ⊕
      RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2)) (s : RandSFEFamilyState 2)
      (hs : coinInv κ s) :
      ((Machine.closeEval (((corruptRouter {0} (flipIdeal κ {0})).handle q).run s)).bind
        fun y => coinVal y.2) = coinVal s ∧
      ∀ y ∈ (Machine.closeEval (((corruptRouter {0} (flipIdeal κ {0})).handle q).run s)).support,
        coinInv κ y.2 := by
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
    · erw [closeEval_corruptRouter_inl]
      split_ifs
      · exact hp hs
      · exact (Machine.closeEval_sample _).symm ▸ coinVal_input κ i x hs
    · by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, Machine.closeEval_sample]
        exact hm (coinVal_input κ i x hs)
      · erw [closeEval_corruptRouter_inr_inl_notMem _ _ hi]
        exact hp hs
    · erw [closeEval_corruptRouter_inr_inr, Machine.closeEval_sample]
      cases q <;> simp only [flipIdeal, fsfeRandCircuitFamily, IdealFunctionality.toProtocol,
        RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor, StateT.run,
        ProbComp.eval_pure] <;> try split_ifs
      all_goals refine ⟨?_, fun y hy => by
        obtain ⟨_, hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
        exact ⟨hs.1, hs.2.secParam_eq, hs.2.inputs_length⟩⟩
      all_goals erw [PMF.pure_map, PMF.pure_bind]
      all_goals by_cases ha : ∀ i : Fin 2, (s.base.sfe.inputs i).isSome = true <;>
        simp [coinVal, SFEState.allSubmitted, ha]
  have hM (q) (s : (execMachine flipIdeal S κ {0}).State) (hs : coinInv κ s.2) :
      ((Machine.closeEval (((execMachine flipIdeal S κ {0}).handle q).run s)).bind
        fun y => coinVal y.2.2) = coinVal s.2 ∧
      ∀ y ∈ (Machine.closeEval (((execMachine flipIdeal S κ {0}).handle q).run s)).support,
        coinInv κ y.2.2 := by
    rcases q with ⟨i, x⟩ | q
    · by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · rw [execMachine_handle_inl_of_mem _ _ _ _ hi]
        exact hp hs
      · rw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
        have hr := hrouter (.inl (i, x)) s.2 hs
        exact hm (by
          erw [closeEval_corruptRouter_inl, ite_eq_right hi] at hr
          exact hr)
    · rw [execMachine_handle_inr, Machine.closeEval_map]
      exact hm (coinRun_preserves (corruptRouter {0} (flipIdeal κ {0})) hrouter
        (liftNet (((S κ {0}).handle q).run s.1)) s.2 hs)
  change (Machine.run (execMachine flipIdeal S κ {0}) (oneShareEnv κ z)).eval true ≤ 2⁻¹
  rw [Machine.eval_run_eq_bind_closeEval, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun s => (execMachine flipIdeal S κ {0}).init.eval s * 2⁻¹)
    fun s => ?_).trans (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  if hs0 : (execMachine flipIdeal S κ {0}).init.eval s = 0 then simp [hs0] else
  have h2 := (PMF.mem_support_pure_iff _ _).mp
    (mem_support_execMachine_init ((PMF.mem_support_iff _ _).mpr hs0)).2
  have hI : coinInv κ s.2 := by
    rw [h2]
    exact ⟨rfl, rfl, by simp⟩
  have hK : coinVal s.2 true = 2⁻¹ := by
    rw [h2]
    simp [coinVal, SFEState.allSubmitted, BitString.uniformList_apply]
  obtain ⟨heq, hkeep⟩ := coinRun_preserves (execMachine flipIdeal S κ {0})
    (Inv := fun s => coinInv κ s.2) (K := fun s => coinVal s.2) hM oneShareSetup s hI
  rw [show oneShareEnv κ z = oneShareSetup >>= _ from rfl, Machine.runFrom_bind,
    Machine.closeEval_bind, PMF.map_bind, PMF.bind_apply, ← hK, ← heq, PMF.bind_apply]
  refine mul_le_mul_right (tsum_le_tsum fun y => ?_) _
  if hy : Machine.closeEval ((execMachine flipIdeal S κ {0}).runFrom oneShareSetup s) y = 0 then
    simp [hy] else
  have hp' := hkeep y ((PMF.mem_support_iff _ _).mpr hy)
  refine mul_le_mul_right ?_ _
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    execMachine_handle_inl_of_notMem flipIdeal S κ {0} (i := 1) (by decide)]
  simp only [flipIdeal, fsfeRandCircuitFamily, IdealFunctionality.toProtocol, StateT.run,
    RandSFEFamilyState.input, ProbComp.eval_pure, Machine.closeEval_map, Machine.closeEval_sample,
    PMF.pure_map, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure]
  cases ho : isZeroOut _ <;> simp [ho, coinVal_eq_of_isZero hp']

/-- Single-share coin flipping is insecure (advantage `≥ 2⁻¹` for every simulator at `{0}`),
whereas all three `randSFE2ProtocolOf{BitOT,HCom2,HComAnd}` endpoints have negligible error (and
exact `0` advantage for `OfHComAnd` on `∅` and `{0, 1}`). -/
private example (κ : ℕ) (z : List Bool)
    (S : Adversary 2 (RandSFERealQ 2) (RandSFERealR 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
    (C : Finset (Fin 2)) (Zb : Environment 2 _ _ BotQ BotR)
    (Z2 : Environment 2 _ _ Hc2Q Hc2R) (Za : Environment 2 _ _ HcaQ HcaR) :
    2⁻¹ ≤ advantage oneShareProt flipIdeal (dummyAdversary 2 _ _) S {0} oneShareEnv κ z ∧
      advantage (randSFE2ProtocolOfBitOT (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)
        flipIdeal (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfBitOT (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)
          (dummyAdversary 2 _ _)) {0} Zb κ z ≤
        authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun _ => 0 + 1) (fun _ => 1)
          (xorRandCircuit 2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)) κ ∧
      advantage (randSFE2ProtocolOfHCom2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)
        flipIdeal (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfHCom2 (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)
          (dummyAdversary 2 _ _)) C Z2 κ z ≤
        randSFE2OfHCom2Err (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam κ ∧
      advantage (randSFE2ProtocolOfHComAnd (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)
        flipIdeal (dummyAdversary 2 _ _)
        (compSim (randSFE2SimOfHComAnd (fun _ => 0) (fun _ => 1) (fun _ => 1) coinFlipFam)
          (dummyAdversary 2 _ _)) ∅ Za κ z = 0 := by
  refine ⟨?_,
    advantage_randSFE2OfBitOT_compSim_le_of_exact _ _ _ coinFlipFam _ (by decide) Zb κ z,
    advantage_randSFE2OfHCom2_compSim_le _ _ _ coinFlipFam _ C Z2 κ z, ?_⟩
  · have hreal := ENNReal.toReal_mono (by simp) (eval_oneShare_ideal_le S κ z)
    rw [advantage, eval_oneShare_real, ← NNReal.coe_le_coe, Game.coe_advantage_pure_true_left]
    norm_num at hreal ⊢
    linarith
  · rw [advantage, eval_exec_randSFE2OfHComAnd_compSim_eq _ _ _ coinFlipFam _ (by decide) Za κ z,
      Game.advantage_self]

end CslibFrontierTests.Crypto.UCRandSFETwoParty
