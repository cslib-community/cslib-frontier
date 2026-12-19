/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.Yao
import CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition.Evaluator
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding

/-! # Yao's protocol: checked instances and boundary tests

Concrete execution and boundary checks for Yao's garbled-circuit protocol, protocol families, and
plain-model schedule word encodings. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Yao

open Cslib Cslib.Probability Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling
  Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

/-! ### Yao's protocol for one AND gate -/

private def andC : Circuit Boolean.signature (1 + 1) 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

private def toyF (k : Bool) (_ : Slot andC.topology) : Bool × Bool := (k, k)

private def toyKey : Wire (1 + 1) andC.size × Bool → Bool :=
  fun p => p.2 || decide (p.1 = Wire.input 1)

private def toyPerm : Wire (1 + 1) andC.size → Bool := fun w => decide (w = Wire.input 0)

-- The evaluator decodes the garbler's message and its OT labels to `x₀ ∧ x₁`, by computation.
example : ∀ a b : Fin 1 → Bool,
    let G := garbleWith andC Boolean.interpretation toyF id toyKey toyPerm
    yaoDecode (n₀ := 1) (n₁ := 1) toyF id (.ofGarbled G a)
      (fun j => G.encoding (Fin.natAdd 1 j) (b j)) = ![a 0 && b 0] := by
  decide

/-! ### Protocol families and token-length width boundary -/

private def andGate : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

private def xorFamily (key t : List Bool) : List Bool :=
  List.zipWith xor (key ++ key) (t ++ t ++ t)

private def andParams : Yao.Params (PointPermute.scheme xorFamily) := ⟨andGate, 1, by decide⟩

private def inputs (a b : Bool) : (i : Fin 2) → Yao.Input andParams i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParams i) (fun _ => a) (fun _ _ => b) i

-- Correctness on the concrete AND gate for `Yao.protocol` and `Yao.oneSidedProtocol`.
example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) → PartyView (Yao.Input andParams) Yao.Coins (Yao.schedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.protocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 = fun _ => [a && b] := by
  rw [Yao.output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn andParams
    _ hr]
  cases a <;> cases b <;> decide

example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) →
        PartyView (Yao.Input andParams) Yao.Coins (Yao.oneSidedSchedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.oneSidedProtocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 0 = [] ∧ r.2 1 = [a && b] := by
  rw [Yao.oneSided_output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn
    andParams _ hr]
  cases a <;> cases b <;> decide

/-! ### Schedule received words and coin words on small schedules -/

private abbrev pingPong : Schedule 2 noOracleSpec :=
  [.message 0 1 (List Bool), .message 1 0 (List Bool)]

example : Schedule.receivedWords (i := 1) pingPong (encBits, encBits, ())
    (fun _ => [true], fun h => absurd h (by decide), ()) = [[true]] := by
  decide

example : Schedule.receivedWords (i := 0) pingPong (encBits, encBits, ())
    (fun h => absurd h (by decide), fun _ => [false, true], ()) = [[false, true]] := by
  decide

example : Schedule.subCoinsWords (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (fun _ _ => encBits) (i := 0) (seqBatchOTSchedule 2 Unit)
    (fun _ _ => [true], fun _ _ => [false], ()) = [[true], [false]] := by
  decide

example : Schedule.encComposedCoins (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (Coins₁ := fun _ => List Bool) (sc₁ := seqBatchOTSchedule 2 Unit) (i := 0) encBits
    (fun _ _ => encBits) ([true, true], fun _ _ => [true], fun _ _ => [false], ()) =
      encProd encBits (encList encBits) ([true, true], [[true], [false]]) := by
  decide

example :
    Schedule.receivedWords (i := 1) (pingPong ++ pingPong)
        (Schedule.MessageEncodings.append pingPong (encBits, encBits, ()) (encBits, encBits, ()))
        (Schedule.Received.append (sc₁ := pingPong) (sc₂ := pingPong)
          (fun _ => [true], fun h => absurd h (by decide), ())
          (fun _ => [false], fun h => absurd h (by decide), ())) = [[true], [false]] :=
  (Schedule.receivedWords_append _ _ _ _ _).trans (by decide)

/-! ### Certified batched-OT composition: external PPT, boundary & non-vacuity checks -/

private def constPRF (_ _ : List Bool) : List Bool := []

private def andParamsConst : Yao.Params (PointPermute.scheme constPRF) := ⟨andGate, 1, by decide⟩

private def inputsConst (a b : Bool) : (i : Fin 2) → Yao.Input andParamsConst i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParamsConst i) (fun _ => a) (fun _ _ => b) i

private def trivialBatchOT (_ : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec []
      ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases (motive := fun i => (batchOTSpec andParamsConst.evaluatorLen (List Bool)).Answer () i)
      () (fun _ _ => []) i

private def unitPartyEncoding : PartyEncoding Unit 2 fun _ _ _ => Unit where
  Rep _ := Unit
  enc _ := encUnit
  rep _ _ _ := Function.Embedding.refl Unit

private def andComposedOneSidedEnv :
    Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF) (fun _ => andParamsConst)
      trivialBatchOT) {0} where
  choose _ _ := pure ⟨inputsConst true false, [true]⟩
  guess _ _ st r :=
    pure (st == List.ofFn (r.1 ⟨0, Finset.mem_singleton_self 0⟩).input)

private def andComposedEnv :
    Environment (Yao.composedFamily (PointPermute.scheme constPRF) (fun _ => andParamsConst)
      trivialBatchOT) {0} where
  choose _ _ := pure ⟨inputsConst true false, [true]⟩
  guess _ _ st r :=
    pure (st == List.ofFn (r.1 ⟨0, Finset.mem_singleton_self 0⟩).input)

-- External-module 0-hypothesis PPT witnesses for non-constant input-reading environments on
-- `Yao.composedOneSidedEncoding` and `Yao.composedEncoding`, exercising `@[expose]` transparency.
example :
    (Yao.oneSidedTransferEnv (PointPermute.scheme constPRF) (fun _ => andParamsConst) trivialBatchOT
      {0} andComposedOneSidedEnv).IsPPT
      (Yao.batchOTEncoding (OT := trivialBatchOT) (fun _ => andParamsConst) encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedOneSidedEncoding (PointPermute.scheme constPRF) (fun _ => andParamsConst)
    (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding
  have hZ : andComposedOneSidedEnv.IsPPT E_c := by
    refine ⟨?_, ?_⟩
    · refine (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
        (encOut := encProd (encDPi E_c.input.enc) encBits)
        (fun i => E_c.input.rep 0 () i (inputsConst true false i), [true])).isPPTOn.congr
        fun (n, d) => ?_
      simp only [andComposedOneSidedEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hst := encGuessInput_state_polyTime (I := {0}) E_c .id'
      have hv := E_c.view.encCoalition_apply_polyTime
        (encGuessInput_views_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
      have hin := Yao.encComposedOneSidedGarblerView_input_polyTime hv
      refine (hst.beq hin).isPPTOn.congr fun x => ?_
      simp only [andComposedOneSidedEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_pure]
      rfl
  exact Yao.isPPT_oneSidedTransferEnv
    (PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])) (.const andParamsConst) hZ

example :
    (Yao.transferEnv (PointPermute.scheme constPRF) (fun _ => andParamsConst) trivialBatchOT
      {0} andComposedEnv).IsPPT
      (Yao.batchOTEncoding (OT := trivialBatchOT) (fun _ => andParamsConst) encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedEncoding (PointPermute.scheme constPRF) (fun _ => andParamsConst)
    (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding
  have hZ : andComposedEnv.IsPPT E_c := by
    refine ⟨?_, ?_⟩
    · refine (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
        (encOut := encProd (encDPi E_c.input.enc) encBits)
        (fun i => E_c.input.rep 0 () i (inputsConst true false i), [true])).isPPTOn.congr
        fun (n, d) => ?_
      simp only [andComposedEnv, E_c, Yao.composedEncoding, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hst := encGuessInput_state_polyTime (I := {0}) E_c .id'
      have hv := E_c.view.encCoalition_apply_polyTime
        (encGuessInput_views_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
      have hin := Yao.encComposedGarblerView_input_polyTime hv
      refine (hst.beq hin).isPPTOn.congr fun x => ?_
      simp only [andComposedEnv, E_c, Yao.composedEncoding, ProbComp.eval_pure]
      rfl
  exact Yao.isPPT_transferEnv
    (PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])) (.const andParamsConst) hZ

-- Concrete word-level boundary check: distinct sender offer pairs encode to distinct words.
example :
    (Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).enc 0
        ((Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).rep 0 () 0
          (fun _ b => [b])) ≠
      (Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).enc 0
        ((Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).rep 0 () 0
          (fun _ b => [!b])) := by
  decide

-- Zero-hypothesis non-vacuity witness: all hypotheses of both asymptotic garbler composition
-- theorems are jointly satisfiable on a garbler-only circuit (`evaluatorLen = 0`).
private def garblerOnlyParams : Yao.Params (PointPermute.scheme constPRF) := ⟨andGate, 2, by decide⟩

private def zeroBatchOT (_ : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec []
      ((batchOTSpec garblerOnlyParams.evaluatorLen (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec garblerOnlyParams.evaluatorLen (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases
      (motive := fun i => (batchOTSpec garblerOnlyParams.evaluatorLen (List Bool)).Answer () i)
      () (fun _ j => Fin.elim0 j) i

private def zeroBatchOTSim :
    SimulatorFamily (Yao.batchOTFamily (fun _ => garblerOnlyParams) zeroBatchOT) {0} :=
  fun _ _ xI _ => pure fun i => ⟨xI i, (), ()⟩

private theorem zeroBatchOT_semiHonestSecure_garbler :
    (Yao.batchOTFamily (fun _ => garblerOnlyParams) zeroBatchOT).SemiHonestSecure
      (fun _ _ => noOracleWorld)
      (fun _ _ => batchOTFunctionality garblerOnlyParams.evaluatorLen (List Bool))
      (fun _ => PMF.pure ()) {0}
      (Yao.batchOTEncoding (OT := zeroBatchOT) (fun _ => garblerOnlyParams) encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_ot := Yao.batchOTEncoding (OT := zeroBatchOT) (fun _ => garblerOnlyParams) encUnit
    unitPartyEncoding unitPartyEncoding
  refine ProtocolFamily.SemiHonestSecure.of_perfect (S := zeroBatchOTSim) ?_ fun n d x => ?_
  · refine (ComputableInPolyTime.const (encIn := encSimInput E_ot)
        (encOut := encDPi fun i : ({0} : Finset (Fin 2)) => E_ot.view.enc i)
        (fun i : ({0} : Finset (Fin 2)) =>
          (Finset.mem_singleton.mp i.property).symm ▸
            (⟨[], encUnit (), encUnit ()⟩ : Yao.BatchOTSenderView))).isPPTOn.congr fun y => ?_
    simp only [zeroBatchOTSim, E_ot, Yao.batchOTEncoding, Yao.batchOTViewEncoding,
      unitPartyEncoding, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    refine congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_)
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  · have hpi : ProbComp.eval (OracleComp.pi (zeroBatchOT n d).sampleCoins) =
        PMF.pure (fun _ => ()) := by
      simp [zeroBatchOT, OracleComp.pi_succ, OracleComp.pi_zero]
    change ProbComp.eval (idealJoint (batchOTFunctionality garblerOnlyParams.evaluatorLen
      (List Bool)) {0} (zeroBatchOTSim n d) x) = (zeroBatchOT n d).realJoint noOracleWorld {0} x
    rw [Protocol.realJoint, Protocol.evalWith_eq, hpi]
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, zeroBatchOTSim,
      pure_bind, ProbComp.eval_pure, zeroBatchOT, Steps.evalWith_done, PMF.pure_bind, PMF.pure_map,
      Prod.map_apply, id_eq, Protocol.outputOfView, Steps.outputAt]
    refine congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_))
    fin_cases i
    · rfl
    · funext j
      exact Fin.elim0 j

example :
    (Yao.composedOneSidedFamily (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
      zeroBatchOT).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => Yao.oneSidedFunctionality (PointPermute.scheme constPRF) garblerOnlyParams)
      (fun _ => PMF.pure ()) {0}
      (Yao.composedOneSidedEncoding (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
        encUnit unitPartyEncoding unitPartyEncoding) ∧
    (Yao.composedFamily (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
      zeroBatchOT).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => Yao.functionality (PointPermute.scheme constPRF) garblerOnlyParams)
      (fun _ => PMF.pure ()) {0}
      (Yao.composedEncoding (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
        encUnit unitPartyEncoding unitPartyEncoding) :=
  ⟨Yao.composedOneSidedFamily_semiHonestSecure_garbler rfl
      (PointPermute.scheme_isValid constPRF).correct
      (PointPermute.scheme_isEfficient (ComputableInPolyTime.const []))
      (fun _ => garblerOnlyParams) (.const garblerOnlyParams) zeroBatchOT
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) encUnit unitPartyEncoding unitPartyEncoding
      zeroBatchOT_semiHonestSecure_garbler,
    Yao.composedFamily_semiHonestSecure_garbler rfl
      (PointPermute.scheme_isValid constPRF).correct
      (PointPermute.scheme_isEfficient (ComputableInPolyTime.const []))
      (fun _ => garblerOnlyParams) (.const garblerOnlyParams) zeroBatchOT
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) encUnit unitPartyEncoding unitPartyEncoding
      zeroBatchOT_semiHonestSecure_garbler⟩

/-! ### Batched-OT composition: empty, evaluator, full-coalition, and instance checks -/

-- Word-level framing check on `Yao.ComposedReductionState` and `Yao.encComposedReductionState`:
-- shifting a bit across adjacent fields or flipping `desc` produces distinct encoded words.
example :
    let e := Yao.encComposedReductionState encBool
    let s₀ : Yao.ComposedReductionState Bool := ⟨false, [true], [], []⟩
    let s₁ : Yao.ComposedReductionState Bool := ⟨false, [], [true], []⟩
    let s₂ : Yao.ComposedReductionState Bool := ⟨false, [], [], [true]⟩
    let s₃ : Yao.ComposedReductionState Bool := ⟨true, [], [], [true]⟩
    e s₀ ≠ e s₁ ∧ e s₁ ≠ e s₂ ∧ e s₂ ≠ e s₃ := by
  decide

private def trivialEvalOTSim :
    SimulatorFamily (Yao.batchOTFamily (fun _ => andParamsConst) trivialBatchOT) {1} :=
  fun _ _ xI _ => pure fun i => ⟨xI i, (), ()⟩

-- Concrete `choose` and `guess` evaluation on `andParamsConst` (`evaluatorLen = 1`), checking
-- token splitting (`some`), the `none` fallback, and one-sided vs two-output party-0 output.
example :
    let Z₁ : Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF)
        (fun _ => andParamsConst) trivialBatchOT) {1} :=
      { choose := fun _ _ => pure ⟨inputsConst true true, [false]⟩
        guess := fun _ _ st r =>
          let v := r.fst ⟨1, Finset.mem_singleton_self 1⟩
          pure (st == [false] && List.ofFn v.input == [true] &&
            (v.received.fst rfl).fn == [true] && (v.received.fst rfl).labels == [[false]] &&
            r.snd 0 == [] && r.snd 1 == [true]) }
    let B₁ := Yao.composedOneSidedEvaluatorToPrvSim (fun _ => pure ()) (fun _ => andParamsConst)
      trivialEvalOTSim Z₁ 1
    let st : Yao.ComposedReductionState Unit := ⟨(), [false], [true], [true]⟩
    ProbComp.eval (B₁.choose ()) = PMF.pure (⟨andGate, [true, true]⟩, st) ∧
      ProbComp.eval (B₁.guess st (some ⟨[true], [false, true], [true, false]⟩)) = PMF.pure true ∧
      ProbComp.eval (B₁.guess st none) = PMF.pure false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Yao.composedOneSidedEvaluatorToPrvSim, pure_bind, ProbComp.eval_pure]
    refine congrArg PMF.pure (Prod.ext (by decide) ?_)
    change Yao.ComposedReductionState.mk () [false] (List.ofFn (inputsConst true true 1))
      ((PointPermute.scheme constPRF).ev andGate (Yao.circuitInput (inputsConst true true))) =
      ⟨(), [false], [true], [true]⟩
    exact congrArg₂ (Yao.ComposedReductionState.mk () [false]) (by decide) (by decide)
  · simp only [Yao.composedOneSidedEvaluatorToPrvSim, trivialEvalOTSim, pure_bind,
      ProbComp.eval_pure, Option.getD_some]
    exact congrArg PMF.pure (by decide)
  · simp only [Yao.composedOneSidedEvaluatorToPrvSim, trivialEvalOTSim, pure_bind,
      ProbComp.eval_pure, Option.getD_none]
    exact congrArg PMF.pure (by decide)

example :
    let Z₂ : Environment (Yao.composedFamily (PointPermute.scheme constPRF)
        (fun _ => andParamsConst) trivialBatchOT) {1} :=
      { choose := fun _ _ => pure ⟨inputsConst true false, [true]⟩
        guess := fun _ _ st r =>
          let v := r.fst ⟨1, Finset.mem_singleton_self 1⟩
          pure (st == [true] && List.ofFn v.input == [false] &&
            (v.received.fst rfl).labels == [[false]] &&
            r.snd 0 == [true] && r.snd 1 == [true]) }
    let B₂ := Yao.composedEvaluatorToPrvSim (fun _ => pure ()) (fun _ => andParamsConst)
      trivialEvalOTSim Z₂ 1
    let st : Yao.ComposedReductionState Unit := ⟨(), [true], [false], [true]⟩
    ProbComp.eval (B₂.choose ()) =
        PMF.pure (⟨andGate, [true, false]⟩, ⟨(), [true], [false], [false]⟩) ∧
      ProbComp.eval (B₂.guess st (some ⟨[true], [false, true], []⟩)) = PMF.pure true ∧
      ProbComp.eval (B₂.guess st none) = PMF.pure false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Yao.composedEvaluatorToPrvSim, pure_bind, ProbComp.eval_pure]
    refine congrArg PMF.pure (Prod.ext (by decide) ?_)
    exact congrArg₂ (Yao.ComposedReductionState.mk () [true]) (by decide) (by decide)
  · simp only [Yao.composedEvaluatorToPrvSim, trivialEvalOTSim, pure_bind, ProbComp.eval_pure,
      Option.getD_some]
    exact congrArg PMF.pure (by decide)
  · simp only [Yao.composedEvaluatorToPrvSim, trivialEvalOTSim, pure_bind, ProbComp.eval_pure,
      Option.getD_none]
    exact congrArg PMF.pure (by decide)

-- Generic zero-transfer (`evaluatorLen = 0`) batched-OT protocol, unconditionally perfectly
-- semi-honest secure for every static coalition `I : Finset (Fin 2)`.
private def zeroOT {Fn : Type} {G : Scheme Fn} (p : Yao.Params G) (hp : p.evaluatorLen = 0)
    (_ : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec [] ((batchOTSpec p.evaluatorLen (List Bool)).Query ())
      (fun _ => Unit) ((batchOTSpec p.evaluatorLen (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases (motive := fun i => (batchOTSpec p.evaluatorLen (List Bool)).Answer () i)
      () (fun _ j => Fin.elim0 (hp ▸ j)) i

private def zeroOTSim {Fn : Type} {G : Scheme Fn} (p : Yao.Params G) (hp : p.evaluatorLen = 0)
    (I : Finset (Fin 2)) :
    SimulatorFamily (Yao.batchOTFamily (fun _ => p) (zeroOT p hp)) I :=
  fun _ _ xI _ => pure fun i => ⟨xI i, (), ()⟩

private theorem zeroOTSim_isPPT {Fn : Type} {G : Scheme Fn} (p : Yao.Params G)
    (hp : p.evaluatorLen = 0) (I : Finset (Fin 2)) :
    (zeroOTSim p hp I).IsPPT (Yao.batchOTEncoding (OT := zeroOT p hp) (fun _ => p) encUnit
      unitPartyEncoding unitPartyEncoding) := by
  let E_ot := Yao.batchOTEncoding (OT := zeroOT p hp) (fun _ => p) encUnit unitPartyEncoding
    unitPartyEncoding
  refine (ComputableInPolyTime.const (encIn := encSimInput E_ot)
      (encOut := encDPi fun i : I => E_ot.view.enc i)
      (fun i : I => Fin.cases (motive := E_ot.view.Rep)
        (⟨[], encUnit (), encUnit ()⟩ : Yao.BatchOTSenderView)
        (fun _ => (⟨[], encUnit (), encUnit ()⟩ : Yao.BatchOTReceiverView)) i.val)).isPPTOn.congr
    fun _ => ?_
  simp only [zeroOTSim, E_ot, Yao.batchOTEncoding, Yao.batchOTViewEncoding, unitPartyEncoding,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
  refine congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_)
  fin_cases j
  · exact congrArg (fun l => Yao.BatchOTSenderView.mk l (encUnit ()) (encUnit ()))
      (List.eq_nil_iff_length_eq_zero.mpr (by simp [hp])).symm
  · change Yao.BatchOTReceiverView.mk [] (encUnit ()) (encUnit ()) =
      Yao.BatchOTReceiverView.mk (List.ofFn _) (encUnit ()) (encUnit ())
    exact congrArg (fun l => Yao.BatchOTReceiverView.mk l (encUnit ()) (encUnit ()))
      (List.eq_nil_iff_length_eq_zero.mpr (List.length_ofFn.trans hp)).symm

private theorem zeroOT_semiHonestSecure {Fn : Type} {G : Scheme Fn} (p : Yao.Params G)
    (hp : p.evaluatorLen = 0) (I : Finset (Fin 2)) :
    (Yao.batchOTFamily (fun _ => p) (zeroOT p hp)).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => batchOTFunctionality p.evaluatorLen (List Bool)) (fun _ => PMF.pure ()) I
      (Yao.batchOTEncoding (OT := zeroOT p hp) (fun _ => p) encUnit unitPartyEncoding
        unitPartyEncoding) := by
  refine ProtocolFamily.SemiHonestSecure.of_perfect (zeroOTSim_isPPT p hp I) fun n d x => ?_
  have hpi : ProbComp.eval (OracleComp.pi (zeroOT p hp n d).sampleCoins) =
      PMF.pure (fun _ => ()) := by
    simp [zeroOT, OracleComp.pi_succ, OracleComp.pi_zero]
  change ProbComp.eval (idealJoint (batchOTFunctionality p.evaluatorLen (List Bool)) I
    (zeroOTSim p hp I n d) x) = (zeroOT p hp n d).realJoint noOracleWorld I x
  rw [Protocol.realJoint, Protocol.evalWith_eq, hpi]
  simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, zeroOTSim, pure_bind,
    ProbComp.eval_pure, zeroOT, Steps.evalWith_done, PMF.pure_bind, PMF.pure_map, Prod.map_apply,
    id_eq, Protocol.outputOfView, Steps.outputAt]
  refine congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_))
  fin_cases i
  · rfl
  · funext j
    exact Fin.elim0 (hp ▸ j)

private def unitSamp : ℕ → ProbComp Unit := fun _ => pure ()

private theorem unitSamp_isPPT : IsPPTOn encUnary encUnit unitSamp :=
  (ComputableInPolyTime.const ()).isPPTOn

-- Zero-hypothesis non-vacuity checks for `∅` and `Finset.univ` on `garblerOnlyParams`
-- (`evaluatorLen = 0`, over `PointPermute.scheme constPRF`).
example :
    let G := PointPermute.scheme constPRF
    let ot := zeroOT garblerOnlyParams rfl
    let E₁ := Yao.composedOneSidedEncoding G (fun _ => garblerOnlyParams) (OT := ot) encUnit
      unitPartyEncoding unitPartyEncoding
    let E₂ := Yao.composedEncoding G (fun _ => garblerOnlyParams) (OT := ot) encUnit
      unitPartyEncoding unitPartyEncoding
    (Yao.composedOneSidedFamily G (fun _ => garblerOnlyParams) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld) (fun _ _ => Yao.oneSidedFunctionality G garblerOnlyParams)
        (fun _ => PMF.pure ()) ∅ E₁ ∧
      (Yao.composedFamily G (fun _ => garblerOnlyParams) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld) (fun _ _ => Yao.functionality G garblerOnlyParams)
        (fun _ => PMF.pure ()) ∅ E₂ ∧
      (Yao.composedOneSidedFamily G (fun _ => garblerOnlyParams) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld) (fun _ _ => Yao.oneSidedFunctionality G garblerOnlyParams)
        (fun _ => PMF.pure ()) Finset.univ E₁ ∧
      (Yao.composedFamily G (fun _ => garblerOnlyParams) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld) (fun _ _ => Yao.functionality G garblerOnlyParams)
        (fun _ => PMF.pure ()) Finset.univ E₂ := by
  have heff : (PointPermute.scheme constPRF).IsEfficient encValidCircuit :=
    PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])
  have hcor := (PointPermute.scheme_isValid constPRF).correct
  exact ⟨Yao.composedOneSidedFamily_semiHonestSecure_empty rfl hcor heff _
      (.const garblerOnlyParams) _ _ _ _ _ _ (zeroOT_semiHonestSecure garblerOnlyParams rfl ∅),
    Yao.composedFamily_semiHonestSecure_empty rfl hcor heff _
      (.const garblerOnlyParams) _ _ _ _ _ _ (zeroOT_semiHonestSecure garblerOnlyParams rfl ∅),
    Yao.composedOneSidedFamily_semiHonestSecure_univ rfl hcor heff _
      (.const garblerOnlyParams) _ _ _ _ _ _
      (zeroOT_semiHonestSecure garblerOnlyParams rfl Finset.univ),
    Yao.composedFamily_semiHonestSecure_univ rfl hcor heff _
      (.const garblerOnlyParams) _ _ _ _ _ _
      (zeroOT_semiHonestSecure garblerOnlyParams rfl Finset.univ)⟩

-- Unconditionally `PrvSimSecureUniversal`, projective, correct, efficient constant-output scheme
-- (`inLen = 1`, `ev = [true]`) witnessing joint satisfiability of the evaluator and all-coalition
-- composition theorems with zero hardness assumptions.
private def constScheme : Scheme Unit where
  inLen _ := 1
  outLen _ := 1
  size _ := 0
  ev _ _ := [true]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [], []⟩
  encode := projectiveEncode
  evalGarbled _ _ := []
  decode _ _ := some [true]

private def constParams : Yao.Params constScheme := ⟨(), 1, by decide⟩

private def constPrvSim : ℕ → PrvSimulator Unit := fun _ _ _ => pure ⟨[], [], []⟩

private theorem constPrvSim_isPPT :
    IsPPTOn (encProd encUnary (encProd encBits encUnit)) encPrvView
      (fun (k, y, φ) => constPrvSim k y φ) :=
  (ComputableInPolyTime.const (⟨[], [], []⟩ : PrvView)).isPPTOn.congr fun (_, _, _) => rfl

private theorem constScheme_isEfficient : constScheme.IsEfficient encUnit :=
  ⟨.const 1, .const 1, (ComputableInPolyTime.const 0).of_enc_eq fun (_, _) => rfl,
    (ComputableInPolyTime.const (⟨[], [], []⟩ : Scheme.Garbled)).of_enc_eq fun (_, _, _) => rfl,
    projectiveEncode_polyTime, (ComputableInPolyTime.const []).of_enc_eq fun (_, _) => rfl,
    (ComputableInPolyTime.const (some [true])).of_enc_eq fun (_, _) => rfl,
    (ComputableInPolyTime.const [true]).of_enc_eq fun (_, _) => rfl⟩

private theorem constScheme_prvSimSecureUniversal :
    constScheme.PrvSimSecureUniversal (SideInfo.circ constScheme) encUnit encUnit := by
  refine ⟨constPrvSim, constPrvSim_isPPT, fun _ _ B _ => ?_⟩
  have hzero : ∀ k, prvSimAdvantage constScheme (SideInfo.circ constScheme) k (constPrvSim k)
      (B k) = 0 := fun k => by
    have heq : ProbComp.eval (prvSimExperiment constScheme (SideInfo.circ constScheme) k
        (constPrvSim k) (B k) false) =
        ProbComp.eval (prvSimExperiment constScheme (SideInfo.circ constScheme) k
          (constPrvSim k) (B k) true) := by
      simp only [prvSimExperiment, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨q, st⟩ => ?_)
      by_cases hlen : q.input.length = constScheme.inLen q.fn
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        simp only [hlen, ↓reduceIte, Bool.false_eq_true]
        simp only [constPrvSim, Scheme.prvView, Scheme.garble, constScheme, ha, bind_assoc,
          pure_bind, ProbComp.eval_bind, PMF.bind_const]
        cases a <;> rfl
      · simp only [hlen, ↓reduceIte]
    simp only [prvSimAdvantage, Experiment.advantage, heq, Game.advantage_self]
  simp only [hzero]
  intro _
  simp

private def constInputs : (i : Fin 2) → Yao.Input constParams i :=
  fun i => Fin.cases (motive := Yao.Input constParams) (fun _ => true) (fun _ j => Fin.elim0 j) i

private def constOneSidedEvalEnv :
    Environment (Yao.composedOneSidedFamily constScheme (fun _ => constParams)
      (zeroOT constParams rfl)) {1} where
  choose _ _ := pure ⟨constInputs, []⟩
  guess _ _ _ r := pure (r.snd 0 == [true])

private def constEvalEnv :
    Environment (Yao.composedFamily constScheme (fun _ => constParams)
      (zeroOT constParams rfl)) {1} where
  choose _ _ := pure ⟨constInputs, []⟩
  guess _ _ _ r := pure (r.snd 0 == [true])

private theorem constOneSidedEvalEnv_isPPT :
    constOneSidedEvalEnv.IsPPT (Yao.composedOneSidedEncoding constScheme (fun _ => constParams)
      (OT := zeroOT constParams rfl) encUnit unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedOneSidedEncoding constScheme (fun _ => constParams)
    (OT := zeroOT constParams rfl) encUnit unitPartyEncoding unitPartyEncoding
  have hout : ComputableInPolyTime (fun x : GuessInput _ {1} => x.outputs 0)
      (encGuessInput E_c) encBits :=
    E_c.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime (I := {1}) E_c .id') 0
  refine ⟨(ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
      (encOut := encProd (encDPi E_c.input.enc) encBits)
      (fun i => E_c.input.rep 0 () i (constInputs i), [])).isPPTOn.congr fun (_, _) => by
        simp only [constOneSidedEvalEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.pure_map]
        rfl,
    (hout.beq (.const [true])).isPPTOn.congr fun _ => rfl⟩

private theorem constEvalEnv_isPPT :
    constEvalEnv.IsPPT (Yao.composedEncoding constScheme (fun _ => constParams)
      (OT := zeroOT constParams rfl) encUnit unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedEncoding constScheme (fun _ => constParams)
    (OT := zeroOT constParams rfl) encUnit unitPartyEncoding unitPartyEncoding
  have hout : ComputableInPolyTime (fun x : GuessInput _ {1} => x.outputs 0)
      (encGuessInput E_c) encBits :=
    E_c.output.encAll_apply_polyTime (encGuessInput_outputs_polyTime (I := {1}) E_c .id') 0
  refine ⟨(ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
      (encOut := encProd (encDPi E_c.input.enc) encBits)
      (fun i => E_c.input.rep 0 () i (constInputs i), [])).isPPTOn.congr fun (_, _) => by
        simp only [constEvalEnv, E_c, Yao.composedEncoding, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.pure_map]
        rfl,
    (hout.beq (.const [true])).isPPTOn.congr fun _ => rfl⟩

-- Zero-hypothesis PPT certificates for both composed evaluator simulators and both reductions,
-- plus concrete `b = true` and `b = false` game-value separation at `n = 1` (party 0 receives
-- `[]` in the one-sided family and `[true]` in the two-output family).
example :
    let ot := zeroOT constParams rfl
    let sOT := zeroOTSim constParams rfl {1}
    let W : WorldFamily (Yao.batchOTFamily (fun _ => constParams) ot) := fun _ _ => noOracleWorld
    let E₁ := Yao.composedOneSidedEncoding constScheme (fun _ => constParams) (OT := ot) encUnit
      unitPartyEncoding unitPartyEncoding
    let E₂ := Yao.composedEncoding constScheme (fun _ => constParams) (OT := ot) encUnit
      unitPartyEncoding unitPartyEncoding
    (Yao.composedOneSidedEvaluatorSim (fun _ => constParams) (SideInfo.circ constScheme)
        constPrvSim W sOT).IsPPT E₁ ∧
      (Yao.composedEvaluatorSim (fun _ => constParams) (SideInfo.circ constScheme)
        constPrvSim W sOT).IsPPT E₂ ∧
      TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encPrvView) encBool
        (Yao.encComposedReductionState encUnit)
        (Yao.composedOneSidedEvaluatorToPrvSim (fun _ => pure ()) (fun _ => constParams) sOT
          constOneSidedEvalEnv) ∧
      TwoStage.IsPPT encUnit (encQuery Unit encUnit) (encSilentOption encPrvView) encBool
        (Yao.encComposedReductionState encUnit)
        (Yao.composedEvaluatorToPrvSim (fun _ => pure ()) (fun _ => constParams) sOT
          constEvalEnv) :=
  ⟨Yao.isPPT_composedOneSidedEvaluatorSim constScheme_isEfficient.inLen .id' constPrvSim_isPPT
      (.const constParams) (zeroOTSim_isPPT constParams rfl {1}),
    Yao.isPPT_composedEvaluatorSim constScheme_isEfficient.inLen .id' constPrvSim_isPPT
      (.const constParams) (zeroOTSim_isPPT constParams rfl {1}),
    Yao.isPPT_composedOneSidedEvaluatorToPrvSim constScheme_isEfficient.inLen
      constScheme_isEfficient.ev (.const constParams) unitSamp_isPPT
      (zeroOTSim_isPPT constParams rfl {1}) constOneSidedEvalEnv_isPPT,
    Yao.isPPT_composedEvaluatorToPrvSim constScheme_isEfficient.inLen
      constScheme_isEfficient.ev (.const constParams) unitSamp_isPPT
      (zeroOTSim_isPPT constParams rfl {1}) constEvalEnv_isPPT⟩

example :
    let ot := zeroOT constParams rfl
    let sOT := zeroOTSim constParams rfl {1}
    let W : WorldFamily (Yao.batchOTFamily (fun _ => constParams) ot) := fun _ _ => noOracleWorld
    let samp : ℕ → ProbComp Unit := fun _ => pure ()
    (Yao.composedOneSidedFamily constScheme (fun _ => constParams) ot).idealGame
        (fun _ _ => Yao.oneSidedFunctionality constScheme constParams)
        (fun m => ProbComp.eval (samp m)) {1}
        (Yao.composedOneSidedEvaluatorSim (fun _ => constParams) (SideInfo.circ constScheme)
          constPrvSim W sOT) constOneSidedEvalEnv 1 = PMF.pure false ∧
      (Yao.batchOTFamily (fun _ => constParams) ot).idealGame
        (fun _ _ => batchOTFunctionality constParams.evaluatorLen (List Bool))
        (fun m => ProbComp.eval (samp m)) {1} sOT
        (Yao.oneSidedTransferEnv constScheme (fun _ => constParams) ot {1}
          constOneSidedEvalEnv) 1 = PMF.pure false ∧
      (Yao.composedFamily constScheme (fun _ => constParams) ot).idealGame
        (fun _ _ => Yao.functionality constScheme constParams)
        (fun m => ProbComp.eval (samp m)) {1}
        (Yao.composedEvaluatorSim (fun _ => constParams) (SideInfo.circ constScheme)
          constPrvSim W sOT) constEvalEnv 1 = PMF.pure true ∧
      (Yao.batchOTFamily (fun _ => constParams) ot).idealGame
        (fun _ _ => batchOTFunctionality constParams.evaluatorLen (List Bool))
        (fun m => ProbComp.eval (samp m)) {1} sOT
        (Yao.transferEnv constScheme (fun _ => constParams) ot {1} constEvalEnv) 1 =
          PMF.pure true := by
  have h1 := Yao.eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim (G := constScheme) rfl
    (fun _ _ _ _ _ _ _ => rfl) Nat.one_pos (fun _ => pure ()) (fun _ => constParams)
    (fun _ _ => noOracleWorld) (SideInfo.circ constScheme) constPrvSim
    (zeroOTSim constParams rfl {1}) constOneSidedEvalEnv
  have h2 := Yao.eval_prvSimExperiment_composedEvaluatorToPrvSim (G := constScheme) rfl
    (fun _ _ _ _ _ _ _ => rfl) Nat.one_pos (fun _ => pure ()) (fun _ => constParams)
    (fun _ _ => noOracleWorld) (SideInfo.circ constScheme) constPrvSim
    (zeroOTSim constParams rfl {1}) constEvalEnv
  have h1f := h1 false
  have h1t := h1 true
  have h2f := h2 false
  have h2t := h2 true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1f h1t h2f h2t
  refine ⟨h1f.symm.trans ?_, h1t.symm.trans ?_, h2f.symm.trans ?_, h2t.symm.trans ?_⟩
  · simp only [prvSimExperiment, Yao.composedOneSidedEvaluatorToPrvSim, constOneSidedEvalEnv,
      constPrvSim, zeroOTSim, ↓reduceIte, Bool.false_eq_true, pure_bind, constScheme,
      Yao.oneSidedOutputs]
    rfl
  · simp only [prvSimExperiment, Yao.composedOneSidedEvaluatorToPrvSim, constOneSidedEvalEnv,
      Scheme.prvView, Scheme.garble, zeroOTSim, ↓reduceIte, pure_bind, constScheme,
      Yao.oneSidedOutputs]
    rfl
  · simp only [prvSimExperiment, Yao.composedEvaluatorToPrvSim, constEvalEnv, constPrvSim,
      zeroOTSim, ↓reduceIte, Bool.false_eq_true, pure_bind, constScheme]
    rfl
  · simp only [prvSimExperiment, Yao.composedEvaluatorToPrvSim, constEvalEnv, Scheme.prvView,
      Scheme.garble, zeroOTSim, ↓reduceIte, pure_bind, constScheme]
    rfl

-- Zero-hypothesis non-vacuity checks for all six `Garbling.Scheme` composition theorems on
-- `constScheme` (`evaluatorLen = 0`).
example (I : Finset (Fin 2)) :
    let ot := zeroOT constParams rfl
    let E₁ := Yao.composedOneSidedEncoding constScheme (fun _ => constParams) (OT := ot) encUnit
      unitPartyEncoding unitPartyEncoding
    let E₂ := Yao.composedEncoding constScheme (fun _ => constParams) (OT := ot) encUnit
      unitPartyEncoding unitPartyEncoding
    let P₁ := Yao.composedOneSidedFamily constScheme (fun _ => constParams) ot
    let P₂ := Yao.composedFamily constScheme (fun _ => constParams) ot
    let setup : ℕ → PMF Unit := fun _ => ProbComp.eval (pure ())
    P₁.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.oneSidedFunctionality constScheme constParams) setup {1} E₁ ∧
      P₂.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality constScheme constParams) setup {1} E₂ ∧
      P₁.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.oneSidedFunctionality constScheme constParams) setup I E₁ ∧
      P₂.SemiHonestSecure (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality constScheme constParams) setup I E₂ := by
  have hcor : constScheme.Correct := fun _ _ _ _ _ _ _ => rfl
  have hOT1 := zeroOT_semiHonestSecure constParams rfl {1}
  have hOTI := zeroOT_semiHonestSecure constParams rfl I
  exact ⟨constScheme_prvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure_evaluator
      constScheme_isEfficient rfl hcor .id' (fun _ => constParams) (.const constParams)
      (zeroOT constParams rfl) (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT
      unitPartyEncoding unitPartyEncoding hOT1,
    constScheme_prvSimSecureUniversal.composedFamily_semiHonestSecure_evaluator
      constScheme_isEfficient rfl hcor .id' (fun _ => constParams) (.const constParams)
      (zeroOT constParams rfl) (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT
      unitPartyEncoding unitPartyEncoding hOT1,
    constScheme_prvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure
      constScheme_isEfficient rfl hcor .id' (fun _ => constParams) (.const constParams)
      (zeroOT constParams rfl) (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT
      unitPartyEncoding unitPartyEncoding I hOTI,
    constScheme_prvSimSecureUniversal.composedFamily_semiHonestSecure
      constScheme_isEfficient rfl hcor .id' (fun _ => constParams) (.const constParams)
      (zeroOT constParams rfl) (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT
      unitPartyEncoding unitPartyEncoding I hOTI⟩

example :
    ∃ S : SimulatorFamily
        (Yao.composedOneSidedFamily constScheme (fun _ => constParams) (zeroOT constParams rfl))
        {1},
      S.IsPPT (Yao.composedOneSidedEncoding constScheme (fun _ => constParams)
        (OT := zeroOT constParams rfl) encUnit unitPartyEncoding unitPartyEncoding) ∧
      Negligible fun n => Game.advantage
        ((Yao.composedOneSidedFamily constScheme (fun _ => constParams)
          (zeroOT constParams rfl)).realGame (fun _ _ => noOracleWorld)
          (fun m => ProbComp.eval (unitSamp m)) {1} constOneSidedEvalEnv n)
        ((Yao.composedOneSidedFamily constScheme (fun _ => constParams)
          (zeroOT constParams rfl)).idealGame
          (fun _ _ => Yao.oneSidedFunctionality constScheme constParams)
          (fun m => ProbComp.eval (unitSamp m)) {1} S constOneSidedEvalEnv n) := by
  have h := Scheme.PrvSimSecure.exists_sim_composedOneSidedFamily_evaluator
    constScheme_prvSimSecureUniversal.prvSimSecure constScheme_isEfficient rfl
    (fun _ _ _ _ _ _ _ => rfl) .id' (fun _ => constParams) (.const constParams)
    (zeroOT constParams rfl) (fun _ _ => noOracleWorld) unitSamp encUnit unitSamp_isPPT
    unitPartyEncoding unitPartyEncoding (zeroOT_semiHonestSecure constParams rfl {1})
    constOneSidedEvalEnv constOneSidedEvalEnv_isPPT
  obtain ⟨S, hS, hneg⟩ := h
  refine ⟨S, ?_, ?_⟩
  · with_reducible exact hS
  · with_reducible exact hneg

example :
    ∃ S : SimulatorFamily
        (Yao.composedFamily constScheme (fun _ => constParams) (zeroOT constParams rfl)) {1},
      S.IsPPT (Yao.composedEncoding constScheme (fun _ => constParams)
        (OT := zeroOT constParams rfl) encUnit unitPartyEncoding unitPartyEncoding) ∧
      Negligible fun n => Game.advantage
        ((Yao.composedFamily constScheme (fun _ => constParams) (zeroOT constParams rfl)).realGame
          (fun _ _ => noOracleWorld) (fun m => ProbComp.eval (unitSamp m)) {1} constEvalEnv n)
        ((Yao.composedFamily constScheme (fun _ => constParams) (zeroOT constParams rfl)).idealGame
          (fun _ _ => Yao.functionality constScheme constParams)
          (fun m => ProbComp.eval (unitSamp m)) {1} S constEvalEnv n) := by
  have h := Scheme.PrvSimSecure.exists_sim_composedFamily_evaluator
    constScheme_prvSimSecureUniversal.prvSimSecure constScheme_isEfficient rfl
    (fun _ _ _ _ _ _ _ => rfl) .id' (fun _ => constParams) (.const constParams)
    (zeroOT constParams rfl) (fun _ _ => noOracleWorld) unitSamp encUnit unitSamp_isPPT
    unitPartyEncoding unitPartyEncoding (zeroOT_semiHonestSecure constParams rfl {1})
    constEvalEnv constEvalEnv_isPPT
  obtain ⟨S, hS, hneg⟩ := h
  refine ⟨S, ?_, ?_⟩
  · with_reducible exact hS
  · with_reducible exact hneg

-- Concrete-parameter instantiations of the four `PointPermute` and `HalfGates` theorems: all
-- non-hardness premises are discharged concretely on the 2-input AND gate (`evaluatorLen = 0`),
-- leaving only the single named hardness assumption (`PseudorandomFunction` or
-- `CircularCorrelationRobust`).
private def andXorAnd : XorAndCircuit := ⟨andGate, fun _ => Or.inr rfl⟩

example {family : List Bool → List Bool → List Bool} (h : PseudorandomFunction family)
    (I : Finset (Fin 2)) :
    let p : Yao.Params (PointPermute.scheme family) := ⟨andGate, 2, Nat.le_refl 2⟩
    let ot := zeroOT p rfl
    (Yao.composedOneSidedFamily (PointPermute.scheme family) (fun _ => p) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.oneSidedFunctionality (PointPermute.scheme family) p)
        (fun _ => ProbComp.eval (pure ())) I
        (Yao.composedOneSidedEncoding (PointPermute.scheme family) (fun _ => p) encUnit
          unitPartyEncoding unitPartyEncoding) ∧
      (Yao.composedFamily (PointPermute.scheme family) (fun _ => p) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality (PointPermute.scheme family) p)
        (fun _ => ProbComp.eval (pure ())) I
        (Yao.composedEncoding (PointPermute.scheme family) (fun _ => p) encUnit
          unitPartyEncoding unitPartyEncoding) :=
  let p : Yao.Params (PointPermute.scheme family) := ⟨andGate, 2, Nat.le_refl 2⟩
  ⟨h.composedOneSidedYao_semiHonestSecure_pointPermute (fun _ => p) (.const p) (zeroOT p rfl)
      (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT unitPartyEncoding
      unitPartyEncoding I (zeroOT_semiHonestSecure p rfl I),
    h.composedYao_semiHonestSecure_pointPermute (fun _ => p) (.const p) (zeroOT p rfl)
      (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT unitPartyEncoding
      unitPartyEncoding I (zeroOT_semiHonestSecure p rfl I)⟩

example {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash)
    (I : Finset (Fin 2)) :
    let p : Yao.Params (HalfGates.scheme hash) := ⟨andXorAnd, 2, Nat.le_refl 2⟩
    let ot := zeroOT p rfl
    (Yao.composedOneSidedFamily (HalfGates.scheme hash) (fun _ => p) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.oneSidedFunctionality (HalfGates.scheme hash) p)
        (fun _ => ProbComp.eval (pure ())) I
        (Yao.composedOneSidedEncoding (HalfGates.scheme hash) (fun _ => p) encUnit
          unitPartyEncoding unitPartyEncoding) ∧
      (Yao.composedFamily (HalfGates.scheme hash) (fun _ => p) ot).SemiHonestSecure
        (fun _ _ => noOracleWorld)
        (fun _ _ => Yao.functionality (HalfGates.scheme hash) p)
        (fun _ => ProbComp.eval (pure ())) I
        (Yao.composedEncoding (HalfGates.scheme hash) (fun _ => p) encUnit
          unitPartyEncoding unitPartyEncoding) :=
  let p : Yao.Params (HalfGates.scheme hash) := ⟨andXorAnd, 2, Nat.le_refl 2⟩
  ⟨h.composedOneSidedYao_semiHonestSecure_halfGates (fun _ => p) (.const p) (zeroOT p rfl)
      (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT unitPartyEncoding
      unitPartyEncoding I (zeroOT_semiHonestSecure p rfl I),
    h.composedYao_semiHonestSecure_halfGates (fun _ => p) (.const p) (zeroOT p rfl)
      (fun _ _ => noOracleWorld) (fun _ => pure ()) encUnit unitSamp_isPPT unitPartyEncoding
      unitPartyEncoding I (zeroOT_semiHonestSecure p rfl I)⟩

end CslibFrontierTests.Crypto.Yao
