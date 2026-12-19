/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-! # Buffered sequential composition of oracle multitape machines

Implements `oComp m₂ m₁ mark`, which buffers `m₁`'s output onto a fresh work tape, marks and
rewinds it with `prepareInput`, and feeds it as the input tape of `m₂` in `t₁ + (t₁ + 4 + t₂)`
steps while carrying `m₁`'s oracle channels across phases.
-/

public section

namespace Cslib.Probability.Internal.BufferedComp

open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

variable {k₀ k₁ : ℕ} {State₀ State₁ Operation OracleState : Type} {x : List Bool}

private def oReserve (k₁ : ℕ) (cfg : Config k₀ Bool State₀ Operation x) :
    Config (k₁ + k₀) Bool State₀ Operation x :=
  cfg.embed (Fin.natAddEmb k₁) (fun _ _ => none) (fun _ => 0)

private def oBuffer (k₁ : ℕ) (cfg : Config k₀ Bool State₀ Operation x) :
    Config (k₁ + k₀ + 2) Bool State₀ Operation x :=
  (OutputToTape.config (oReserve k₁ cfg)).embed Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)

private def oSource (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (k₁ : ℕ) :
    MultiTapePTM (k₁ + k₀ + 2) Bool State₀ Operation :=
  ((m₁.extendTapes (Fin.natAddEmb k₁)).outputToTape).extendTapes Fin.castSuccEmb

private def oConsumer (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (k₀ : ℕ) :
    MultiTapePTM (k₁ + k₀ + 2) Bool State₁ Operation :=
  (m₂.extendTapes (Fin.castAddEmb k₀)).inputFromTape

private noncomputable def oContinuation (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (k₀ : ℕ)
    (mark : Bool) : MultiTapePTM (k₁ + k₀ + 2) Bool
      ((MarkWorkState ⊕ RewindWorkState) ⊕ State₁) Operation :=
  (ofDeterministic (prepareInput (k₁ + k₀) mark)).seq (oConsumer m₂ k₀)

/-- Buffered sequential composition of two oracle multitape PTMs: runs `m₁` to write its output
onto a buffer work tape, prepares that buffer with sentinel `mark`, and runs `m₂` on it. -/
noncomputable def oComp (m₂ : MultiTapePTM k₁ Bool State₁ Operation)
    (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (mark : Bool) :
    MultiTapePTM (k₁ + k₀ + 2) Bool
      (State₀ ⊕ ((MarkWorkState ⊕ RewindWorkState) ⊕ State₁)) Operation :=
  (oSource m₁ k₁).seq (oContinuation m₂ k₀ mark)

private def oConsumerConfig (mark : Bool) (cfg₀ : Config k₀ Bool State₀ Operation x)
    (cfg₁ : Config k₁ Bool State₁ Operation cfg₀.tapes.output) :
    Config (k₁ + k₀ + 2) Bool State₁ Operation x :=
  InputFromTape.config mark
    (cfg₁.embed (Fin.castAddEmb k₀)
      (oReserve k₁ cfg₀).tapes.workTapes (oReserve k₁ cfg₀).tapes.workTapePos)
    x cfg₀.tapes.inputPos

private def oReady (mark : Bool) (k₁ : ℕ) (cfg₀ : Config k₀ Bool State₀ Operation x) :
    Config (k₁ + k₀ + 2) Bool (MarkWorkState ⊕ RewindWorkState) Operation x where
  tapes := ⟨none, cfg₀.tapes.inputPos,
    Fin.append (oReserve k₁ cfg₀).tapes.workTapes
      ![tapeOfList cfg₀.tapes.output, Function.update (fun _ => none) (-1) (some mark)],
    Fin.append (oReserve k₁ cfg₀).tapes.workTapePos (fun _ => 0), []⟩
  channels := cfg₀.channels

private theorem lastCases_two_eq_append {n : ℕ} {α : Type} (f : Fin n → α) (a b : α) :
    Fin.lastCases b (Fin.lastCases a f) = Fin.append f ![a, b] := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun r => ?_) j) i
  · rw [Fin.lastCases_last, show Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) from Fin.ext rfl,
      Fin.append_right]
    rfl
  · rw [Fin.lastCases_castSucc, Fin.lastCases_last,
      show (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) from Fin.ext rfl, Fin.append_right]
    rfl
  · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
      show r.castSucc.castSucc = Fin.castAdd 2 r from Fin.ext rfl, Fin.append_left]

private theorem oBuffer_tapes (k₁ : ℕ) (cfg₀ : Config k₀ Bool State₀ Operation x) :
    (oBuffer k₁ cfg₀).tapes =
      ⟨cfg₀.tapes.state, cfg₀.tapes.inputPos,
        Fin.append (oReserve k₁ cfg₀).tapes.workTapes
          ![tapeOfList cfg₀.tapes.output, fun _ => none],
        Fin.append (oReserve k₁ cfg₀).tapes.workTapePos
          ![(cfg₀.tapes.output.length : ℤ), 0], []⟩ := by
  simp only [oBuffer, Config.embed, OutputToTape.config, MultiTapeTM.embed_castSucc,
    MultiTapeTM.outCfg, lastCases_two_eq_append]
  rfl

private theorem natAdd_zero_ne_one (n : ℕ) : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 :=
  fun h => Nat.zero_ne_one (Nat.add_left_cancel (congrArg Fin.val h))

private theorem runFrom_oPrepare (mark : Bool) (k₁ : ℕ)
    (cfg₀ : Config k₀ Bool State₀ Operation x) :
    (prepareInput (k₁ + k₀) mark).runFrom
        ((oBuffer k₁ cfg₀).tapes.withState
          (some (prepareInput (k₁ + k₀) mark).q₀)) (cfg₀.tapes.output.length + 4) =
      (oReady mark k₁ cfg₀).tapes := by
  rw [MultiTapeTM.runFrom_prepareInput mark _ cfg₀.tapes.output
    (by simp only [oBuffer_tapes, Fin.append_right, Matrix.cons_val_zero])
    (by simp only [oBuffer_tapes, Fin.append_right, Matrix.cons_val_zero])
    (by simp only [oBuffer_tapes, Fin.append_right, Matrix.cons_val_one, Matrix.cons_val_fin_one]),
    oBuffer_tapes]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    dsimp only [Cfg.withState, oReady]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Function.update_of_ne (Fin.castAdd_ne_natAdd j 1), Fin.append_left, Fin.append_left]
    · fin_cases j
      · rw [show ((fun i => i) ⟨0, by decide⟩ : Fin 2) = 0 from rfl,
          Function.update_of_ne (natAdd_zero_ne_one (k₁ + k₀)), Fin.append_right, Fin.append_right]
        rfl
      · simp only [tm_step_simps, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · funext i
    dsimp only [Cfg.withState, oReady]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Function.update_of_ne (Fin.castAdd_ne_natAdd j 0), Fin.append_left, Fin.append_left]
    · fin_cases j
      · simp only [tm_step_simps, Fin.zero_eta]
      · rw [show ((fun i => i) ⟨1, by decide⟩ : Fin 2) = 1 from rfl,
          Function.update_of_ne (natAdd_zero_ne_one (k₁ + k₀)).symm, Fin.append_right,
          Fin.append_right]
        rfl

private theorem start_oReady (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Operation x) :
    Sequential.start (oConsumer m₂ k₀) (oReady mark k₁ cfg₀) =
      oConsumerConfig mark cfg₀
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels } := by
  refine Config.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Config.embed, MultiTapeTM.embed_castAdd, oReserve,
          MultiTapeTM.embed_natAdd, Cfg.init, tm_step_simps]
    · fin_cases j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Cfg.init, tm_step_simps, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun r => ?_) (fun r => ?_) j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Config.embed, MultiTapeTM.embed_castAdd, oReserve,
          MultiTapeTM.embed_natAdd, Cfg.init, tm_step_simps]
    · fin_cases j <;>
        simp only [Sequential.start, oConsumer, oReady, oConsumerConfig, InputFromTape.config,
          MultiTapeTM.inCfg, Config.embed, MultiTapeTM.embed, Cfg.init, tm_step_simps, Fin.zero_eta,
          Fin.mk_one, Fin.val_one, Nat.cast_one, sub_self]

private theorem runOracleConfigFrom_oSource [DecidableEq Operation]
    (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (k₁ fuel : ℕ) (x : List Bool) :
    (oSource m₁ k₁).runOracleConfigFrom fuel ((oSource m₁ k₁).initialConfig x) =
      oBuffer k₁ <$> m₁.runOracleConfigFrom fuel (m₁.initialConfig x) := by
  simp only [oSource, runOracleConfigFrom, MultiTapeMachine.initialConfig_extendTapes,
    MultiTapeMachine.initialConfig_outputToTape, MultiTapePTM.runConfigFrom_embed,
    MultiTapePTM.runConfigFrom_outputToTape, Functor.map_map]
  rfl

private theorem runOracleConfigFrom_oConsumer [DecidableEq Operation]
    (m₂ : MultiTapePTM k₁ Bool State₁ Operation) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Operation x)
    (cfg₁ : Config k₁ Bool State₁ Operation cfg₀.tapes.output) (fuel : ℕ) :
    (oConsumer m₂ k₀).runOracleConfigFrom fuel (oConsumerConfig mark cfg₀ cfg₁) =
      oConsumerConfig mark cfg₀ <$> m₂.runOracleConfigFrom fuel cfg₁ := by
  simp only [oConsumer, oConsumerConfig, runOracleConfigFrom,
    MultiTapePTM.runConfigFrom_inputFromTape, MultiTapePTM.runConfigFrom_embed, Functor.map_map]
  rfl

private theorem runWith_oContinuation [DecidableEq Operation]
    (m₂ : MultiTapePTM k₁ Bool State₁ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Operation x) (prepareTime runTime : ℕ) (s₁ : OracleState)
    (hprepare : cfg₀.tapes.output.length + 4 ≤ prepareTime)
    (hrun : ∀ final ∈ (ProbOracleComp.runWith oracle
      (m₂.runOracleConfigFrom runTime
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels }) s₁).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle
      ((oContinuation m₂ k₀ mark).runOracleConfigFrom (prepareTime + runTime)
        (Sequential.start (oContinuation m₂ k₀ mark) (oBuffer k₁ cfg₀))) s₁ =
      (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom runTime
        { tapes := Cfg.init m₂.initial cfg₀.tapes.output, channels := cfg₀.channels }) s₁).map
        (fun (final, s₂) => (Sequential.right (oConsumerConfig mark cfg₀ final), s₂)) := by
  let prep := prepareInput (k₁ + k₀) mark
  let initial := Sequential.start (ofDeterministic prep) (oBuffer k₁ cfg₀)
  have hdet := runFrom_oPrepare mark k₁ cfg₀
  change prep.runFrom initial.tapes (cfg₀.tapes.output.length + 4) = _ at hdet
  have hprep : prep.runFrom initial.tapes prepareTime = (oReady mark k₁ cfg₀).tapes := by
    rw [prep.runFrom_eq_of_halt initial.tapes hprepare (congrArg Cfg.state hdet), hdet]
  have hstate : ProbOracleComp.runWith oracle
      ((ofDeterministic prep).runOracleConfigFrom prepareTime initial) s₁ =
      PMF.pure (oReady mark k₁ cfg₀, s₁) := by
    rw [run_interpret_runOracleConfigFrom_ofDeterministic, hprep]
    rfl
  change ProbOracleComp.runWith oracle
    (((ofDeterministic prep).seq (oConsumer m₂ k₀)).runOracleConfigFrom
      _ (Sequential.left (oConsumer m₂ k₀) initial)) s₁ = _
  rw [run_interpret_runOracleConfigFrom_seq _ _ oracle _ prepareTime runTime s₁
    (by simp only [hstate, PMF.support_pure, Set.mem_singleton_iff, forall_eq, oReady])
    (fun res hresult final hfinal => by
      supp_cases hresult [hstate]
      rw [start_oReady] at hfinal
      supp_cases hfinal [runOracleConfigFrom_oConsumer, runWith_norm] with ⟨⟨res, s₂⟩, hres, rfl⟩
      exact hrun (res, s₂) hres),
    hstate, PMF.pure_bind, start_oReady, runOracleConfigFrom_oConsumer, ProbOracleComp.runWith_map,
    PMF.map_comp]
  rfl

/-- Exact output distribution and halting guarantee of `oComp m₂ m₁ mark` over `t₁ + (t₁ + 4 + t₂)`
steps whenever `m₁` halts in `t₁` steps and `m₂` halts in `t₂` steps from every supported output
and channel configuration produced by `m₁`. -/
theorem oComp_runOracle_and_halted [DecidableEq Operation]
    (m₁ : MultiTapePTM k₀ Bool State₀ Operation) (m₂ : MultiTapePTM k₁ Bool State₁ Operation)
    (oracle : Operation × List Bool → StateT OracleState PMF (List Bool)) (mark : Bool)
    (x : List Bool) (t₁ t₂ : ℕ) (s : OracleState)
    (hfirst : ∀ final ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support, final.1.tapes.state = none)
    (hsecond : ∀ result ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support,
      ∀ final ∈ (ProbOracleComp.runWith oracle
        (m₂.runOracleConfigFrom t₂
          { tapes := Cfg.init m₂.initial result.1.tapes.output,
            channels := result.1.channels }) result.2).support,
        final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle ((oComp m₂ m₁ mark).runOracle (t₁ + (t₁ + 4 + t₂)) x) s =
        (ProbOracleComp.runWith oracle (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).bind
          (fun (cfg₀, s₁) =>
            (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom t₂
              { tapes := Cfg.init m₂.initial cfg₀.tapes.output,
                channels := cfg₀.channels }) s₁).map (Prod.map (fun c => c.tapes.output) id)) ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle ((oComp m₂ m₁ mark).runOracleConfigFrom
          (t₁ + (t₁ + 4 + t₂)) ((oComp m₂ m₁ mark).initialConfig x)) s).support,
        final.1.tapes.state = none := by
  have hlen : ∀ cfg₀ s₁, (cfg₀, s₁) ∈ (ProbOracleComp.runWith oracle
      (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).support →
      cfg₀.tapes.output.length ≤ t₁ := fun cfg₀ s₁ hres => by
    simpa only [MultiTapeMachine.initialConfig, Cfg.init, List.length_nil, Nat.zero_add] using
      length_output_le_of_mem_support_runOracleConfigFrom m₁ oracle t₁ (m₁.initialConfig x) s hres
  have hcomp : ProbOracleComp.runWith oracle ((oComp m₂ m₁ mark).runOracleConfigFrom
        (t₁ + (t₁ + 4 + t₂)) ((oComp m₂ m₁ mark).initialConfig x)) s =
      (ProbOracleComp.runWith oracle (m₁.runOracleConfigFrom t₁ (m₁.initialConfig x)) s).bind
        (fun (cfg₀, s₁) =>
          (ProbOracleComp.runWith oracle (m₂.runOracleConfigFrom t₂
            { tapes := Cfg.init m₂.initial cfg₀.tapes.output,
              channels := cfg₀.channels }) s₁).map
            (fun (cfg₁, s₂) =>
              (Sequential.right (Sequential.right (oConsumerConfig mark cfg₀ cfg₁)), s₂))) := by
    change ProbOracleComp.runWith oracle
      (((oSource m₁ k₁).seq (oContinuation m₂ k₀ mark)).runOracleConfigFrom
        _ (Sequential.left (oContinuation m₂ k₀ mark) ((oSource m₁ k₁).initialConfig x))) s = _
    rw [run_interpret_runOracleConfigFrom_seq _ _ oracle _ t₁ (t₁ + 4 + t₂) s
      (fun _ hr => by
        supp_cases hr [runOracleConfigFrom_oSource, runWith_norm] with ⟨⟨cfg₀, s₁⟩, hcfg₀, rfl⟩
        exact hfirst (cfg₀, s₁) hcfg₀)
      (fun _ hr _ hf => by
        supp_cases hr [runOracleConfigFrom_oSource, runWith_norm] with ⟨⟨cfg₀, s₁⟩, hcfg₀, rfl⟩
        dsimp only [Prod.map_apply, id_eq] at hf
        have := hlen cfg₀ s₁ hcfg₀
        supp_cases hf [runWith_oContinuation m₂ oracle mark cfg₀ (t₁ + 4) t₂ s₁
          (by omega) (hsecond (cfg₀, s₁) hcfg₀)] with ⟨⟨cfg₁, s₂⟩, hcfg₁, rfl⟩
        change cfg₁.tapes.state.map Sum.inr = none
        rw [hsecond (cfg₀, s₁) hcfg₀ (cfg₁, s₂) hcfg₁]
        rfl),
      runOracleConfigFrom_oSource, ProbOracleComp.runWith_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨cfg₀, s₁⟩ hcfg₀ => ?_
    dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    have := hlen cfg₀ s₁ hcfg₀
    rw [runWith_oContinuation m₂ oracle mark cfg₀ (t₁ + 4) t₂ s₁
      (by omega) (hsecond (cfg₀, s₁) hcfg₀), PMF.map_comp]
    rfl
  refine ⟨?_, fun final hfinal => ?_⟩
  · rw [runOracle_eq_map, ProbOracleComp.runWith_map, hcomp, PMF.map_bind]
    congr 1
    funext ⟨cfg₀, s₁⟩
    rw [PMF.map_comp]
    rfl
  · supp_cases hfinal [hcomp] with ⟨⟨cfg₀, s₁⟩, hcfg₀, ⟨cfg₁, s₂⟩, hcfg₁, rfl⟩
    change (cfg₁.tapes.state.map Sum.inr).map Sum.inr = none
    rw [hsecond (cfg₀, s₁) hcfg₀ (cfg₁, s₂) hcfg₁]
    rfl

end Cslib.Probability.Internal.BufferedComp
