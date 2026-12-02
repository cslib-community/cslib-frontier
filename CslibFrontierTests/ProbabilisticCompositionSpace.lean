/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PairSampler.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Probability.PMF.Bind

/-! Actual sampler-to-native-consumer composition, including a consumer that never halts. -/

namespace CslibFrontierTests.ProbabilisticCompositionSpace

open Cslib Turing MultiTapeMachine MultiTapePTM MultiTapeTM

private theorem sampler_output_length (y r word : List Bool)
    (h : word ∈ (ProbComp.eval (pairSampler.runClosed
      ((delimit y ++ r).length + 1) (delimit y ++ r))).support) :
    word.length = (delimit y).length + r.length := by
  rw [eval_pairSampler] at h
  obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  rw [List.length_append, BitString.length_of_mem_support_uniformList hcoins]

-- Both machines have zero work tapes, but their actual composition retains the sampled word.
-- The bound grows with the unary allocation and the framed captured input.
example (y : List Bool) (budget : ℕ) :
    ((ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))).comp
      pairSampler true).toNTM.RunsInSpace (delimit y ++ List.replicate budget true)
        (2 * (2 * ((delimit y).length + budget + 2) + 1)) := by
  have h := runsInSpace_toNTM_comp pairSampler
    (ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))) true
    (sourceSpace := 0) (consumerSpace := 0) (outputBound := (delimit y).length + budget)
    (pairSampler_halted y (List.replicate budget true)) (by simp)
    (fun word hword => by simpa using (sampler_output_length y _ word hword).le)
    (fun _ _ => by simp)
  simpa using h

-- Omitting the two actual buffer tapes cannot give a valid zero-space certificate.
example (input : List Bool) :
    ¬ ((ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))).comp
      pairSampler true).toNTM.RunsInSpace input 0 := by
  intro h
  have := h.le
  omega

private theorem copy_halted (word : List Bool) : ∀ final ∈ (ProbComp.eval
    ((ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))).runClosedConfigFrom
      (word.length + 1) ((ofDeterministic MultiTapeTM.copyInput).initialConfig word))).support,
    final.tapes.state = none :=
  ofDeterministic_halted _
    ((MultiTapeTM.CopyInput.computesInTimeAndSpace word).runFrom_of_le le_rfl).1

-- The same compiled machine really copies the sampled pair; its output law is not an assumed
-- consumer contract. The complete clock includes the native buffer handoff.
example (y r : List Bool) :
    ProbComp.eval (((ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))).comp
      pairSampler true).runClosed
        (((delimit y ++ r).length + 1) + ((delimit y ++ r).length + 1 + 4 +
          ((delimit y ++ r).length + 1))) (delimit y ++ r)) =
      (BitString.uniformList r.length).map (delimit y ++ ·) := by
  have hcopy (word : List Bool) (hword : word ∈ (ProbComp.eval (pairSampler.runClosed
      ((delimit y ++ r).length + 1) (delimit y ++ r))).support) :
      word.length = (delimit y ++ r).length := by
    simpa only [List.length_append] using sampler_output_length y r word hword
  rw [eval_comp pairSampler (ofDeterministic MultiTapeTM.copyInput) true (delimit y ++ r)
    ((delimit y ++ r).length + 1) ((delimit y ++ r).length + 1) (pairSampler_halted y r)
    (fun word hword => by rw [← hcopy word hword]; exact copy_halted word)]
  rw [Probability.PMF.monad_bind_eq_bind]
  calc
    _ = (ProbComp.eval (pairSampler.runClosed ((delimit y ++ r).length + 1)
        (delimit y ++ r))).bind PMF.pure := by
      apply Probability.PMF.bind_congr_on_support
      intro word hword
      rw [eval_runClosed_ofDeterministic, ← hcopy word hword]
      rw [((MultiTapeTM.CopyInput.computesInTimeAndSpace word).runFrom_of_le le_rfl).2]
    _ = _ := by rw [PMF.bind_pure, eval_pairSampler]

-- A concrete consumer with no work tapes and an endless live control state.
private def spin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ _ := .step
    { inputTape := 0, workTapes := Fin.elim0, output := none, state := some () }
    Empty.elim Empty.elim

private theorem spin_replay (input : List Bool) (coins : List Bool) :
    spin.runClosedConfigFromCoins coins (spin.initialConfig input) = spin.initialConfig input := by
  have hstep (bit : Bool) : (spin.withCoin bit).step (spin.initialConfig input) =
      spin.initialConfig input := by
    rw [Config.eq_iff_tapes_eq]
    apply Cfg.ext_zero_tapes <;>
      simp [MultiTapeMachine.step, initialConfig, spin, MultiTapePTM.withCoin, Config.step,
      Turing.Action.apply, Cfg.init]
  induction coins with
  | nil => rfl
  | cons bit coins ih =>
    change spin.runClosedConfigFromCoins coins ((spin.withCoin bit).step
      (spin.initialConfig input)) = _
    rw [hstep, ih]

example (input : List Bool) (coins : List Bool) :
    (spin.runClosedConfigFromCoins coins (spin.initialConfig input)).tapes.state ≠ none := by
  rw [spin_replay]
  simp [initialConfig, Cfg.init]

-- No consumer halting premise: this all-prefix bound also covers the endless consumer.
example (y r : List Bool) :
    (spin.comp pairSampler false).toNTM.RunsInSpace (delimit y ++ r)
      (2 * (2 * ((delimit y).length + r.length + 2) + 1)) := by
  simpa using runsInSpace_toNTM_comp pairSampler spin false
    (sourceSpace := 0) (consumerSpace := 0) (outputBound := (delimit y).length + r.length)
    (pairSampler_halted y r) (by simp)
    (fun word hword => (sampler_output_length y r word hword).le) (fun _ _ => by simp)

-- Empty intermediate output still incurs the two-tape compiler layout and boundary handling.
example : ((ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))).comp
    uniformListMachine false).toNTM.RunsInSpace [] 10 := by
  simpa using runsInSpace_toNTM_comp uniformListMachine
    (ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))) false
    (sourceSpace := 0) (consumerSpace := 0) (outputBound := 0)
    (uniformListMachine_halted []) (by simp) (fun word hword => by
      rw [eval_uniformListMachine] at hword
      exact (BitString.length_of_mem_support_uniformList hword).le) (fun _ _ => by simp)

-- The preparer copies the empty frame and its unary allocation; the consumer copies the
-- actual sampled bit after the frame. Both stages are ordinary deterministic tables.
private noncomputable abbrev sampleAndCopy :=
  ((ofDeterministic (MultiTapeTM.copyInput (Symbol := Bool))).comp pairSampler true).comp
    (ofDeterministic MultiTapeTM.copyInput) true

private theorem sampleAndCopy_eval (budget : ℕ) :
    ProbComp.eval (sampleAndCopy.runClosed (5 * budget + 18)
      (delimit [] ++ List.replicate budget true)) =
      (BitString.uniformList budget).map (delimit [] ++ ·) := by
  have h := comp_pairSampler_of_computesInTimeAndSpace MultiTapeTM.copyInput MultiTapeTM.copyInput
    (y := []) (budget := budget) (f := (delimit [] ++ ·)) (tr := budget + 2) (sr := 0)
    (MultiTapeTM.CopyInput.computesInTimeAndSpace _) (fun w hw => by
      simpa [hw, delimit] using MultiTapeTM.CopyInput.computesInTimeAndSpace (delimit [] ++ w))
  convert h.2.1 using 1
  congr 2
  simp only [delimit, List.flatMap_nil, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

-- Zero allocation never adds a bit.
example : ProbComp.eval (sampleAndCopy.runClosed 18 [false]) = PMF.pure [false] := by
  simpa [delimit] using sampleAndCopy_eval 0

-- At one bit, both output words occur and no other word is supported.
example (word : List Bool) :
    word ∈ (ProbComp.eval (sampleAndCopy.runClosed 23 [false, true])).support ↔
      word = [false, false] ∨ word = [false, true] := by
  rw [show ProbComp.eval (sampleAndCopy.runClosed 23 [false, true]) = _ from sampleAndCopy_eval 1,
    PMF.mem_support_map_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := BitString.length_of_mem_support_uniformList hw
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h
    cases b <;> decide
  · rintro (rfl | rfl)
    · exact ⟨[false], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩
    · exact ⟨[true], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩

end CslibFrontierTests.ProbabilisticCompositionSpace
