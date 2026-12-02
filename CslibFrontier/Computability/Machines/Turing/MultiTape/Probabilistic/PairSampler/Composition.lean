/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PairSampler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Probability.PMF.Bind

/-!
# Preparing, sampling and replaying a fixed number of coins

A deterministic preparer writes a framed payload and a unary coin allocation. The native
`pairSampler` copies the frame and samples exactly that many bits. A deterministic replay machine
then consumes the framed payload and the sampled bits. Its time and space certificates are needed
only for tapes with the allocated length.

## Main definitions

* `Turing.MultiTapePTM.sampleAndReplay` composes the preparer, sampler and replay machines.

## Main results

* `Turing.MultiTapePTM.comp_pairSampler_of_computesInTimeAndSpace` gives the output law, a halting
  clock, and work space on every path prefix, including both buffered handoffs.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeTM

/-- Run the deterministic preparer, replace its unary allocation by fresh coins after the frame,
then feed the sampled input to the deterministic replay machine. -/
noncomputable abbrev sampleAndReplay {kp kr : ℕ} {P R : Type}
    (prepare : MultiTapeTM kp Bool P) (replay : MultiTapeTM kr Bool R) :=
  ((ofDeterministic replay).comp pairSampler true).comp (ofDeterministic prepare) true

/-- Preparing a framed payload, sampling its allocated tape, and replaying the resulting input
produces the specified image of the uniform tape distribution. Both composition handoffs are
charged. The space bound covers intermediate configurations as well as halted ones. -/
theorem comp_pairSampler_of_computesInTimeAndSpace {kp kr : ℕ} {P R : Type}
    (prepare : MultiTapeTM kp Bool P) (replay : MultiTapeTM kr Bool R)
    {x y : List Bool} {budget tp sp tr sr : ℕ} {f : List Bool → List Bool}
    (hp : prepare.ComputesInTimeAndSpace x (delimit y ++ List.replicate budget true) tp sp)
    (hr : ∀ w : List Bool, w.length = budget →
      replay.ComputesInTimeAndSpace (delimit y ++ w) (f w) tr sr) :
    let width := (delimit y).length + budget
    let time := 2 * tp + 4 + 2 * (width + 1) + 4 + tr
    let replaySpace := (kr + 2) * (2 * max sr (width + 2) + 1)
    let machine := sampleAndReplay prepare replay
    (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom time (machine.initialConfig x))).support,
      final.tapes.state = none) ∧
    ProbComp.eval (machine.runClosed time x) = (BitString.uniformList budget).map f ∧
    machine.toNTM.RunsInSpace x
      ((kr + 2 + kp + 2) * (2 * max (max sp replaySpace) (width + 2) + 1)) := by
  let input := delimit y ++ List.replicate budget true
  let width := (delimit y).length + budget
  let sampleTime := width + 1
  let innerTime := sampleTime + (sampleTime + 4 + tr)
  let inner := (ofDeterministic replay).comp pairSampler true
  have hlen : (delimit y ++ List.replicate budget true).length = width := by simp [width]
  have hs := pairSampler_halted y (List.replicate budget true)
  have hsample := eval_pairSampler y (List.replicate budget true)
  rw [hlen] at hs hsample
  rw [List.length_replicate] at hsample
  have hrs : ∀ word ∈ (ProbComp.eval (pairSampler.runClosed sampleTime input)).support,
      ∀ final ∈ (ProbComp.eval ((ofDeterministic replay).runClosedConfigFrom tr
        ((ofDeterministic replay).initialConfig word))).support, final.tapes.state = none := by
    rw [hsample, PMF.support_map, Set.forall_mem_image]
    exact fun w hw => ofDeterministic_halted replay
      ((hr w (BitString.length_of_mem_support_uniformList hw)).runFrom_of_le le_rfl).1
  have hiHalt := comp_halted pairSampler (ofDeterministic replay) true input sampleTime tr hs hrs
  have hiLaw : ProbComp.eval (inner.runClosed innerTime input) =
      (BitString.uniformList budget).map f := by
    rw [eval_comp pairSampler (ofDeterministic replay) true input sampleTime tr hs hrs,
      Probability.PMF.monad_bind_eq_bind, hsample, PMF.bind_map, ← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    simp only [Function.comp_apply, eval_runClosed_ofDeterministic,
      ((hr w (BitString.length_of_mem_support_uniformList hw)).runFrom_of_le le_rfl).2]
  have hiSpace : inner.toNTM.RunsInSpace input
      ((kr + 2) * (2 * max sr (width + 2) + 1)) := by
    apply (runsInSpace_toNTM_comp pairSampler (ofDeterministic replay) true
      (sourceSpace := 0) (consumerSpace := sr) (outputBound := width) hs (by simp) ?_ ?_).mono
    · simp
    · rw [hsample, PMF.support_map, Set.forall_mem_image]
      intro w hw
      simp [width, BitString.length_of_mem_support_uniformList hw]
    · rw [hsample, PMF.support_map, Set.forall_mem_image, toNTM_ofDeterministic]
      exact fun w hw => (hr w (BitString.length_of_mem_support_uniformList hw)).2.2
  have hpr := hp.runFrom_of_le le_rfl
  have hpHalt := ofDeterministic_halted prepare
    (cfg := (ofDeterministic prepare).initialConfig x) hpr.1
  have hpLaw : ProbComp.eval ((ofDeterministic prepare).runClosed tp x) = PMF.pure input := by
    rw [eval_runClosed_ofDeterministic, hpr.2]
  have hfinal : ∀ word ∈ (ProbComp.eval ((ofDeterministic prepare).runClosed tp x)).support,
      ∀ final ∈ (ProbComp.eval
        (inner.runClosedConfigFrom innerTime (inner.initialConfig word))).support,
      final.tapes.state = none := by
    rw [hpLaw, PMF.support_pure, Set.forall_mem_singleton]
    exact hiHalt
  dsimp only
  rw [show 2 * tp + 4 + 2 * ((delimit y).length + budget + 1) + 4 + tr =
    tp + (tp + 4 + innerTime) by dsimp [innerTime, sampleTime, width]; omega]
  refine ⟨comp_halted (ofDeterministic prepare) inner true x tp innerTime hpHalt hfinal, ?_, ?_⟩
  · rw [eval_comp (ofDeterministic prepare) inner true x tp innerTime hpHalt hfinal,
      Probability.PMF.monad_bind_eq_bind, hpLaw, PMF.pure_bind, hiLaw]
  · apply runsInSpace_toNTM_comp (ofDeterministic prepare) inner true
      (time := tp) hpHalt
    · rw [toNTM_ofDeterministic]
      exact hp.2.2
    · rw [hpLaw, PMF.support_pure, Set.forall_mem_singleton]
      exact hlen.le
    · rw [hpLaw, PMF.support_pure, Set.forall_mem_singleton]
      exact hiSpace

end Turing.MultiTapePTM
