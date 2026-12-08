/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix

/-!
# Keeping the input word across an explicit-time halting computation

Explicit-time halting counterpart to `Cslib.Probability.IsPPTOn.keep_input`: prepares the delimited
input word as a prefix on the shared output tape and extends the probabilistic phase's tapes so it
still runs on its original input, returning `(a, b)` in time linear in `(input a).length` plus the
phase's own halting bound `ta a`.

## Main results

* `Cslib.Probability.ComputesInTimeOn.keep_input`: retain the input argument alongside the sampled
  result in explicit halting time.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

private theorem runFrom_delimitPrefix {α : Type} (input : α ↪ List Bool) :
    ∃ (k₀ : ℕ) (State₀ : Type) (_ : Finite State₀) (tm₀ : MultiTapeTM k₀ Bool State₀) (c₀ : ℕ),
      ∀ a : α,
        tm₀.runFrom (tm₀.initCfg (input a)) (c₀ * ((input a).length + 1)) =
          wordsCfg (input a) none (fun _ => []) (delimit (input a)) := by
  have hdeg : ComputableInDegree (fun a : α => delimit (input a)) input encBits 1 1 :=
    ComputableInDegree.of_delimit fun _ => rfl
  rcases Internal.NormalForm.degree hdeg with ⟨t, s, ⟨c₀, hc₀⟩, -, htidy⟩
  rcases htidy with ⟨k₀, State₀, hfin₀, tm₀, htm₀⟩
  refine ⟨k₀, State₀, hfin₀, tm₀, c₀, fun a => ?_⟩
  obtain ⟨u, hh, hl, ht, _⟩ := computesTidily_iff.mp (htm₀ a)
  have hhead : u.head = tm₀.initCfg (input a) :=
    hh.trans (Cfg.init_eq_wordsCfg tm₀.q₀ (input a)).symm
  have hrun : tm₀.runFrom (tm₀.initCfg (input a)) u.time =
      wordsCfg (input a) none (fun _ => []) (delimit (input a)) :=
    hhead ▸ (runPath_apply_eq_runFrom u (.last _)).symm.trans hl
  have hhalt : (tm₀.runFrom (tm₀.initCfg (input a)) u.time).Halted := by
    rw [hrun]; rfl
  have hle : u.time ≤ c₀ * ((input a).length + 1) := by
    simpa only [pow_one] using ht.trans (hc₀ a)
  exact (tm₀.runFrom_eq_of_halt _ hle hhalt).trans hrun

/-- Keep the original argument `a` available beside a sampled result in explicit halting time:
there exists a linear framing constant `c₀` depending only on `input` (never on `program` or `ta`)
such that any halting realization in time `ta` lifts to `fun a => (fun b => (a, b)) <$> program a`
in time `fun a => c₀ * ((input a).length + 1) + ta a`. -/
theorem ComputesInTimeOn.keep_input {α : Type} {input : α ↪ List Bool} :
    ∃ c₀ : ℕ, ∀ {β : Type} {left : β ↪ List Bool} {ta : α → ℕ} {program : α → ProbComp β},
      ComputesInTimeOn input left ta program →
      ComputesInTimeOn input (encProd input left)
        (fun a => c₀ * ((input a).length + 1) + ta a)
        (fun a => (fun b => (a, b)) <$> program a) := by
  obtain ⟨k₀, State₀, hfin₀, tm₀, c₀, htm₀⟩ := runFrom_delimitPrefix input
  refine ⟨c₀, fun {β} {left} {ta} {program} hprog => ?_⟩
  obtain ⟨kA, StateA, _, mA, hmA⟩ := hprog
  let srcPTM : MultiTapePTM (k₀ + kA) Bool StateA := mA.extendTapes (Fin.natAddEmb k₀)
  refine ⟨k₀ + kA, _, inferInstance,
    (MultiTapePTM.ofDeterministic (tm₀.extendTapes (Fin.castAddEmb kA))).seq srcPTM,
    fun a => ?_⟩
  let inp := input a
  let pre := delimit inp
  let prepTM := tm₀.extendTapes (Fin.castAddEmb kA)
  let tf := c₀ * (inp.length + 1)
  have hview : viewCfg (Fin.castAddEmb kA) (prepTM.initCfg inp) = tm₀.initCfg inp := rfl
  have hprep : prepTM.runFrom (prepTM.initCfg inp) tf = wordsCfg inp none (fun _ => []) pre := by
    change (tm₀.extendTapes (Fin.castAddEmb kA)).runFrom (prepTM.initCfg inp) tf = _
    rw [runFrom_extendTapes, hview, htm₀ a,
      show prepTM.initCfg inp = wordsCfg inp (some prepTM.q₀) (fun _ => []) [] from
        Cfg.init_eq_wordsCfg _ _]
    exact embed_wordsCfg (Fin.castAddEmb kA) (fun _ => rfl) (fun _ _ => rfl)
  have hhalt := MultiTapePTM.runClosedConfigFrom_extendTapes_halted mA (Fin.natAddEmb k₀)
    (ta a) inp (hmA a).2
  refine ⟨?_, MultiTapePTM.seq_prependOutput_halted prepTM srcPTM inp pre tf _ hprep hhalt⟩
  rw [MultiTapePTM.eval_seq_prependOutput prepTM srcPTM inp pre tf _ hprep hhalt,
    congrArg ProbComp.eval (mA.runClosed_extendTapes (Fin.natAddEmb k₀) (ta a) inp),
    ← (hmA a).1, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  rfl

end Cslib.Probability
