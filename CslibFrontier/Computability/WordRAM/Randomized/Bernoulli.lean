/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# A word RAM with indexed Bernoulli trials

An original extension for real-valued input probabilities. A tag on a random instruction
changes its source operand from an inclusive upper bound to an index into a read-only
family of biases. Each tagged instruction draws a fresh bit, costs one machine step and
gives no other access to the bias. An edge trial can use the index of an adjacency slot,
with bias zero on padding. The table is an external input to the semantics.

This extension assumes a hardware operation beyond uniform integer sampling.

## Main definitions

* `Code` tags the random instructions that read a bias by index.
* `step` and `eval` describe a single transition and the distribution at a fixed clock.

## Main results

* `eval_untagged` recovers the ordinary randomized word RAM for every clock.
* `eval_trial` and `eval_uniform` identify the two one-step sampling laws.
-/

public section

namespace Cslib.WordRAM.Bernoulli

open scoped unitInterval

variable {B : Basis} {r : ℕ}

/-- A tag selects a Bernoulli draw for a random instruction.
Tags on other instructions have no effect. -/
structure Code (B : Basis) (r : ℕ) where
  /-- Flat instruction list with ordinary branch targets. -/
  program : Program B r
  /-- Program counters of the indexed coin instructions. -/
  tagged : Finset ℕ

/-- Execute one extended instruction. A zero-width word cannot store a general bit. -/
@[expose] def step (w : ℕ) (p : Code B r) (cfg : RandCfg r) :
    ProbOracleComp (fun _ : ℕ => Bool) (RandCfg r) :=
  match cfg with
  | .running s =>
    match p.program[s.pc]? with
    | some (.rand dst src) =>
      if s.pc ∈ p.tagged then
        if 0 < w ∧ Fits w (s.data.regs src) then do
          let b ← ProbOracleComp.query (spec := fun _ : ℕ => Bool) (s.data.regs src)
          pure (.running ⟨s.pc + 1, s.data.set dst b.toNat⟩)
        else pure .faulted
      else ProbOracleComp.sample (stepRand w p.program (.running s))
    | _ => ProbOracleComp.sample (stepRand w p.program (.running s))
  | c => pure c

/-- Distribution after T instructions with independent trials at the given biases. -/
@[expose] noncomputable def eval (bias : ℕ → I) (w : ℕ) (p : Code B r) (T : ℕ) (s : State r) :
    PMF (RandCfg r) :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (fun i => Probability.PMF.coin (bias i)))
    (OracleComp.iterate T (step w p) (.running s))

private theorem step_untagged (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    step w ⟨p, ∅⟩ cfg = ProbOracleComp.sample (stepRand w p cfg) := by
  cases cfg with
  | running s =>
    simp only [step]
    split <;> simp
  | _ => rfl

/-- Empty tags recover the ordinary randomized machine with the same clock and output. -/
theorem eval_untagged (bias : ℕ → I) (w : ℕ) (p : Program B r) (T : ℕ) (s : State r) :
    eval bias w ⟨p, ∅⟩ T s = evalRand w p T s := by
  have h (cfg : RandCfg r) : OracleComp.iterate T (step w ⟨p, ∅⟩) cfg =
      ProbOracleComp.sample (runRand w p T cfg) := by
    induction T generalizing cfg with
    | zero => simp
    | succ T ih =>
      rw [OracleComp.iterate_succ_bind, step_untagged, runRand_succ, ProbOracleComp.sample_bind]
      exact congrArg _ (funext ih)
  rw [eval, h, ProbOracleComp.evalWith_sumHandler_unifOracle_sample, evalRand]

/-- One tagged step has exactly the pushforward of the addressed Bernoulli law.
Only the destination register and the program counter change. -/
theorem eval_trial (bias : ℕ → I) {w : ℕ} {p : Code B r} {s : State r} {dst src : Fin r}
    (hp : p.program[s.pc]? = some (.rand dst src)) (ht : s.pc ∈ p.tagged)
    (hw : 0 < w) (hf : Fits w (s.data.regs src)) :
    eval bias w p 1 s = (Probability.PMF.coin (bias (s.data.regs src))).map fun b =>
      RandCfg.running ⟨s.pc + 1, s.data.set dst b.toNat⟩ := by
  simp only [eval, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, step, hp, ht,
    hw, hf, and_self, ↓reduceIte, OracleComp.evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_query, OracleComp.evalWith_pure]
  rfl

/-- An ordinary random instruction samples uniformly over the entire inclusive range
of its source, even when other instructions in the program are tagged. -/
theorem eval_uniform (bias : ℕ → I) {w : ℕ} {p : Code B r} {s : State r} {dst src : Fin r}
    (hp : p.program[s.pc]? = some (.rand dst src)) (ht : s.pc ∉ p.tagged)
    (hf : Fits w (s.data.regs src)) :
    eval bias w p 1 s = (Probability.PMF.uniformOfFintype (Fin (s.data.regs src + 1))).map fun i =>
      RandCfg.running ⟨s.pc + 1, s.data.set dst i.val⟩ := by
  simp only [eval, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, step, hp, ht,
    ↓reduceIte, stepRand_rand_of_fits hp hf,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_bind,
    ProbComp.eval_unifFin, ProbComp.eval_pure]
  rfl

end Cslib.WordRAM.Bernoulli
