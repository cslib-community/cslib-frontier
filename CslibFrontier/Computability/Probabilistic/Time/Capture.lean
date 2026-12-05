/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix

/-!
# Timed input capture for halting probabilistic programs

Provides explicit halting step bounds when pairing a plain polynomial-time deterministic function
`keep : α → κ` alongside a closed probabilistic computation `program : α → ProbComp β` using
`encProd keepEnc right`.

## Main results

* `Cslib.Probability.ComputesInTimeOn.pair_poly`: retain an efficiently computable value beside a
  sampled result with an explicit additive polynomial overhead `tk (input a).length + tp a`.
-/

public section

namespace Cslib.Probability

open Cslib.Encoding Turing Turing.MultiTapeTM Turing.MultiTapePTM

private lemma runClosedConfigFrom_extendTapes_halted {k k' : ℕ} {Symbol State : Type}
    (machine : MultiTapePTM k Symbol State) (e : Fin k ↪ Fin k') (fuel : ℕ) (inp : List Symbol)
    (hhalt : ∀ final ∈ (machine.runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig machine inp)).eval.support, final.tapes.state = none) :
    ∀ final ∈ ((machine.extendTapes e).runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig (machine.extendTapes e) inp)).eval.support,
      final.tapes.state = none := by
  intro final hmem
  have hcfg : MultiTapeMachine.initialConfig (machine.extendTapes e) inp =
      (MultiTapeMachine.initialConfig machine inp).embed e (fun _ _ => none) (fun _ => 0) :=
    MultiTapeMachine.initialConfig_extendTapes machine e inp
  have hrun := MultiTapeMachine.runConfigFrom_embed machine e
    (fun choices => choices <$> ProbComp.uniform Bool)
    (fun _ _ => rfl) Empty.elim
    (MultiTapeMachine.initialConfig machine inp) (fun _ _ => none) (fun _ => 0) fuel
  change final ∈ (ProbComp.eval (MultiTapeMachine.runConfigFrom
    (MultiTapeMachine.extendTapes machine e) (fun choices => choices <$> ProbComp.uniform Bool)
    Empty.elim fuel (MultiTapeMachine.initialConfig (machine.extendTapes e) inp))).support at hmem
  rw [hcfg, hrun] at hmem
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨final₀, hfinal₀, rfl⟩ := hmem
  exact hhalt final₀ hfinal₀

private lemma computesInTimeOn_prepend_tidy {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    {program : α → ProbComp β} {tk tp : α → ℕ}
    {k₁ : ℕ} {State₁ : Type} [Finite State₁] (tm : MultiTapeTM k₁ Bool State₁) {sk : α → ℕ}
    (htm : ∀ a,
      tm.ComputesTidilyInTimeAndSpace (input a) (delimit (keepEnc (keep a))) (tk a) (sk a))
    (hprog : ComputesInTimeOn input right tp program) :
    ComputesInTimeOn input (encProd keepEnc right) (fun a => tk a + tp a)
      (fun a => (fun b => (keep a, b)) <$> program a) := by
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hprog
  let e₁ : Fin k₁ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_right k₁ k₂)
  refine ⟨max k₁ k₂, State₁ ⊕ State₂, inferInstance,
    (MultiTapePTM.ofDeterministic (tm.extendTapes e₁)).seq (m₂.extendTapes e₂), fun a => ?_⟩
  obtain ⟨p, hhead, hlast, hpt, _⟩ := computesTidily_iff.mp ((htm a).extendTapes e₁)
  have hprep : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
      (tk a) = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) := by
    have h1 : p.head = (tm.extendTapes e₁).initCfg (input a) :=
      hhead.trans (Cfg.init_eq_wordsCfg _ _).symm
    have h2 : MultiTapeTM.runFrom (tm := tm.extendTapes e₁) ((tm.extendTapes e₁).initCfg (input a))
        p.time = wordsCfg (input a) none (fun _ => []) (delimit (keepEnc (keep a))) :=
      h1 ▸ (runPath_apply_eq_runFrom p (.last _)).symm.trans hlast
    have hhalt : (MultiTapeTM.runFrom (tm := tm.extendTapes e₁)
        ((tm.extendTapes e₁).initCfg (input a)) p.time).state = none := by rw [h2]; rfl
    exact (MultiTapeTM.runFrom_eq_of_halt (tm.extendTapes e₁) _ hpt hhalt).trans h2
  have hsrc := runClosedConfigFrom_extendTapes_halted m₂ e₂ (tp a) (input a) (hm₂ a).2
  refine ⟨?_, seq_prependOutput_halted (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a)
    (tp a) hprep hsrc⟩
  rw [eval_seq_prependOutput (tm.extendTapes e₁) (m₂.extendTapes e₂) (input a) _ (tk a) (tp a)
    hprep hsrc, runClosed_extendTapes, ← (hm₂ a).1, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Encoding.encProd_apply]

/-- Retain a plain polynomial-time deterministic value `keep a` alongside a sampled result of
`program a`, charging an additive polynomial overhead `tk (input a).length` independent of
`program`. -/
theorem ComputesInTimeOn.pair_poly {α κ β : Type} {input : α ↪ List Bool}
    {keepEnc : κ ↪ List Bool} {right : β ↪ List Bool} {keep : α → κ}
    (hkeep : ComputableInPolyTime keep input keepEnc) :
    ∃ tk : ℕ → ℕ, PolynomiallyBounded tk ∧
      ∀ {program : α → ProbComp β} {tp : α → ℕ},
        ComputesInTimeOn input right tp program →
        ComputesInTimeOn input (encProd keepEnc right) (fun a => tk (input a).length + tp a)
          (fun a => (fun b => (keep a, b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (keepEnc (keep a))) input Encoding.encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.of_enc_eq hkeep fun _ => rfl)
  obtain ⟨t, s, ht, hs, hcomp⟩ := hdel.exists_bounds
  obtain ⟨c, k₁, State₁, hfin, tm, htidy⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp
  refine ⟨fun m => 2 * t m + 3 * s m + c, ?_, fun hprog =>
    computesInTimeOn_prepend_tidy tm (fun a => htidy a) hprog⟩
  exact (((PolynomiallyBounded.const 2).mul ht).add ((PolynomiallyBounded.const 3).mul hs)).add
    (PolynomiallyBounded.const c)

end Cslib.Probability
