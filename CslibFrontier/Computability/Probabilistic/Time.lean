/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryTake
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Explicit-time intrinsically halting probabilistic realizations

`Cslib.Probability.ComputesInTimeOn input output t program` asserts that one finite-control
fair-coin machine realizes `program` across all inputs `a` within `t a` steps and has actually
reached a halting state (`final.tapes.state = none`) on every supported execution at step `t a`.

Requiring actual halting rather than clock-cutoff fuel makes monotonicity in the step schedule
(`ComputesInTimeOn.mono`) hold unconditionally for arbitrary functions `t₁ ≤ t₂`, without requiring
`t₂` to be computable, and makes sequential monadic composition (`ComputesInTimeOn.bind`) incur an
explicit machine-independent step bound `2 * t₁ a + t₂' a + 4`. Together with the clock compiler of
`CslibFrontier.Computability.Probabilistic.PPT.Clock`, uniform strict polynomial time (`IsPPTOn` and
`IsPPT`) is equivalent to `ComputesInTimeOn` / `ComputesInTime` under a polynomially bounded step
schedule (`isPPTOn_iff_exists_polyBounded_computesInTimeOn`,
`isPPT_iff_exists_polyBounded_computesInTime`).

## Main definitions

* `Cslib.Probability.ComputesInTimeOn`: uniform halting fair-coin realization within an explicit
  step schedule on encoded inputs.
* `Cslib.Probability.ComputesInTime`: uniform halting fair-coin realization parameterized by a
  unary security parameter and auxiliary input length.

## Main results

* `Cslib.Probability.ComputesInTimeOn.mono`: unconditional step-schedule monotonicity.
* `Cslib.Probability.ComputesInTimeOn.congr`, `Cslib.Probability.ComputesInTimeOn.length_le`:
  distributional congruence and supported output-length bound `≤ t a`.
* `Cslib.Probability.ComputesInTimeOn.uniform_bool`: drawing a fair bit in `1` step.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.computesInTimeOn`: plain deterministic computations
  lift with exact step bound `t`.
* `Cslib.Probability.ComputesInTimeOn.bind`, `.keep_input`, `.bind_with`, `.map_with`,
  `.preprocess`, `.map`: quantitative composition (including retained-input variants) with explicit
  step bounds.
* `Cslib.Probability.isPPTOn_iff_exists_polyBounded_computesInTimeOn`,
  `Cslib.Probability.isPPT_iff_exists_polyBounded_computesInTime`: equivalence with `IsPPTOn` and
  `IsPPT`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 7.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.11.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- One finite fair-coin machine realizes the encoded program within `t a` steps on every input `a`
and has halted on every supported configuration at step `t a`. -/
@[expose] def ComputesInTimeOn {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (t : α → ℕ) (program : α → ProbComp β) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : Turing.MultiTapePTM k Bool State),
    ∀ a, (ProbComp.eval (program a)).map output =
      ProbComp.eval (machine.runClosed (t a) (input a)) ∧
      ∀ final ∈ (ProbComp.eval (machine.runConfigFrom (ProbComp.uniform Bool) Empty.elim
        (t a) (machine.initialConfig (input a)))).support,
        final.tapes.state = none

/-- Uniform halting fair-coin realization on a unary security parameter and auxiliary bit string,
indexed by `(n, aux.length)`. -/
@[expose] def ComputesInTime {β : Type} (output : β ↪ List Bool) (t : ℕ → ℕ → ℕ)
    (program : ℕ → List Bool → ProbComp β) : Prop :=
  ComputesInTimeOn (encProd encUnary encBits) output
    (fun input => t input.1 input.2.length) (fun input => program input.1 input.2)

namespace ComputesInTimeOn

variable {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
  {output : γ ↪ List Bool} {t t₁ t₂ : α → ℕ} {program program' : α → ProbComp γ}

/-- Enlarging the step schedule preserves halting realization, without requiring the larger
schedule to be computable. -/
theorem mono (h : ComputesInTimeOn input output t₁ program) (hle : ∀ a, t₁ a ≤ t₂ a) :
    ComputesInTimeOn input output t₂ program := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := h
  refine ⟨k, State, hfinite, machine, fun a => ?_⟩
  obtain ⟨hout, hhalt⟩ := hmachine a
  refine ⟨hout.trans (machine.eval_runClosed_eq_of_halted (input a) (hle a) hhalt).symm,
    fun final hfinal => hhalt final ?_⟩
  change final ∈ (ProbComp.eval
    (machine.runClosedConfigFrom (t₂ a) (machine.initialConfig (input a)))).support at hfinal
  rwa [machine.eval_runClosedConfigFrom_eq_of_halted _ (hle a) hhalt] at hfinal

/-- Distributional equality preserves the realizing machine and step schedule. -/
theorem congr (h : ComputesInTimeOn input output t program)
    (heq : ∀ a, ProbComp.eval (program a) = ProbComp.eval (program' a)) :
    ComputesInTimeOn input output t program' := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := h
  refine ⟨k, State, hfinite, machine, fun a => ?_⟩
  obtain ⟨hout, hhalt⟩ := hmachine a
  exact ⟨(congrArg (PMF.map output) (heq a)).symm.trans hout, hhalt⟩

/-- Every supported encoded output has length at most the step budget `t a`. -/
theorem length_le (h : ComputesInTimeOn input output t program) (a : α) {result : γ}
    (hresult : result ∈ (ProbComp.eval (program a)).support) :
    (output result).length ≤ t a := by
  obtain ⟨k, State, _, machine, hmachine⟩ := h
  have hmap : output result ∈ ((ProbComp.eval (program a)).map output).support :=
    (PMF.mem_support_map_iff output (ProbComp.eval (program a)) (output result)).mpr
      ⟨result, hresult, rfl⟩
  rw [(hmachine a).1] at hmap
  exact machine.length_output_eval_runClosed_le (t a) (input a) (output result) hmap

/-- Sampling one fair bit takes `1` step on any input encoding. -/
theorem uniform_bool (input : α ↪ List Bool) :
    ComputesInTimeOn input encBool (fun _ => 1) (fun _ => ProbComp.uniform Bool) := by
  refine ⟨0, Unit, inferInstance, Turing.MultiTapePTM.coinMachine (Operation := Empty), fun a => ?_⟩
  let cfg := (Turing.MultiTapePTM.coinMachine (Operation := Empty)).initialConfig (input a)
  have hcfg : ProbComp.eval
      ((Turing.MultiTapePTM.coinMachine (Operation := Empty)).runConfigFrom
        (ProbComp.uniform Bool) Empty.elim 1 cfg) =
      (ProbComp.eval (ProbComp.uniform Bool)).map fun bit =>
        cfg.step { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
          (fun _ => none) (fun _ => 0) := by
    simp [cfg, Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom,
      Turing.MultiTapeMachine.initialConfig, Turing.Cfg.init,
      Turing.MultiTapePTM.coinMachine, PMF.map]
  refine ⟨?_, ?_⟩
  · rw [Turing.MultiTapePTM.runClosed_eq_map, ProbComp.eval_map]
    change _ = PMF.map (fun final => final.tapes.output)
      (ProbComp.eval ((Turing.MultiTapePTM.coinMachine (Operation := Empty)).runConfigFrom
        (ProbComp.uniform Bool) Empty.elim 1 cfg))
    rw [hcfg, PMF.map_comp]
    rfl
  · rw [hcfg]
    intro final hfinal
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    rfl

/-- Sequence two halting probabilistic realizations, charging `2 * t₁ a + t₂' a + 4` steps where
`t₂' a` upper-bounds `t₂` across supported intermediate outputs of `first a`. -/
theorem bind {first : α → ProbComp β} {second : β → ProbComp γ}
    {t₂ : β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesInTimeOn middle output t₂ second)
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ b ≤ t₂' a) :
    ComputesInTimeOn input output (fun a => 2 * t₁ a + t₂' a + 4)
      (fun a => do
        let b ← first a
        second b) := by
  obtain ⟨k₁, State₁, hfin₁, m₁, hm₁⟩ := hfirst
  obtain ⟨k₂, State₂, hfin₂, m₂, hm₂⟩ := hsecond
  refine ⟨k₂ + k₁ + 2, _, inferInstance, m₂.comp m₁ true, fun a => ?_⟩
  obtain ⟨hout₁, hhalt₁⟩ := hm₁ a
  have hhalt₂ : ∀ word ∈ (ProbComp.eval (m₁.runClosed (t₁ a) (input a))).support,
      ∀ final ∈ (ProbComp.eval
        (m₂.runClosedConfigFrom (t₂' a) (m₂.initialConfig word))).support,
        final.tapes.state = none := by
    intro word hword final hfinal
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hout₁ ▸ hword)
    rw [m₂.eval_runClosedConfigFrom_eq_of_halted _ (ht₂ a b hb) (hm₂ b).2] at hfinal
    exact (hm₂ b).2 final hfinal
  have hstep : 2 * t₁ a + t₂' a + 4 = t₁ a + (t₁ a + 4 + t₂' a) := by omega
  dsimp only
  rw [hstep]
  refine ⟨?_, Turing.MultiTapePTM.comp_halted m₁ m₂ true (input a) (t₁ a) (t₂' a) hhalt₁ hhalt₂⟩
  rw [Turing.MultiTapePTM.eval_comp m₁ m₂ true (input a) (t₁ a) (t₂' a) hhalt₁ hhalt₂,
    ProbComp.eval_bind, PMF.map_bind]
  change (ProbComp.eval (first a)).bind (fun b => (ProbComp.eval (second b)).map output) =
    (ProbComp.eval (m₁.runClosed (t₁ a) (input a))).bind
      (fun word => ProbComp.eval (m₂.runClosed (t₂' a) word))
  rw [← hout₁, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun b hb => ?_
  dsimp only [Function.comp_def]
  rw [m₂.eval_runClosed_eq_of_halted (middle b) (ht₂ a b hb) (hm₂ b).2]
  exact (hm₂ b).1

/-- Retain the encoded caller input as a delimited prefix beside a probabilistic output, charging
framing and rewind (`4 * (input a).length + 8` steps). -/
theorem keep_input {program : α → ProbComp β}
    (hprogram : ComputesInTimeOn input middle t program) :
    ComputesInTimeOn input (encProd input middle)
      (fun a => 4 * (input a).length + 8 + t a)
      (fun a => (fun b => (a, b)) <$> program a) := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := hprogram
  let delimit0 := Encodings.frameT.toTM.seq (rewindInput Bool)
  let e : Fin 0 ↪ Fin k := Function.Embedding.ofIsEmpty
  let prepare := delimit0.extendTapes e
  refine ⟨k, _, inferInstance, (Turing.MultiTapePTM.ofDeterministic prepare).seq machine,
    fun a => ?_⟩
  obtain ⟨hout, hhalt⟩ := hmachine a
  have htidy0 : delimit0.ComputesTidilyInTimeAndSpace (input a) (delimit (input a))
      (4 * (input a).length + 8) 0 := by
    simpa only [Encodings.frameT_q₀, Encodings.frameT_run] using
      Encodings.frameT.computesTidily (input a)
  have hrun0 : delimit0.runFrom (delimit0.initCfg (input a)) (4 * (input a).length + 8) =
      Turing.wordsCfg (input a) none (fun _ => []) (delimit (input a)) :=
    htidy0.runFrom_initCfg_eq
  have hprep : prepare.runFrom (prepare.initCfg (input a)) (4 * (input a).length + 8) =
      Turing.wordsCfg (input a) none (fun _ => []) (delimit (input a)) := by
    dsimp only [prepare]
    rw [Turing.MultiTapeTM.runFrom_extendTapes,
      show Turing.MultiTapeTM.viewCfg e ((delimit0.extendTapes e).initCfg (input a)) =
          delimit0.initCfg (input a) from
        Turing.Cfg.ext rfl rfl (funext fun j => Fin.elim0 j)
          (funext fun j => Fin.elim0 j) rfl, hrun0]
    refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;>
      · simp only [Turing.MultiTapeTM.embed, Turing.wordsCfg]
        cases h : Turing.MultiTapeTM.partialInv e l with
        | none => first | rfl | (apply funext; intro z; cases z <;> rfl)
        | some j => exact Fin.elim0 j
  refine ⟨?_, Turing.MultiTapePTM.seq_prependOutput_halted prepare machine (input a)
    (delimit (input a)) (4 * (input a).length + 8) (t a) hprep hhalt⟩
  rw [Turing.MultiTapePTM.eval_seq_prependOutput prepare machine (input a) (delimit (input a))
    (4 * (input a).length + 8) (t a) hprep hhalt, ← hout, ProbComp.eval_map, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- Monadic composition where the continuation also receives the caller's original input `a`. -/
theorem bind_with {first : α → ProbComp β} {second : α → β → ProbComp γ}
    {t₂ : α × β → ℕ} {t₂' : α → ℕ}
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesInTimeOn (encProd input middle) output t₂ (fun p => second p.1 p.2))
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ (a, b) ≤ t₂' a) :
    ComputesInTimeOn input output (fun a => 2 * (4 * (input a).length + 8 + t₁ a) + t₂' a + 4)
      (fun a => do
        let b ← first a
        second a b) := by
  refine (hfirst.keep_input.bind hsecond (fun a p hp => ?_)).congr (fun a => by simp)
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hp
  obtain ⟨b, hb, rfl⟩ := hp
  exact ht₂ a b hb

/-- A polynomially bounded halting schedule gives a uniform strict PPT certificate. -/
theorem isPPTOn (ht : PolyBounded (fun a => (input a).length) t)
    (h : ComputesInTimeOn input output t program) :
    IsPPTOn input output program := by
  obtain ⟨c, d, hle⟩ := ht.exists_le
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := h.mono hle
  exact ⟨k, State, hfinite, machine, c, d, fun a => (hmachine a).1⟩

end ComputesInTimeOn

/-- A program returning its declared encoding has the same explicit-time halting certificates. -/
theorem computesInTimeOn_iff_encoded {α β : Type} {input : α ↪ List Bool}
    {output : β ↪ List Bool} {t : α → ℕ} {program : α → ProbComp β} :
    ComputesInTimeOn input output t program ↔
      ComputesInTimeOn input encBits t (fun a => output <$> program a) := by
  simp only [ComputesInTimeOn, ProbComp.eval_map, encBits, Function.Embedding.coe_refl, PMF.map_id]

end Cslib.Probability

/-- Lift a plain deterministic time-and-space computation to a fair-coin halting realization with
the exact same step bound `t`. -/
theorem Turing.MultiTapeTM.ComputableInTimeAndSpace.computesInTimeOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {f : α → β} {t s : α → ℕ}
    (h : ComputableInTimeAndSpace f input output t s) :
    Cslib.Probability.ComputesInTimeOn input output t (fun a => pure (f a)) := by
  obtain ⟨k, State, hfinite, tm, htm⟩ := h
  refine ⟨k, State, hfinite, Turing.MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  obtain ⟨⟨u, hu, hout⟩, htime, -⟩ := htm a
  have hhalt : (tm.runFrom (tm.initCfg (input a)) (t a)).state = none :=
    Turing.MultiTapeTM.runsInTime_iff_halted.mp htime
  have heq : tm.runFrom (tm.initCfg (input a)) u = tm.runFrom (tm.initCfg (input a)) (t a) := by
    rcases le_total u (t a) with hut | htu
    · exact (tm.runFrom_eq_of_halt _ hut hu).symm
    · exact tm.runFrom_eq_of_halt _ htu hhalt
  refine ⟨?_, ?_⟩
  · rw [Cslib.ProbComp.eval_pure, PMF.pure_map,
      Turing.MultiTapePTM.eval_runClosed_ofDeterministic, ← heq, hout]
  · intro final hfinal
    change final ∈ (Cslib.ProbComp.eval
      ((Turing.MultiTapePTM.ofDeterministic tm).runClosedConfigFrom (t a)
        ((Turing.MultiTapePTM.ofDeterministic tm).initialConfig (input a)))).support at hfinal
    rw [Turing.MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic,
      PMF.mem_support_pure_iff] at hfinal
    exact hfinal ▸ hhalt

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Deterministically prepare the input of an explicit-time halting probabilistic program. -/
theorem ComputesInTimeOn.preprocess {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp : β → ℕ} {tf sf : α → ℕ} {program : β → ProbComp γ} {prepare : α → β}
    (hprogram : ComputesInTimeOn middle output tp program)
    (hprepare : ComputableInTimeAndSpace prepare input middle tf sf) :
    ComputesInTimeOn input output (fun a => 2 * tf a + tp (prepare a) + 4)
      (fun a => program (prepare a)) := by
  refine (hprepare.computesInTimeOn.bind hprogram ?_).congr fun a => by simp
  intro a b hb
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
  rw [hb]

/-- Deterministically postprocess every sampled result of an explicit-time halting program. -/
theorem ComputesInTimeOn.map {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp tf' : α → ℕ} {tf sf : β → ℕ} {program : α → ProbComp β} {f : β → γ}
    (hprogram : ComputesInTimeOn input middle tp program)
    (hf : ComputableInTimeAndSpace f middle output tf sf)
    (htf : ∀ a b, b ∈ (ProbComp.eval (program a)).support → tf b ≤ tf' a) :
    ComputesInTimeOn input output (fun a => 2 * tp a + tf' a + 4)
      (fun a => f <$> program a) := by
  simpa only [bind_pure_comp] using hprogram.bind hf.computesInTimeOn htf

/-- Deterministically postprocess every sampled result using both the input and the sample. -/
theorem ComputesInTimeOn.map_with {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {t₁ tf' : α → ℕ} {tf sf : α × β → ℕ} {program : α → ProbComp β} {f : α → β → γ}
    (hprogram : ComputesInTimeOn input middle t₁ program)
    (hf : ComputableInTimeAndSpace (fun p => f p.1 p.2) (encProd input middle) output tf sf)
    (htf : ∀ a b, b ∈ (ProbComp.eval (program a)).support → tf (a, b) ≤ tf' a) :
    ComputesInTimeOn input output (fun a => 2 * (4 * (input a).length + 8 + t₁ a) + tf' a + 4)
      (fun a => f a <$> program a) := by
  simpa only [bind_pure_comp] using
    hprogram.bind_with (second := fun a b => pure (f a b)) hf.computesInTimeOn htf

/-- Postprocess with a deterministic length-indexed bound under a monotone step function, using
`hprogram.length_le` to bound the intermediate encoded word length by `tp a`. -/
theorem ComputesInTimeOn.map_ofLength {α β γ : Type} {input : α ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {tp : α → ℕ} {tf sf : ℕ → ℕ} {program : α → ProbComp β} {f : β → γ}
    (hprogram : ComputesInTimeOn input middle tp program)
    (hf : ComputableInTimeAndSpaceOfLength f middle output tf sf)
    (hmono : Monotone tf) :
    ComputesInTimeOn input output (fun a => 2 * tp a + tf (tp a) + 4)
      (fun a => f <$> program a) :=
  hprogram.map hf fun a _ hb => hmono (hprogram.length_le a hb)

/-- **Uniform strict PPT is equivalent to halting realization under a polynomially bounded step
schedule.** The forward direction compiles the clocked witness via `IsPPTOn.exists_halting_machine`;
the backward direction pads the halting schedule via `ComputesInTimeOn.mono`. -/
theorem isPPTOn_iff_exists_polyBounded_computesInTimeOn {α β : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → ProbComp β} :
    IsPPTOn input output program ↔
      ∃ t, PolyBounded (fun a => (input a).length) t ∧
        ComputesInTimeOn input output t program := by
  constructor
  · intro h
    obtain ⟨k, State, hfinite, machine, c, d, hout, hhalt⟩ := h.exists_halting_machine
    exact ⟨fun a => c * ((input a).length + 1) ^ d,
      PolyBounded.of_forall_le c d (fun _ => le_rfl),
      k, State, hfinite, machine, fun a => ⟨hout a, hhalt (input a)⟩⟩
  · rintro ⟨t, ht, hcomp⟩
    exact hcomp.isPPTOn ht

namespace ComputesInTime

variable {β : Type} {output : β ↪ List Bool} {t t₁ t₂ : ℕ → ℕ → ℕ}
  {program program' : ℕ → List Bool → ProbComp β}

/-- Expose the underlying `ComputesInTimeOn` certificate on `encProd encUnary encBits`. -/
theorem on (h : ComputesInTime output t program) :
    ComputesInTimeOn (encProd encUnary encBits) output
      (fun input => t input.1 input.2.length) (fun input => program input.1 input.2) := h

/-- Enlarging a parameterized step schedule preserves halting realization unconditionally. -/
theorem mono (h : ComputesInTime output t₁ program) (hle : ∀ n m, t₁ n m ≤ t₂ n m) :
    ComputesInTime output t₂ program :=
  h.on.mono fun input => hle input.1 input.2.length

/-- Distributional equality preserves parameterized halting realization. -/
theorem congr (h : ComputesInTime output t program)
    (heq : ∀ n aux, ProbComp.eval (program n aux) = ProbComp.eval (program' n aux)) :
    ComputesInTime output t program' :=
  h.on.congr fun input => heq input.1 input.2

/-- Every supported encoded output on `(n, aux)` has length at most `t n aux.length`. -/
theorem length_le (h : ComputesInTime output t program) (n : ℕ) (aux : List Bool) {result : β}
    (hresult : result ∈ (ProbComp.eval (program n aux)).support) :
    (output result).length ≤ t n aux.length :=
  h.on.length_le (n, aux) hresult

/-- A polynomially bounded parameterized halting schedule gives `IsPPT`. -/
theorem isPPT (ht : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t))
    (h : ComputesInTime output t program) :
    IsPPT output program :=
  IsPPTOn.isPPT (h.on.isPPTOn (by growth_poly))

end ComputesInTime

/-- **Parameterized uniform strict PPT is equivalent to `ComputesInTime` under a polynomially
bounded schedule in `n + aux.length`.** -/
theorem isPPT_iff_exists_polyBounded_computesInTime {β : Type}
    {output : β ↪ List Bool} {program : ℕ → List Bool → ProbComp β} :
    IsPPT output program ↔
      ∃ t : ℕ → ℕ → ℕ,
        PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t) ∧
        ComputesInTime output t program := by
  constructor
  · intro h
    obtain ⟨t₀, ht₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp h.on
    obtain ⟨c, d, hle⟩ := ht₀.exists_le
    refine ⟨fun n m => c * 2 ^ d * (n + m + 1) ^ d,
      PolyBounded.of_forall_le (c * 2 ^ d) d (fun p => le_rfl), ?_⟩
    refine hcomp.mono fun input => (hle input).trans ?_
    have hsize : (encProd encUnary encBits input).length + 1 ≤
        2 * (input.1 + input.2.length + 1) := by
      enc_len
    calc c * ((encProd encUnary encBits input).length + 1) ^ d
        ≤ c * (2 * (input.1 + input.2.length + 1)) ^ d :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsize d)
      _ = c * 2 ^ d * (input.1 + input.2.length + 1) ^ d := by
          rw [Nat.mul_pow, ← Nat.mul_assoc]
  · rintro ⟨t, ht, hcomp⟩
    exact hcomp.isPPT ht

/-- Running prefix maximum `max_{i ≤ k} f i`, turning any schedule into a monotone one. -/
@[expose] def natMaxPrefix (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => max (natMaxPrefix f k) (f (k + 1))

theorem le_natMaxPrefix (f : ℕ → ℕ) (k : ℕ) : f k ≤ natMaxPrefix f k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

theorem natMaxPrefix_mono {f : ℕ → ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    natMaxPrefix f k₁ ≤ natMaxPrefix f k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem natMaxPrefix_le_of_forall {f : ℕ → ℕ} {K t : ℕ} (h : ∀ m ≤ K, f m ≤ t)
    {m : ℕ} (hm : m ≤ K) : natMaxPrefix f m ≤ t := by
  induction m with
  | zero => exact h 0 hm
  | succ m ih => exact max_le (ih (Nat.le_of_succ_le hm)) (h (m + 1) hm)

theorem natMaxPrefix_mono_fn {f g : ℕ → ℕ} (h : ∀ m, f m ≤ g m) (k : ℕ) :
    natMaxPrefix f k ≤ natMaxPrefix g k := by
  induction k with
  | zero => exact h 0
  | succ k ih => exact max_le (ih.trans (le_max_left _ _)) ((h (k + 1)).trans (le_max_right _ _))

/-- Two-variable prefix maximum `max_{i ≤ a, j ≤ b} f i j`, monotone in both arguments. -/
@[expose] def natMaxPrefix2 (f : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  natMaxPrefix (fun i => natMaxPrefix (f i) b) a

theorem le_natMaxPrefix2 (f : ℕ → ℕ → ℕ) (a b : ℕ) : f a b ≤ natMaxPrefix2 f a b :=
  (le_natMaxPrefix (f a) b).trans (le_natMaxPrefix (fun i => natMaxPrefix (f i) b) a)

theorem natMaxPrefix2_mono {f : ℕ → ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    natMaxPrefix2 f a₁ b₁ ≤ natMaxPrefix2 f a₂ b₂ :=
  (natMaxPrefix_mono ha).trans (natMaxPrefix_mono_fn (fun _ => natMaxPrefix_mono hb) a₂)

theorem natMaxPrefix2_le_of_forall {f : ℕ → ℕ → ℕ} {A B t : ℕ}
    (h : ∀ a ≤ A, ∀ b ≤ B, f a b ≤ t) {a b : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    natMaxPrefix2 f a b ≤ t :=
  natMaxPrefix_le_of_forall (fun i hi => natMaxPrefix_le_of_forall (fun j hj => h i hi j hj) hb) ha

end Cslib.Probability
