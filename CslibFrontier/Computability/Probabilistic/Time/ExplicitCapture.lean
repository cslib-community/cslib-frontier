/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Probabilistic.Oracle.Time.ExplicitCapture

/-!
# Explicit-time halting capture and branching combinators

This module provides explicit-time intrinsically halting closed combinators matching
`CslibFrontier.Computability.Probabilistic.Oracle.Time.ExplicitCapture` together with a 2D
monotone envelope helper:

* `Cslib.Probability.ComputesInTimeOn.keep_input`: retain the input word beside the output.
* `Cslib.Probability.ComputesInTimeOn.bind_with`: dependent monadic composition retaining the
  caller input across the first stage.
* `Cslib.Probability.ComputesInTimeOn.map_with`: dependent deterministic postprocessing.
* `Cslib.Probability.ComputesInTimeOn.condFalse`: run a closed Boolean branch when a
  deterministic guard holds, returning `false` otherwise (`Bool.not` discharged internally).
* `Cslib.Probability.mono2D`: prefix-supremum monotone envelope of a two-argument bound.
-/

public section

namespace Cslib.Probability

open _root_.Turing _root_.Turing.MultiTapeTM

section KeepInput

/-- Retain the encoded caller input beside the output of an explicit-time halting closed
program, charging `3 * (input a).length + 2` deterministic prefix steps. -/
theorem ComputesInTimeOn.keep_input {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {t : α → ℕ} {program : α → ProbComp β}
    (hprogram : ComputesInTimeOn input output t program) :
    ComputesInTimeOn input (encProd input output)
      (fun a => 3 * (input a).length + 2 + t a)
      (fun a => (fun b => (a, b)) <$> program a) := by
  have hk := (hprogram.computesOracleInTimeOn (Operation := Empty)).keep_input
  have hc : ComputesOracleInTimeOn (Operation := Empty) input (encProd input output)
      (fun a => 3 * (input a).length + 2 + t a)
      (fun a => ProbOracleComp.sample ((fun b => (a, b)) <$> program a)) :=
    hk.congr (program' := fun a => ProbOracleComp.sample ((fun b => (a, b)) <$> program a))
      fun a _ _ _ => by simp only [ProbOracleComp.sample_map]
  exact hc.computesInTimeOn

/-- Dependent sequential composition of explicit-time halting closed programs, retaining `a`
across `first` and passing `(a, b)` to `second` in
`6 * (input a).length + 2 * t₁ a + t₂' a + 8` steps. -/
theorem ComputesInTimeOn.bind_with {α β γ : Type} {input : α ↪ List Bool}
    {left : β ↪ List Bool} {right : γ ↪ List Bool}
    {t₁ t₂' : α → ℕ} {t₂ : α × β → ℕ}
    {first : α → ProbComp β} {second : α → β → ProbComp γ}
    (hfirst : ComputesInTimeOn input left t₁ first)
    (hsecond : ComputesInTimeOn (encProd input left) right t₂ (fun p => second p.1 p.2))
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ (a, b) ≤ t₂' a) :
    ComputesInTimeOn input right
      (fun a => 6 * (input a).length + 2 * t₁ a + t₂' a + 8)
      (fun a => do
        let b ← first a
        second a b) := by
  have hkeep := hfirst.keep_input
  have hbind := hkeep.bind hsecond fun a p hp => by
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      (by simpa [ProbComp.eval_map] using hp)
    exact ht₂ a b hb
  refine (hbind.mono fun a => by omega).congr fun a => ?_
  simp [ProbComp.eval_bind]

/-- Dependent deterministic postprocessing of an explicit-time halting closed program. -/
theorem ComputesInTimeOn.map_with {α β γ : Type} {input : α ↪ List Bool}
    {left : β ↪ List Bool} {right : γ ↪ List Bool}
    {tp tf' : α → ℕ} {tf sf : α × β → ℕ}
    {program : α → ProbComp β} {f : α → β → γ}
    (hprogram : ComputesInTimeOn input left tp program)
    (hf : ComputableInTimeAndSpace (fun p : α × β => f p.1 p.2) (encProd input left) right tf sf)
    (htf : ∀ a b, b ∈ (ProbComp.eval (program a)).support → tf (a, b) ≤ tf' a) :
    ComputesInTimeOn input right
      (fun a => 6 * (input a).length + 2 * tp a + tf' a + 8)
      (fun a => f a <$> program a) := by
  simpa only [bind_pure_comp] using
    hprogram.bind_with (second := fun a b => pure (f a b)) hf.computesInTimeOn htf

end KeepInput

section CondFalse

private def boolNotTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some (!(sym.getD false)), state := none }

private theorem boolNot_timeAndSpace :
    ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, boolNotTM, fun b => ?_⟩
  have h1 : boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1 =
      { boolNotTM.initCfg (encBool b) with state := none, output := encBool (!b) } := by
    change boolNotTM.step (boolNotTM.initCfg (encBool b)) = _
    have hsym : (boolNotTM.initCfg (encBool b)).inputSymbol = some b := by
      rw [Turing.Cfg.inputSymbol_eq_inputAt]
      cases b <;> rfl
    rw [MultiTapeTM.step_of_state
      (show (boolNotTM.initCfg (encBool b)).state = some () from rfl)]
    rw [hsym]
    simp only [boolNotTM, MultiTapeTM.tr_ofTr]
    cases b <;> tm_step [encBool_apply]
  have hhalt : (boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1).Halted := by
    rw [h1]
  have htime : boolNotTM.RunsInTime (encBool b) 1 :=
    MultiTapeTM.runsInTime_iff_halted.mpr hhalt
  exact ⟨⟨1, hhalt, by rw [h1]⟩, htime, by simp⟩

/-- Run `yes a` when a deterministic Boolean guard `cond a` holds, and return `false` otherwise,
via `MultiTapePTM.orElse` and `Bool.not` with explicit halting overhead. -/
theorem ComputesInTimeOn.condFalse {α : Type} {input : α ↪ List Bool}
    {cond : α → Bool} {tc sc : α → ℕ} {ty : α → ℕ}
    {yes : α → ProbComp Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesInTimeOn input encBool ty yes) :
    ComputesInTimeOn input encBool
      (fun a => 4 * tc a + 2 * (input a).length + 4 * ty a + 29)
      (fun a => if cond a then yes a else pure false) := by
  let notCond : α → ProbComp Bool := fun a => pure (!cond a)
  let notYes : α → ProbComp Bool := fun a => Bool.not <$> yes a
  have hnc : ComputesInTimeOn input encBool (fun a => 2 * tc a + 5) notCond := by
    simpa [notCond] using
      (hcond.computesInTimeOn.map boolNot_timeAndSpace (tf' := fun _ => 1) fun _ _ _ => le_rfl)
  have hny : ComputesInTimeOn input encBool (fun a => 2 * ty a + 5) notYes :=
    hyes.map boolNot_timeAndSpace fun _ _ _ => le_rfl
  obtain ⟨k₁, S₁, _, m₁, hm₁⟩ := hnc
  obtain ⟨k₂, S₂, _, m₂, hm₂⟩ := hny
  let M := m₁.orElse m₂
  let tOr : α → ℕ := fun a => (2 * tc a + 5) + ((input a).length + 2 + (2 * ty a + 5))
  have hor : ComputesInTimeOn input encBool tOr
      (fun a => if !cond a then pure true else notYes a) := by
    refine ⟨k₁ + k₂ + 1, _, inferInstance, M, fun a => ?_⟩
    refine ⟨?_, MultiTapePTM.orElse_halted m₁ m₂ (input a) _ _ (hm₁ a).2 (hm₂ a).2⟩
    rw [MultiTapePTM.eval_runClosed_orElse m₁ m₂ (input a) _ _ (hm₁ a).2 (hm₂ a).2,
      ← (hm₁ a).1, ← (hm₂ a).1]
    simp only [notCond, ProbComp.eval_pure, PMF.pure_map]
    cases cond a <;> simp [encBool_apply, PMF.pure_map]
  have hfin := hor.map boolNot_timeAndSpace (tf' := fun _ => 1) fun _ _ _ => le_rfl
  refine (hfin.mono fun a => by dsimp only [tOr]; omega).congr fun a => ?_
  cases cond a <;> simp [notYes, Functor.map_map]

end CondFalse

section Mono2D

/-- Two-dimensional monotone envelope of `f` in `(l₁, l₂)` via prefix supremum, keeping explicit
bounding schedules monotone. -/
@[expose] def mono2D (f : ℕ → ℕ → ℕ) (l₁ l₂ : ℕ) : ℕ :=
  (Finset.range (l₁ + 1)).sup fun i => (Finset.range (l₂ + 1)).sup fun j => f i j

/-- `f l₁ l₂` is bounded by `mono2D f l₁ l₂`. -/
theorem le_mono2D (f : ℕ → ℕ → ℕ) (l₁ l₂ : ℕ) : f l₁ l₂ ≤ mono2D f l₁ l₂ := by
  refine le_trans ?_ (Finset.le_sup (f := fun i => (Finset.range (l₂ + 1)).sup fun j => f i j)
    (Finset.mem_range.mpr (Nat.lt_succ_self l₁)))
  exact Finset.le_sup (f := fun j => f l₁ j) (Finset.mem_range.mpr (Nat.lt_succ_self l₂))

/-- `mono2D f` is monotone in both arguments. -/
theorem mono2D_mono (f : ℕ → ℕ → ℕ) {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    mono2D f a₁ a₂ ≤ mono2D f b₁ b₂ := by
  refine Finset.sup_le fun i hi => ?_
  have hi' : i ∈ Finset.range (b₁ + 1) :=
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ h₁))
  refine le_trans ?_ (Finset.le_sup (f := fun k => (Finset.range (b₂ + 1)).sup fun j => f k j) hi')
  exact Finset.sup_le fun j hj => Finset.le_sup (f := fun j => f i j)
    (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ h₂)))

end Mono2D

end Cslib.Probability
