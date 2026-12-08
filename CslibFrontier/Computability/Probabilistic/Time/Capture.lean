/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ExplicitBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OrElse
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
* `Cslib.Probability.ComputesInTimeOn.bind_with`, `Cslib.Probability.ComputesInTimeOn.map_with`:
  dependent sequential composition and postprocessing retaining `a` across `first`.
* `Cslib.Probability.ComputesInTimeOn.condFalse`: run a halting Boolean branch under a
  deterministic guard via `MultiTapePTM.orElse`.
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

/-- Dependent sequential composition of explicit-time halting closed programs, retaining `a`
across `first` and passing `(a, b)` to `second` with linear framing constant `c₀` depending only
on `input`. -/
theorem ComputesInTimeOn.bind_with {α : Type} {input : α ↪ List Bool} :
    ∃ c₀ : ℕ, ∀ {β γ : Type} {left : β ↪ List Bool} {right : γ ↪ List Bool}
      {t₁ t₂' : α → ℕ} {t₂ : α × β → ℕ}
      {first : α → ProbComp β} {second : α → β → ProbComp γ},
      ComputesInTimeOn input left t₁ first →
      ComputesInTimeOn (encProd input left) right t₂ (fun p => second p.1 p.2) →
      (∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ (a, b) ≤ t₂' a) →
      ComputesInTimeOn input right
        (fun a => c₀ * ((input a).length + 1) + 2 * t₁ a + t₂' a + 4)
        (fun a => do
          let b ← first a
          second a b) := by
  obtain ⟨ck, hk⟩ := ComputesInTimeOn.keep_input (input := input)
  refine ⟨2 * ck, fun hfirst hsecond ht₂ => ?_⟩
  have hbind := (hk hfirst).bind hsecond fun a p hp => by
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      (by simpa [ProbComp.eval_map] using hp)
    exact ht₂ a b hb
  refine (hbind.mono fun a => by ring_nf; omega).congr fun a => ?_
  simp [ProbComp.eval_bind]

/-- Dependent deterministic postprocessing of an explicit-time halting closed program with linear
framing constant `c₀` depending only on `input`. -/
theorem ComputesInTimeOn.map_with {α : Type} {input : α ↪ List Bool} :
    ∃ c₀ : ℕ, ∀ {β γ : Type} {left : β ↪ List Bool} {right : γ ↪ List Bool}
      {tp tf' : α → ℕ} {tf sf : α × β → ℕ}
      {program : α → ProbComp β} {f : α → β → γ},
      ComputesInTimeOn input left tp program →
      ComputableInTimeAndSpace (fun p : α × β => f p.1 p.2) (encProd input left) right tf sf →
      (∀ a b, b ∈ (ProbComp.eval (program a)).support → tf (a, b) ≤ tf' a) →
      ComputesInTimeOn input right
        (fun a => c₀ * ((input a).length + 1) + 2 * tp a + tf' a + 4)
        (fun a => f a <$> program a) := by
  obtain ⟨c₀, hb⟩ := ComputesInTimeOn.bind_with (input := input)
  exact ⟨c₀, fun {β γ left right tp tf' tf sf program f} hprogram hf htf => by
    simpa only [bind_pure_comp] using
      hb hprogram (right := right) (second := fun a b => pure (f a b)) hf.computesInTimeOn htf⟩

private def boolNotTM : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ sym _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some (!(sym.getD false)), state := none }

/-- Deterministic `1`-step, `0`-space realization of `Bool.not`. -/
theorem computableInTimeAndSpace_boolNot :
    ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, boolNotTM, fun b => ?_⟩
  have hsym : (boolNotTM.initCfg (encBool b)).inputSymbol = some b := by
    rw [Turing.Cfg.inputSymbol_eq_inputAt]
    cases b <;> rfl
  have h1 : boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1 =
      { boolNotTM.initCfg (encBool b) with state := none, output := encBool (!b) } := by
    change boolNotTM.step (boolNotTM.initCfg (encBool b)) = _
    rw [MultiTapeTM.step_of_state
      (show (boolNotTM.initCfg (encBool b)).state = some () from rfl), hsym]
    simp only [boolNotTM, MultiTapeTM.tr_ofTr]
    cases b <;> refine Turing.Cfg.ext rfl rfl (funext fun i => i.elim0) (funext fun i => i.elim0)
      (by simp [Turing.Action.apply, encBool_apply])
  have hhalt : (boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1).Halted := by rw [h1]
  exact ⟨⟨1, hhalt, by rw [h1]⟩, MultiTapeTM.runsInTime_iff_halted.mpr hhalt, by simp⟩

/-- Run `yes a` when a deterministic Boolean guard `cond a` holds, and return `false` otherwise,
via `MultiTapePTM.orElse` and `Bool.not` with explicit halting overhead. -/
theorem ComputesInTimeOn.condFalse {α : Type} {input : α ↪ List Bool}
    {cond : α → Bool} {tc sc ty : α → ℕ} {yes : α → ProbComp Bool}
    (hcond : ComputableInTimeAndSpace cond input encBool tc sc)
    (hyes : ComputesInTimeOn input encBool ty yes) :
    ComputesInTimeOn input encBool
      (fun a => 4 * tc a + 2 * (input a).length + 4 * ty a + 29)
      (fun a => if cond a then yes a else pure false) := by
  let notCond : α → ProbComp Bool := fun a => pure (!cond a)
  let notYes : α → ProbComp Bool := fun a => Bool.not <$> yes a
  have hnc : ComputesInTimeOn input encBool (fun a => 2 * tc a + 5) notCond := by
    simpa [notCond] using (hcond.computesInTimeOn.map computableInTimeAndSpace_boolNot
      (tf' := fun _ => 1) fun _ _ _ => le_rfl)
  have hny : ComputesInTimeOn input encBool (fun a => 2 * ty a + 5) notYes :=
    hyes.map computableInTimeAndSpace_boolNot fun _ _ _ => le_rfl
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
  have hfin := hor.map computableInTimeAndSpace_boolNot (tf' := fun _ => 1) fun _ _ _ => le_rfl
  refine (hfin.mono fun a => by dsimp only [tOr]; omega).congr fun a => ?_
  cases cond a <;> simp [notYes, Functor.map_map]

end Cslib.Probability
