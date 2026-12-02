/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
public import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support

/-!
# Stateful `ProbOracleComp` identical-until-bad hops and monotone bad-flag combinators

Cryptographic game hops on stateful oracle handlers typically augment a base state `σ` to `σ × Bool`
with a sticky Boolean bad flag (`FlagBad`), proving that two handlers agree on good transitions and
that dropping the flag recovers the unflagged executions. Meanwhile, adversaries with private
randomness (`ProbOracleComp spec`) run against `OracleComp.sumHandler` with stateless uniform coin
draws on the left, which preserve oracle state and never trigger bad events.

This module eliminates both sources of per-proof boilerplate:

1. **All-events `CloseTo` and `sumHandler` lifting for `OracleComp.IdenticalUntilBad`**:
   `IdenticalUntilBad.closeTo_run` upgrades the difference lemma to `CloseTo` on the joint
   result-and-state distribution `PMF (α × σ)`, and `IdenticalUntilBad.sumHandler_lift_left` lifts
   any external `IdenticalUntilBad` across memoryless left calls.
2. **Monotone Boolean bad-flag combinators (`FlagBad`, `IsFlagMonotone`,
   `IdenticalUntilBad.of_flag`, `withBadFlag`)**: `IsFlagMonotone` discharges absorption once for
   any handler that keeps `true` latched; `IdenticalUntilBad.of_flag` reduces `IdenticalUntilBad` to
   latched; `IdenticalUntilBad.of_flag` reduces `IdenticalUntilBad` to agreement on `(s, false)`
   transitions into `(s', false)`; `run_interpret_map_fst_of_flag` drops a flag whose marginal on
   `(a, s')` is independent of the flag bit; and `withBadFlag` packages a per-step `(a, (s', b'))`
   kernel into a monotone flagged handler automatically.
3. **`ProbOracleComp.IdenticalUntilBad`, bad-event bounds, invariant-guarded coupling, and
   cost-bounded liftings**: lifts `run_apply`, `symm`, `bind_apply_le`, `bad_eq`, `abs_sub_le`,
   `closeTo_run`, `closeTo_bind`, `runWith_map_fst`, `toOuterMeasure_bad_le`,
   `toOuterMeasure_bad_choose_two_cost_le`, `toOuterMeasure_bad_choose_two_le`,
   `IsCostBounded.measure_runWith_le`, and `IsCostBounded.run_interpret` directly to
   `ProbOracleComp.runWith` / stateful `ProbOracleComp` interpretation under external query
   budgets (`ProbOracleComp.IsQueryBounded` / `OracleComp.IsCostBounded`), with no manual
   `Sum.inl` case splits; adds `toOuterMeasure_runWith_le_of_good` for invariant-guarded two-cost
   residual-budget coupling (without requiring `¬good` absorption) and
   `toOuterMeasure_runWith_eq_zero_of_invariant` for zero-measure invariant discharge.

## Main definitions

* `Cslib.OracleComp.FlagBad`: the bad-state predicate `st.2 = true` on `σ × Bool`.
* `Cslib.OracleComp.IsFlagMonotone`: Boolean flag monotonicity (`true` transitions stay `true`).
* `Cslib.OracleComp.withBadFlag`: lift a step returning `(a, (s', stepBad))` into a monotone
  `StateT (σ × Bool) PMF` handler via `||`.
* `Cslib.ProbOracleComp.IdenticalUntilBad`: identical-until-bad relation lifted to
  `ProbOracleComp.runWith`.

## Main results

* `Cslib.OracleComp.IdenticalUntilBad.closeTo_run`,
  `Cslib.OracleComp.IdenticalUntilBad.closeTo_bind`: all-events `CloseTo` difference lemmas.
* `Cslib.OracleComp.IdenticalUntilBad.sumHandler_lift_left`: lift `IdenticalUntilBad` across
  memoryless left calls.
* `Cslib.OracleComp.IsFlagMonotone.absorb`, `Cslib.OracleComp.IdenticalUntilBad.of_flag`,
  `Cslib.OracleComp.run_interpret_map_fst_of_flag`: generic monotone-flag constructors and marginal
  projection.
* `Cslib.OracleComp.withBadFlag_false`, `Cslib.OracleComp.isFlagMonotone_withBadFlag`,
  `Cslib.OracleComp.identicalUntilBad_withBadFlag`,
  `Cslib.OracleComp.run_interpret_withBadFlag_map_fst`: `withBadFlag` laws.
* `Cslib.OracleComp.IdenticalUntilBad.probOracleComp`,
  `Cslib.ProbOracleComp.identicalUntilBad_iff`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.run_apply`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.symm`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.bind_apply_le`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.bad_eq`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.abs_sub_le`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.closeTo_run`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.closeTo_bind`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.of_flag`,
  `Cslib.ProbOracleComp.identicalUntilBad_withBadFlag`,
  `Cslib.ProbOracleComp.runWith_map_fst`,
  `Cslib.ProbOracleComp.runWith_withBadFlag_map_fst`: `ProbOracleComp.runWith` difference lemmas and
  flag combinators.
* `Cslib.ProbOracleComp.closeTo_runWith_of_untilBad_inv`: the all-events `CloseTo` difference lemma
  for two handlers that agree on the good states satisfying an invariant.
* `Cslib.ProbOracleComp.toOuterMeasure_bad_le`,
  `Cslib.ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le`,
  `Cslib.ProbOracleComp.toOuterMeasure_bad_choose_two_le`: linear and triangular bad-event union
  bounds for `ProbOracleComp.runWith`.
* `Cslib.ProbOracleComp.toOuterMeasure_runWith_le_of_good`: invariant-guarded two-cost
  residual-budget coupling for `ProbOracleComp.runWith` (without `¬good` absorption).
* `Cslib.ProbOracleComp.toOuterMeasure_runWith_eq_zero_of_invariant`: zero-measure invariant
  discharge for `ProbOracleComp.runWith`.
* `Cslib.ProbOracleComp.IsCostBounded.measure_runWith_le`,
  `Cslib.ProbOracleComp.IsCostBounded.run_interpret`: lifting `OracleComp.IsCostBounded` state
  measures and stateful handler composition across private uniform sampling.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

public section

namespace Cslib.OracleComp

open Probability
open scoped ENNReal

section CloseToAndSum

variable {ι σ α β : Type} {spec : ι → Type}
  {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}

/-- **All-events difference lemma**: handlers that agree until `bad` induce joint output-and-state
distributions within `CloseTo` error equal to the probability of reaching a bad state. -/
theorem IdenticalUntilBad.closeTo_run (h : IdenticalUntilBad first second bad)
    (program : OracleComp spec α) (s : σ) :
    CloseTo ((interpret first program).run s) ((interpret second program).run s)
      (((interpret first program).run s).toOuterMeasure {x | bad x.2}) := by
  classical
  intro event
  have ht (μ : PMF (α × σ)) :
      (μ.bind fun out => PMF.pure (decide (out ∈ event))) true = μ.toOuterMeasure event := by
    change (μ.map (fun out => decide (out ∈ event))) true = _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp)
  simpa only [ht] using h.bind_apply_le program s (fun out => PMF.pure (decide (out ∈ event))) true

/-- **All-events difference lemma for continuations**: postprocessing two identical-until-bad runs
by a shared randomized continuation `next` preserves `CloseTo` within the bad-event probability. -/
theorem IdenticalUntilBad.closeTo_bind (h : IdenticalUntilBad first second bad)
    (program : OracleComp spec α) (s : σ) (next : α × σ → PMF β) :
    CloseTo (((interpret first program).run s).bind next)
      (((interpret second program).run s).bind next)
      (((interpret first program).run s).toOuterMeasure {x | bad x.2}) :=
  (h.closeTo_run program s).bind_left next

/-- Lifting a memoryless handler on the left of `sumHandler` preserves `IdenticalUntilBad` on the
right. -/
theorem IdenticalUntilBad.sumHandler_lift_left {ι₁ : Type} {spec₁ : ι₁ → Type}
    (left : (q : ι₁) → PMF (spec₁ q)) (h : IdenticalUntilBad first second bad) :
    IdenticalUntilBad
      (sumHandler (fun q => StateT.lift (left q)) first)
      (sumHandler (fun q => StateT.lift (left q)) second) bad where
  agree q s hs a s' hs' := by
    cases q with
    | inl q₁ => rfl
    | inr q₂ => exact h.agree q₂ s hs a s' hs'
  absorb_first q s hs x hx := by
    cases q with
    | inl q₁ => exact (Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx).symm ▸ hs
    | inr q₂ => exact h.absorb_first q₂ s hs x hx
  absorb_second q s hs x hx := by
    cases q with
    | inl q₁ => exact (Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx).symm ▸ hs
    | inr q₂ => exact h.absorb_second q₂ s hs x hx

end CloseToAndSum

/-! ### Monotone Boolean bad-flag combinators -/

section BadFlag

variable {ι σ α : Type} {spec : ι → Type}

/-- Bad-state predicate on an augmented state `σ × Bool` testing whether the Boolean flag is
`true`. -/
abbrev FlagBad {σ : Type} (st : σ × Bool) : Prop := st.2 = true

/-- A stateful handler on `σ × Bool` has a *monotone bad flag* when every supported transition from
`(s, true)` preserves `FlagBad`. -/
@[expose] def IsFlagMonotone (handler : (q : ι) → StateT (σ × Bool) PMF (spec q)) : Prop :=
  ∀ q s, ∀ x ∈ (handler q (s, true)).support, FlagBad x.2

/-- A monotone Boolean flag makes `FlagBad` absorbing on every state. -/
theorem IsFlagMonotone.absorb {handler : (q : ι) → StateT (σ × Bool) PMF (spec q)}
    (h : IsFlagMonotone handler) :
    ∀ q st, FlagBad st → ∀ x ∈ (handler q st).support, FlagBad x.2 := by
  rintro q ⟨s, b⟩ hst x hx
  dsimp only [FlagBad] at hst
  subst hst
  exact h q s x hx

/-- Construct `IdenticalUntilBad` on `σ × Bool` from flag monotonicity of both handlers and
pointwise agreement on `(s, false)` transitions that remain at `(s', false)`. -/
theorem IdenticalUntilBad.of_flag {first second : (q : ι) → StateT (σ × Bool) PMF (spec q)}
    (hfirst : IsFlagMonotone first) (hsecond : IsFlagMonotone second)
    (hagree : ∀ q s a s', first q (s, false) (a, (s', false)) =
      second q (s, false) (a, (s', false))) :
    IdenticalUntilBad first second FlagBad where
  agree := by
    rintro q ⟨s, b⟩ hs a ⟨s', b'⟩ hs'
    obtain rfl := Bool.eq_false_iff.mpr hs
    obtain rfl := Bool.eq_false_iff.mpr hs'
    exact hagree q s a s'
  absorb_first := hfirst.absorb
  absorb_second := hsecond.absorb

/-- Projecting away the Boolean flag of a handler on `σ × Bool` recovers an unflagged execution
whenever each step's `(a, s')` marginal is independent of the input flag. -/
theorem run_interpret_map_fst_of_flag (flagged : (q : ι) → StateT (σ × Bool) PMF (spec q))
    (unflagged : (q : ι) → StateT σ PMF (spec q))
    (hstep : ∀ q s b, (flagged q (s, b)).map (Prod.map id Prod.fst) = unflagged q s)
    (program : OracleComp spec α) (s : σ) (b : Bool) :
    ((interpret flagged program).run (s, b)).map (Prod.map id Prod.fst) =
      (interpret unflagged program).run s :=
  run_interpret_map_state flagged unflagged Prod.fst (fun q ⟨s', b'⟩ => hstep q s' b') program
    (s, b)

/-- Lift a step kernel `step : (q : ι) → σ → PMF (spec q × (σ × Bool))` returning an answer, next
state, and per-call bad indicator into a stateful handler on `σ × Bool` that latches the flag via
`||`. -/
@[expose] noncomputable def withBadFlag (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (q : ι) : StateT (σ × Bool) PMF (spec q) :=
  fun (s, b) => (step q s).map (Prod.map id (Prod.map id (b || ·)))

/-- Starting from `b = false`, one step of `withBadFlag step` has the exact law `step q s`. -/
@[simp] theorem withBadFlag_false (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (q : ι) (s : σ) :
    withBadFlag step q (s, false) = step q s := by
  have hid : (Prod.map (id : spec q → spec q) (Prod.map (id : σ → σ) (false || ·))) = id := by
    ext ⟨a, s', b'⟩ <;> simp
  simp only [withBadFlag, hid, PMF.map_id]

/-- Every handler built with `withBadFlag` has a monotone Boolean bad flag. -/
theorem isFlagMonotone_withBadFlag (step : (q : ι) → σ → PMF (spec q × (σ × Bool))) :
    IsFlagMonotone (withBadFlag step) := by
  intro q s
  rw [withBadFlag, PMF.support_map, Set.forall_mem_image]
  exact fun _ _ => rfl

/-- Two `withBadFlag` handlers are `IdenticalUntilBad` whenever their underlying kernels assign
equal probability to every unflagged outcome `(a, (s', false))`. -/
theorem identicalUntilBad_withBadFlag (step₁ step₂ : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (hagree : ∀ q s a s', step₁ q s (a, (s', false)) = step₂ q s (a, (s', false))) :
    IdenticalUntilBad (withBadFlag step₁) (withBadFlag step₂) FlagBad :=
  IdenticalUntilBad.of_flag (isFlagMonotone_withBadFlag step₁) (isFlagMonotone_withBadFlag step₂)
    fun q s a s' => by simp only [withBadFlag_false, hagree q s a s']

/-- Dropping the Boolean flag after one step of `withBadFlag` drops the per-step indicator,
independently of the prior flag `b`. -/
@[simp] theorem withBadFlag_map_fst (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (q : ι) (s : σ) (b : Bool) :
    (withBadFlag step q (s, b)).map (Prod.map id Prod.fst) =
      (step q s).map (Prod.map id Prod.fst) := by
  simp only [withBadFlag, PMF.map_comp]
  rfl

/-- Dropping the Boolean flag of an adaptive `withBadFlag` execution recovers the unflagged
execution whenever each step's `(a, s')` marginal matches `unflagged`. -/
theorem run_interpret_withBadFlag_map_fst (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (unflagged : (q : ι) → StateT σ PMF (spec q))
    (hstep : ∀ q s, (step q s).map (Prod.map id Prod.fst) = unflagged q s)
    (program : OracleComp spec α) (s : σ) (b : Bool) :
    ((interpret (withBadFlag step) program).run (s, b)).map (Prod.map id Prod.fst) =
      (interpret unflagged program).run s :=
  run_interpret_map_fst_of_flag (withBadFlag step) unflagged
    (fun q s' b' => (withBadFlag_map_fst step q s' b').trans (hstep q s')) program s b

end BadFlag

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

open Probability OracleComp
open scoped ENNReal

variable {Query State α β : Type} {spec : Query → Type}

/-- Two stateful external handlers agree until `bad` under `ProbOracleComp.runWith`: their lifted
`sumHandler`s with private uniform coin sampling satisfy `OracleComp.IdenticalUntilBad`. -/
@[expose] def IdenticalUntilBad (first second : (q : Query) → StateT State PMF (spec q))
    (bad : State → Prop) : Prop :=
  OracleComp.IdenticalUntilBad
    (sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) first)
    (sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) second) bad

/-- Lift `OracleComp.IdenticalUntilBad` on external handlers to `ProbOracleComp.IdenticalUntilBad`
across private uniform sampling. -/
theorem _root_.Cslib.OracleComp.IdenticalUntilBad.probOracleComp
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : OracleComp.IdenticalUntilBad first second bad) :
    ProbOracleComp.IdenticalUntilBad first second bad :=
  h.sumHandler_lift_left ProbComp.unifOracle

/-- Restrict `ProbOracleComp.IdenticalUntilBad` back to the external handlers. -/
theorem IdenticalUntilBad.toOracleComp
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : ProbOracleComp.IdenticalUntilBad first second bad) :
    OracleComp.IdenticalUntilBad first second bad where
  agree q s hs a s' hs' := h.agree (.inr q) s hs a s' hs'
  absorb_first q s hs x hx := h.absorb_first (.inr q) s hs x hx
  absorb_second q s hs x hx := h.absorb_second (.inr q) s hs x hx

/-- `ProbOracleComp.IdenticalUntilBad` holds if and only if the external handlers satisfy
`OracleComp.IdenticalUntilBad`. -/
theorem identicalUntilBad_iff {first second : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} :
    ProbOracleComp.IdenticalUntilBad first second bad ↔
      OracleComp.IdenticalUntilBad first second bad :=
  ⟨IdenticalUntilBad.toOracleComp, OracleComp.IdenticalUntilBad.probOracleComp⟩

namespace IdenticalUntilBad

variable {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}

/-- Construct `ProbOracleComp.IdenticalUntilBad` on `State × Bool` from monotone Boolean flags on
both external handlers and agreement on `(s, false) ↦ (a, (s', false))`. -/
theorem of_flag {first second : (q : Query) → StateT (State × Bool) PMF (spec q)}
    (hfirst : IsFlagMonotone first) (hsecond : IsFlagMonotone second)
    (hagree : ∀ q s a s', first q (s, false) (a, (s', false)) =
      second q (s, false) (a, (s', false))) :
    ProbOracleComp.IdenticalUntilBad first second FlagBad :=
  (OracleComp.IdenticalUntilBad.of_flag hfirst hsecond hagree).probOracleComp

/-- Symmetric relation for `ProbOracleComp.IdenticalUntilBad`. -/
theorem symm (h : ProbOracleComp.IdenticalUntilBad first second bad) :
    ProbOracleComp.IdenticalUntilBad second first bad :=
  OracleComp.IdenticalUntilBad.symm h

/-- Equal outcome probabilities at good final states under `ProbOracleComp.runWith`. -/
theorem run_apply (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (a : α) (s' : State) (hs' : ¬bad s') :
    runWith first program s (a, s') = runWith second program s (a, s') := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.run_apply h program s a s' hs'

/-- **The difference lemma** ([BonehShoup2023], Theorem 4.7) for `ProbOracleComp.runWith`. -/
theorem bind_apply_le (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) (b : β) :
    (runWith first program s).bind next b ≤
      (runWith second program s).bind next b +
        (runWith first program s).toOuterMeasure {x | bad x.2} := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.bind_apply_le h program s next b

/-- Both external handlers reach `bad` with equal probability under `ProbOracleComp.runWith`. -/
theorem bad_eq (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) :
    (runWith first program s).toOuterMeasure {x | bad x.2} =
      (runWith second program s).toOuterMeasure {x | bad x.2} := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.bad_eq h program s

/-- **Two-sided difference lemma** ([BonehShoup2023], Theorem 4.7) for `ProbOracleComp.runWith`. -/
theorem abs_sub_le (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) (b : β) :
    |((runWith first program s).bind next b).toReal -
        ((runWith second program s).bind next b).toReal| ≤
      ((runWith first program s).toOuterMeasure {x | bad x.2}).toReal := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.abs_sub_le h program s next b

/-- All-events `CloseTo` difference lemma on joint `(α × State)` outcomes of
`ProbOracleComp.runWith`. -/
theorem closeTo_run (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) :
    CloseTo (runWith first program s) (runWith second program s)
      ((runWith first program s).toOuterMeasure {x | bad x.2}) := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.closeTo_run h program s

/-- All-events `CloseTo` difference lemma across a continuation `next` after
`ProbOracleComp.runWith`. -/
theorem closeTo_bind (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) :
    CloseTo ((runWith first program s).bind next) ((runWith second program s).bind next)
      ((runWith first program s).toOuterMeasure {x | bad x.2}) := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.closeTo_bind h program s next

end IdenticalUntilBad

/-- Two external `withBadFlag` handlers satisfy `ProbOracleComp.IdenticalUntilBad` whenever their
underlying kernels assign equal mass to unflagged outcomes `(a, (s', false))`. -/
theorem identicalUntilBad_withBadFlag
    (step₁ step₂ : (q : Query) → State → PMF (spec q × (State × Bool)))
    (hagree : ∀ q s a s', step₁ q s (a, (s', false)) = step₂ q s (a, (s', false))) :
    ProbOracleComp.IdenticalUntilBad (withBadFlag step₁) (withBadFlag step₂) FlagBad :=
  (OracleComp.identicalUntilBad_withBadFlag step₁ step₂ hagree).probOracleComp

/-- Projecting away the Boolean flag of an external handler on `State × Bool` recovers the unflagged
`ProbOracleComp.runWith` execution whenever each step's `(a, s')` marginal is independent of `b`. -/
theorem runWith_map_fst (flagged : (q : Query) → StateT (State × Bool) PMF (spec q))
    (unflagged : (q : Query) → StateT State PMF (spec q))
    (hstep : ∀ q s b, (flagged q (s, b)).map (Prod.map id Prod.fst) = unflagged q s)
    (program : ProbOracleComp spec α) (s : State) (b : Bool) :
    (runWith flagged program (s, b)).map (Prod.map id Prod.fst) = runWith unflagged program s :=
  runWith_map_state flagged unflagged Prod.fst (fun q ⟨s', b'⟩ => hstep q s' b') program (s, b)

/-- Projecting away the Boolean flag of `withBadFlag step` under `ProbOracleComp.runWith` recovers
`runWith unflagged` whenever each step's `(a, s')` marginal matches `unflagged`. -/
theorem runWith_withBadFlag_map_fst (step : (q : Query) → State → PMF (spec q × (State × Bool)))
    (unflagged : (q : Query) → StateT State PMF (spec q))
    (hstep : ∀ q s, (step q s).map (Prod.map id Prod.fst) = unflagged q s)
    (program : ProbOracleComp spec α) (s : State) (b : Bool) :
    (runWith (withBadFlag step) program (s, b)).map (Prod.map id Prod.fst) =
      runWith unflagged program s :=
  runWith_map_fst (withBadFlag step) unflagged
    (fun q s' b' => (withBadFlag_map_fst step q s' b').trans (hstep q s')) program s b

/-- Invariant-restricted identical-until-bad bound for `ProbOracleComp.runWith`. -/
theorem closeTo_runWith_of_untilBad_inv
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (inv bad : State → Prop)
    (hinv₁ : ∀ q s, inv s → ¬bad s → ∀ a s', (a, s') ∈ (h₁ q s).support → ¬bad s' → inv s')
    (habsorb₁ : ∀ q s, bad s → ∀ x ∈ (h₁ q s).support, bad x.2)
    (hagree : ∀ q s, inv s → ¬bad s → ∀ a s', ¬bad s' → h₁ q s (a, s') = h₂ q s (a, s'))
    (prog : ProbOracleComp spec α) {s₀ : State} (hi₀ : inv s₀) (hb₀ : ¬bad s₀) :
    CloseTo (runWith h₁ prog s₀) (runWith h₂ prog s₀)
      ((runWith h₁ prog s₀).toOuterMeasure {x | bad x.2}) := by
  classical
  let Good : Type := { p : State × Bool // p.2 = true → inv p.1 ∧ ¬bad p.1 }
  let lift (h : (q : Query) → StateT State PMF (spec q)) :
      (q : Query) → StateT Good PMF (spec q) :=
    fun q p => (h q p.val.1).map fun (a, s') =>
      (a, ⟨(s', p.val.2 && decide (inv s' ∧ ¬bad s')), fun hok =>
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).2⟩)
  let badG : Good → Prop := fun p => p.val.2 = false
  have hiub : ProbOracleComp.IdenticalUntilBad (lift h₁) (lift h₂) badG := by
    refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨?_, ?_, ?_⟩
    · intro q p hp a p' hp'
      have hok : p.val.2 = true := Bool.eq_true_of_not_eq_false hp
      have hok' : p'.val.2 = true := Bool.eq_true_of_not_eq_false hp'
      obtain ⟨his, hnbs⟩ := p.property hok
      obtain ⟨his', hnbs'⟩ := p'.property hok'
      have hdec : decide (inv p'.val.1 ∧ ¬bad p'.val.1) = true := decide_eq_true ⟨his', hnbs'⟩
      have hval (h : (q : Query) → StateT State PMF (spec q)) :
          lift h q p (a, p') = h q p.val.1 (a, p'.val.1) := by
        rw [PMF.map_apply, tsum_eq_single (a, p'.val.1)]
        · have heq : (a, p') =
              (a, ⟨(p'.val.1, p.val.2 && decide (inv p'.val.1 ∧ ¬bad p'.val.1)), fun hok =>
                of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).2⟩) := by
            refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
            simp [hok, hok', hdec]
          simp [heq]
        · intro x hx
          split_ifs with h
          · exact False.elim (hx (Prod.ext (congrArg Prod.fst h).symm
              (congrArg (fun z : spec q × Good => z.2.val.1) h).symm))
          · rfl
      rw [hval h₁, hval h₂]
      exact hagree q p.val.1 his hnbs a p'.val.1 hnbs'
    · intro q p hp x hx
      obtain ⟨⟨a, s'⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have hp2 : p.val.2 = false := hp
      cases heq
      simp only [badG, hp2, Bool.false_and]
    · intro q p hp x hx
      obtain ⟨⟨a, s'⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have hp2 : p.val.2 = false := hp
      cases heq
      simp only [badG, hp2, Bool.false_and]
  let p₀ : Good := ⟨(s₀, true), fun _ => ⟨hi₀, hb₀⟩⟩
  have hproj (h : (q : Query) → StateT State PMF (spec q)) :
      (ProbOracleComp.runWith (lift h) prog p₀).map (Prod.map id fun p : Good => p.val.1) =
        ProbOracleComp.runWith h prog s₀ := by
    refine ProbOracleComp.runWith_map_state (lift h) h (fun p : Good => p.val.1) (fun q p => ?_)
      prog p₀
    simp only [lift, PMF.map_comp]
    exact PMF.map_id _
  have hclose := (hiub.closeTo_run prog p₀).map (Prod.map id fun p : Good => p.val.1)
  rw [hproj h₁, hproj h₂] at hclose
  let eqvInv : Good → Prop := fun p => p.val.2 = false ↔ bad p.val.1
  have hpres : ∀ q p, eqvInv p → ∀ a p', (a, p') ∈ (lift h₁ q p).support → eqvInv p' := by
    intro q p hp a p' hmem
    obtain ⟨⟨a', s'⟩, hs', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    have hs'eq : p'.val.1 = s' := (congrArg (fun z : spec q × Good => z.2.val.1) heq).symm
    have hok' : p'.val.2 = (p.val.2 && decide (inv s' ∧ ¬bad s')) :=
      (congrArg (fun z : spec q × Good => z.2.val.2) heq).symm
    dsimp only [eqvInv]
    rw [hs'eq, hok']
    cases hflag : p.val.2
    · have hb : bad p.val.1 := hp.mp hflag
      simp only [Bool.false_and, true_iff]
      exact habsorb₁ q p.val.1 hb (a', s') hs'
    · obtain ⟨his, hnbs⟩ := p.property hflag
      simp only [Bool.true_and, decide_eq_false_iff_not, not_and, not_not]
      constructor
      · intro h
        by_contra hnbs'
        exact hnbs' (h (hinv₁ q p.val.1 his hnbs a' s' hs' hnbs'))
      · intro hbs' _
        exact hbs'
  have hbadEq : (ProbOracleComp.runWith (lift h₁) prog p₀).toOuterMeasure {x | badG x.2} =
      (ProbOracleComp.runWith h₁ prog s₀).toOuterMeasure {x | bad x.2} := by
    have hsupp : ∀ x ∈ (ProbOracleComp.runWith (lift h₁) prog p₀).support, eqvInv x.2 := by
      rintro ⟨a, p⟩ hx
      exact ProbOracleComp.runWith_invariant (lift h₁) eqvInv hpres prog p₀
        (by simp [eqvInv, p₀, hb₀]) a p hx
    rw [← hproj h₁, PMF.toOuterMeasure_map_apply]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ (ProbOracleComp.runWith (lift h₁) prog p₀).support
    · have heqv := hsupp x hx
      by_cases hb : badG x.2
      · have hb1 : x ∈ {y : α × Good | badG y.2} := hb
        have hb2 : x ∈ (Prod.map id fun p : Good => p.val.1) ⁻¹' {y : α × State | bad y.2} :=
          heqv.mp hb
        rw [Set.indicator_of_mem hb1, Set.indicator_of_mem hb2]
      · have hb1 : x ∉ {y : α × Good | badG y.2} := hb
        have hb2 : x ∉ (Prod.map id fun p : Good => p.val.1) ⁻¹' {y : α × State | bad y.2} :=
          mt heqv.mpr hb
        rw [Set.indicator_of_notMem hb1, Set.indicator_of_notMem hb2]
    · have h0 : ProbOracleComp.runWith (lift h₁) prog p₀ x = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr hx
      simp [Set.indicator_apply, h0]
  rwa [hbadEq] at hclose

/-! ### Bad-event union bounds for `ProbOracleComp.runWith` -/

/-- **Accumulated probability of a bad state under `ProbOracleComp.runWith`.** Let each external
call `q` from a good state turn bad with probability at most `cost q * budget s` and raise `budget`
by at most `δ` (while private coin draws cost nothing and leave state unchanged). Then a program
making at most `n` external queries (`program.IsQueryBounded n`), whose external calls have cost at
most `k`, reaches a bad state from `s` with probability at most `k * (budget s + n * δ)`. -/
theorem toOuterMeasure_bad_le {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (cost : Query → ℕ) (budget : State → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s → (handler q s).toOuterMeasure {x | bad x.2} ≤ cost q * budget s)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      budget x.2 ≤ budget s + δ)
    {program : ProbOracleComp spec α} {n k : ℕ} (hn : program.IsQueryBounded n)
    (hk : IsCostBounded (Sum.elim (fun _ => 0) cost) program k) {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤ k * (budget s + n * δ) := by
  rw [runWith_eq_run_interpret]
  simpa only [mul_zero, add_zero] using
    OracleComp.toOuterMeasure_bad_le_two
      (handler := sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) handler) (bad := bad)
      (Sum.elim (fun _ => 0) cost) (Sum.elim (fun _ => 0) (fun _ => 1)) budget 0 δ 0
      (fun
        | .inl _, _, hst => by simp [Cslib.Probability.PMF.toOuterMeasure_lift_eq_zero _ _ hst]
        | .inr q, st, hst => by simpa only [Sum.elim_inr, mul_zero, add_zero] using hstep q st hst)
      (fun
        | .inl _, _, _, _, hx, _ => by simp [Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx]
        | .inr q, st, hst, x, hx, hgood => by
          simpa only [Sum.elim_inr, mul_zero, add_zero, Nat.cast_one, one_mul] using
            hgrow q st hst x hx hgood)
      hk hn hs

/-- **Two-cost triangular bad-state union bound under `ProbOracleComp.runWith`.** When external
calls carry budgets `k₁` for `cost₁` (charging `(cost₁ q * size s + (cost₁ q).choose 2) * δ` and
growing `size`) and `k₂` for `cost₂` (growing `size` passively), `runWith handler program s`
reaches `bad` with probability at most `(k₁ * size s + k₁ * k₂ + k₁.choose 2) * δ`. The
`(cost₁ q).choose 2` term covers a call that adds several points and may collide among them. -/
theorem toOuterMeasure_bad_choose_two_cost_le {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (cost₁ cost₂ : Query → ℕ) (size : State → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤
        (cost₁ q * size s + (cost₁ q).choose 2 : ℕ) * δ)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost₁ q + cost₂ q)
    {program : ProbOracleComp spec α} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded (Sum.elim (fun _ => 0) cost₁) program k₁)
    (hk₂ : IsCostBounded (Sum.elim (fun _ => 0) cost₂) program k₂)
    {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤
      (k₁ * size s + k₁ * k₂ + k₁.choose 2 : ℕ) * δ := by
  rw [runWith_eq_run_interpret]
  exact
  OracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) handler)
    (Sum.elim (fun _ => 0) cost₁) (Sum.elim (fun _ => 0) cost₂) size δ
    (fun
      | .inl _, _, hst => by simp [Cslib.Probability.PMF.toOuterMeasure_lift_eq_zero _ _ hst]
      | .inr q, st, hst => hstep q st hst)
    (fun
      | .inl _, _, _, _, hx, _ => by simp [Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx]
      | .inr q, st, hst, x, hx, hgood => hgrow q st hst x hx hgood)
    hk₁ hk₂ hs

/-- **Triangular bad-state union bound under `ProbOracleComp.runWith`.** If each external call from
a good state `s` turns bad with probability at most `size s * δ` and increases `size` by at most
`1`, then a program making at most `n` external queries (`program.IsQueryBounded n`) reaches a bad
state from `s` with probability at most `(n * size s + n.choose 2) * δ`. -/
theorem toOuterMeasure_bad_choose_two_le {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (size : State → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s → (handler q s).toOuterMeasure {x | bad x.2} ≤ size s * δ)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 → size x.2 ≤ size s + 1)
    {program : ProbOracleComp spec α} {n : ℕ} (hn : program.IsQueryBounded n)
    {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤
      (n * size s + n.choose 2 : ℕ) * δ := by
  simpa only [mul_zero, add_zero] using
    toOuterMeasure_bad_choose_two_cost_le (fun _ => 1) (fun _ => 0) size δ
      (fun q s hs => by
        simpa only [one_mul, Nat.choose_eq_zero_of_lt Nat.one_lt_two, add_zero, Nat.cast_id] using
          hstep q s hs)
      (fun q s hs x hx hgood => by simpa only [add_zero] using hgrow q s hs x hx hgood)
      hn (IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) program) hs

/-- **Invariant-guarded two-cost residual-budget coupling for `ProbOracleComp.runWith`.**
Suppose `first` and `second` are stateful external oracle handlers, `good : State → Prop` is a
good-state predicate, and `a b : Set (α × State)` satisfy `x ∈ a → x ∈ b` on good final states.
If from every good state `s`:
- on good next states (`good x.2`), `first q s x ≤ second q s x` (without requiring `¬good` to be
  absorbing);
- whenever the residual budgets satisfy `used₁ s + cost₁ q ≤ Q₁` and `used₂ s + cost₂ q ≤ Q₂`,
  one call to `first q s` leaves `good` with probability at most `cost₁ q * δ₁ + cost₂ q * δ₂`;
- every supported transition of `first q s` from `good s` to `good r.2` increases `used₁` by at
  most `cost₁ q` and `used₂` by at most `cost₂ q`;

then for any `ProbOracleComp` program with external cost budgets `k₁, k₂` satisfying
`used₁ s + k₁ ≤ Q₁` and `used₂ s + k₂ ≤ Q₂`, starting at a good state `s`,
`(runWith first prog s).toOuterMeasure a ≤`
`(runWith second prog s).toOuterMeasure b + k₁ * δ₁ + k₂ * δ₂`. -/
theorem toOuterMeasure_runWith_le_of_good
    (first second : (q : Query) → StateT State PMF (spec q))
    (good : State → Prop) (a b : Set (α × State))
    (cost₁ cost₂ : Query → ℕ) (used₁ used₂ : State → ℕ) (Q₁ Q₂ : ℕ) (δ₁ δ₂ : ℝ≥0∞)
    (hterm : ∀ x, good x.2 → x ∈ a → x ∈ b)
    (hagree : ∀ q s, good s → ∀ x, good x.2 → first q s x ≤ second q s x)
    (hstep : ∀ q s, good s → used₁ s + cost₁ q ≤ Q₁ → used₂ s + cost₂ q ≤ Q₂ →
      (first q s).toOuterMeasure {r | ¬good r.2} ≤ cost₁ q * δ₁ + cost₂ q * δ₂)
    (hgrow : ∀ q s, good s → ∀ r ∈ (first q s).support, good r.2 →
      used₁ r.2 ≤ used₁ s + cost₁ q ∧ used₂ r.2 ≤ used₂ s + cost₂ q)
    {prog : ProbOracleComp spec α} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded (Sum.elim (fun _ => 0) cost₁) prog k₁)
    (hk₂ : IsCostBounded (Sum.elim (fun _ => 0) cost₂) prog k₂)
    {s : State} (hs : good s) (hQ₁ : used₁ s + k₁ ≤ Q₁) (hQ₂ : used₂ s + k₂ ≤ Q₂) :
    (runWith first prog s).toOuterMeasure a ≤
      (runWith second prog s).toOuterMeasure b + k₁ * δ₁ + k₂ * δ₂ := by
  classical
  induction hk₁ generalizing s k₂ with
  | pure v k₁ =>
    simp only [runWith_pure, PMF.toOuterMeasure_pure_apply]
    split_ifs with ha hb
    · exact le_self_add.trans le_self_add
    · exact (hb (hterm (v, s) hs ha)).elim
    · exact zero_le
    · exact zero_le
  | liftBind q cont k₁ _ ih =>
    obtain ⟨hle₂, hcont₂⟩ := IsCostBounded.liftBind_iff.mp hk₂
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero, Nat.sub_zero] at hQ₁ hQ₂ hcont₂ ⊢
      have hbind (h : (q : Query) → StateT State PMF (spec q)) :
          runWith h (OracleComp.query (Sum.inl m) >>= cont) s =
            (ProbComp.unifOracle m).bind fun x => runWith h (cont x) s := by
        rw [runWith_bind, runWith_eq_run_interpret, OracleComp.run_interpret_query,
          OracleComp.sumHandler_inl]
        simp only [StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind]
      rw [hbind first, hbind second, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      calc
        ∑' x, ProbComp.unifOracle m x * (runWith first (cont x) s).toOuterMeasure a
          ≤ ∑' x, ProbComp.unifOracle m x *
              ((runWith second (cont x) s).toOuterMeasure b + (k₁ : ℝ≥0∞) * δ₁ +
                (k₂ : ℝ≥0∞) * δ₂) :=
            tsum_le_tsum fun x => mul_le_mul_of_nonneg_left
              (ih x (hcont₂ x) hs hQ₁ hQ₂) zero_le
        _ = (∑' x, ProbComp.unifOracle m x * (runWith second (cont x) s).toOuterMeasure b) +
              (k₁ : ℝ≥0∞) * δ₁ + (k₂ : ℝ≥0∞) * δ₂ := by
            simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | inr q =>
      simp only [Sum.elim_inr] at hQ₁ hle₂ hcont₂ ⊢
      rw [runWith_bind, runWith_bind,
        show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
        runWith_query, runWith_query, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      set K : ℝ≥0∞ := (k₁ : ℝ≥0∞) * δ₁ + ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) * δ₂
      have htsum :
          ∑' x, first q s x * (runWith first (cont x.1) x.2).toOuterMeasure a ≤
            (∑' x, second q s x * (runWith second (cont x.1) x.2).toOuterMeasure b) +
              K + (first q s).toOuterMeasure {r | ¬good r.2} := by
        calc
          ∑' x, first q s x * (runWith first (cont x.1) x.2).toOuterMeasure a
            ≤ ∑' x, (second q s x * (runWith second (cont x.1) x.2).toOuterMeasure b +
                first q s x * K + {r | ¬good r.2}.indicator (first q s) x) := by
              refine tsum_le_tsum fun x => ?_
              by_cases hgx : good x.2
              · by_cases hx : x ∈ (first q s).support
                · obtain ⟨hg₁, hg₂⟩ := hgrow q s hs x hx hgx
                  have hih := ih x.1 (hcont₂ x.1) hgx (by omega) (by omega)
                  have h1 : first q s x * (runWith first (cont x.1) x.2).toOuterMeasure a ≤
                      first q s x * ((runWith second (cont x.1) x.2).toOuterMeasure b + K) :=
                    mul_le_mul_of_nonneg_left (by simpa only [K, add_assoc] using hih) zero_le
                  have h2 : first q s x * (runWith second (cont x.1) x.2).toOuterMeasure b ≤
                      second q s x * (runWith second (cont x.1) x.2).toOuterMeasure b :=
                    mul_le_mul_of_nonneg_right (hagree q s hs x hgx) zero_le
                  rw [mul_add] at h1
                  exact h1.trans ((add_le_add h2 le_rfl).trans le_self_add)
                · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
              · rw [Set.indicator_of_mem hgx]
                exact (mul_le_of_le_one_right zero_le (PMF.toOuterMeasure_le_one _ _)).trans
                  le_add_self
          _ = (∑' x, second q s x * (runWith second (cont x.1) x.2).toOuterMeasure b) +
                K + (first q s).toOuterMeasure {r | ¬good r.2} := by
              rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
                PMF.toOuterMeasure_apply]
      refine htsum.trans ?_
      refine (add_le_add le_rfl (hstep q s hs (by omega) (by omega))).trans_eq ?_
      have hk₂ : ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) + (cost₂ q : ℝ≥0∞) = (k₂ : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel hle₂
      simp only [K, Nat.cast_add]
      conv_rhs => rw [← hk₂]
      ring

/-- If `inv` is an invariant of `oracle` holding at `s`, then any event disjoint from `inv` on the
final state has outer measure zero under `runWith oracle prog s`. -/
theorem toOuterMeasure_runWith_eq_zero_of_invariant
    (oracle : (q : Query) → StateT State PMF (spec q)) (inv : State → Prop)
    (hstep : ∀ q s, inv s → ∀ a s', (a, s') ∈ (oracle q s).support → inv s')
    (prog : ProbOracleComp spec α) {s : State} (hs : inv s)
    {event : Set (α × State)} (hdisj : ∀ x ∈ event, ¬inv x.2) :
    (runWith oracle prog s).toOuterMeasure event = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro ⟨a, s'⟩ hsupp hev
  exact hdisj (a, s') hev (runWith_invariant oracle inv hstep prog s hs a s' hsupp)

/-! ### Cost-bounded state measures and stateful handler composition for `ProbOracleComp` -/

/-- If each external call `q` increases `size : State → ℕ` by at most `cost q` on every supported
transition, then any `cost`-bounded `ProbOracleComp` increases `size` by at most `n` under
`runWith` (private coin draws leave `State` unchanged). -/
theorem IsCostBounded.measure_runWith_le {cost : Query → ℕ} {program : ProbOracleComp spec α}
    {n : ℕ} (h : IsCostBounded (Sum.elim (fun _ => 0) cost) program n)
    (oracle : (q : Query) → StateT State PMF (spec q)) (size : State → ℕ)
    (hstep : ∀ q s res s', (res, s') ∈ (oracle q s).support → size s' ≤ size s + cost q)
    {s s' : State} {result : α}
    (hmem : (result, s') ∈ (runWith oracle program s).support) :
    size s' ≤ size s + n := by
  rw [runWith_eq_run_interpret] at hmem
  refine h.measure_le _ size (fun q st res st' hx => ?_) hmem
  cases q with
  | inl m =>
    have heq : st' = st := Cslib.Probability.PMF.snd_eq_of_mem_support_lift (z := (res, st')) hx
    simp [heq]
  | inr q => exact hstep q st res st' hx

/-- A `ProbOracleComp` with external cost budget `n`, run through a stateful `ProbOracleComp`
handler whose call `q` has target cost at most `cost q`, has target cost at most `n` (private
coin draws via `StateT.lift (sample (ProbComp.unifFin m))` cost zero). -/
theorem IsCostBounded.run_interpret {Query' : Type} {spec' : Query' → Type} {σ : Type}
    {cost : Query → ℕ} {cost' : Query' → ℕ}
    {handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)}
    (hhandler : ∀ q s,
      IsCostBounded (Sum.elim (fun _ => 0) cost') ((handler q).run s) (cost q))
    {program : ProbOracleComp spec α} {n : ℕ}
    (h : IsCostBounded (Sum.elim (fun _ => 0) cost) program n) (s : σ) :
    IsCostBounded (Sum.elim (fun _ => 0) cost')
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (sample (ProbComp.unifFin m))) handler)
        program).run s) n := by
  refine OracleComp.IsCostBounded.run_interpret (fun q st => ?_) h s
  rcases q with m | q
  · simpa [OracleComp.sumHandler, StateT.run_lift] using
      (isCostBounded_sample cost' (ProbComp.unifFin m)).bind fun a => .pure (a, st) 0
  · exact hhandler q st

end Cslib.ProbOracleComp
