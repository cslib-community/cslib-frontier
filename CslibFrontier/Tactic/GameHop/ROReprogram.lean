/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
public import CslibFrontier.Crypto.Game.CloseTo.RejectedProgramming
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
public import CslibFrontier.Tactic.GameHop
import CslibFrontier.Languages.Probabilistic.RandomOracle.SinglePoint
import CslibFrontier.Probability.PMF.Event

/-!
# Tactic for lazy random-oracle commutation and reprogramming hops

Lazy random-oracle proofs combine two recurring families of steps: exact commutation/reprogramming
identities (commuting `RandomOracle.answer` calls, commuting `answerList` with `answer`, passing an
unrelated `Function.update` across `answer`, discarding unused `memoize` prefix calls, switching
between eager tables and lazy caches) and bounded-hit reprogramming hops (single-point `answer`
programming, prepending a `memoize` cache entry, hidden-set cache disagreement, adaptive
`lazyProgramHandler` vs. `overwriteProgramHandler` programming, and rejected-trial write erasure).

This module provides `ro_reprogram` together with canonical `Game.advantage` (`ℝ≥0` / `ℝ`),
`Pr[...]` (`ℝ`), and `CloseTo` bridge lemmas connecting directly to
`CslibFrontier/Crypto/Game/CloseTo/RandomOracle.lean`,
`CslibFrontier/Crypto/Game/CloseTo/RejectedProgramming.lean`, and
`CslibFrontier/Languages/Probabilistic/RandomOracle/`:

* `ro_reprogram` / `ro_reprogram S` / `ro_reprogram [S] using h` / `ro_reprogram [S] using [...]`:
  discharges exact lazy-RO equalities (`PMF` / `ProbComp.eval`) and bounded-hit reprogramming hops
  on `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`,
  `Game.succProbability`, and `CloseTo` goals, handling symmetry, `ℝ≥0` / `ℝ` coercions, shared
  leading `PMF.bind` prefixes, and optional witness discharge.

## Main definitions

* `ro_reprogram`: commute or reprogram lazy random-oracle queries across exact equality and
  bounded-hit advantage/`CloseTo` goals.

## Main results

* `Cslib.RandomOracle.answer_bind_comm`,
  `Cslib.RandomOracle.answerList_bind_answer_bind`,
  `Cslib.RandomOracle.answer_update_bind_of_ne`: continuation-form exact lazy-RO commutation laws.
* `Cslib.RandomOracle.coe_advantage_interpret_answer_update_le`,
  `Cslib.RandomOracle.advantage_interpret_answer_update_le`,
  `Cslib.RandomOracle.coe_advantage_runWith_answer_update_le`,
  `Cslib.RandomOracle.advantage_runWith_answer_update_le`: `Pr[...]`-stated single-point `answer`
  reprogramming bounds.
* `Cslib.RandomOracle.coe_advantage_interpret_memoize_cons_le`,
  `Cslib.RandomOracle.advantage_interpret_memoize_cons_le`,
  `Cslib.RandomOracle.coe_advantage_interpret_memoize_cons_bind_le`,
  `Cslib.RandomOracle.advantage_interpret_memoize_cons_bind_le`,
  `Cslib.RandomOracle.closeTo_interpret_memoize_cons_le`,
  `Cslib.RandomOracle.closeTo_interpret_memoize_cons_map_le`,
  `Cslib.RandomOracle.closeTo_interpret_memoize_cons_bind_le`: prepended `memoize` cache-entry
  reprogramming bridges.
* `Cslib.RandomOracle.coe_advantage_runWith_answer_of_hit_le`,
  `Cslib.RandomOracle.advantage_runWith_answer_of_hit_le`,
  `Cslib.RandomOracle.coe_advantage_runWith_answer_of_hit_bind_le`,
  `Cslib.RandomOracle.advantage_runWith_answer_of_hit_bind_le`: `Pr[...]`-stated hidden-set
  hitting reprogramming bridges.
* `Cslib.RandomOracle.coe_advantage_lazyProgram_overwriteProgram_choose_two`,
  `Cslib.RandomOracle.advantage_runWith_lazyProgram_overwriteProgram_le`,
  `Cslib.RandomOracle.coe_advantage_runWith_lazyProgram_overwriteProgram_choose_two`:
  `Pr[...]`-stated adaptive random-oracle programming bridges.
* `Cslib.RandomOracle.advantage_eraseRejectedTrialWrites_le`,
  `Cslib.RandomOracle.coe_advantage_eraseRejectedTrialWrites_le`: `Pr[...]`-stated rejected-trial
  write-erasure bridges.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7, Section 19.6.1, and Section 20.3.5.
-/

public section

namespace Cslib.RandomOracle

open Crypto Probability OracleComp
open scoped ENNReal NNReal

private theorem apply_le_of_prob_singleton_le {α : Type*} {μ : PMF α} {a : α} {δ : ℝ≥0}
    (h : Pr[μ, {a}] ≤ (δ : ℝ)) : μ a ≤ (δ : ℝ≥0∞) := by
  have h1 : (μ a).toReal ≤ (δ : ℝ≥0∞).toReal := by
    simpa only [PMF.toOuterMeasure_apply_singleton, ENNReal.coe_toReal] using h
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top μ a) (ENNReal.coe_ne_top)).mp h1

private theorem toOuterMeasure_le_of_prob_le {α : Type*} {μ : PMF α} {S : Set α} {δ : ℝ≥0}
    (h : Pr[μ, S] ≤ (δ : ℝ)) : μ.toOuterMeasure S ≤ (δ : ℝ≥0∞) := by
  have h1 : (μ.toOuterMeasure S).toReal ≤ (δ : ℝ≥0∞).toReal := by
    simpa only [ENNReal.coe_toReal] using h
  exact (ENNReal.toReal_le_toReal (Probability.PMF.toOuterMeasure_ne_top μ S) ENNReal.coe_ne_top).mp
    h1

/-! ### Continuation-form exact lazy-RO commutation laws -/

section ExactComm

universe u

/-- Commute two consecutive lazy `RandomOracle.answer` calls before any continuation `k`. -/
theorem answer_bind_comm {Query : Type u} {Response : Query → Type u} {β : Type u}
    [DecidableEq Query] (dist : (q : Query) → PMF (Response q))
    (q₁ q₂ : Query) (cache : Cache Response)
    (k : Response q₁ → Response q₂ → Cache Response → PMF β) :
    ((answer dist q₁ cache).bind fun p₁ =>
      (answer dist q₂ p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    ((answer dist q₂ cache).bind fun p₂ =>
      (answer dist q₁ p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2) := by
  have h := congrArg
    (PMF.bind · fun ⟨⟨v₁, v₂⟩, c⟩ => k v₁ v₂ c)
    (answer_comm dist q₁ q₂ cache)
  simpa only [pmf_norm] using h

/-- Commute a trailing `RandomOracle.answer` query before `answerList` under a continuation `k`. -/
theorem answerList_bind_answer_bind {Query : Type u} {Response : Query → Type u} {β : Type u}
    [DecidableEq Query] (dist : (q : Query) → PMF (Response q))
    (qs : List Query) (q : Query) (cache : Cache Response)
    (k : Response q → Cache Response → PMF β) :
    ((answerList dist qs cache).bind fun c₁ =>
      (answer dist q c₁).bind fun p => k p.1 p.2) =
    ((answer dist q cache).bind fun p =>
      (answerList dist qs p.2).bind fun c₂ => k p.1 c₂) := by
  have h := congrArg (PMF.bind · fun ⟨v, c⟩ => k v c) (answerList_bind_answer dist qs q cache)
  simpa only [pmf_norm] using h

/-- Commute an unrelated cache update `Function.update cache target (some w)` past `answer` under
a continuation `k`. -/
theorem answer_update_bind_of_ne {Query : Type u} {Response : Query → Type u} {β : Type u}
    [DecidableEq Query] (dist : (q : Query) → PMF (Response q))
    {q target : Query} (hne : q ≠ target) (w : Response target) (cache : Cache Response)
    (k : Response q × Cache Response → PMF β) :
    (answer dist q (Function.update cache target (some w))).bind k =
      (answer dist q cache).bind fun p => k (p.1, Function.update p.2 target (some w)) := by
  rw [answer_update_of_ne dist hne w cache, PMF.bind_map]
  rfl

end ExactComm

/-! ### Single-point `answer` reprogramming bridges (`SinglePoint.lean`) -/

section SinglePointBridges

/-- Real-valued single-point `RandomOracle.answer` reprogramming bound for `OracleComp`. -/
theorem coe_advantage_interpret_answer_update_le {Q V : Type} [DecidableEq Q]
    (law : PMF V) (program : OracleComp (fun _ : Q => V) Bool) (point : Q) (key : V) {B : ℝ}
    (hB : Pr[(OracleComp.interpret (answer fun _ => law) program).run fun _ => none,
      {r | r.2 point ≠ none}] ≤ B) :
    (Game.advantage
      (((OracleComp.interpret (answer fun _ => law) program).run
        (Function.update (fun _ => none) point (some key))).map Prod.fst)
      (((OracleComp.interpret (answer fun _ => law) program).run
        fun _ => none).map Prod.fst) : ℝ) ≤ B := by
  have h := programmed_bounds law program point key true
  exact (Game.advantage_le_of_apply_le (Probability.PMF.toOuterMeasure_ne_top _ _) h.1 h.2).trans hB

/-- Nonnegative-real single-point `RandomOracle.answer` reprogramming bound for `OracleComp`. -/
theorem advantage_interpret_answer_update_le {Q V : Type} [DecidableEq Q]
    (law : PMF V) (program : OracleComp (fun _ : Q => V) Bool) (point : Q) (key : V) {B : ℝ≥0}
    (hB : Pr[(OracleComp.interpret (answer fun _ => law) program).run fun _ => none,
      {r | r.2 point ≠ none}] ≤ (B : ℝ)) :
    Game.advantage
      (((OracleComp.interpret (answer fun _ => law) program).run
        (Function.update (fun _ => none) point (some key))).map Prod.fst)
      (((OracleComp.interpret (answer fun _ => law) program).run
        fun _ => none).map Prod.fst) ≤ B :=
  NNReal.coe_le_coe.mp (coe_advantage_interpret_answer_update_le law program point key hB)

/-- Real-valued single-point `RandomOracle.answer` reprogramming bound for `ProbOracleComp`. -/
theorem coe_advantage_runWith_answer_update_le {Q V : Type} [DecidableEq Q]
    (law : PMF V) (program : ProbOracleComp (fun _ : Q => V) Bool) (point : Q) (key : V) {B : ℝ}
    (hB : Pr[ProbOracleComp.runWith (answer fun _ => law) program fun _ => none,
      {r | r.2 point ≠ none}] ≤ B) :
    (Game.advantage
      ((ProbOracleComp.runWith (answer fun _ => law) program
        (Function.update (fun _ => none) point (some key))).map Prod.fst)
      ((ProbOracleComp.runWith (answer fun _ => law) program
        fun _ => none).map Prod.fst) : ℝ) ≤ B := by
  have h := programmed_bounds_prob law program point key true
  exact (Game.advantage_le_of_apply_le (Probability.PMF.toOuterMeasure_ne_top _ _) h.1 h.2).trans hB

/-- Nonnegative-real single-point `RandomOracle.answer` reprogramming bound for `ProbOracleComp`. -/
theorem advantage_runWith_answer_update_le {Q V : Type} [DecidableEq Q]
    (law : PMF V) (program : ProbOracleComp (fun _ : Q => V) Bool) (point : Q) (key : V) {B : ℝ≥0}
    (hB : Pr[ProbOracleComp.runWith (answer fun _ => law) program fun _ => none,
      {r | r.2 point ≠ none}] ≤ (B : ℝ)) :
    Game.advantage
      ((ProbOracleComp.runWith (answer fun _ => law) program
        (Function.update (fun _ => none) point (some key))).map Prod.fst)
      ((ProbOracleComp.runWith (answer fun _ => law) program
        fun _ => none).map Prod.fst) ≤ B :=
  NNReal.coe_le_coe.mp (coe_advantage_runWith_answer_update_le law program point key hB)

end SinglePointBridges

/-! ### Prepended `memoize` cache-entry reprogramming bridges -/

section MemoizeConsBridges

/-- Monotone `CloseTo` bound for prepending one entry to `memoize`. -/
theorem closeTo_interpret_memoize_cons_le {Query Value α : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α) (cache : List (Query × Value))
    {B : ℝ≥0∞}
    (hB : ((OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, [])).toOuterMeasure {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target} ≤ B) :
    CloseTo
      (((OracleComp.interpret (memoize dist) program).run ((target, value) :: cache)).map Prod.fst)
      (((OracleComp.interpret (memoize dist) program).run cache).map Prod.fst) B :=
  (closeTo_run_interpret_memoize_cons dist target value program cache).mono hB

/-- Monotone `CloseTo` bound for prepending one entry to `memoize` under a postprocessing map
`post : α → β` on the program output. -/
theorem closeTo_interpret_memoize_cons_map_le {Query Value α β : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α) (cache : List (Query × Value))
    (post : α → β) {B : ℝ≥0∞}
    (hB : ((OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, [])).toOuterMeasure {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target} ≤ B) :
    CloseTo
      (((OracleComp.interpret (memoize dist) program).run
        ((target, value) :: cache)).map fun out => post out.1)
      (((OracleComp.interpret (memoize dist) program).run cache).map fun out => post out.1) B := by
  have h := (closeTo_run_interpret_memoize_cons dist target value program cache).map post
  simp only [PMF.map_comp, Function.comp_def] at h
  exact h.mono hB

/-- Monotone `CloseTo` bound for prepending one entry to `memoize` before a continuation `next`. -/
theorem closeTo_interpret_memoize_cons_bind_le {Query Value α β : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α) (cache : List (Query × Value))
    (next : α → PMF β) {B : ℝ≥0∞}
    (hB : ((OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, [])).toOuterMeasure {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target} ≤ B) :
    CloseTo
      ((((OracleComp.interpret (memoize dist) program).run
        ((target, value) :: cache)).map Prod.fst).bind next)
      ((((OracleComp.interpret (memoize dist) program).run cache).map Prod.fst).bind next) B :=
  ((closeTo_run_interpret_memoize_cons dist target value program cache).bind_left next).mono hB

/-- Real-valued `Game.advantage` bound for prepending one entry to `memoize` before a continuation
`next`, stated in `Pr[...]` notation. -/
theorem coe_advantage_interpret_memoize_cons_bind_le {Query Value α : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α) (cache : List (Query × Value))
    (next : α → Game) {B : ℝ}
    (hB : Pr[(OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, []), {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}] ≤ B) :
    (Game.advantage
      ((((OracleComp.interpret (memoize dist) program).run
        ((target, value) :: cache)).map Prod.fst).bind next)
      ((((OracleComp.interpret (memoize dist) program).run cache).map Prod.fst).bind next) : ℝ) ≤
      B := by
  have hadv := Game.coe_advantage_bind_le_of_closeTo
    (closeTo_run_interpret_memoize_cons dist target value program cache) next
  have htoReal := ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) hadv
  rw [ENNReal.coe_toReal] at htoReal
  exact htoReal.trans hB

/-- Nonnegative-real `Game.advantage` bound for prepending one entry to `memoize` before a
continuation `next`, stated in `Pr[...]` notation. -/
theorem advantage_interpret_memoize_cons_bind_le {Query Value α : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) α) (cache : List (Query × Value))
    (next : α → Game) {B : ℝ≥0}
    (hB : Pr[(OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, []), {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}] ≤ (B : ℝ)) :
    Game.advantage
      ((((OracleComp.interpret (memoize dist) program).run
        ((target, value) :: cache)).map Prod.fst).bind next)
      ((((OracleComp.interpret (memoize dist) program).run cache).map Prod.fst).bind next) ≤ B :=
  NNReal.coe_le_coe.mp
    (coe_advantage_interpret_memoize_cons_bind_le dist target value program cache next hB)

/-- Real-valued `Game.advantage` bound for prepending one entry to `memoize` on a `Bool` program. -/
theorem coe_advantage_interpret_memoize_cons_le {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) Bool) (cache : List (Query × Value)) {B : ℝ}
    (hB : Pr[(OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, []), {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}] ≤ B) :
    (Game.advantage
      (((OracleComp.interpret (memoize dist) program).run ((target, value) :: cache)).map Prod.fst)
      (((OracleComp.interpret (memoize dist) program).run cache).map Prod.fst) : ℝ) ≤ B := by
  simpa only [PMF.bind_pure] using
    coe_advantage_interpret_memoize_cons_bind_le dist target value program cache PMF.pure hB

/-- Nonnegative-real `Game.advantage` bound for prepending one entry to `memoize` on a `Bool`
program. -/
theorem advantage_interpret_memoize_cons_le {Query Value : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (target : Query) (value : Value)
    (program : OracleComp (fun _ : Query => Value) Bool) (cache : List (Query × Value)) {B : ℝ≥0}
    (hB : Pr[(OracleComp.interpret (OracleComp.withTranscript (memoize dist)) program).run
        (cache, []), {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target}] ≤ (B : ℝ)) :
    Game.advantage
      (((OracleComp.interpret (memoize dist) program).run ((target, value) :: cache)).map Prod.fst)
      (((OracleComp.interpret (memoize dist) program).run cache).map Prod.fst) ≤ B :=
  NNReal.coe_le_coe.mp (coe_advantage_interpret_memoize_cons_le dist target value program cache hB)

end MemoizeConsBridges

/-! ### Hidden-set hitting reprogramming bridges (`closeTo_runWith_answer_of_hit_le`) -/

section HitBoundBridges

/-- Real-valued `Game.advantage` hidden-set reprogramming bound with continuation `next`, stated in
`Pr[...]` notation. -/
theorem coe_advantage_runWith_answer_of_hit_bind_le {Query Value α β : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (μ : PMF β)
    (base₁ : β → Cache (fun _ : Query => Value)) (base₂ : Cache (fun _ : Query => Value))
    (S : β → Set Query) {ε : ℝ≥0} {B : ℝ}
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ (ε : ℝ))
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) α)
    (hq : program.IsQueryBounded qMax) (next : α → Game)
    (hB : (qMax : ℝ) * (ε : ℝ) ≤ B) :
    (Game.advantage
      ((μ.bind fun a =>
        (ProbOracleComp.runWith (answer dist) program (base₁ a)).map Prod.fst).bind next)
      (((ProbOracleComp.runWith (answer dist) program base₂).map Prod.fst).bind next) : ℝ) ≤ B := by
  have hclose := closeTo_runWith_answer_of_hit_le dist μ base₁ base₂ S (ε : ℝ≥0∞)
    hagree (fun q => toOuterMeasure_le_of_prob_le (hhit q)) program hq
  have hadv := Game.coe_advantage_bind_le_of_closeTo hclose next
  have hne : (qMax : ℝ≥0∞) * (ε : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top qMax) ENNReal.coe_ne_top
  have htoReal := ENNReal.toReal_mono hne hadv
  rw [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at htoReal
  exact htoReal.trans hB

/-- Nonnegative-real `Game.advantage` hidden-set reprogramming bound with continuation `next`,
stated in `Pr[...]` notation. -/
theorem advantage_runWith_answer_of_hit_bind_le {Query Value α β : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (μ : PMF β)
    (base₁ : β → Cache (fun _ : Query => Value)) (base₂ : Cache (fun _ : Query => Value))
    (S : β → Set Query) {ε B : ℝ≥0}
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ (ε : ℝ))
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) α)
    (hq : program.IsQueryBounded qMax) (next : α → Game)
    (hB : (qMax : ℝ≥0) * ε ≤ B) :
    Game.advantage
      ((μ.bind fun a =>
        (ProbOracleComp.runWith (answer dist) program (base₁ a)).map Prod.fst).bind next)
      (((ProbOracleComp.runWith (answer dist) program base₂).map Prod.fst).bind next) ≤ B :=
  NNReal.coe_le_coe.mp <|
    coe_advantage_runWith_answer_of_hit_bind_le dist μ base₁ base₂ S hagree hhit program hq next
      (by exact_mod_cast hB)

/-- Real-valued `Game.advantage` hidden-set reprogramming bound on a `Bool` program, stated in
`Pr[...]` notation. -/
theorem coe_advantage_runWith_answer_of_hit_le {Query Value β : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (μ : PMF β)
    (base₁ : β → Cache (fun _ : Query => Value)) (base₂ : Cache (fun _ : Query => Value))
    (S : β → Set Query) {ε : ℝ≥0} {B : ℝ}
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ (ε : ℝ))
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) Bool)
    (hq : program.IsQueryBounded qMax)
    (hB : (qMax : ℝ) * (ε : ℝ) ≤ B) :
    (Game.advantage
      (μ.bind fun a => (ProbOracleComp.runWith (answer dist) program (base₁ a)).map Prod.fst)
      ((ProbOracleComp.runWith (answer dist) program base₂).map Prod.fst) : ℝ) ≤ B := by
  simpa only [PMF.bind_pure] using
    coe_advantage_runWith_answer_of_hit_bind_le dist μ base₁ base₂ S hagree hhit program hq
      PMF.pure hB

/-- Nonnegative-real `Game.advantage` hidden-set reprogramming bound on a `Bool` program, stated
in `Pr[...]` notation. -/
theorem advantage_runWith_answer_of_hit_le {Query Value β : Type} [DecidableEq Query]
    (dist : Query → PMF Value) (μ : PMF β)
    (base₁ : β → Cache (fun _ : Query => Value)) (base₂ : Cache (fun _ : Query => Value))
    (S : β → Set Query) {ε B : ℝ≥0}
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ (ε : ℝ))
    {qMax : ℕ} (program : ProbOracleComp (fun _ : Query => Value) Bool)
    (hq : program.IsQueryBounded qMax)
    (hB : (qMax : ℝ≥0) * ε ≤ B) :
    Game.advantage
      (μ.bind fun a => (ProbOracleComp.runWith (answer dist) program (base₁ a)).map Prod.fst)
      ((ProbOracleComp.runWith (answer dist) program base₂).map Prod.fst) ≤ B :=
  NNReal.coe_le_coe.mp <|
    coe_advantage_runWith_answer_of_hit_le dist μ base₁ base₂ S hagree hhit program hq
      (by exact_mod_cast hB)

end HitBoundBridges

/-! ### Adaptive programming and rejected-write erasure `Pr[...]` bridges -/

section AdaptiveBridges

variable {Req Query Digest Log α : Type} {Reply : Req → Type} {Coins : Req → Type}

/-- Real-valued sharpened adaptive RO programming bound (`OracleComp`) with a `Pr[...]` min-entropy
premise. -/
theorem coe_advantage_lazyProgram_overwriteProgram_choose_two
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0} {B : ℝ}
    (hminEnt : ∀ req, active req = true → ∀ q, Pr[(samplePre req).map (point req), {q}] ≤ (δ : ℝ))
    {program : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game)
    (hB : ((q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) : ℝ) * (δ : ℝ) ≤ B) :
    (Game.advantage
      (((OracleComp.interpret (lazyProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next)
      (((OracleComp.interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        program).run (cache, log)).bind next) : ℝ) ≤ B := by
  have h := advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    dist active inactive samplePre point finish
    (fun req hact q => apply_le_of_prob_singleton_le (hminEnt req hact q)) hqS hqH cache log next
  have hcoe := NNReal.coe_le_coe.mpr h
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at hcoe
  exact hcoe.trans hB

/-- Nonnegative-real rectangular adaptive RO programming bound (`ProbOracleComp.runWith`) with a
`Pr[...]` min-entropy premise. -/
theorem advantage_runWith_lazyProgram_overwriteProgram_le
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ B : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, Pr[(samplePre req).map (point req), {q}] ≤ (δ : ℝ))
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game)
    (hB : ((q_S * (cache.length + q_S + q_H) : ℕ) : ℝ≥0) * δ ≤ B) :
    Game.advantage
      ((ProbOracleComp.runWith
        (lazyProgramHandler dist active inactive samplePre point finish) program
          (cache, log)).bind next)
      ((ProbOracleComp.runWith
        (overwriteProgramHandler dist active inactive samplePre point finish) program
          (cache, log)).bind next) ≤ B := by
  have hclose := closeTo_runWith_lazyProgramHandler_overwriteProgramHandler
    dist active inactive samplePre point finish
    (fun req hact q => apply_le_of_prob_singleton_le (hminEnt req hact q)) hqS hqH cache log
  have hadv := Game.coe_advantage_bind_le_of_closeTo hclose next
  have hne : ((q_S * (cache.length + q_S + q_H) : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hnn := ENNReal.toNNReal_mono hne hadv
  simp only [ENNReal.toNNReal_coe, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] at hnn
  exact hnn.trans hB

/-- Real-valued sharpened adaptive RO programming bound (`ProbOracleComp.runWith`) with a `Pr[...]`
min-entropy premise. -/
theorem coe_advantage_runWith_lazyProgram_overwriteProgram_choose_two
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0} {B : ℝ}
    (hminEnt : ∀ req, active req = true → ∀ q, Pr[(samplePre req).map (point req), {q}] ≤ (δ : ℝ))
    {program : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) program q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) program q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game)
    (hB : ((q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) : ℝ) * (δ : ℝ) ≤ B) :
    (Game.advantage
      ((ProbOracleComp.runWith
        (lazyProgramHandler dist active inactive samplePre point finish) program
          (cache, log)).bind next)
      ((ProbOracleComp.runWith
        (overwriteProgramHandler dist active inactive samplePre point finish) program
          (cache, log)).bind next) : ℝ) ≤ B := by
  have h := advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le
    dist active inactive samplePre point finish
    (fun req hact q => apply_le_of_prob_singleton_le (hminEnt req hact q)) hqS hqH cache log next
  have hcoe := NNReal.coe_le_coe.mpr h
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at hcoe
  exact hcoe.trans hB

/-- Nonnegative-real `Game.advantage` bound for erasing rejected-trial writes, stated in `Pr[...]`
notation. -/
theorem advantage_eraseRejectedTrialWrites_le {Msg Key Value Out Ω : Type}
    [BEq Key] [LawfulBEq Key]
    (μ : PMF Ω) (point : Msg → Ω → Key) (digest : Ω → Value) (reply : Msg → Ω → Option Out)
    {program : OracleComp ((fun _ : Msg => Option Out) ⊕ₒ (fun _ : Key => Value)) Bool}
    {T H : ℕ}
    (hs : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program T)
    (hh : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program H)
    {δ B : ℝ≥0} (hδ : ∀ m k, Pr[μ.map (point m), {k}] ≤ (δ : ℝ))
    (st : List (Key × Value)) (hB : (T : ℝ≥0) * ((H : ℝ≥0) * δ) ≤ B) :
    Game.advantage
      (((OracleComp.interpret (m := StateT (List (Key × Value)) PMF) (fun q s =>
        μ.map fun x => programmedTrialStep true point digest reply q x s) program).run st).map
        Prod.fst)
      (((OracleComp.interpret (m := StateT (List (Key × Value)) PMF) (fun q s =>
        μ.map fun x => programmedTrialStep false point digest reply q x s) program).run st).map
        Prod.fst) ≤ B := by
  have hclose := closeTo_eraseRejectedTrialWrites μ point digest reply hs hh
    (fun m k => apply_le_of_prob_singleton_le (hδ m k)) st
  have hadv : (Game.advantage _ _ : ℝ≥0∞) ≤ (T : ℝ≥0∞) * ((H : ℝ≥0∞) * (δ : ℝ≥0∞)) :=
    Game.closeTo_iff_coe_advantage_le.mp hclose
  have hne : (T : ℝ≥0∞) * ((H : ℝ≥0∞) * (δ : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top)
  have hnn := ENNReal.toNNReal_mono hne hadv
  simp only [ENNReal.toNNReal_coe, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] at hnn
  exact hnn.trans hB

/-- Real-valued `Game.advantage` bound for erasing rejected-trial writes, stated in `Pr[...]`
notation. -/
theorem coe_advantage_eraseRejectedTrialWrites_le {Msg Key Value Out Ω : Type}
    [BEq Key] [LawfulBEq Key]
    (μ : PMF Ω) (point : Msg → Ω → Key) (digest : Ω → Value) (reply : Msg → Ω → Option Out)
    {program : OracleComp ((fun _ : Msg => Option Out) ⊕ₒ (fun _ : Key => Value)) Bool}
    {T H : ℕ}
    (hs : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) program T)
    (hh : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) program H)
    {δ : ℝ≥0} {B : ℝ} (hδ : ∀ m k, Pr[μ.map (point m), {k}] ≤ (δ : ℝ))
    (st : List (Key × Value)) (hB : (T : ℝ) * ((H : ℝ) * (δ : ℝ)) ≤ B) :
    (Game.advantage
      (((OracleComp.interpret (m := StateT (List (Key × Value)) PMF) (fun q s =>
        μ.map fun x => programmedTrialStep true point digest reply q x s) program).run st).map
        Prod.fst)
      (((OracleComp.interpret (m := StateT (List (Key × Value)) PMF) (fun q s =>
        μ.map fun x => programmedTrialStep false point digest reply q x s) program).run st).map
        Prod.fst) : ℝ) ≤ B := by
  have h := NNReal.coe_le_coe.mpr
    (advantage_eraseRejectedTrialWrites_le μ point digest reply hs hh hδ st le_rfl)
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at h
  exact h.trans hB

end AdaptiveBridges

end Cslib.RandomOracle

namespace Cslib.Tactic.GameHop.ROReprogram

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open Cslib.Tactic.BindChain

private inductive GoalMode where
  | eqPMF (T : Expr)
  | advNNReal
  | advReal
  | closeTo (α : Expr)

private structure ParsedGoal where
  mode : GoalMode
  lhs : Expr
  rhs : Expr
  bound? : Option Expr

private meta def expandGameAbbrevs (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``Cslib.Crypto.Encryption.advantage ||
    n == ``Cslib.Crypto.Experiment.advantage ||
    n == ``Cslib.Crypto.Experiment.succProbability

private meta def defEqInst (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances <| isDefEq a b

private meta def parseGoal? (prop : Expr) : MetaM (Option ParsedGoal) := do
  let p0 ← expandGameAbbrevs prop
  let p := p0.cleanupAnnotations
  if p.isAppOfArity ``Eq 3 then
    let args := p.getAppArgs
    if (← whnfR args[0]!).isAppOf ``PMF then
      return some { mode := .eqPMF args[0]!, lhs := args[1]!, rhs := args[2]!, bound? := none }
  if p.isAppOfArity ``CloseTo 4 then
    let args := p.getAppArgs
    return some {
      mode := .closeTo args[0]!, lhs := args[1]!, rhs := args[2]!, bound? := some args[3]!
    }
  if p.isAppOfArity ``LE.le 4 then
    let args := p.getAppArgs
    let lhsLe := args[2]!.cleanupAnnotations
    let rhsLe := args[3]!.cleanupAnnotations
    if lhsLe.isAppOfArity ``Game.advantage 2 then
      let aargs := lhsLe.getAppArgs
      return some {
        mode := .advNNReal, lhs := aargs[0]!, rhs := aargs[1]!, bound? := some rhsLe
      }
    if lhsLe.isAppOfArity ``NNReal.toReal 1 then
      let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``Game.advantage 2 then
        let aargs := inner.getAppArgs
        return some {
          mode := .advReal, lhs := aargs[0]!, rhs := aargs[1]!, bound? := some rhsLe
        }
  return none

private meta def prepareGoal (goal : MVarId) : MetaM (MVarId × ParsedGoal) :=
  goal.withContext do
    let orig ← instantiateMVars (← goal.getType)
    let unfolded ← expandGameAbbrevs orig
    let mut curGoal := goal
    if unfolded != orig then
      curGoal ← curGoal.replaceTargetDefEq unfolded
    if let some info ← parseGoal? unfolded then
      return (curGoal, info)
    let p := unfolded.cleanupAnnotations
    if p.isAppOfArity ``LE.le 4 then
      let args := p.getAppArgs
      let lhsLe := args[2]!.cleanupAnnotations
      let rhsLe := args[3]!.cleanupAnnotations
      if lhsLe.isAppOfArity ``Game.succProbability 1 && rhsLe.isAppOfArity ``HAdd.hAdd 6 then
        let g₀ := lhsLe.getAppArgs[0]!
        let hargs := rhsLe.getAppArgs
        let s1 := hargs[4]!.cleanupAnnotations
        let s2 := hargs[5]!.cleanupAnnotations
        if s1.isAppOfArity ``Game.succProbability 1 then
          let g₁ := s1.getAppArgs[0]!
          let [g'] ← curGoal.apply (← mkAppOptM ``Game.succProbability_le_add_of_advantage_le
            #[some g₀, some g₁, some s2])
            | throwError "ro_reprogram: unexpected subgoals reducing `Game.succProbability`"
          return (g', { mode := .advNNReal, lhs := g₀, rhs := g₁, bound? := some s2 })
        if s2.isAppOfArity ``Game.succProbability 1 then
          let g₁ := s2.getAppArgs[0]!
          let B := hargs[4]!
          let hComm ← mkAppM ``add_comm #[s2, B]
          let newRhs := (← inferType hComm).getAppArgs[1]!
          let hEq ← mkCongrArg (mkApp3 p.getAppFn args[0]! args[1]! lhsLe) (← mkEqSymm hComm)
          let gSwap ← curGoal.replaceTargetEq
            (mkApp4 p.getAppFn args[0]! args[1]! lhsLe newRhs) hEq
          let [g'] ← gSwap.apply (← mkAppOptM ``Game.succProbability_le_add_of_advantage_le
            #[some g₀, some g₁, some B])
            | throwError "ro_reprogram: unexpected subgoals reducing `Game.succProbability`"
          return (g', { mode := .advNNReal, lhs := g₀, rhs := g₁, bound? := some B })
      if lhsLe.isAppOfArity ``NNReal.toReal 1 && rhsLe.isAppOfArity ``HAdd.hAdd 6 then
        let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
        if inner.isAppOfArity ``Game.succProbability 1 then
          let g₀ := inner.getAppArgs[0]!
          let hargs := rhsLe.getAppArgs
          let s1 := hargs[4]!.cleanupAnnotations
          let s2 := hargs[5]!.cleanupAnnotations
          if s1.isAppOfArity ``NNReal.toReal 1 &&
              s1.getAppArgs[0]!.cleanupAnnotations.isAppOfArity ``Game.succProbability 1 then
            let g₁ := s1.getAppArgs[0]!.cleanupAnnotations.getAppArgs[0]!
            let [g'] ← curGoal.apply (← mkAppOptM ``Game.coe_succProbability_le_add_of_advantage_le
              #[some g₀, some g₁, some s2])
              | throwError "ro_reprogram: unexpected subgoals reducing `(succProbability : ℝ)`"
            return (g', { mode := .advReal, lhs := g₀, rhs := g₁, bound? := some s2 })
          if s2.isAppOfArity ``NNReal.toReal 1 &&
              s2.getAppArgs[0]!.cleanupAnnotations.isAppOfArity ``Game.succProbability 1 then
            let g₁ := s2.getAppArgs[0]!.cleanupAnnotations.getAppArgs[0]!
            let B := hargs[4]!
            let hComm ← mkAppM ``add_comm #[s2, B]
            let newRhs := (← inferType hComm).getAppArgs[1]!
            let hEq ← mkCongrArg (mkApp3 p.getAppFn args[0]! args[1]! lhsLe) (← mkEqSymm hComm)
            let gSwap ← curGoal.replaceTargetEq
              (mkApp4 p.getAppFn args[0]! args[1]! lhsLe newRhs) hEq
            let [g'] ← gSwap.apply (← mkAppOptM ``Game.coe_succProbability_le_add_of_advantage_le
              #[some g₀, some g₁, some B])
              | throwError "ro_reprogram: unexpected subgoals reducing `(succProbability : ℝ)`"
            return (g', { mode := .advReal, lhs := g₀, rhs := g₁, bound? := some B })
    throwError "ro_reprogram: expected a `PMF` equality, `Game.advantage`, `(Game.advantage : ℝ)`, \
      `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal\
      {indentExpr orig}"

private meta def rebuildGoalProp (mode : GoalMode) (L R : Expr) (B? : Option Expr) : MetaM Expr :=
  match mode, B? with
  | .eqPMF T, _ => mkAppOptM ``Eq #[some T, some L, some R]
  | .advNNReal, some B => do
    let adv ← mkAppM ``Game.advantage #[L, R]
    mkAppM ``LE.le #[adv, B]
  | .advReal, some B => do
    let adv ← mkAppM ``Game.advantage #[L, R]
    let coeAdv := mkApp (mkConst ``NNReal.toReal) adv
    mkAppM ``LE.le #[coeAdv, B]
  | .closeTo α, some B =>
    mkAppOptM ``CloseTo #[some α, some L, some R, some B]
  | _, _ => throwError "ro_reprogram: internal error rebuilding goal"

private meta def flipGoal (goal : MVarId) (info : ParsedGoal) : MetaM (MVarId × ParsedGoal) :=
  goal.withContext do
    let newProp ← rebuildGoalProp info.mode info.rhs info.lhs info.bound?
    let g' ← mkFreshExprSyntheticOpaqueMVar newProp (← goal.getTag)
    let prf ← match info.mode with
      | .eqPMF _ => mkEqSymm g'
      | .advNNReal =>
        let hComm ← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs]
        mkAppM ``Eq.trans_le #[hComm, g']
      | .advReal =>
        let hComm ← mkAppM ``Game.advantage_comm #[info.lhs, info.rhs]
        let hCoeComm ← mkCongrArg (mkConst ``NNReal.toReal) hComm
        mkAppM ``Eq.trans_le #[hCoeComm, g']
      | .closeTo _ =>
        mkAppM ``CloseTo.symm #[g']
    goal.assign prf
    return (g'.mvarId!, { info with lhs := info.rhs, rhs := info.lhs })

private meta def runCleanProbe? {α : Type} (check : α → MetaM Bool) (act : TacticM α) :
    TacticM (Option α) := do
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  Core.resetMessageLog
  try
    let res ← Term.withoutErrToSorry act
    let probeMsgs ← Core.getMessageLog
    if probeMsgs.hasErrors || !(← check res) then
      saved.restore
      Core.setMessageLog savedMsgs
      return none
    Core.setMessageLog (savedMsgs ++ probeMsgs)
    return some res
  catch _ =>
    saved.restore
    Core.setMessageLog savedMsgs
    return none

private meta def tryElabExpected? (stx : Syntax) (ty : Expr) : TacticM (Option Expr) :=
  runCleanProbe?
    (fun e => do
      let tyInst ← instantiateMVars ty
      return !e.hasSorry && !tyInst.hasSorry && !e.hasExprMVar && !tyInst.hasExprMVar)
    do
      let v ← Term.elabTermEnsuringType stx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v

private meta def tryElabStandalone? (stx : Syntax) : TacticM (Option (Expr × Expr)) :=
  runCleanProbe?
    (fun (e, ty) => pure (!e.hasSorry && !ty.hasSorry && !e.hasExprMVar && !ty.hasExprMVar))
    do
      let v ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars v
      let ty ← instantiateMVars (← inferType e)
      return (e, ty)

/-- Try closing a simple side-condition or trailing bound goal automatically (handling mvar RHS,
`rfl`, `le_rfl`, `ring1`, `push_cast; ring1`, `decide`, `assumption`, and `Pr[...]` / `decide`
equivalences). -/
private meta def tryAutoCloseSide (g : MVarId) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let p := ty.cleanupAnnotations
  if p.isAppOfArity ``LE.le 4 then
    let lhs := p.getAppArgs[2]!
    let rhs := p.getAppArgs[3]!
    if rhs.isMVar then
      if ← withReducibleAndInstances (isDefEq rhs lhs) then
        g.assign (← mkAppM ``le_refl #[lhs])
        return true
    if ← defEqInst lhs rhs then
      g.assign (← mkAppM ``le_refl #[lhs])
      return true
  if let some (_, l, r) := p.eq? then
    if ← defEqInst l r then
      g.assign (← mkEqRefl l)
      return true
  let saved ← saveState
  try
    Term.withoutErrToSorry do
      setGoals [g]
      evalTactic (← `(tactic|
        first
        | assumption
        | exact le_rfl
        | exact rfl
        | exact zero_le _
        | (apply le_of_eq; first | ring1 | (push_cast; ring1) | ac_rfl)
        | ((try simp only [Game.coe_succProbability, ← PMF.monad_map_eq_map,
             Cslib.Probability.PMF.probability_map_decide_mem, Set.mem_ofPred_eq]);
           exact le_rfl)
        | decide))
      unless (← getUnsolvedGoals).isEmpty do failure
    return true
  catch _ =>
    saved.restore
    return false

/-- Try closing open subgoals using `usingStxs` (order-independent, also instantiating peeled
variables) and `tryAutoCloseSide`. -/
private meta def finishSubgoals (goals : List MVarId) (usingStxs : Array Syntax)
    (peeledVars : Array Expr) : TacticM (List MVarId) := do
  -- First pass: discharge with explicit `using` terms so implicit mvars (`δ`, `q_S`, `q_H`,
  -- `qMax`) get instantiated before attempting trailing-bound auto-close!
  let mut rem := goals
  for uStx in usingStxs do
    let mut matched := false
    let mut nextRem : List MVarId := []
    for g in rem do
      if matched then
        nextRem := nextRem ++ [g]
        continue
      let ok ← g.withContext do
        let gTy ← instantiateMVars (← g.getType)
        if let some prf ← tryElabExpected? uStx gTy then
          g.assign prf
          return true
        if !peeledVars.isEmpty then
          if let some (uExpr, _) ← tryElabStandalone? uStx then
            let applied? ← runCleanProbe?
              (fun pf => do
                let pf ← instantiateMVars pf
                return !pf.hasSorry && !pf.hasExprMVar)
              do
                let mut cur := uExpr
                for v in peeledVars do
                  let curTy ← whnf (← inferType cur)
                  if curTy.isForall then
                    let vTy ← inferType v
                    if ← withNewMCtxDepth (isDefEq curTy.bindingDomain! vTy) then
                      cur := mkApp cur v
                unless ← isDefEq (← inferType cur) gTy do failure
                instantiateMVars cur
            if let some pf := applied? then
              g.assign pf
              return true
        return false
      if ok then
        matched := true
      else
        nextRem := nextRem ++ [g]
    rem := nextRem
  -- Second pass: auto-close remaining trivial side-conditions and ground bounds.
  let mut finalGoals : List MVarId := []
  for g in rem do
    let g' ← g.withContext do
      let tyInst ← instantiateMVars (← g.getType)
      g.replaceTargetDefEq tyInst
    if !(← tryAutoCloseSide g') then
      finalGoals := finalGoals ++ [g']
  return finalGoals

/-- Try applying a candidate lemma `lemName` (directly or after flipping the goal) to `goal`,
synthesizing typeclass instances and returning the list of non-instance remaining subgoals.
When `extraArg?` is supplied, attempt to unify it with a matching metavariable argument. -/
private meta def tryApplyCandidate? (goal : MVarId) (info : ParsedGoal) (lemName : Name)
    (allowFlip := true) (extraArg? : Option Syntax := none)
    (usingStxs : Array Syntax := #[]) (peeledVars : Array Expr := #[])
    (wrapMono := false) : TacticM (Option (List MVarId)) := do
  for doFlip in (if allowFlip then [false, true] else [false]) do
    let saved ← saveState
    let savedMsgs ← Core.getMessageLog
    Core.resetMessageLog
    try
      let (curGoal, curInfo) ← if doFlip then flipGoal goal info else pure (goal, info)
      let res ← curGoal.withContext do
        let lemConst ← mkConstWithFreshMVarLevels lemName
        let lemTy ← inferType lemConst
        let (mvars, bis, concl) ← forallMetaTelescope lemTy
        let applied := mkAppN lemConst mvars
        let targetTy ← instantiateMVars (← curGoal.getType)
        let mut extraBoundGoal? : Option MVarId := none
        if wrapMono then
          -- Match `concl` against `targetTy` up to bound monotonicity (`le_trans`/`CloseTo.mono`)
          let some cInfo ← parseGoal? concl | failure
          let some tInfo ← parseGoal? targetTy | failure
          let okEndpoints ← match cInfo.mode, tInfo.mode with
            | .advNNReal, .advNNReal | .advReal, .advReal | .closeTo _, .closeTo _
            | .advNNReal, .advReal =>
              withReducibleAndInstances
                (isDefEq cInfo.lhs tInfo.lhs <&&> isDefEq cInfo.rhs tInfo.rhs)
            | _, _ => pure false
          unless okEndpoints do failure
          let some cB := cInfo.bound? | failure
          let some tB := tInfo.bound? | failure
          let cB' ← match cInfo.mode, tInfo.mode with
            | .advNNReal, .advReal => pure (mkApp (mkConst ``NNReal.toReal) cB)
            | _, _ => pure cB
          let boundProp ← mkAppM ``LE.le #[cB', tB]
          let bM ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
          let prfBase ← match cInfo.mode, tInfo.mode with
            | .advNNReal, .advReal =>
              let adv ← mkAppM ``Game.advantage #[cInfo.lhs, cInfo.rhs]
              let hIff ← mkAppOptM ``NNReal.coe_le_coe #[some adv, some cB]
              mkAppM ``Iff.mpr #[hIff, applied]
            | _, _ => pure applied
          let fullPrf ← match tInfo.mode with
            | .advNNReal | .advReal => mkAppM ``le_trans #[prfBase, bM]
            | .closeTo _ => mkAppM ``CloseTo.mono #[prfBase, bM]
            | .eqPMF _ => failure
          curGoal.assign fullPrf
          extraBoundGoal? := some bM.mvarId!
        else
          unless ← withReducibleAndInstances (isDefEq concl targetTy) do failure
          curGoal.assign applied
        -- If an explicit extra argument (e.g. secret set `S`) was supplied, bind it to the first
        -- unassigned non-prop metavariable whose type it matches!
        if let some argStx := extraArg? then
          let mut boundArg := false
          for i in [0:mvars.size] do
            if boundArg then break
            let mv := mvars[i]!
            if !(← mv.mvarId!.isAssigned) then
              let mvTy ← instantiateMVars (← inferType mv)
              if !(← isProp mvTy) && (← isClass? mvTy).isNone then
                if let some argVal ← tryElabExpected? argStx mvTy then
                  if ← isDefEq mv argVal then
                    boundArg := true
        -- Synthesize typeclass instances for unassigned instance mvars.
        for i in [0:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) && bis[i]!.isInstImplicit then
            let mvTy ← instantiateMVars (← inferType mv)
            if let some inst ← synthInstance? mvTy then
              unless ← isDefEq mv inst do failure
            else
              failure
        -- Collect remaining unassigned Prop subgoals, and verify no non-Prop data mvar is dangling
        -- (Wait: `using` terms can instantiate data mvars like `δ`, `q_S`, `q_H`, `qMax`!).
        let mut propGoals : List MVarId := []
        for i in [0:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← inferType mv)
            if ← isProp mvTy then
              propGoals := propGoals ++ [mv.mvarId!]
        if let some bG := extraBoundGoal? then
          propGoals := propGoals ++ [bG]
        let remGoals ← finishSubgoals propGoals usingStxs peeledVars
        -- Re-synthesize any newly-ground instance mvars (e.g. after `using` resolved a type/set).
        for i in [0:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) && bis[i]!.isInstImplicit then
            let mvTy ← instantiateMVars (← inferType mv)
            if let some inst ← synthInstance? mvTy then
              unless ← isDefEq mv inst do failure
            else
              failure
        -- Reject candidate if any non-Prop data metavariable remains unassigned.
        for i in [0:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← inferType mv)
            if !(← isProp mvTy) && !remGoals.contains mv.mvarId! then
              failure
        let _ := curInfo
        return remGoals
      Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog))
      return some res
    catch _ =>
      saved.restore
      Core.setMessageLog savedMsgs
  return none

/-- Exact lazy-RO commutation / reprogramming candidates tried on `PMF` equality goals. -/
private meta def exactEqCandidates : Array Name := #[
  ``RandomOracle.answer_comm,
  ``RandomOracle.answer_bind_comm,
  ``RandomOracle.answerList_bind_answer,
  ``RandomOracle.answerList_bind_answer_bind,
  ``RandomOracle.answer_update_of_ne,
  ``RandomOracle.answer_update_bind_of_ne,
  ``RandomOracle.runWith_memoize_discard_prog,
  ``RandomOracle.runWith_memoize_bind_query_of_none,
  ``RandomOracle.runWith_memoize_map_fst_eq_answer,
  ``RandomOracle.runWith_memoize_bind_answer,
  ``RandomOracle.run_interpret_memoize,
  ``RandomOracle.run_interpret_memoize_prob,
  ``RandomOracle.interpret_eq_lazy,
  ``RandomOracle.interpret_prob_eq_lazy,
  ``RandomOracle.uniform_interpret_eq_lazy,
  ``RandomOracle.uniform_interpret_prob_eq_lazy,
  ``RandomOracle.interpret_eq_memoize,
  ``RandomOracle.interpret_prob_eq_memoize,
  ``RandomOracle.eval_run_interpret_memoize_eq_eager,
  ``RandomOracle.eval_run_interpret_memoize_prob_eq_eager,
  ``RandomOracle.answer_complete,
  ``RandomOracle.answer_bind_complete,
  ``RandomOracle.run_interpret_answer_complete,
  ``RandomOracle.run_interpret_answer_complete_prob,
  ``RandomOracle.runWith_memoize_lookup_congr,
  ``RandomOracle.runWith_memoize_lookup_congr_gen
]

/-- Try closing an exact `PMF` equality goal using `exactEqCandidates` (both directly and after
`normalizeBindHead` keeping `PMF.map`). -/
private meta def tryExactROEq? (goal : MVarId) (info : ParsedGoal)
    (extraArg? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := do
  -- First try on the raw goal (preserving `PMF.map` and `do` shapes like `interpret_eq_lazy`)
  for lem in exactEqCandidates do
    if let some rem ← tryApplyCandidate? goal info lem true extraArg? usingStxs peeledVars
        false then
      return some rem
  -- Next normalize outer heads (`ProbComp.eval`, `Bind.bind`, `PMF.bind_bind`, keeping `PMF.map`)
  let saved ← saveState
  let (lNorm, hl?) ← normalizeBindHead info.lhs (preserveMap := true)
  let (rNorm, hr?) ← normalizeBindHead info.rhs (preserveMap := true)
  if hl?.isSome || hr?.isSome then
    let origProp ← instantiateMVars (← goal.getType)
    let newProp ← rebuildGoalProp info.mode lNorm rNorm none
    let uL ← getLevel (← inferType info.lhs)
    let uR ← getLevel (← inferType info.rhs)
    let mut hAcc? : Option Expr := none
    if let some hL := hl? then
      let ctxL ← withLocalDeclD `_L (← inferType info.lhs) fun xL => do
        mkLambdaFVars #[xL] (← rebuildGoalProp info.mode xL info.rhs none)
      let midProp ← rebuildGoalProp info.mode lNorm info.rhs none
      let hStep := mkApp6 (mkConst ``congrArg [uL, .succ .zero])
        (← inferType info.lhs) (mkSort .zero) info.lhs lNorm ctxL (← castEqProof info.lhs lNorm hL)
      hAcc? ← chainEqOpt origProp midProp hAcc? (some hStep)
    if let some hR := hr? then
      let ctxR ← withLocalDeclD `_R (← inferType info.rhs) fun xR => do
        mkLambdaFVars #[xR] (← rebuildGoalProp info.mode lNorm xR none)
      let hStep := mkApp6 (mkConst ``congrArg [uR, .succ .zero])
        (← inferType info.rhs) (mkSort .zero) info.rhs rNorm ctxR (← castEqProof info.rhs rNorm hR)
      hAcc? ← chainEqOpt origProp newProp hAcc? (some hStep)
    let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
    let gNorm ← goal.replaceTargetEq newProp (← castEqProof origProp newProp hFinal)
    let infoNorm := { info with lhs := lNorm, rhs := rNorm }
    for lem in exactEqCandidates do
      if let some rem ← tryApplyCandidate? gNorm infoNorm lem true extraArg? usingStxs peeledVars
          false then
        return some rem
  saved.restore
  return none

/-- Bounded-hit RO reprogramming candidates per `GoalMode`.
Each entry is `(lemmaName, wrapMono)`: `wrapMono = true` wraps with `le_trans` / `CloseTo.mono`
(and `NNReal.coe_le_coe` when lifting `ℝ≥0` → `ℝ`). -/
private meta def boundedCandidates (mode : GoalMode) (wantRect : Bool) : Array (Name × Bool) :=
  match mode with
  | .advNNReal =>
    let adapt :=
      if wantRect then #[
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_le, true),
        (``RandomOracle.advantage_runWith_lazyProgram_overwriteProgram_le, false),
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le, true),
        (``RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le,
          true)
      ] else #[
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le, true),
        (``RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le,
          true),
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_le, true),
        (``RandomOracle.advantage_runWith_lazyProgram_overwriteProgram_le, false)
      ]
    adapt ++ #[
      (``RandomOracle.advantage_interpret_answer_update_le, false),
      (``RandomOracle.advantage_runWith_answer_update_le, false),
      (``RandomOracle.advantage_interpret_memoize_cons_le, false),
      (``RandomOracle.advantage_interpret_memoize_cons_bind_le, false),
      (``RandomOracle.advantage_runWith_answer_of_hit_le, false),
      (``RandomOracle.advantage_runWith_answer_of_hit_bind_le, false),
      (``RandomOracle.advantage_eraseRejectedTrialWrites_le, false)
    ]
  | .advReal =>
    let adapt :=
      if wantRect then #[
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_le, true),
        (``RandomOracle.advantage_runWith_lazyProgram_overwriteProgram_le, true),
        (``RandomOracle.coe_advantage_lazyProgram_overwriteProgram_choose_two, false),
        (``RandomOracle.coe_advantage_runWith_lazyProgram_overwriteProgram_choose_two, false),
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le, true),
        (``RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le,
          true)
      ] else #[
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le, true),
        (``RandomOracle.advantage_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two_le,
          true),
        (``RandomOracle.coe_advantage_lazyProgram_overwriteProgram_choose_two, false),
        (``RandomOracle.coe_advantage_runWith_lazyProgram_overwriteProgram_choose_two, false),
        (``RandomOracle.advantage_lazyProgramHandler_overwriteProgramHandler_le, true),
        (``RandomOracle.advantage_runWith_lazyProgram_overwriteProgram_le, true)
      ]
    adapt ++ #[
      (``RandomOracle.coe_advantage_interpret_answer_update_le, false),
      (``RandomOracle.coe_advantage_runWith_answer_update_le, false),
      (``RandomOracle.coe_advantage_interpret_memoize_cons_le, false),
      (``RandomOracle.coe_advantage_interpret_memoize_cons_bind_le, false),
      (``RandomOracle.coe_advantage_runWith_answer_of_hit_le, false),
      (``RandomOracle.coe_advantage_runWith_answer_of_hit_bind_le, false),
      (``RandomOracle.coe_advantage_eraseRejectedTrialWrites_le, false)
    ]
  | .closeTo _ =>
    let adapt :=
      if wantRect then #[
        (``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler, true),
        (``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler, true),
        (``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two, true),
        (``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two,
          true)
      ] else #[
        (``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler_choose_two, true),
        (``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler_choose_two,
          true),
        (``RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler, true),
        (``RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler, true)
      ]
    adapt ++ #[
      (``RandomOracle.closeTo_interpret_memoize_cons_le, false),
      (``RandomOracle.closeTo_interpret_memoize_cons_map_le, false),
      (``RandomOracle.closeTo_interpret_memoize_cons_bind_le, false),
      (``RandomOracle.closeTo_runWith_answer_of_hit_le, true),
      (``RandomOracle.closeTo_eraseRejectedTrialWrites, true)
    ]
  | .eqPMF _ => #[]

/-- Heuristic: prefer the rectangular adaptive bound when the goal bound does not mention
`Nat.choose`. -/
private meta def prefersRectangular (bound? : Option Expr) : Bool :=
  match bound? with
  | none => false
  | some b =>
    !b.isMVar && (b.find? (·.isConstOf ``Nat.choose)).isNone &&
      (b.find? (·.isConstOf ``List.length)).isSome

/-- Try matching `CloseTo (μ₁.map fun out => post out.1) (μ₂.map fun out => post out.1) B` where
`μ₁`, `μ₂` are `OracleComp.interpret (memoize dist)` runs differing by a prepended cache entry,
explicitly factoring `post : α → β` out of `fun out => ... out.1` and unfolding handler aliases. -/
private meta def tryMemoizeConsMap? (goal : MVarId) (info : ParsedGoal)
    (usingStxs : Array Syntax) (peeledVars : Array Expr) : TacticM (Option (List MVarId)) := do
  let .closeTo _ := info.mode | return none
  let lC := info.lhs.cleanupAnnotations
  let rC := info.rhs.cleanupAnnotations
  if !lC.isAppOfArity ``PMF.map 4 || !rC.isAppOfArity ``PMF.map 4 then return none
  let fnL := lC.getAppArgs[2]!
  let fnR := rC.getAppArgs[2]!
  unless ← defEqInst fnL fnR do return none
  -- Extract `post : α → β` from `fnL : α × σ → β` when `fnL` uses its argument only via `.1`.
  let post? : Option Expr ← do
    let fnTy ← whnf (← inferType fnL)
    let .forallE _ dom _ _ := fnTy | return none
    let domW := (← whnfR dom).cleanupAnnotations
    if !domW.isAppOfArity ``Prod 2 then return none
    let α := domW.getAppArgs[0]!
    withLocalDeclD `out dom fun outVar => do
      let body := (mkApp fnL outVar).headBeta
      let fstOut ← mkAppM ``Prod.fst #[outVar]
      withLocalDeclD `x α fun xVar => do
        let replaced := body.replace fun sub =>
          if sub == fstOut || sub == .proj ``Prod 0 outVar then some xVar else none
        if replaced.containsFVar outVar.fvarId! then return none
        return some (← mkLambdaFVars #[xVar] replaced)
  let some post := post? | return none
  for doFlip in [false, true] do
    let saved ← saveState
    let savedMsgs ← Core.getMessageLog
    Core.resetMessageLog
    try
      let (curGoal, _) ← if doFlip then flipGoal goal info else pure (goal, info)
      let res ← curGoal.withContext do
        let lemConst ←
          mkConstWithFreshMVarLevels ``RandomOracle.closeTo_interpret_memoize_cons_map_le
        let (mvars, bis, concl) ← forallMetaTelescope (← inferType lemConst)
        -- `post` is parameter index 10 (`Query, Value, α, β, DecidableEq, dist, target, value,
        -- program, cache, post, B, hB`).
        unless ← isDefEq mvars[10]! post do failure
        let targetTy ← instantiateMVars (← curGoal.getType)
        unless ← isDefEq concl targetTy do failure
        curGoal.assign (mkAppN lemConst mvars)
        for i in [0:mvars.size] do
          let mv := mvars[i]!
          if !(← mv.mvarId!.isAssigned) && bis[i]!.isInstImplicit then
            let mvTy ← instantiateMVars (← inferType mv)
            if let some inst ← synthInstance? mvTy then
              unless ← isDefEq mv inst do failure
            else failure
        let hBG := mvars[mvars.size - 1]!.mvarId!
        finishSubgoals [hBG] usingStxs peeledVars
      Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog))
      return some res
    catch _ =>
      saved.restore
      Core.setMessageLog savedMsgs
  return none

/-- Try discharging an advantage or `CloseTo` goal via an exact lazy-RO equality `L = R`. -/
private meta def tryZeroViaExactROEq? (goal : MVarId) (info : ParsedGoal)
    (extraArg? : Option Syntax) (usingStxs : Array Syntax) (peeledVars : Array Expr) :
    TacticM (Option (List MVarId)) := do
  let some B := info.bound? | return none
  let saved ← saveState
  try
    let T ← inferType info.lhs
    let eqProp ← mkEq info.lhs info.rhs
    let eqM ← mkFreshExprSyntheticOpaqueMVar eqProp `ro_eq
    let eqInfo : ParsedGoal := {
      mode := .eqPMF T, lhs := info.lhs, rhs := info.rhs, bound? := none
    }
    let some remEq ← tryExactROEq? eqM.mvarId! eqInfo extraArg? usingStxs peeledVars | do
      saved.restore
      return none
    let mut extraGoals := remEq
    let zeroExpr ← match info.mode with
      | .advNNReal => mkNumeral (mkConst ``NNReal) 0
      | .advReal => mkNumeral (mkConst ``Real) 0
      | .closeTo _ => mkNumeral (mkConst ``ENNReal) 0
      | .eqPMF _ => failure
    if B.isMVar then
      if ← isDefEq B zeroExpr then pure ()
    let zeroLeTy ← mkAppM ``LE.le #[zeroExpr, B]
    let zM ← mkFreshExprSyntheticOpaqueMVar zeroLeTy `bound
    let zClosed ← tryAutoCloseSide zM.mvarId!
    if !zClosed then extraGoals := extraGoals ++ [zM.mvarId!]
    let prf ← match info.mode with
      | .advNNReal =>
        let hEqAdv ← mkCongrArg (mkApp (mkConst ``Game.advantage) info.lhs) eqM
        let hSelf ← mkAppM ``Game.advantage_self #[info.lhs]
        mkAppM ``Eq.trans_le #[← mkEqTrans (← mkEqSymm hEqAdv) hSelf, zM]
      | .advReal =>
        let hEqAdv ← mkCongrArg (mkApp (mkConst ``Game.advantage) info.lhs) eqM
        let hSelf ← mkAppM ``Game.advantage_self #[info.lhs]
        let hCoe ← mkCongrArg (mkConst ``NNReal.toReal) (← mkEqTrans (← mkEqSymm hEqAdv) hSelf)
        mkAppM ``Eq.trans_le #[← mkEqTrans hCoe (mkConst ``NNReal.coe_zero), zM]
      | .closeTo _ =>
        let motive ← withLocalDeclD `_X T fun x => do
          mkLambdaFVars #[x] (← mkAppM ``CloseTo #[info.lhs, x, zeroExpr])
        let hZero ← mkEqNDRec motive (← mkAppM ``CloseTo.refl #[info.lhs]) eqM
        mkAppM ``CloseTo.mono #[hZero, zM]
      | .eqPMF _ => failure
    goal.assign prf
    return some extraGoals
  catch _ =>
    saved.restore
    return none

/-- Peel one shared leading `PMF.bind` stage across any `GoalMode`. -/
private meta def peelOneSharedBind? (goal : MVarId) (info : ParsedGoal) :
    MetaM (Option (MVarId × ParsedGoal × Expr × Expr)) := goal.withContext do
  let (lNorm, hl?) ← normalizeBindHead info.lhs (preserveMap := true)
  let (rNorm, hr?) ← normalizeBindHead info.rhs (preserveMap := true)
  if !lNorm.isAppOfArity ``PMF.bind 4 || !rNorm.isAppOfArity ``PMF.bind 4 then return none
  let lArgs := lNorm.getAppArgs
  let rArgs := rNorm.getAppArgs
  let αL := lArgs[0]!; let βL := lArgs[1]!; let μL := lArgs[2]!; let kL := lArgs[3]!
  let αR := rArgs[0]!; let μR := rArgs[2]!; let kR := rArgs[3]!
  unless (← defEqInst αL αR) && (← defEqInst μL μR) do return none
  let mut curGoal := goal
  if hl?.isSome || hr?.isSome then
    let origProp ← instantiateMVars (← goal.getType)
    let newProp ← rebuildGoalProp info.mode lNorm rNorm info.bound?
    let uL ← getLevel (← inferType info.lhs)
    let uR ← getLevel (← inferType info.rhs)
    let mut hAcc? : Option Expr := none
    if let some hL := hl? then
      let ctxL ← withLocalDeclD `_L (← inferType info.lhs) fun xL => do
        mkLambdaFVars #[xL] (← rebuildGoalProp info.mode xL info.rhs info.bound?)
      let midProp ← rebuildGoalProp info.mode lNorm info.rhs info.bound?
      let hStep := mkApp6 (mkConst ``congrArg [uL, .succ .zero])
        (← inferType info.lhs) (mkSort .zero) info.lhs lNorm ctxL (← castEqProof info.lhs lNorm hL)
      hAcc? ← chainEqOpt origProp midProp hAcc? (some hStep)
    if let some hR := hr? then
      let ctxR ← withLocalDeclD `_R (← inferType info.rhs) fun xR => do
        mkLambdaFVars #[xR] (← rebuildGoalProp info.mode lNorm xR info.bound?)
      let hStep := mkApp6 (mkConst ``congrArg [uR, .succ .zero])
        (← inferType info.rhs) (mkSort .zero) info.rhs rNorm ctxR (← castEqProof info.rhs rNorm hR)
      hAcc? ← chainEqOpt origProp newProp hAcc? (some hStep)
    let hFinal := hAcc?.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) newProp)
    curGoal ← curGoal.replaceTargetEq newProp (← castEqProof origProp newProp hFinal)
  let chosenName : Name := match kL.cleanupAnnotations with
    | .lam n _ _ _ => if !n.isAnonymous && !n.isInternal then n else `x
    | _ => match kR.cleanupAnnotations with
      | .lam n _ _ _ => if !n.isAnonymous && !n.isInternal then n else `x
      | _ => `x
  let memName := Name.appendAfter chosenName "_mem"
  let lemmaApp ← match info.mode, info.bound? with
    | .eqPMF _, _ => do
      let u ← getDecLevel αL
      let v ← getDecLevel βL
      pure (mkAppN (mkConst ``Cslib.Probability.PMF.bind_congr_on_support [u, v])
        #[αL, βL, μL, kL, kR])
    | .advNNReal, some B => do
      let u ← getDecLevel αL
      pure (mkAppN (mkConst ``Game.advantage_bind_le_of_support [u]) #[αL, μL, kL, kR, B])
    | .advReal, some B => do
      let u ← getDecLevel αL
      pure (mkAppN (mkConst ``Game.coe_advantage_bind_le_of_support [u]) #[αL, μL, kL, kR, B])
    | .closeTo _, some B => do
      let u ← getDecLevel αL
      let v ← getDecLevel βL
      pure (mkAppN (mkConst ``CloseTo.bind_right [u, v]) #[αL, βL, μL, kL, kR, B])
    | _, _ => return none
  let .forallE _ premiseTy _ _ ← whnf (← inferType lemmaApp) | return none
  let g1MVar ← mkFreshExprSyntheticOpaqueMVar premiseTy (← curGoal.getTag)
  curGoal.assign (mkApp lemmaApp g1MVar)
  let (xFVar, g2) ← g1MVar.mvarId!.intro chosenName
  let (memFVar, g3) ← g2.intro memName
  g3.withContext do
    let t3 ← instantiateMVars (← g3.getType)
    let some info3 ← parseGoal? t3 | return none
    let L3 := info3.lhs.headBeta
    let R3 := info3.rhs.headBeta
    let g4 ← if L3 != info3.lhs || R3 != info3.rhs then
        g3.replaceTargetDefEq (← rebuildGoalProp info3.mode L3 R3 info3.bound?)
      else pure g3
    return some (g4, { info3 with lhs := L3, rhs := R3 }, mkFVar xFVar, mkFVar memFVar)

/-- Bracketed list or single witness term for `ro_reprogram ... using ...`. -/
syntax roReprogramUsingArg := ("[" term,* "]") <|> term

/-- Commute or reprogram lazy random-oracle queries across exact `PMF` / `ProbComp.eval` equality
goals and bounded-hit `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`,
`Experiment.advantage`, `Game.succProbability`, or `CloseTo` goals.

* Exact equalities: discharges lazy-RO commutation (`RandomOracle.answer_comm`,
  `RandomOracle.answer_bind_comm`, `RandomOracle.answerList_bind_answer`), unrelated cache updates
  (`RandomOracle.answer_update_of_ne`), cache-lookup congruence
  (`RandomOracle.runWith_memoize_lookup_congr`), prefix-query discarding
  (`RandomOracle.runWith_memoize_discard_prog`, `RandomOracle.runWith_memoize_bind_query_of_none`),
  and eager/lazy equivalence (`RandomOracle.interpret_prob_eq_lazy`,
  `RandomOracle.interpret_prob_eq_memoize`, etc.).
* Bounded reprogramming hops: discharges or reduces single-point `answer` programming, prepended
  `memoize` cache entries (`closeTo_run_interpret_memoize_cons`), hidden-set cache disagreement
  (`closeTo_runWith_answer_of_hit_le`, with optional `ro_reprogram S`), adaptive two-channel
  `lazyProgramHandler` vs. `overwriteProgramHandler` programming (both sharpened `choose 2` and
  rectangular bounds), and rejected-trial write erasure (`closeTo_eraseRejectedTrialWrites`),
  automatically handling symmetry, `ℝ≥0` / `ℝ` coercions, shared leading `PMF.bind` prefixes, and
  optional `using h` / `using [h₁, h₂, ...]` witness discharge. -/
syntax (name := roReprogram) "ro_reprogram" (ppSpace colGt term)? : tactic

@[tactic_alt roReprogram]
syntax (name := roReprogramUsing) "ro_reprogram" (ppSpace colGt term)?
  " using " roReprogramUsingArg : tactic

private meta def extractUsingArray (stx? : Option (TSyntax ``roReprogramUsingArg)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(roReprogramUsingArg| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(roReprogramUsingArg| $t:term) => return #[t.raw]
  | _ => throwUnsupportedSyntax

private meta def runROReprogram (extraArg? : Option Syntax)
    (usingStx? : Option (TSyntax ``roReprogramUsingArg)) : TacticM Unit := withMainContext do
  let origGoals ← getUnsolvedGoals
  let mainGoal ← getMainGoal
  let siblingGoals := origGoals.drop 1
  let usingStxs ← extractUsingArray usingStx?
  let saved ← saveState
  let (curGoal0, curInfo0) ← prepareGoal mainGoal
  let mut curGoal := curGoal0
  let mut curInfo := curInfo0
  let mut peeledVars : Array Expr := #[]
  let mut matched? : Option (List MVarId) := none
  for _ in [0:12] do
    match curInfo.mode with
    | .eqPMF _ =>
      if let some rem ← tryExactROEq? curGoal curInfo extraArg? usingStxs peeledVars then
        matched? := some rem
        break
    | .advNNReal | .advReal | .closeTo _ =>
      let wantRect := prefersRectangular curInfo.bound?
      let cands := boundedCandidates curInfo.mode wantRect
      let mut hitBounded := false
      for (lem, wrapMono) in cands do
        if let some rem ← tryApplyCandidate? curGoal curInfo lem true extraArg? usingStxs
            peeledVars wrapMono then
          matched? := some rem
          hitBounded := true
          break
      if hitBounded then break
      if let some rem ← tryMemoizeConsMap? curGoal curInfo usingStxs peeledVars then
        matched? := some rem
        break
      if let some rem ← tryZeroViaExactROEq? curGoal curInfo extraArg? usingStxs peeledVars then
        matched? := some rem
        break
    match ← peelOneSharedBind? curGoal curInfo with
    | some (gNext, infoNext, xVar, memVar) =>
      curGoal := gNext
      curInfo := infoNext
      peeledVars := peeledVars.push xVar |>.push memVar
    | none => break
  match matched? with
  | some newGoals => setGoals (newGoals ++ siblingGoals)
  | none =>
    saved.restore
    let origTy ← instantiateMVars (← mainGoal.getType)
    throwError "ro_reprogram: could not match a lazy random-oracle commutation or reprogramming \
      rule in goal{indentExpr origTy}"

elab_rules : tactic
  | `(tactic| ro_reprogram $[$arg?]?) =>
    runROReprogram (arg?.map (·.raw)) none
  | `(tactic| ro_reprogram $[$arg?]? using $uStx) =>
    runROReprogram (arg?.map (·.raw)) (some uStx)

end Cslib.Tactic.GameHop.ROReprogram

end
