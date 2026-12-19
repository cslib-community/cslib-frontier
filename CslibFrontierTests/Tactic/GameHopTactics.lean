/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of the until_bad, ro_reprogram, and hybrid_step tactics)

import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.GameHop.UntilBad

/-!
# Tactic behavior tests for `until_bad`, `ro_reprogram`, and `hybrid_step`

Focused tactic regression suite covering syntax variants, prefix alignment, symmetry and coercion
dispatch, metavariable interoperability with `game_trans` and `peel_binds`, sibling-goal
preservation, concrete game hops, and negative `#guard_msgs` diagnostics.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.GameHopTactics

open Cslib Cslib.Crypto Cslib.Interactive Cslib.OracleComp Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal

/-! ### `until_bad` tactic behavior and diagnostics -/

section UntilBadTests

/-- Concrete 1-bit collision-flagged stateful oracle (`withBadFlag`): real oracle returns the query
when `q = secret` while the ideal oracle returns `false`, setting the bad flag on `q = secret`. -/
private noncomputable def flagOracleReal (secret : Bool) (q : Bool) (_ : Unit) :
    PMF (Bool × (Unit × Bool)) :=
  PMF.pure (if q = secret then q else false, ((), q == secret))

private noncomputable def flagOracleIdeal (secret : Bool) (q : Bool) (_ : Unit) :
    PMF (Bool × (Unit × Bool)) :=
  PMF.pure (false, ((), q == secret))

/-- Explicit `until_bad FlagBad` on a concrete `withBadFlag` `ProbOracleComp` hop, leaving the clean
`OracleComp.IdenticalUntilBad` subgoal without `Sum.inl` boilerplate. -/
example (secret : Bool) (prog : ProbOracleComp (fun _ : Bool => Bool) Bool) :
    (Game.advantage
      ((ProbOracleComp.runWith (withBadFlag (flagOracleReal secret)) prog ((), false)).map Prod.fst)
      ((ProbOracleComp.runWith (withBadFlag (flagOracleIdeal secret)) prog
        ((), false)).map Prod.fst) : ℝ) ≤
      Pr[ProbOracleComp.runWith (withBadFlag (flagOracleReal secret)) prog ((), false),
        {x | FlagBad x.2}] := by
  until_bad FlagBad
  refine OracleComp.identicalUntilBad_withBadFlag _ _ fun q _ a s' => ?_
  by_cases hq : q = secret
  · simp [flagOracleReal, flagOracleIdeal, hq]
  · simp [flagOracleReal, flagOracleIdeal, hq]

-- Shared key-generation `PMF.bind` prefix peeling + automatic `OracleComp.IdenticalUntilBad` →
-- `ProbOracleComp.IdenticalUntilBad` lift + symmetry + `using [hiub, hB]` + sibling-goal safety.
set_option linter.style.multiGoal false in
example {Key Query State α : Type} {spec : Query → Type}
    (keygen : PMF Key)
    (h₁ h₂ : Key → (q : Query) → StateT State PMF (spec q))
    (bad : State → Prop)
    (hiub : ∀ k, OracleComp.IdenticalUntilBad (h₂ k) (h₁ k) bad)
    (prog : ProbOracleComp spec α) (s : State) (next : Key → α × State → Game)
    (B : ℝ≥0) (hB : ∀ k ∈ keygen.support,
      Pr[ProbOracleComp.runWith (h₂ k) prog s, {x | bad x.2}] ≤ (B : ℝ)) :
    Game.advantage
      (keygen.bind fun k => (ProbOracleComp.runWith (h₁ k) prog s).bind (next k))
      (keygen.bind fun k => (ProbOracleComp.runWith (h₂ k) prog s).bind (next k)) ≤ B ∧
      Nonempty ℕ := by
  constructor
  until_bad using [hiub, hB]
  exact ⟨0⟩

/-- `until_bad` coerces `α → Bool` bad predicates to `Set α`, normalizes `DecidablePred` `Pr[decide
<$> μ]`, handles reversed agreement hypotheses, and reduces `Game.succProbability` add-form. -/
example (μ : PMF (Fin 4)) (f g : Fin 4 → Game)
    (hagree : ∀ a ∈ μ.support, a ∉ ({0} : Set (Fin 4)) → g a = f a) :
    (Game.succProbability (μ.bind f) : ℝ) ≤
      (Game.succProbability (μ.bind g) : ℝ) +
        Pr[(fun a : Fin 4 => decide (a ∈ ({0} : Set (Fin 4)))) <$> μ] := by
  until_bad ({0} : Set (Fin 4)) using hagree

example {α β : Type} (μ : PMF α) (f g : α → PMF β) (isBad : α → Bool) (B : ℝ≥0∞)
    (hagree : ∀ a ∈ μ.support, isBad a ≠ true → f a = g a)
    (hB : μ.toOuterMeasure {a | isBad a = true} ≤ B) :
    CloseTo (μ.bind f) (μ.bind g) B := by
  until_bad isBad using [hagree, hB]

/-- Reversed-orientation stateless-oracle hop (`Game.runStatelessOracle`) with `until_bad isBad
using [hq, hagree, hbad]`. -/
example {T α : Type} (μ : PMF T) (o₁ : T → List Bool → List Bool) (o₂ : List Bool → List Bool)
    (isBad : T → List Bool → Bool) (next : T → α → Game) {Q : ℕ} {δ : ℝ≥0}
    {prog : FunctionOracleComp Unit α} (hq : prog.IsQueryBounded Q)
    (hagree : ∀ τ req, isBad τ req = false → o₁ τ req = o₂ req)
    (hbad : ∀ req, Pr[μ.map fun τ => isBad τ req] ≤ (δ : ℝ)) :
    Game.advantage
      (μ.bind fun τ => Game.runStatelessOracle o₂ prog (next τ))
      (μ.bind fun τ => Game.runStatelessOracle (o₁ τ) prog (next τ)) ≤ (Q : ℝ≥0) * δ := by
  until_bad isBad using [hq, hagree, hbad]

/-- Regression: reversed `using [hB, hagree]` after `PMF.bind` peeling must skip mismatched goals
instead of assigning an ill-typed term, and partial `using hB` on peeled `ProbOracleComp.runWith`
must leave the clean `IdenticalUntilBad` subgoal. -/
example {Key α : Type} (keygen : PMF Key) (μ : Key → PMF α) (f g : Key → α → Game)
    (bad : Key → Set α) (B : ℝ)
    (hagree : ∀ k ∈ keygen.support, ∀ a ∈ (μ k).support, a ∉ bad k → f k a = g k a)
    (hB : ∀ k ∈ keygen.support, Pr[μ k, bad k] ≤ B) :
    (Game.advantage
      (keygen.bind fun k => (μ k).bind (f k))
      (keygen.bind fun k => (μ k).bind (g k)) : ℝ) ≤ B := by
  until_bad (bad k) using [hB, hagree]

example {Key Query State α : Type} {spec : Query → Type}
    (keygen : PMF Key)
    (h₁ h₂ : Key → (q : Query) → StateT State PMF (spec q))
    (bad : State → Prop)
    (hiub : ∀ k, OracleComp.IdenticalUntilBad (h₁ k) (h₂ k) bad)
    (prog : ProbOracleComp spec α) (s : State) (next : Key → α × State → Game)
    (B : ℝ≥0) (hB : ∀ k ∈ keygen.support,
      Pr[ProbOracleComp.runWith (h₁ k) prog s, {x | bad x.2}] ≤ (B : ℝ)) :
    Game.advantage
      (keygen.bind fun k => (ProbOracleComp.runWith (h₁ k) prog s).bind (next k))
      (keygen.bind fun k => (ProbOracleComp.runWith (h₂ k) prog s).bind (next k)) ≤ B := by
  until_bad bad using hB
  exact hiub k

/-- Regression: an explicit `bad₁` is not silently overridden by a `using` proof mentioning a
different bad predicate `bad₂`. -/
example {Query State α : Type} {spec : Query → Type}
    {h₁ h₂ : (q : Query) → StateT State PMF (spec q)} {bad₁ bad₂ : State → Prop}
    (hiub₁ : OracleComp.IdenticalUntilBad h₁ h₂ bad₁)
    (_hiub₂ : OracleComp.IdenticalUntilBad h₁ h₂ bad₂)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Game.advantage
      ((ProbOracleComp.runWith h₁ prog s).bind next)
      ((ProbOracleComp.runWith h₂ prog s).bind next) : ℝ) ≤
      Pr[ProbOracleComp.runWith h₁ prog s, {x | bad₁ x.2}] := by
  until_bad bad₁ using _hiub₂
  exact hiub₁

/--
error: until_bad: expected a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  until_bad

/--
error: until_bad: could not align an identical-until-bad hop in goal
  g₀.advantage g₁ ≤ 1
Expected stateful `OracleComp.interpret` / `ProbOracleComp.runWith` runs, a `Game.runStatelessOracle` mixture, or a `PMF.bind` mixture with a bad event `bad`.
-/
#guard_msgs in
example (g₀ g₁ : Game) : Game.advantage g₀ g₁ ≤ 1 := by
  until_bad

end UntilBadTests

/-! ### `ro_reprogram` tactic behavior and diagnostics -/

section ROReprogramTests

/-- Outer shared-prefix peeling + reversed `answerList` / `answer` commutation + unrelated cache
update commuting via `using hne`. -/
example (μ : PMF Bool) (qs : Bool → List (Fin 3)) (q : Bool → Fin 3)
    (cache : Cache (fun _ : Fin 3 => Bool))
    (k : Bool → Bool → Cache (fun _ : Fin 3 => Bool) → PMF Bool) :
    let dist := fun _ : Fin 3 => PMF.uniformOfFintype Bool
    (μ.bind fun a => (answer dist (q a) cache).bind fun p =>
      (answerList dist (qs a) p.2).bind fun c₂ => k a p.1 c₂) =
    (μ.bind fun a => (answerList dist (qs a) cache).bind fun c₁ =>
      (answer dist (q a) c₁).bind fun p => k a p.1 p.2) := by
  intro dist
  ro_reprogram

example (w : Bool) (cache : Cache (fun _ : Fin 3 => Bool))
    (k : Bool × Cache (fun _ : Fin 3 => Bool) → PMF Bool) :
    let dist := fun _ : Fin 3 => PMF.uniformOfFintype Bool
    (answer dist 0 (Function.update cache 1 (some w))).bind k =
      (answer dist 0 cache).bind fun p => k (p.1, Function.update p.2 1 (some w)) := by
  intro dist
  ro_reprogram using (by decide : (0 : Fin 3) ≠ 1)

/-- Closing an `advantage ≤ 0` goal via exact eager/lazy RO equivalence (`tryZeroViaExactROEq?`),
plus unused `memoize` prefix discard. -/
example (prog : ProbOracleComp (fun _ : Fin 2 => Bool) Bool) :
    let dist := fun _ : Fin 2 => PMF.uniformOfFintype Bool
    Game.advantage
      ((ProbOracleComp.runWith (memoize dist) prog []).map Prod.fst)
      (do
        let table ← PMF.pi dist
        OracleComp.interpret
          (sumHandler ProbComp.unifOracle (fun q => PMF.pure (table q))) prog) ≤ 0 := by
  intro dist
  ro_reprogram

example (prefixProg prog : ProbOracleComp (fun _ : Fin 2 => Bool) Bool) (c : List (Fin 2 × Bool)) :
    let dist := fun _ : Fin 2 => PMF.uniformOfFintype Bool
    ((ProbOracleComp.runWith (memoize dist) prefixProg c).bind fun r =>
      (ProbOracleComp.runWith (memoize dist) prog r.2).map Prod.fst) =
    (ProbOracleComp.runWith (memoize dist) prog c).map Prod.fst := by
  intro dist
  ro_reprogram

/-- Bounded-hit single-point `answer` reprogramming (reversed, `ℝ≥0` `using hB`) and prepended
`memoize` cache entry under a postprocessing map `fun out => (tag, out.1)`. -/
example (prog : ProbOracleComp (fun _ : Fin 4 => Bool) Bool) (point : Fin 4) (key : Bool)
    (B : ℝ≥0)
    (hB : Pr[ProbOracleComp.runWith (answer fun _ => PMF.uniformOfFintype Bool) prog fun _ => none,
      {r | r.2 point ≠ none}] ≤ (B : ℝ)) :
    Game.advantage
      ((ProbOracleComp.runWith (answer fun _ => PMF.uniformOfFintype Bool) prog
        (Function.update (fun _ => none) point (some key))).map Prod.fst)
      ((ProbOracleComp.runWith (answer fun _ => PMF.uniformOfFintype Bool) prog
        fun _ => none).map Prod.fst) ≤ B := by
  ro_reprogram using hB

example (tag : Bool) (target : Fin 4) (val : Bool)
    (prog : OracleComp (fun _ : Fin 4 => Bool) Bool) (cache : List (Fin 4 × Bool)) (B : ℝ≥0∞)
    (hB : ((OracleComp.interpret
        (OracleComp.withTranscript (memoize fun _ => PMF.uniformOfFintype Bool)) prog).run
        (cache, [])).toOuterMeasure {(_, _, trace) | ∃ entry ∈ trace, entry.1 = target} ≤ B) :
    CloseTo
      (((OracleComp.interpret (memoize fun _ => PMF.uniformOfFintype Bool) prog).run
        ((target, val) :: cache)).map fun out => (tag, out.1))
      (((OracleComp.interpret (memoize fun _ => PMF.uniformOfFintype Bool) prog).run
        cache).map fun out => (tag, out.1)) B := by
  ro_reprogram using hB

/-- Hidden-set hitting (`ro_reprogram S using [hagree, hhit, hq]`, reversed orientation) and
adaptive `lazyProgramHandler` vs `overwriteProgramHandler` (`choose 2` reversed + rectangular
`Pr[...]` min-entropy dispatch) + rejected-trial erasure. -/
example {Query Value β : Type} [DecidableEq Query] (dist : Query → PMF Value) (μ : PMF β)
    (base₁ : β → Cache (fun _ : Query => Value)) (base₂ : Cache (fun _ : Query => Value))
    (S : β → Set Query) {ε : ℝ≥0} {qMax : ℕ}
    (prog : ProbOracleComp (fun _ : Query => Value) Bool)
    (hagree : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₂ q)
    (hhit : ∀ q, Pr[μ, {a | q ∈ S a}] ≤ (ε : ℝ))
    (hq : prog.IsQueryBounded qMax) :
    Game.advantage
      ((ProbOracleComp.runWith (answer dist) prog base₂).map Prod.fst)
      (μ.bind fun a => (ProbOracleComp.runWith (answer dist) prog (base₁ a)).map Prod.fst) ≤
      (qMax : ℝ≥0) * ε := by
  ro_reprogram S using [hagree, hhit, hq]

example {Req Query Digest Log α : Type} {Reply : Req → Type} {Coins : Req → Type}
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q, ((samplePre req).map (point req)) q ≤ (δ : ℝ≥0∞))
    {prog : OracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Game.advantage
      (((OracleComp.interpret (overwriteProgramHandler dist active inactive samplePre point finish)
        prog).run (cache, log)).bind next)
      (((OracleComp.interpret (lazyProgramHandler dist active inactive samplePre point finish)
        prog).run (cache, log)).bind next) ≤
      (q_S * cache.length + q_S * q_H + q_S.choose 2 : ℕ) * δ := by
  ro_reprogram using [hminEnt, hqS, hqH]

example {Req Query Digest Log α : Type} {Reply : Req → Type} {Coins : Req → Type}
    [BEq Query] [LawfulBEq Query]
    (dist : PMF Digest) (active : Req → Bool)
    (inactive : (req : Req) → active req = false → Log → PMF (Reply req × Log))
    (samplePre : (req : Req) → PMF (Coins req))
    (point : (req : Req) → Coins req → Query)
    (finish : (req : Req) → Coins req → Digest → Log → Reply req × Log)
    {δ : ℝ≥0}
    (hminEnt : ∀ req, active req = true → ∀ q,
      Pr[(samplePre req).map (point req), {q}] ≤ (δ : ℝ))
    {prog : ProbOracleComp (Reply ⊕ₒ fun _ : Query => Digest) α} {q_S q_H : ℕ}
    (hqS : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) prog q_S)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) prog q_H)
    (cache : List (Query × Digest)) (log : Log)
    (next : α × (List (Query × Digest) × Log) → Game) :
    Game.advantage
      ((ProbOracleComp.runWith
        (lazyProgramHandler dist active inactive samplePre point finish) prog (cache, log)).bind
          next)
      ((ProbOracleComp.runWith
        (overwriteProgramHandler dist active inactive samplePre point finish) prog
          (cache, log)).bind next) ≤
      ((q_S * (cache.length + q_S + q_H) : ℕ) : ℝ≥0) * δ := by
  ro_reprogram using [hminEnt, hqS, hqH]

example {Msg Key Value Out Ω : Type} [BEq Key] [LawfulBEq Key]
    (μ : PMF Ω) (point : Msg → Ω → Key) (digest : Ω → Value) (reply : Msg → Ω → Option Out)
    {prog : OracleComp ((fun _ : Msg => Option Out) ⊕ₒ (fun _ : Key => Value)) Bool} {T H : ℕ}
    (hs : IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog T)
    (hh : IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog H)
    {δ : ℝ≥0} (hδ : ∀ m k, Pr[μ.map (point m), {k}] ≤ (δ : ℝ)) (st : List (Key × Value)) :
    Game.advantage
      (((OracleComp.interpret (m := StateT (List (Key × Value)) PMF) (fun q s =>
        μ.map fun x => programmedTrialStep true point digest reply q x s) prog).run st).map
        Prod.fst)
      (((OracleComp.interpret (m := StateT (List (Key × Value)) PMF) (fun q s =>
        μ.map fun x => programmedTrialStep false point digest reply q x s) prog).run st).map
        Prod.fst) ≤ (T : ℝ≥0) * ((H : ℝ≥0) * δ) := by
  ro_reprogram using [hs, hh, hδ]

/-- Regression: reversed/unrelated `using [hwrong, hne]` after `PMF.bind` peeling must reject
`hwrong` cleanly instead of assigning it to the side condition `q k ≠ target k`. -/
example {Key : Type} (keygen : PMF Key) (q target : Key → Fin 3) (w : Key → Bool)
    (cache : Cache (fun _ : Fin 3 => Bool))
    (k : Key → Bool × Cache (fun _ : Fin 3 => Bool) → PMF Bool)
    (_hwrong : ∀ _ : Key, True) (hne : ∀ key, q key ≠ target key) :
    let dist := fun _ : Fin 3 => PMF.uniformOfFintype Bool
    (keygen.bind fun key =>
      (answer dist (q key) (Function.update cache (target key) (some (w key)))).bind (k key)) =
    (keygen.bind fun key =>
      (answer dist (q key) cache).bind fun p =>
        k key (p.1, Function.update p.2 (target key) (some (w key)))) := by
  intro dist
  ro_reprogram using [_hwrong, hne]

/--
error: ro_reprogram: expected a `PMF` equality, `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  ro_reprogram

/--
error: ro_reprogram: could not match a lazy random-oracle commutation or reprogramming rule in goal
  g₀.advantage g₁ ≤ 1
-/
#guard_msgs in
example (g₀ g₁ : Game) : Game.advantage g₀ g₁ ≤ 1 := by
  ro_reprogram

end ROReprogramTests

/-! ### `hybrid_step` tactic behavior and diagnostics -/

section HybridStepTests

/-- Reversed endpoints + reversed summands (`Fin q` and `Finset.range q` in `ℝ≥0` and `ℝ`), plus
`Fin (q + 1)` indexing and `Game.advantage_hybrid_average`. -/
example (H : ℕ → Game) (q : ℕ) :
    Game.advantage (H q) (H 0) ≤ ∑ i : Fin q, Game.advantage (H (i.val + 1)) (H i.val) := by
  hybrid_step

example (H : ℕ → Game) (q : ℕ) :
    (Game.advantage (H 0) (H q) : ℝ) ≤
      ∑ i ∈ Finset.range q, (Game.advantage (H (i + 1)) (H i) : ℝ) := by
  hybrid_step

example {q : ℕ} (H : Fin (q + 1) → Game) :
    (Game.advantage (H 0) (H (Fin.last q)) : ℝ) ≤
      ∑ i : Fin q, (Game.advantage (H i.castSucc) (H i.succ) : ℝ) := by
  hybrid_step H

example (H : ℕ → Game) (q : ℕ) [NeZero q] :
    Game.advantage (H 0) (H q) ≤ (q : ℝ≥0) *
      Game.advantage
        ((PMF.uniformOfFintype (Fin q)).bind
          (fun i => if i.val < q then H i.val else PMF.pure false))
        ((PMF.uniformOfFintype (Fin q)).bind
          (fun i => if i.val < q then H (i.val + 1) else PMF.pure false)) := by
  hybrid_step

/-- Swapped `ε * q` bound with reversed `∀ i < q` step proof, `ℝ≥0 → ℝ` coercion on `using`,
`Game.hybridFamily` auto-endpoint simplification, explicit `hybrid_step H, q using [hstep, hB]`,
and `CloseTo` reversed-step hybrid. -/
example (H : ℕ → Game) (q : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i < q, Game.advantage (H (i + 1)) (H i) ≤ ε) :
    (Game.advantage (H 0) (H q) : ℝ) ≤ (ε : ℝ) * (q : ℝ) := by
  hybrid_step using hstep

example {R : Type} {m : ℕ} (run : (Fin m → PMF R) → Game) (d₁ d₂ : PMF R) (ε : ℝ≥0)
    (hstep : ∀ i : Fin m,
      Game.advantage
        (run (Game.hybridFamily (fun _ => d₁) (fun _ => d₂) i.val))
        (run (Game.hybridFamily (fun _ => d₁) (fun _ => d₂) (i.val + 1))) ≤ ε) :
    Game.advantage (run (fun _ => d₁)) (run (fun _ => d₂)) ≤ (m : ℝ≥0) * ε := by
  hybrid_step (fun k => run (Game.hybridFamily (fun _ => d₁) (fun _ => d₂) k)) using hstep

example (G₀ G₁ : Game) (H : ℕ → Game) (q : ℕ) (ε B : ℝ≥0)
    (h0 : G₀ = H 0) (hq : G₁ = H q)
    (hstep : ∀ i : Fin q, Game.advantage (H i.val) (H (i.val + 1)) ≤ ε)
    (hB : (q : ℝ≥0) * ε ≤ B) :
    Game.advantage G₀ G₁ ≤ B := by
  hybrid_step H, q using [hstep, hB]
  · exact h0
  · exact hq

example {α : Type} (H : ℕ → PMF α) (q : ℕ) (f : Fin q → ℝ≥0∞)
    (hstep : ∀ i : Fin q, CloseTo (H (i.val + 1)) (H i.val) (f i)) :
    CloseTo (H 0) (H q) (∑ i : Fin q, f i) := by
  hybrid_step using hstep

/-- Regression: `Fin (q + 1) → Game` with `using hB` discharges the trailing sum bound, and
`hybrid_step using hstep` rejects an `i`-dependent `f i` against an outer metavariable `?ε`
without creating an ill-typed assignment. -/
example {q : ℕ} (H : Fin (q + 1) → Game) (B : ℝ≥0)
    (hB : ∑ i : Fin q, Game.advantage (H i.castSucc) (H i.succ) ≤ B) :
    Game.advantage (H 0) (H (Fin.last q)) ≤ B := by
  hybrid_step H using hB

example (H : ℕ → Game) (q : ℕ) (f : Fin q → ℝ≥0) (M : ℝ≥0)
    (hstep : ∀ i : Fin q, Game.advantage (H i.val) (H (i.val + 1)) ≤ f i)
    (hmax : ∀ i : Fin q, f i ≤ M) :
    ∃ ε : ℝ≥0, Game.advantage (H 0) (H q) ≤ (q : ℝ≥0) * ε := by
  apply Exists.intro
  · hybrid_step using hstep
    intro i
    exact (hstep i).trans (hmax i)

/--
error: hybrid_step: expected a `Fin (q + 1) → ...` family, got
  Fin (q + 2) → Game
-/
#guard_msgs in
example {q : ℕ} (H : Fin (q + 2) → Game) (B : ℝ≥0) :
    Game.advantage (H 0) (H (Fin.last (q + 1))) ≤ B := by
  hybrid_step H

/--
error: hybrid_step: could not infer hybrid family `H`; supply it via `hybrid_step H`
-/
#guard_msgs in
example (g₀ g₁ : Game) (B : ℝ≥0) : Game.advantage g₀ g₁ ≤ B := by
  hybrid_step

/--
error: hybrid_step: expected a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  hybrid_step

end HybridStepTests

/-! ### Combined end-to-end multi-hop proof (`game_trans` + `peel_binds` + `ro_reprogram` +
`until_bad` + `hybrid_step`) -/

section CombinedMultiHop

/-- End-to-end 4-hop security proof composing `game_trans`, `peel_binds`, `ro_reprogram`,
`until_bad`, and `hybrid_step` across `?ε_i` hop metavariables in a single real-valued bound. -/
example {Key Query Value State α : Type} [DecidableEq Query]
    (keygen : PMF Key)
    (law : PMF Value)
    (roProg : ProbOracleComp (fun _ : Query => Value) Bool)
    (point : Query) (keyVal : Value)
    (h₁ h₂ : Key → (q : Query) → StateT State PMF Value)
    (badState : State → Prop)
    (hiub : ∀ k, OracleComp.IdenticalUntilBad (h₁ k) (h₂ k) badState)
    (stateProg : ProbOracleComp (fun _ : Query => Value) α) (s₀ : State)
    (next : Key → α × State → Game)
    (H : ℕ → Game) (q : ℕ) (fHyb : Fin q → ℝ≥0)
    (hStep : ∀ i : Fin q, Game.advantage (H i.val) (H (i.val + 1)) ≤ fHyb i)
    (hBridge1 :
      ((ProbOracleComp.runWith (answer fun _ => law) roProg fun _ => none).map Prod.fst) =
      (keygen.bind fun k => (ProbOracleComp.runWith (h₁ k) stateProg s₀).bind (next k)))
    (hBridge2 :
      (keygen.bind fun k => (ProbOracleComp.runWith (h₂ k) stateProg s₀).bind (next k)) = H 0)
    (badKey : Set Key) (tailReal tailIdeal : Key → Game)
    (hBridge3 : H q = keygen.bind tailReal)
    (hTailAgree : ∀ k ∈ keygen.support, k ∉ badKey → tailReal k = tailIdeal k)
    (εBad : ℝ)
    (hBadState : ∀ k ∈ keygen.support,
      Pr[ProbOracleComp.runWith (h₁ k) stateProg s₀, {x | badState x.2}] ≤ εBad) :
    (Game.advantage
      ((ProbOracleComp.runWith (answer fun _ => law) roProg
        (Function.update (fun _ => none) point (some keyVal))).map Prod.fst)
      (keygen.bind tailIdeal) : ℝ) ≤
      Pr[ProbOracleComp.runWith (answer fun _ => law) roProg fun _ => none,
        {r | r.2 point ≠ none}] +
      εBad + (∑ i : Fin q, (fHyb i : ℝ)) + Pr[keygen, badKey] := by
  let G₁ := (ProbOracleComp.runWith (answer fun _ => law) roProg fun _ => none).map Prod.fst
  let G₂ := keygen.bind fun k => (ProbOracleComp.runWith (h₂ k) stateProg s₀).bind (next k)
  let G₃ := H q
  game_trans [G₁, G₂, G₃]
  · -- Hop 0: single-point lazy RO reprogramming
    ro_reprogram
  · -- Hop 1: `peel_binds` + stateful `ProbOracleComp` identical-until-bad
    dsimp only [G₁, G₂]
    rewrite [hBridge1]
    peel_binds k
    until_bad using [hiub k, hBadState k k_mem]
  · -- Hop 2: `q`-step hybrid telescoping synthesizing per-step sum into `?ε_2`
    dsimp only [G₂, G₃]
    rewrite [hBridge2]
    hybrid_step H, q using fun i => NNReal.coe_le_coe.mpr (hStep i)
  · -- Hop 3: mixture agreeing outside `badKey`
    dsimp only [G₃]
    rewrite [hBridge3]
    until_bad using hTailAgree
  · -- Trailing arithmetic bound
    exact le_rfl

end CombinedMultiHop

end CslibFrontierTests.Tactic.GameHopTactics
