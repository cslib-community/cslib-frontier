/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Game.CloseTo -- shake: keep
public import CslibFrontier.Crypto.Game.Order -- shake: keep
public import CslibFrontier.Crypto.Game.UntilBad
public import CslibFrontier.Probability.PMF.Bind -- shake: keep
public meta import Lean.Elab.Tactic

/-!
# Core lemmas and goal classification for `game_trans` and `peel_binds`

Object-level bridge lemmas for `ℝ`-valued `Game.advantage`, `Game.succProbability`, `CloseTo`,
and `Game.runStatelessOracle`, together with shared metaprogramming primitives (`expandGameAbbrevs`,
`HopMode`, `ParsedHopGoal`, `matchHopEndpoints`, `prepareGameTransGoal`) independent of
`BindChain`.

## Main results

* `Cslib.Crypto.Game.coe_advantage_triangle_add`: real-valued triangle step combining two hop
  bounds.
* `Cslib.Crypto.Game.succProbability_le_of_advantage_pure_false_le`,
  `Cslib.Crypto.Game.coe_succProbability_le_of_advantage_pure_false_le`: bridge lemmas reducing
  one-sided `Game.succProbability` bounds to `Game.advantage · (PMF.pure false)`.
* `Cslib.Crypto.Game.coe_advantage_bind_le_of_support`,
  `Cslib.Crypto.Game.coe_advantage_runStatelessOracle_le_of_support`,
  `Cslib.Crypto.Game.closeTo_runStatelessOracle`,
  `Cslib.Crypto.Game.runStatelessOracle_congr_on_support`,
  `Cslib.Crypto.Game.runStatelessOracle_comm`: support-restricted and commutation bridge lemmas for
  `ℝ`-valued `Game.advantage`, `CloseTo`, and `Game.runStatelessOracle`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Combine two real-valued game-hop bounds across an intermediate game. -/
theorem coe_advantage_triangle_add (g₀ g₁ g₂ : Game) {ε₁ ε₂ : ℝ}
    (h₁ : (advantage g₀ g₁ : ℝ) ≤ ε₁) (h₂ : (advantage g₁ g₂ : ℝ) ≤ ε₂) :
    (advantage g₀ g₂ : ℝ) ≤ ε₁ + ε₂ := by
  have htri := NNReal.coe_le_coe.mpr (advantage_triangle g₀ g₁ g₂)
  rw [NNReal.coe_add] at htri
  exact htri.trans (add_le_add h₁ h₂)

/-- Bounding `advantage g₀ (PMF.pure false) ≤ B` bounds `succProbability g₀ ≤ B`. -/
theorem succProbability_le_of_advantage_pure_false_le {g₀ : Game} {B : ℝ≥0}
    (h : advantage g₀ (PMF.pure false) ≤ B) :
    succProbability g₀ ≤ B :=
  (advantage_pure_false g₀) ▸ h

/-- Real-valued version of `succProbability_le_of_advantage_pure_false_le`. -/
theorem coe_succProbability_le_of_advantage_pure_false_le {g₀ : Game} {B : ℝ}
    (h : (advantage g₀ (PMF.pure false) : ℝ) ≤ B) :
    (succProbability g₀ : ℝ) ≤ B :=
  (congrArg NNReal.toReal (advantage_pure_false g₀)) ▸ h

/-- Support-restricted real-valued `PMF.bind` advantage bound. -/
theorem coe_advantage_bind_le_of_support {α : Type*} (μ : PMF α) (game1 game2 : α → Game)
    {ε : ℝ} (h : ∀ a ∈ μ.support, (advantage (game1 a) (game2 a) : ℝ) ≤ ε) :
    (advantage (μ.bind game1) (μ.bind game2) : ℝ) ≤ ε := by
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  let ε' : ℝ≥0 := ⟨ε, (NNReal.coe_nonneg _).trans (h a₀ ha₀)⟩
  exact NNReal.coe_le_coe.mpr
    (advantage_bind_le_of_support μ game1 game2 (ε := ε') fun a ha => h a ha)

/-- Support-restricted real-valued continuation bound for `runStatelessOracle`. -/
theorem coe_advantage_runStatelessOracle_le_of_support {α : Type}
    (o : List Bool → List Bool) (prog : FunctionOracleComp Unit α)
    (next₁ next₂ : α → Game) {ε : ℝ}
    (h : ∀ out ∈ (ProbComp.eval
      ((prog.runState fun req (s : Unit) => pure (o req.2, s)).run ())).support,
      (advantage (next₁ out.1) (next₂ out.1) : ℝ) ≤ ε) :
    (advantage (runStatelessOracle o prog next₁) (runStatelessOracle o prog next₂) : ℝ) ≤ ε :=
  coe_advantage_bind_le_of_support _ _ _ h

/-- Support-restricted `CloseTo` continuation bound for `runStatelessOracle`. -/
theorem closeTo_runStatelessOracle {α : Type}
    (o : List Bool → List Bool) (prog : FunctionOracleComp Unit α)
    (next₁ next₂ : α → Game) {ε : ℝ≥0∞}
    (h : ∀ out ∈ (ProbComp.eval
      ((prog.runState fun req (s : Unit) => pure (o req.2, s)).run ())).support,
      CloseTo (next₁ out.1) (next₂ out.1) ε) :
    CloseTo (runStatelessOracle o prog next₁) (runStatelessOracle o prog next₂) ε :=
  CloseTo.bind_right _ h

/-- Support-restricted continuation congruence for `runStatelessOracle`. -/
theorem runStatelessOracle_congr_on_support {α : Type}
    (o : List Bool → List Bool) (prog : FunctionOracleComp Unit α)
    (next₁ next₂ : α → Game)
    (h : ∀ out ∈ (ProbComp.eval
      ((prog.runState fun req (s : Unit) => pure (o req.2, s)).run ())).support,
      next₁ out.1 = next₂ out.1) :
    runStatelessOracle o prog next₁ = runStatelessOracle o prog next₂ :=
  Cslib.Probability.PMF.bind_congr_on_support _ _ _ h

/-- Commute two independent `runStatelessOracle` stages. -/
theorem runStatelessOracle_comm {α β : Type}
    (o₁ : List Bool → List Bool) (prog₁ : FunctionOracleComp Unit α)
    (o₂ : List Bool → List Bool) (prog₂ : FunctionOracleComp Unit β)
    (next : α → β → Game) :
    runStatelessOracle o₁ prog₁ (fun a => runStatelessOracle o₂ prog₂ (next a)) =
      runStatelessOracle o₂ prog₂ (fun b => runStatelessOracle o₁ prog₁ (fun a => next a b)) := by
  unfold runStatelessOracle
  exact PMF.bind_comm _ _ _

end Cslib.Crypto.Game

end

public meta section

namespace Cslib.Tactic.GameHop

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability

/-- Unfold reducible game/experiment advantage and success-probability abbreviations. -/
def expandGameAbbrevs (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``Cslib.Crypto.Encryption.advantage ||
    n == ``Cslib.Crypto.Experiment.advantage ||
    n == ``Cslib.Crypto.Experiment.succProbability

/-- Relation family handled by `game_trans`. -/
inductive HopMode where
  /-- `ℝ≥0`-valued `Game.advantage` inequality. -/
  | advNNReal
  /-- `ℝ`-valued `(Game.advantage : ℝ)` inequality. -/
  | advReal
  /-- `CloseTo` distance on `PMF α`. -/
  | closeTo (α : Expr)

/-- Parsed endpoints and error bound of a `game_trans` goal. -/
structure ParsedHopGoal where
  /-- Relation family (`advNNReal`, `advReal`, or `closeTo`). -/
  mode : HopMode
  /-- Starting game or distribution. -/
  start : Expr
  /-- Target game or distribution. -/
  stop : Expr
  /-- Upper bound expression. -/
  bound : Expr
  /-- Whether the original goal required an initial conversion (such as `Encryption.advantage`
  unfolding or `Game.succProbability` reduction) to reach `(mode, start, stop, bound)`. -/
  converted : Bool

/-- Type of intermediate items (`Game` or `PMF α`) for `m`. -/
def HopMode.itemType (m : HopMode) : MetaM Expr :=
  match m with
  | .advNNReal | .advReal => return mkConst ``Game
  | .closeTo α => mkAppM ``PMF #[α]

/-- Type of error bounds (`ℝ≥0`, `ℝ`, or `ℝ≥0∞`) for `m`. -/
def HopMode.boundType (m : HopMode) : Expr :=
  match m with
  | .advNNReal => mkConst ``NNReal
  | .advReal => mkConst ``Real
  | .closeTo _ => mkConst ``ENNReal

/-- Construct the hop proposition between `a` and `b` with bound `ε`. -/
def HopMode.mkHopProp (m : HopMode) (a b ε : Expr) : MetaM Expr := do
  match m with
  | .advNNReal =>
    let adv ← mkAppM ``Game.advantage #[a, b]
    mkAppM ``LE.le #[adv, ε]
  | .advReal =>
    let adv ← mkAppM ``Game.advantage #[a, b]
    let coeAdv := mkApp (mkConst ``NNReal.toReal) adv
    mkAppM ``LE.le #[coeAdv, ε]
  | .closeTo α =>
    mkAppOptM ``CloseTo #[some α, some a, some b, some ε]

/-- Check `isDefEq x targetA` and `isDefEq y targetB` at `.instances` transparency (unfolding
`abbrev` and `let`, never `def` games), restoring state on mismatch. -/
def matchHopEndpoints (x y targetA targetB : Expr) : MetaM Bool := do
  let saved ← saveState
  let ok ← withReducibleAndInstances (isDefEq x targetA <&&> isDefEq y targetB)
  unless ok do saved.restore
  return ok

/-- Extract `g` from `Game.succProbability g` (`isReal = false`) or
`(Game.succProbability g : ℝ)` (`isReal = true`). -/
private def unwrapSuccProb? (isReal : Bool) (e : Expr) : Option Expr :=
  let c := e.cleanupAnnotations
  if isReal then
    if c.isAppOfArity ``NNReal.toReal 1 then
      let inner := c.getAppArgs[0]!.cleanupAnnotations
      if inner.isAppOfArity ``Game.succProbability 1 then some inner.getAppArgs[0]! else none
    else none
  else
    if c.isAppOfArity ``Game.succProbability 1 then some c.getAppArgs[0]! else none

/-- Reduce a `Game.succProbability g₀ ≤ rhsLe` (or `ℝ`-coerced) goal to a `Game.advantage` goal. -/
private def reduceSuccProbGoal (curGoal : MVarId) (p : Expr) (args : Array Expr)
    (lhsLe rhsLe g₀ : Expr) (isReal : Bool) : MetaM (MVarId × ParsedHopGoal) := do
  let mode := if isReal then HopMode.advReal else HopMode.advNNReal
  let label := if isReal then "`(succProbability : ℝ)`" else "`Game.succProbability`"
  let addThm := if isReal then ``Game.coe_succProbability_le_add_of_advantage_le
    else ``Game.succProbability_le_add_of_advantage_le
  let pureThm := if isReal then ``Game.coe_succProbability_le_of_advantage_pure_false_le
    else ``Game.succProbability_le_of_advantage_pure_false_le
  if rhsLe.isAppOfArity ``HAdd.hAdd 6 then
    let hargs := rhsLe.getAppArgs
    let s1 := hargs[4]!.cleanupAnnotations
    let s2 := hargs[5]!.cleanupAnnotations
    if let some g₁ := unwrapSuccProb? isReal s1 then
      let B := hargs[5]!
      let [g'] ← curGoal.apply (← mkAppOptM addThm #[some g₀, some g₁, some B])
        | throwError "game_trans: unexpected subgoals reducing {label}"
      return (g', { mode, start := g₀, stop := g₁, bound := B, converted := true })
    if let some g₁ := unwrapSuccProb? isReal s2 then
      let B := hargs[4]!
      let hComm ← mkAppM ``add_comm #[s2, B]
      let newRhs := (← inferType hComm).getAppArgs[1]!
      let hEq ← mkCongrArg (mkApp3 p.getAppFn args[0]! args[1]! lhsLe) (← mkEqSymm hComm)
      let gSwap ← curGoal.replaceTargetEq
        (mkApp4 p.getAppFn args[0]! args[1]! lhsLe newRhs) hEq
      let [g'] ← gSwap.apply (← mkAppOptM addThm #[some g₀, some g₁, some B])
        | throwError "game_trans: unexpected subgoals reducing {label}"
      return (g', { mode, start := g₀, stop := g₁, bound := B, converted := true })
  let [g'] ← curGoal.apply (← mkAppOptM pureThm #[some g₀, some rhsLe])
    | throwError "game_trans: unexpected subgoals reducing {label}"
  let advTerm := (← g'.getType).getAppArgs[2]!
  let pureFalse := if isReal then advTerm.getAppArgs[0]!.getAppArgs[1]! else advTerm.getAppArgs[1]!
  return (g', { mode, start := g₀, stop := pureFalse, bound := rhsLe, converted := true })

/-- Reduce `Encryption.advantage` or `Game.succProbability` goals to `(HopMode, start, stop, B)`
and return the transformed `MVarId`. -/
def prepareGameTransGoal (goal : MVarId) : MetaM (MVarId × ParsedHopGoal) :=
  goal.withContext do
    let orig ← instantiateMVars (← goal.getType)
    let unfolded ← GameHop.expandGameAbbrevs orig
    let mut curGoal := goal
    let mut converted := false
    if unfolded != orig then
      curGoal ← curGoal.replaceTargetDefEq unfolded
      converted := true
    let p := unfolded.cleanupAnnotations
    if p.isAppOfArity ``CloseTo 4 then
      let args := p.getAppArgs
      return (curGoal, {
        mode := .closeTo args[0]!
        start := args[1]!
        stop := args[2]!
        bound := args[3]!
        converted
      })
    if p.isAppOfArity ``LE.le 4 then
      let args := p.getAppArgs
      let lhsLe := args[2]!.cleanupAnnotations
      let rhsLe := args[3]!.cleanupAnnotations
      if lhsLe.isAppOfArity ``Game.advantage 2 then
        let aargs := lhsLe.getAppArgs
        return (curGoal, {
          mode := .advNNReal
          start := aargs[0]!
          stop := aargs[1]!
          bound := rhsLe
          converted
        })
      if lhsLe.isAppOfArity ``Game.succProbability 1 then
        return ← reduceSuccProbGoal curGoal p args lhsLe rhsLe lhsLe.getAppArgs[0]! false
      if lhsLe.isAppOfArity ``NNReal.toReal 1 then
        let inner := lhsLe.getAppArgs[0]!.cleanupAnnotations
        if inner.isAppOfArity ``Game.advantage 2 then
          let aargs := inner.getAppArgs
          return (curGoal, {
            mode := .advReal
            start := aargs[0]!
            stop := aargs[1]!
            bound := rhsLe
            converted
          })
        if inner.isAppOfArity ``Game.succProbability 1 then
          return ← reduceSuccProbGoal curGoal p args lhsLe rhsLe inner.getAppArgs[0]! true
    throwError "game_trans: expected a `Game.advantage`, `Encryption.advantage`, \
      `Game.succProbability`, or `CloseTo` goal{indentExpr orig}"

end Cslib.Tactic.GameHop

end
