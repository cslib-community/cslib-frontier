/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Tactic.GameHop.Core
public import CslibFrontier.Tactic.GameHop.PeelBinds
public meta import Lean.Elab.Tactic
public meta import CslibFrontier.Tactic.GameHop.HopMatch

/-!
# Tactics for cryptographic game hops and shared random draws

Cryptographic security proofs repeatedly step across explicit sequences of hybrid games and couple
shared leading `PMF.bind` (or `Game.runStatelessOracle`) stages while retaining support membership.
This module provides `game_trans` and re-exports `peel_binds` (`GameHop.PeelBinds`) together with
the object-level bridge lemmas (`GameHop.Core`):

* `game_trans`: split a distinguishing-advantage, success-probability, or `CloseTo` bound
  (including `Experiment.advantage` and `Experiment.succProbability`) across intermediate games or
  distributions — given explicitly, with `_` placeholders, or omitted altogether when inferred from
  `using [...]` hop proofs — with optional `using [...]` hop discharge handling symmetry
  (`Game.advantage_comm`, `CloseTo.symm`), equality (`Game.advantage_self`, `CloseTo.refl`), and
  `ℝ≥0 → ℝ` coercion.
* `peel_binds`: normalize visible monadic sampling chains and peel shared `PMF.bind` and
  `Game.runStatelessOracle` stages on `Game.advantage`, `Encryption.advantage`,
  `Experiment.advantage`, `CloseTo`, or `PMF` equality goals, introducing each draw `x` together
  with `x_mem : x ∈ μ.support`.

## Main definitions

* `game_trans`: chain game-hop bounds across explicit or `using`-inferred intermediate games or
  distributions.
* `peel_binds`: peel coupled leading `PMF.bind` and `Game.runStatelessOracle` stages with support
  hypotheses.
-/

public meta section

namespace Cslib.Tactic.GameHop

open Lean Meta Elab Tactic
open Cslib.Crypto Cslib.Probability

/-- Bracketed or comma-separated list of intermediate games or distributions for `game_trans`. -/
syntax gameTransMids := ("[" term,* "]") <|> (term,+)

/-- Bracketed list or single hop proof term for `game_trans ... using ...`. -/
syntax gameTransUsing := ("[" term,* "]") <|> term

/-- Step a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`,
`Game.succProbability`, `(Game.succProbability : ℝ)`, `Experiment.succProbability`, or `CloseTo`
goal across a sequence of intermediate games or distributions (given explicitly, with `_`
placeholders, or inferred from `using [...]` hop proofs):

* `game_trans [g₁, g₂, ...]` (or `game_trans g₁, g₂, ...`) creates one hop subgoal per step
  (`G₀ → g₁`, `g₁ → g₂`, ..., `gₘ → Gₖ`) followed by a trailing bound subgoal
  `?ε₀ + ?ε₁ + ... + ?εₘ ≤ B`. One-sided `Game.succProbability G₀ ≤ B` (or
  `Experiment.succProbability e₀ ≤ B`) goals (when `B` does not already add another
  `succProbability`) hop from `G₀` to `PMF.pure false` and accept `Game.succProbability gₘ ≤ ε` /
  `Experiment.succProbability eₘ ≤ ε` hop proofs at `PMF.pure false`.
* `game_trans [g₁, g₂] using [h₀, h₁, h₂]` discharges hop subgoals directly (use `_` to leave a
  hop open, or `_` in the intermediate list — or omit the intermediate list altogether as
  `game_trans using [h₀, h₁, h₂]` — to infer intermediate games/distributions from `using` proofs),
  unfolding `Encryption.advantage`, `Experiment.advantage`, and `Experiment.succProbability`,
  automatically orienting reversed `Game.advantage_comm` / `CloseTo.symm` bounds, lifting `ℝ≥0`
  advantage bounds to `ℝ`, turning equalities `A = B` into `0` error, and closing the trailing sum
  bound when it holds by `rfl`, `ac_rfl`, or `ring` (with `Pi.add_apply` normalization and
  `push_cast` fallback on `ℝ`).
* `game_trans` (with no intermediates) unfolds `Encryption.advantage`, `Experiment.advantage`, and
  `Experiment.succProbability`, reduces `Game.succProbability G₀ ≤ Game.succProbability G₁ + B` to
  `Game.advantage G₀ G₁ ≤ B`, or reduces `Game.succProbability G₀ ≤ B` to
  `Game.advantage G₀ (PMF.pure false) ≤ B` (`game_trans using [h]` also closes a single hop up to
  symmetry). -/
syntax (name := gameTrans) "game_trans" (ppSpace colGt gameTransMids)?
  (colGt " using " gameTransUsing)? : tactic

private def extractTermArrayMids (stx? : Option (TSyntax ``gameTransMids)) :
    TacticM (Array Syntax) := do
  let some stx := stx? | return #[]
  match stx with
  | `(gameTransMids| [$ts,*]) => return ts.getElems.map (·.raw)
  | `(gameTransMids| $ts:term,*) => return ts.getElems.map (·.raw)
  | _ => throwUnsupportedSyntax

private def extractTermArrayUsing (stx? : Option (TSyntax ``gameTransUsing)) :
    TacticM (Option (Array Syntax)) := do
  let some stx := stx? | return none
  match stx with
  | `(gameTransUsing| [$ts,*]) => return some (ts.getElems.map (·.raw))
  | `(gameTransUsing| $t:term) => return some #[t.raw]
  | _ => throwUnsupportedSyntax

elab_rules : tactic
  | `(tactic| game_trans $[$mids?]? $[using $using?]?) => withMainContext do
    let origGoals ← getUnsolvedGoals
    let mainGoal ← getMainGoal
    let siblingGoals := origGoals.drop 1
    let midStxs ← extractTermArrayMids mids?
    let usingStxs? ← extractTermArrayUsing using?
    let (curGoal, info) ← GameHop.prepareGameTransGoal mainGoal
    -- Pure 0-intermediate conversion without `using`: leave the single converted goal directly!
    if midStxs.isEmpty && usingStxs?.isNone then
      unless info.converted do
        throwError "game_trans: supply at least one intermediate game/distribution \
          (e.g. `game_trans [g₁]`) or `using [h]`"
      setGoals (curGoal :: siblingGoals)
      return
    curGoal.withContext do
      let midSpecs : Array (Option Syntax) ←
        if mids?.isNone then
          match usingStxs? with
          | some uArr =>
            if uArr.isEmpty then
              throwError "game_trans: supply at least one hop proof in `using [...]`"
            pure (Array.replicate (uArr.size - 1) none)
          | none => pure #[]
        else
          pure <| midStxs.map fun s => if s.isOfKind ``Lean.Parser.Term.hole then none else some s
      let hasHoleMid := midSpecs.any (·.isNone)
      if hasHoleMid && usingStxs?.isNone then
        throwError "game_trans: intermediate `_` requires `using [...]` hop proofs to infer it"
      let itemTy ← info.mode.itemType
      let mut pts : Array Expr := #[info.start]
      for idx in [0:midSpecs.size] do
        match midSpecs[idx]! with
        | some mStx =>
          let gExpr ← Term.elabTermEnsuringType mStx (some itemTy)
          Term.synthesizeSyntheticMVarsNoPostponing
          pts := pts.push (← instantiateMVars gExpr)
        | none =>
          pts := pts.push (← mkFreshExprMVar itemTy .natural (Name.mkSimple s!"mid_{idx}"))
      pts := pts.push info.stop
      let numHops := pts.size - 1
      if let some uArr := usingStxs? then
        if uArr.size != numHops then
          throwError "game_trans: {midStxs.size} intermediate item(s) produce {numHops} hop(s), \
            but `using` supplied {uArr.size} term(s)"
      let boundTy := info.mode.boundType
      let mut epsMVars : Array Expr := #[]
      let mut hopGoals : Array MVarId := #[]
      let mut hopProofs : Array Expr := #[]
      for i in [0:numHops] do
        let eps ← mkFreshExprMVar boundTy .natural (Name.mkSimple s!"ε_{i}")
        let hopProp ← info.mode.mkHopProp pts[i]! pts[i + 1]! eps
        let hopMVar ← mkFreshExprSyntheticOpaqueMVar hopProp (Name.mkSimple s!"hop_{i}")
        epsMVars := epsMVars.push eps
        hopGoals := hopGoals.push hopMVar.mvarId!
        hopProofs := hopProofs.push hopMVar
      -- Build left-associated sum `?ε₀ + ?ε₁ + ...`
      let mut sumExpr := epsMVars[0]!
      for i in [1:numHops] do
        sumExpr ← mkAppM ``HAdd.hAdd #[sumExpr, epsMVars[i]!]
      let boundProp ← mkAppM ``LE.le #[sumExpr, info.bound]
      let boundMVar ← mkFreshExprSyntheticOpaqueMVar boundProp `bound
      -- Chain the triangle proof across all hops + `boundMVar`.
      let mut accPrf := hopProofs[0]!
      for i in [1:numHops] do
        accPrf ← match info.mode with
          | .advNNReal =>
            let hTri ← mkAppM ``Game.advantage_triangle #[pts[0]!, pts[i]!, pts[i + 1]!]
            let hAdd ← mkAppM ``add_le_add #[accPrf, hopProofs[i]!]
            mkAppM ``le_trans #[hTri, hAdd]
          | .advReal =>
            mkAppM ``Game.coe_advantage_triangle_add
              #[pts[0]!, pts[i]!, pts[i + 1]!, accPrf, hopProofs[i]!]
          | .closeTo _ =>
            mkAppM ``CloseTo.trans #[accPrf, hopProofs[i]!]
      let fullPrf ← match info.mode with
        | .advNNReal | .advReal => mkAppM ``le_trans #[accPrf, boundMVar]
        | .closeTo _ => mkAppM ``CloseTo.mono #[accPrf, boundMVar]
      curGoal.assign fullPrf
      -- Discharge any non-hole `using` terms, inferring `_` intermediates via fixed point first.
      let mut remainingHops : List MVarId := []
      if let some uArr := usingStxs? then
        let mut solved : Array Bool := Array.replicate numHops false
        let mut rawElabs : Array (Option (Option (Expr × Expr))) := Array.replicate numHops none
        if hasHoleMid then
          for i in [0:numHops] do
            let uStx := uArr[i]!
            let elab? ← if uStx.isOfKind ``Lean.Parser.Term.hole then pure none
              else GameHop.elabStandaloneHop? uStx
            rawElabs := rawElabs.set! i (some elab?)
          let mut progress := true
          while progress do
            progress := false
            for allowBoth in [false, true] do
              if allowBoth && progress then break
              for i in [0:numHops] do
                if solved[i]! then continue
                let some (some (uExpr, uTy)) := rawElabs[i]! | continue
                let a ← instantiateMVars pts[i]!
                let b ← instantiateMVars pts[i + 1]!
                if (a.isMVar && b.isMVar) != allowBoth then continue
                if ← GameHop.tryAssignElaboratedHop hopGoals[i]! info.mode a b epsMVars[i]! uExpr
                    uTy then
                  solved := solved.set! i true
                  progress := true
                  if allowBoth then break
          for i in [1:pts.size - 1] do
            if (← instantiateMVars pts[i]!).isMVar then
              throwError "game_trans: could not infer intermediate game/distribution `_` \
                from `using` proofs"
        for i in [0:numHops] do
          if solved[i]! then continue
          let uStx := uArr[i]!
          if uStx.isOfKind ``Lean.Parser.Term.hole then
            let instTy ← instantiateMVars (← hopGoals[i]!.getType)
            remainingHops := remainingHops ++ [← hopGoals[i]!.replaceTargetDefEq instTy]
          else
            GameHop.solveHopGoalWith hopGoals[i]! info.mode (← instantiateMVars pts[i]!)
              (← instantiateMVars pts[i + 1]!) epsMVars[i]! uStx rawElabs[i]!
      else
        remainingHops := hopGoals.toList
      -- Instantiate metavariables in `boundMVar`'s target; auto-close if ground and immediate.
      let boundClosed ← if remainingHops.isEmpty then
          GameHop.tryAutoCloseBound boundMVar.mvarId! info.mode sumExpr info.bound
        else
          pure false
      let mut finalNewGoals := remainingHops
      if !boundClosed then
        let instBoundTy ← instantiateMVars (← boundMVar.mvarId!.getType)
        let bGoal ← boundMVar.mvarId!.replaceTargetDefEq instBoundTy
        finalNewGoals := finalNewGoals ++ [bGoal]
      setGoals (finalNewGoals ++ siblingGoals)

end Cslib.Tactic.GameHop

end
