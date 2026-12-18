/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Bool

/-!
# Distinguishing-advantage notation and stateful oracle execution helpers

`Adv[G₀, G₁]` is the distinguishing advantage, as a nonnegative real number (`ℝ≥0`), between two
Boolean experiments `G₀` and `G₁`. Each argument may be either a probabilistic program
`e : ProbComp Bool`, evaluated via `ProbComp.eval e`, or a discrete Boolean distribution
`g : PMF Bool` (`Game`). Just like `Pr[e]` and `$ᵗ α` in
`CslibFrontier.Languages.Probabilistic.Notation`, `Adv[G₀, G₁]` introduces no wrapper constant:
it elaborates directly to `Cslib.Crypto.Game.advantage`, so `game_trans`, `peel_binds`, and every
`Game` lemma apply without unfolding. The elaborator tries both sides as `ProbComp Bool` first,
then both as `PMF Bool`, and finally mixed `(ProbComp Bool, PMF Bool)` pairs.

Alongside the notation, this module provides a `ℝ≥0` / `ℝ` algebraic bridge API (`Adv[G, G] = 0`,
symmetry, triangle inequality, `|Pr[G₀] - Pr[G₁]|`, one-sided `pure false` success probability,
exact Boolean post-processing `Adv[G₀ >>= k, G₁ >>= k] = Adv[G₀, G₁] * Adv[k true, k false]`,
and bind monotonicity) with zero `ENNReal` leakage, together with stateful and dual-oracle
`ProbOracleComp` helpers (`runState'`, `runStateDual`, `swapOracles`, `simulateState`) that hide
`StateT.lift` and `OracleComp.sumHandler` boilerplate in game-hopping proofs.

## Main definitions

* `Adv[G₀, G₁]`: scoped distinguishing-advantage notation elaborating to `Game.advantage`.
* `Cslib.Crypto.elabGameAdvantage`, `Cslib.Crypto.delabGameAdvantage`: elaborator and delaborator
  for `Adv[G₀, G₁]`.
* `Cslib.ProbOracleComp.runState'`: run an oracle program against a stateful oracle and return its
  output `ProbComp α` (discarding the final state).
* `Cslib.ProbOracleComp.runStateDual`: run a dual-oracle program `ProbOracleComp (spec₁ ⊕ₒ spec₂)`
  against two stateful handlers sharing state `σ`.
* `Cslib.ProbOracleComp.swapOracles`: swap the left and right channels of a dual-oracle program.
* `Cslib.ProbOracleComp.simulateState`: run an oracle program against a stateful handler into
  another oracle interface `ProbOracleComp spec'`.

## Main results

* `Cslib.Crypto.Game.advantage_eq_zero_iff`, `Cslib.Crypto.Game.coe_advantage_eq_abs_sub`,
  `Cslib.Crypto.Game.advantage_triangle_add`, `Cslib.Crypto.Game.coe_advantage_triangle`,
  `Cslib.Crypto.Game.advantage_bind_eq`, `Cslib.Crypto.Game.advantage_bind_le_left`,
  `Cslib.Crypto.Game.advantage_map_le`: `Game`-level `Adv[...]` bridge and post-processing laws.
* `Cslib.ProbComp.advantage_self`, `Cslib.ProbComp.advantage_comm`,
  `Cslib.ProbComp.advantage_triangle`, `Cslib.ProbComp.advantage_triangle_add`,
  `Cslib.ProbComp.coe_advantage`, `Cslib.ProbComp.advantage_pure_false`,
  `Cslib.ProbComp.coe_advantage_pure_false`, `Cslib.ProbComp.advantage_eq_zero_of_eval_eq`,
  `Cslib.ProbComp.advantage_eq_zero_iff`, `Cslib.ProbComp.advantage_bind_eq`,
  `Cslib.ProbComp.advantage_bind_le_left`, `Cslib.ProbComp.advantage_map_le`,
  `Cslib.ProbComp.advantage_bind_le`, `Cslib.ProbComp.advantage_bind_le_of_support`,
  `Cslib.ProbComp.advantage_bind_comm`: program-level `Adv[...]` algebra and monotonicity laws.
* `Cslib.ProbOracleComp.runState_simulate`, `Cslib.ProbOracleComp.eval_runState_congr`,
  `Cslib.ProbOracleComp.runState'_pure`, `Cslib.ProbOracleComp.runState'_bind`,
  `Cslib.ProbOracleComp.runState'_query`, `Cslib.ProbOracleComp.runState'_sample`,
  `Cslib.ProbOracleComp.runState'_lift`, `Cslib.ProbOracleComp.eval_runState'`,
  `Cslib.ProbOracleComp.advantage_runState'_eq_zero_of_eval_eq`,
  `Cslib.ProbOracleComp.runStateDual_swapOracles`, `Cslib.ProbOracleComp.simulateState_pure`,
  `Cslib.ProbOracleComp.simulateState_bind`, `Cslib.ProbOracleComp.simulateState_query`,
  `Cslib.ProbOracleComp.simulateState_lift`, `Cslib.ProbOracleComp.run_simulateState`:
  stateful and dual-oracle execution, channel-swapping, and reduction-flattening laws.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 3.1.
-/

public section

namespace Cslib.Crypto

/-- `Adv[G₀, G₁]` is the distinguishing advantage (`ℝ≥0`) between Boolean experiments `G₀` and
`G₁`, where each side is either a program `ProbComp Bool` (evaluated with `ProbComp.eval`) or a
distribution `PMF Bool` (`Game`). -/
scoped syntax (name := gameAdvantage) "Adv[" term ", " term "]" : term

open Lean Elab Term in
/-- Elaborate `Adv[G₀, G₁]` to `Cslib.Crypto.Game.advantage`, trying both arguments as
`ProbComp Bool`, then both as `PMF Bool`, then mixed `(ProbComp Bool, PMF Bool)` pairs. -/
@[scoped term_elab gameAdvantage]
meta def elabGameAdvantage : TermElab := fun stx expectedType? => do
  let `(Adv[$g₀, $g₁]) := stx | throwUnsupportedSyntax
  let progProg ← Term.observing <| withoutErrToSorry <| elabTerm
    (← `(Cslib.Crypto.Game.advantage
      (Cslib.ProbComp.eval ($g₀ : Cslib.ProbComp Bool))
      (Cslib.ProbComp.eval ($g₁ : Cslib.ProbComp Bool)))) expectedType?
  let .error errPP _ := progProg | applyResult progProg
  let distDist ← Term.observing <| withoutErrToSorry <| elabTerm
    (← `(Cslib.Crypto.Game.advantage
      ($g₀ : Cslib.Crypto.Game) ($g₁ : Cslib.Crypto.Game))) expectedType?
  let .error errDD _ := distDist | applyResult distDist
  let progDist ← Term.observing <| withoutErrToSorry <| elabTerm
    (← `(Cslib.Crypto.Game.advantage
      (Cslib.ProbComp.eval ($g₀ : Cslib.ProbComp Bool))
      ($g₁ : Cslib.Crypto.Game))) expectedType?
  let .error _ _ := progDist | applyResult progDist
  let distProg ← Term.observing <| withoutErrToSorry <| elabTerm
    (← `(Cslib.Crypto.Game.advantage
      ($g₀ : Cslib.Crypto.Game)
      (Cslib.ProbComp.eval ($g₁ : Cslib.ProbComp Bool)))) expectedType?
  let .error _ _ := distProg | applyResult distProg
  if (← errPP.toMessageData.toString) == (← errDD.toMessageData.toString) then
    return ← applyResult progProg
  throwError "`Adv[G₀, G₁]` needs Boolean experiments of type `ProbComp Bool` or `PMF Bool`.\
    \nAs `ProbComp Bool`:{indentD errPP.toMessageData}\
    \nAs `PMF Bool`:{indentD errDD.toMessageData}"

open Lean Meta PrettyPrinter Delaborator SubExpr in
/-- Print `Cslib.Crypto.Game.advantage` using `Adv[G₀, G₁]` notation, unwrapping `ProbComp.eval`
on either argument. -/
@[scoped delab app.Cslib.Crypto.Game.advantage]
meta def delabGameAdvantage : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard <| e.isAppOfArity ``Cslib.Crypto.Game.advantage 2
  let g₀ ← withNaryArg 0 do
    if (← getExpr).isAppOfArity ``Cslib.ProbComp.eval 2 then
      withAppArg delab
    else
      delab
  let g₁ ← withNaryArg 1 do
    if (← getExpr).isAppOfArity ``Cslib.ProbComp.eval 2 then
      withAppArg delab
    else
      delab
  `(Adv[$g₀, $g₁])

namespace Game

open Probability
open scoped ENNReal NNReal

/-- Two Boolean games have distinguishing advantage zero if and only if they have the same
distribution. -/
@[scoped grind =]
theorem advantage_eq_zero_iff (g₀ g₁ : Game) : Adv[g₀, g₁] = 0 ↔ g₀ = g₁ := by
  constructor
  · intro h
    have hsucc : g₀.succProbability = g₁.succProbability := nnDist_eq_zero.mp h
    apply Probability.PMF.ext_bool
    have hcoe := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hsucc
    simpa only [succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] using hcoe
  · rintro rfl
    exact advantage_self g₀

/-- As a real number, `Adv[g₀, g₁]` is `|Pr[g₀] - Pr[g₁]|`. -/
theorem coe_advantage_eq_abs_sub (g₀ g₁ : Game) :
    (Adv[g₀, g₁] : ℝ) = |Pr[g₀] - Pr[g₁]| :=
  coe_advantage g₀ g₁

/-- Combine two `ℝ≥0` distinguishing-advantage hop bounds across an intermediate game. -/
theorem advantage_triangle_add {g₀ g₁ g₂ : Game} {ε₁ ε₂ : ℝ≥0}
    (h₁ : Adv[g₀, g₁] ≤ ε₁) (h₂ : Adv[g₁, g₂] ≤ ε₂) :
    Adv[g₀, g₂] ≤ ε₁ + ε₂ :=
  (advantage_triangle g₀ g₁ g₂).trans (add_le_add h₁ h₂)

/-- Real-valued triangle inequality for `Adv[g₀, g₂]`. -/
theorem coe_advantage_triangle (g₀ g₁ g₂ : Game) :
    (Adv[g₀, g₂] : ℝ) ≤ Adv[g₀, g₁] + Adv[g₁, g₂] := by
  exact_mod_cast advantage_triangle g₀ g₁ g₂

/-- As a real number, comparing a game against certain failure `PMF.pure false` yields `Pr[g]`. -/
@[scoped grind =]
theorem coe_advantage_pure_false (g : Game) :
    (Adv[g, PMF.pure false] : ℝ) = Pr[g] := by
  rw [advantage_pure_false, coe_succProbability]

/-- As a real number, comparing certain failure `PMF.pure false` against `g` yields `Pr[g]`. -/
@[scoped grind =]
theorem coe_advantage_pure_false_left (g : Game) :
    (Adv[PMF.pure false, g] : ℝ) = Pr[g] := by
  rw [advantage_pure_false_left, coe_succProbability]

/-- **Exact Boolean post-processing law**: chaining any randomized Boolean post-processor
`k : Bool → Game` multiplies the distinguishing advantage by `Adv[k true, k false]`. -/
theorem advantage_bind_eq (g₀ g₁ : Game) (k : Bool → Game) :
    Adv[g₀.bind k, g₁.bind k] = Adv[g₀, g₁] * Adv[k true, k false] := by
  apply NNReal.eq
  rw [NNReal.coe_mul, coe_advantage_eq_abs_sub, coe_advantage_eq_abs_sub,
    coe_advantage_eq_abs_sub, ← abs_mul]
  have hbind (g : Game) :
      Pr[g.bind k] = Pr[g] * (Pr[k true] - Pr[k false]) + Pr[k false] := by
    rw [Probability.PMF.bind_apply_toReal, Fintype.sum_bool,
      Probability.PMF.toReal_false_eq_one_sub]
    ring
  rw [hbind g₀, hbind g₁]
  congr 1
  ring

/-- **Post-processing monotonicity (`PMF.bind`)**: randomized Boolean post-processing cannot
increase distinguishing advantage. -/
theorem advantage_bind_le_left (g₀ g₁ : Game) (k : Bool → Game) :
    Adv[g₀.bind k, g₁.bind k] ≤ Adv[g₀, g₁] := by
  rw [advantage_bind_eq]
  exact mul_le_of_le_one_right zero_le (advantage_le_one _ _)

/-- **Post-processing monotonicity (`PMF.map`)**: deterministic Boolean post-processing cannot
increase distinguishing advantage. -/
theorem advantage_map_le (g₀ g₁ : Game) (f : Bool → Bool) :
    Adv[g₀.map f, g₁.map f] ≤ Adv[g₀, g₁] := by
  rw [PMF.map, PMF.map]
  exact advantage_bind_le_left g₀ g₁ (fun b => PMF.pure (f b))

end Game

end Cslib.Crypto

namespace Cslib.ProbComp

open Crypto Probability
open scoped NNReal

/-- Every Boolean program has zero distinguishing advantage against itself. -/
@[scoped grind =]
theorem advantage_self (e : ProbComp Bool) : Adv[e, e] = 0 :=
  Game.advantage_self (eval e)

/-- Distinguishing advantage between Boolean programs is symmetric. -/
theorem advantage_comm (e₀ e₁ : ProbComp Bool) : Adv[e₀, e₁] = Adv[e₁, e₀] :=
  Game.advantage_comm (eval e₀) (eval e₁)

/-- Triangle inequality for distinguishing advantage between Boolean programs. -/
theorem advantage_triangle (e₀ e₁ e₂ : ProbComp Bool) :
    Adv[e₀, e₂] ≤ Adv[e₀, e₁] + Adv[e₁, e₂] :=
  Game.advantage_triangle (eval e₀) (eval e₁) (eval e₂)

/-- Combine two `ℝ≥0` advantage hop bounds between Boolean programs across an intermediate
program. -/
theorem advantage_triangle_add {e₀ e₁ e₂ : ProbComp Bool} {ε₁ ε₂ : ℝ≥0}
    (h₁ : Adv[e₀, e₁] ≤ ε₁) (h₂ : Adv[e₁, e₂] ≤ ε₂) :
    Adv[e₀, e₂] ≤ ε₁ + ε₂ :=
  Game.advantage_triangle_add h₁ h₂

/-- As a real number, the advantage between two Boolean programs is `|Pr[e₀] - Pr[e₁]|`. -/
theorem coe_advantage (e₀ e₁ : ProbComp Bool) :
    (Adv[e₀, e₁] : ℝ) = |Pr[e₀] - Pr[e₁]| :=
  Game.coe_advantage_eq_abs_sub (eval e₀) (eval e₁)

/-- Comparing a Boolean program against `pure false` measures its success probability. -/
@[scoped grind =]
theorem advantage_pure_false (e : ProbComp Bool) :
    Adv[e, pure false] = Game.succProbability (eval e) := by
  rw [eval_pure, Game.advantage_pure_false]

/-- Comparing `pure false` against a Boolean program measures its success probability. -/
@[scoped grind =]
theorem advantage_pure_false_left (e : ProbComp Bool) :
    Adv[pure false, e] = Game.succProbability (eval e) := by
  rw [eval_pure, Game.advantage_pure_false_left]

/-- As a real number, comparing a Boolean program against `pure false` yields `Pr[e]`. -/
@[scoped grind =]
theorem coe_advantage_pure_false (e : ProbComp Bool) :
    (Adv[e, pure false] : ℝ) = Pr[e] := by
  rw [advantage_pure_false, Game.coe_succProbability]

/-- As a real number, comparing `pure false` against a Boolean program yields `Pr[e]`. -/
@[scoped grind =]
theorem coe_advantage_pure_false_left (e : ProbComp Bool) :
    (Adv[pure false, e] : ℝ) = Pr[e] := by
  rw [advantage_pure_false_left, Game.coe_succProbability]

/-- Programs with identical output distributions have zero distinguishing advantage. -/
theorem advantage_eq_zero_of_eval_eq {e₀ e₁ : ProbComp Bool} (h : eval e₀ = eval e₁) :
    Adv[e₀, e₁] = 0 := by
  rw [h, Game.advantage_self]

/-- Two Boolean programs have distinguishing advantage zero if and only if they have the same
output distribution. -/
@[scoped grind =]
theorem advantage_eq_zero_iff (e₀ e₁ : ProbComp Bool) :
    Adv[e₀, e₁] = 0 ↔ eval e₀ = eval e₁ :=
  Game.advantage_eq_zero_iff (eval e₀) (eval e₁)

/-- **Exact Boolean post-processing law for programs**: sequencing a Boolean post-processor
`k : Bool → ProbComp Bool` scales distinguishing advantage by `Adv[k true, k false]`. -/
theorem advantage_bind_eq (e₀ e₁ : ProbComp Bool) (k : Bool → ProbComp Bool) :
    Adv[e₀ >>= k, e₁ >>= k] = Adv[e₀, e₁] * Adv[k true, k false] := by
  rw [eval_bind, eval_bind]
  exact Game.advantage_bind_eq (eval e₀) (eval e₁) (fun b => eval (k b))

/-- **Post-processing monotonicity for programs (`>>=`)**: randomized Boolean post-processing
cannot increase distinguishing advantage. -/
theorem advantage_bind_le_left (e₀ e₁ : ProbComp Bool) (k : Bool → ProbComp Bool) :
    Adv[e₀ >>= k, e₁ >>= k] ≤ Adv[e₀, e₁] := by
  rw [eval_bind, eval_bind]
  exact Game.advantage_bind_le_left (eval e₀) (eval e₁) (fun b => eval (k b))

/-- **Post-processing monotonicity for programs (`<$>`)**: deterministic Boolean post-processing
cannot increase distinguishing advantage. -/
theorem advantage_map_le (e₀ e₁ : ProbComp Bool) (f : Bool → Bool) :
    Adv[f <$> e₀, f <$> e₁] ≤ Adv[e₀, e₁] := by
  rw [eval_map, eval_map]
  exact Game.advantage_map_le (eval e₀) (eval e₁) f

/-- A uniform advantage bound on continuations transfers across a shared first-stage program. -/
theorem advantage_bind_le {α : Type} (p : ProbComp α) (g₀ g₁ : α → ProbComp Bool) {ε : ℝ≥0}
    (h : ∀ a, Adv[g₀ a, g₁ a] ≤ ε) :
    Adv[p >>= g₀, p >>= g₁] ≤ ε := by
  rw [eval_bind, eval_bind]
  exact Game.advantage_bind_le_nnreal (eval p) (fun a => eval (g₀ a)) (fun a => eval (g₁ a)) h

/-- A support-restricted advantage bound on continuations transfers across a shared first-stage
program. -/
theorem advantage_bind_le_of_support {α : Type} (p : ProbComp α) (g₀ g₁ : α → ProbComp Bool)
    {ε : ℝ≥0} (h : ∀ a ∈ (eval p).support, Adv[g₀ a, g₁ a] ≤ ε) :
    Adv[p >>= g₀, p >>= g₁] ≤ ε := by
  rw [eval_bind, eval_bind]
  exact Game.advantage_bind_le_of_support (eval p) (fun a => eval (g₀ a)) (fun a => eval (g₁ a)) h

/-- Commuting two independent first-stage programs preserves distinguishing advantage. -/
theorem advantage_bind_comm {α β : Type} (p : ProbComp α) (q : ProbComp β)
    (f g : α → β → ProbComp Bool) :
    Adv[do let a ← p; let b ← q; f a b, do let a ← p; let b ← q; g a b] =
      Adv[do let b ← q; let a ← p; f a b, do let b ← q; let a ← p; g a b] := by
  simp only [eval_bind]
  exact Game.advantage_bind_comm (eval p) (eval q)
    (fun a b => eval (f a b)) (fun a b => eval (g a b))

end Cslib.ProbComp

namespace Cslib.ProbOracleComp

open Crypto
open OracleComp (sumHandler)
open scoped NNReal

variable {Query Query' Q₁ Q₂ α β σ : Type} {spec : Query → Type} {spec' : Query' → Type}
  {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}

/-! ### Stateful execution helpers -/

/-- Run `A` against a stateful oracle `O` starting from `s`, returning the output program
`ProbComp α` and discarding the final oracle state. -/
@[expose] def runState' (A : ProbOracleComp spec α)
    (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) : ProbComp α :=
  Prod.fst <$> (A.runState O).run s

/-- Returning a value under `runState'` makes no calls and returns `pure a`. -/
@[simp, scoped grind =]
theorem runState'_pure (a : α) (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) :
    (pure a : ProbOracleComp spec α).runState' O s = pure a := rfl

/-- Sequencing under `runState'` threads the intermediate state into the continuation. -/
@[simp, scoped grind =]
theorem runState'_bind (A : ProbOracleComp spec α) (next : α → ProbOracleComp spec β)
    (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) :
    (A >>= next).runState' O s =
      (A.runState O).run s >>= fun r => (next r.1).runState' O r.2 := by
  simp only [runState', runState_bind, StateT.run_bind, map_bind]

/-- Mapping the result commutes with `runState'`. -/
@[simp, scoped grind =]
theorem runState'_map (f : α → β) (A : ProbOracleComp spec α)
    (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) :
    (f <$> A).runState' O s = f <$> A.runState' O s := by
  simp only [runState', runState_map, StateT.run_map, Functor.map_map]

/-- A single external query under `runState'` runs the oracle and keeps its reply. -/
@[simp, scoped grind =]
theorem runState'_query (q : Query) (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) :
    (query q : ProbOracleComp spec (spec q)).runState' O s = Prod.fst <$> (O q).run s := by
  simp only [runState', runState_query]

/-- A private sample under `runState'` runs directly and leaves the state unused. -/
@[simp, scoped grind =]
theorem runState'_sample (program : ProbComp α)
    (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) :
    (sample program : ProbOracleComp spec α).runState' O s = program := by
  simp only [runState', runState_sample, StateT.run_lift, bind_pure_comp, Functor.map_map]
  exact id_map program

/-- Against a memoryless lifted oracle, `runState'` reduces to `ProbOracleComp.run`. -/
@[simp]
theorem runState'_lift (A : ProbOracleComp spec α) (O : (q : Query) → ProbComp (spec q)) (s : σ) :
    A.runState' (fun q => StateT.lift (O q)) s = A.run O := by
  simp only [runState', runState_lift, Functor.map_map]
  exact id_map (A.run O)

/-- The output law of `runState'` is the first marginal of `ProbOracleComp.runWith`. -/
theorem eval_runState' (A : ProbOracleComp spec α)
    (O : (q : Query) → StateT σ ProbComp (spec q)) (s : σ) :
    ProbComp.eval (A.runState' O s) =
      (runWith (fun q st => ProbComp.eval (O q st)) A s).map Prod.fst := by
  rw [runState', ProbComp.eval_map, eval_runState]

/-- Running a simulated program against a stateful oracle `O` runs the original program against
the stateful handler `fun q => (h q).runState O`. -/
@[simp, scoped grind =]
theorem runState_simulate (h : (q : Query) → ProbOracleComp spec' (spec q))
    (A : ProbOracleComp spec α) (O : (q : Query') → StateT σ ProbComp (spec' q)) :
    (simulate h A).runState O = A.runState fun q => (h q).runState O := by
  induction A using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [simulate_bind, simulate_sample, runState_bind, runState_sample, ih]
  | query_bind q cont ih =>
    simp only [simulate_bind, simulate_query, runState_bind, runState_query, ih]

/-- `runState'` counterpart of `runState_simulate`. -/
@[simp, scoped grind =]
theorem runState'_simulate (h : (q : Query) → ProbOracleComp spec' (spec q))
    (A : ProbOracleComp spec α) (O : (q : Query') → StateT σ ProbComp (spec' q)) (s : σ) :
    (simulate h A).runState' O s = A.runState' (fun q => (h q).runState O) s := by
  simp only [runState', runState_simulate]

/-- Pointwise equal stateful handlers produce identical `runState` computations. -/
theorem runState_congr (A : ProbOracleComp spec α)
    {O₁ O₂ : (q : Query) → StateT σ ProbComp (spec q)}
    (h : ∀ q st, (O₁ q).run st = (O₂ q).run st) :
    A.runState O₁ = A.runState O₂ := by
  have heq : O₁ = O₂ := funext fun q => funext fun st => h q st
  rw [heq]

/-- Pointwise distributionally equal stateful handlers induce the same joint output-and-state
distribution under `runState`. -/
theorem eval_runState_congr (A : ProbOracleComp spec α)
    {O₁ O₂ : (q : Query) → StateT σ ProbComp (spec q)}
    (h : ∀ q st, ProbComp.eval ((O₁ q).run st) = ProbComp.eval ((O₂ q).run st)) (s : σ) :
    ProbComp.eval ((A.runState O₁).run s) = ProbComp.eval ((A.runState O₂).run s) := by
  rw [eval_runState, eval_runState]
  have heq : (fun q st => ProbComp.eval (O₁ q st)) = (fun q st => ProbComp.eval (O₂ q st)) :=
    funext fun q => funext fun st => h q st
  rw [heq]

/-- Pointwise distributionally equal stateful handlers induce zero distinguishing advantage under
`runState'`. -/
theorem advantage_runState'_eq_zero_of_eval_eq (A : ProbOracleComp spec Bool)
    {O₁ O₂ : (q : Query) → StateT σ ProbComp (spec q)}
    (h : ∀ q st, ProbComp.eval ((O₁ q).run st) = ProbComp.eval ((O₂ q).run st)) (s : σ) :
    Adv[A.runState' O₁ s, A.runState' O₂ s] = 0 := by
  apply ProbComp.advantage_eq_zero_of_eval_eq
  simp only [runState', ProbComp.eval_map, eval_runState_congr A h s]

/-! ### Dual-oracle execution and channel swapping -/

/-- Run a dual-oracle program `ProbOracleComp (spec₁ ⊕ₒ spec₂) α` against two stateful handlers
`O₁` and `O₂` sharing state `σ`, hiding `OracleComp.sumHandler`. -/
@[expose] def runStateDual (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) : StateT σ ProbComp α :=
  A.runState (sumHandler O₁ O₂)

/-- Returning a value under `runStateDual` makes no queries and preserves the state. -/
@[simp, scoped grind =]
theorem runStateDual_pure (a : α) (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (pure a : ProbOracleComp (spec₁ ⊕ₒ spec₂) α).runStateDual O₁ O₂ = pure a := rfl

/-- Sequencing under `runStateDual` threads the shared state through both stages. -/
@[simp, scoped grind =]
theorem runStateDual_bind (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α)
    (next : α → ProbOracleComp (spec₁ ⊕ₒ spec₂) β)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (A >>= next).runStateDual O₁ O₂ =
      A.runStateDual O₁ O₂ >>= fun a => (next a).runStateDual O₁ O₂ :=
  runState_bind A next (sumHandler O₁ O₂)

/-- Mapping the result commutes with `runStateDual`. -/
@[simp, scoped grind =]
theorem runStateDual_map (f : α → β) (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (f <$> A).runStateDual O₁ O₂ = f <$> A.runStateDual O₁ O₂ :=
  runState_map f A (sumHandler O₁ O₂)

/-- A private sample under `runStateDual` lifts into `StateT σ ProbComp` unchanged. -/
@[simp, scoped grind =]
theorem runStateDual_sample (program : ProbComp α)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (sample program : ProbOracleComp (spec₁ ⊕ₒ spec₂) α).runStateDual O₁ O₂ =
      StateT.lift program :=
  runState_sample program (sumHandler O₁ O₂)

/-- A single external query under `runStateDual` dispatches to `sumHandler O₁ O₂`. -/
@[simp, scoped grind =]
theorem runStateDual_query (q : Q₁ ⊕ Q₂)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (query (spec := spec₁ ⊕ₒ spec₂) q).runStateDual O₁ O₂ = sumHandler O₁ O₂ q :=
  runState_query q (sumHandler O₁ O₂)

/-- A left-channel query under `runStateDual` invokes `O₁`. -/
@[scoped grind =]
theorem runStateDual_query_inl (q : Q₁)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (query (spec := spec₁ ⊕ₒ spec₂) (.inl q)).runStateDual O₁ O₂ = O₁ q :=
  runStateDual_query (.inl q) O₁ O₂

/-- A right-channel query under `runStateDual` invokes `O₂`. -/
@[scoped grind =]
theorem runStateDual_query_inr (q : Q₂)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    (query (spec := spec₁ ⊕ₒ spec₂) (.inr q)).runStateDual O₁ O₂ = O₂ q :=
  runStateDual_query (.inr q) O₁ O₂

/-- Evaluating a `runStateDual` run is `runWith` against the sum of the evaluated handlers. -/
theorem eval_runStateDual (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) (s : σ) :
    ProbComp.eval ((A.runStateDual O₁ O₂).run s) =
      runWith (sumHandler (m := StateT σ PMF) (fun q st => ProbComp.eval (O₁ q st))
        (fun q st => ProbComp.eval (O₂ q st))) A s := by
  rw [runStateDual, eval_runState]
  have hsum : (fun q st => ProbComp.eval (sumHandler O₁ O₂ q st)) =
      sumHandler (m := StateT σ PMF) (fun q st => ProbComp.eval (O₁ q st))
        (fun q st => ProbComp.eval (O₂ q st)) := by
    funext q st
    cases q <;> rfl
  rw [hsum]

/-- Swap the left and right external oracle channels of a dual-oracle program. -/
@[expose] def swapOracles (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α) :
    ProbOracleComp (spec₂ ⊕ₒ spec₁) α :=
  simulate (fun
    | .inl q => query (spec := spec₂ ⊕ₒ spec₁) (.inr q)
    | .inr q => query (spec := spec₂ ⊕ₒ spec₁) (.inl q)) A

/-- Swapping channels on a pure program returns `pure a`. -/
@[simp, scoped grind =]
theorem swapOracles_pure (a : α) :
    (pure a : ProbOracleComp (spec₁ ⊕ₒ spec₂) α).swapOracles = pure a := rfl

/-- Swapping channels commutes with sequencing. -/
@[simp, scoped grind =]
theorem swapOracles_bind (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α)
    (next : α → ProbOracleComp (spec₁ ⊕ₒ spec₂) β) :
    (A >>= next).swapOracles = A.swapOracles >>= fun a => (next a).swapOracles :=
  simulate_bind _ A next

/-- Swapping channels preserves private sampling. -/
@[simp, scoped grind =]
theorem swapOracles_sample (program : ProbComp α) :
    (sample program : ProbOracleComp (spec₁ ⊕ₒ spec₂) α).swapOracles = sample program :=
  simulate_sample _ program

/-- Swapping channels sends a left query to the right channel. -/
@[scoped grind =]
theorem swapOracles_query_inl (q : Q₁) :
    (query (spec := spec₁ ⊕ₒ spec₂) (.inl q)).swapOracles =
      query (spec := spec₂ ⊕ₒ spec₁) (.inr q) :=
  simulate_query _ (Sum.inl q : Q₁ ⊕ Q₂)

/-- Swapping channels sends a right query to the left channel. -/
@[scoped grind =]
theorem swapOracles_query_inr (q : Q₂) :
    (query (spec := spec₁ ⊕ₒ spec₂) (.inr q)).swapOracles =
      query (spec := spec₂ ⊕ₒ spec₁) (.inl q) :=
  simulate_query _ (Sum.inr q : Q₁ ⊕ Q₂)

/-- Swapping oracle channels is an involution. -/
@[simp, scoped grind =]
theorem swapOracles_swapOracles (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α) :
    A.swapOracles.swapOracles = A := by
  induction A using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [swapOracles_bind, swapOracles_sample, ih]
  | query_bind q cont ih =>
    cases q with
    | inl q₁ =>
      simp only [swapOracles_bind, ih]
      rw [swapOracles_query_inl, swapOracles_query_inr]
    | inr q₂ =>
      simp only [swapOracles_bind, ih]
      rw [swapOracles_query_inr, swapOracles_query_inl]

/-- **Handler swapping**: running `A.swapOracles` against `(O₂, O₁)` is identical to running `A`
against `(O₁, O₂)`. -/
@[simp, scoped grind =]
theorem runStateDual_swapOracles (A : ProbOracleComp (spec₁ ⊕ₒ spec₂) α)
    (O₁ : (q : Q₁) → StateT σ ProbComp (spec₁ q))
    (O₂ : (q : Q₂) → StateT σ ProbComp (spec₂ q)) :
    A.swapOracles.runStateDual O₂ O₁ = A.runStateDual O₁ O₂ := by
  rw [runStateDual, swapOracles, runState_simulate]
  refine runState_congr A fun q st => ?_
  cases q with
  | inl q₁ => exact congrFun (runState_query (Sum.inr q₁) (sumHandler O₂ O₁)) st
  | inr q₂ => exact congrFun (runState_query (Sum.inl q₂) (sumHandler O₂ O₁)) st

/-! ### Stateful oracle-to-oracle reductions (`simulateState`) -/

/-- Run `A : ProbOracleComp spec α` against a stateful handler
`O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)`, preserving fresh private sampling
and hiding `StateT.lift` / `OracleComp.sumHandler` plumbing. -/
@[expose] def simulateState (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (A : ProbOracleComp spec α) : StateT σ (ProbOracleComp spec') α :=
  OracleComp.interpret
    (sumHandler (fun n => StateT.lift (sample (ProbComp.unifFin n))) O) A

/-- Returning a value under `simulateState` makes no oracle calls and preserves state. -/
@[simp, scoped grind =]
theorem simulateState_pure (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) (a : α) :
    simulateState O (pure a : ProbOracleComp spec α) = pure a := rfl

/-- Sequencing under `simulateState` threads the state across both stages. -/
@[simp, scoped grind =]
theorem simulateState_bind (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (A : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    simulateState O (A >>= next) = simulateState O A >>= fun a => simulateState O (next a) :=
  OracleComp.interpret_bind _ _ _

/-- Mapping the result commutes with `simulateState`. -/
@[simp, scoped grind =]
theorem simulateState_map (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (f : α → β) (A : ProbOracleComp spec α) :
    simulateState O (f <$> A) = f <$> simulateState O A :=
  OracleComp.interpret_map _ _ _

/-- A single external query under `simulateState` invokes `O q`. -/
@[simp, scoped grind =]
theorem simulateState_query (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (q : Query) :
    simulateState O (query q : ProbOracleComp spec (spec q)) = O q :=
  interpret_query _ _ _

/-- A private sample under `simulateState` lifts directly into `StateT σ (ProbOracleComp spec')`. -/
@[simp, scoped grind =]
theorem simulateState_sample (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbComp α) :
    simulateState O (sample program : ProbOracleComp spec α) = StateT.lift (sample program) := by
  funext s
  simp only [simulateState, interpret_sample]
  change (OracleComp.interpret (m := StateT σ (ProbOracleComp spec')) _ program).run s = _
  rw [OracleComp.run_interpret_lift]
  simp only [StateT.lift, bind_pure_comp]
  congr 1
  change OracleComp.interpret (fun n => sample (spec := spec') (ProbComp.unifFin n)) program =
    sample program
  rw [sample, OracleComp.substitute_eq_interpret]
  congr 1

/-- A memoryless lifted handler under `simulateState` reduces to `ProbOracleComp.simulate` while
keeping the state unchanged. -/
@[simp]
theorem simulateState_lift (O : (q : Query) → ProbOracleComp spec' (spec q))
    (A : ProbOracleComp spec α) (s : σ) :
    (simulateState (fun q => StateT.lift (O q)) A).run s = (·, s) <$> simulate O A := by
  have hlift :
      sumHandler (fun n => StateT.lift (σ := σ) (sample (spec := spec') (ProbComp.unifFin n)))
        (fun q => StateT.lift (O q)) =
      fun q => StateT.lift (sumHandler (fun n => sample (ProbComp.unifFin n)) O q) := by
    funext q
    cases q <;> rfl
  rw [simulateState, hlift, OracleComp.run_interpret_lift]
  congr 1
  rw [simulate, OracleComp.substitute_eq_interpret]

/-- Running a stateful reduction `simulateState O A` against a stateless outer oracle `ext`
collapses into a single `ProbOracleComp.runState`. -/
@[simp, scoped grind =]
theorem run_simulateState (O : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (A : ProbOracleComp spec α) (ext : (q : Query') → ProbComp (spec' q)) (s : σ) :
    ((simulateState O A).run s).run ext =
      (A.runState fun q st => ((O q).run st).run ext).run s := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
      run_bind, run_sample, run_pure, runState_bind, runState_sample, ih]
  | query_bind q cont ih =>
    simp only [simulateState_bind, simulateState_query, StateT.run_bind, run_bind,
      runState_bind, runState_query, ih]
    rfl

end Cslib.ProbOracleComp
