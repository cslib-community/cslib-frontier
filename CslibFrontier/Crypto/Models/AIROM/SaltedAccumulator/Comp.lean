/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.Defs

/-!
# Salted Hash-Tree Accumulator: Oracle-Program Verifiers and Tree Evaluators

This module provides the `ProbOracleComp` counterparts of the pure accumulator verification,
tracing, and tree-evaluation functions defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.Defs`, together with their exact query
bounds and execution equivalences against a fixed oracle `H`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAccumulator.evalLastInputAuxComp`, `evalLastInputComp`:
  evaluate all but the last hash along a witness path.
* `Cslib.Crypto.AIROM.SaltedAccumulator.verifyMemBoundedComp`, `verifyNonMemBoundedComp`:
  depth-bounded oracle-program membership and non-membership verifiers.
* `Cslib.Crypto.AIROM.SaltedAccumulator.traceStepsAuxComp`, `traceWitnessComp`:
  oracle-program witness tracers returning `Option (AccOpen Elem Out)`.
* `Cslib.Crypto.AIROM.SaltedAccumulator.evalTreeComp`, `openTreeComp`:
  oracle-program evaluators for an `AccTree`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedAccumulator

open Cslib.ProbOracleComp

/-- Oracle program that evaluates all but the final hash of an authentication path starting from
input `cur`, returning the final `AccInput` to be queried against `H (a, .)`. Makes at most
`steps.length` oracle queries. -/
@[expose] noncomputable def evalLastInputAuxComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) :
    AccInput Elem Out → List (AccStep Elem Out) →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Option (AccInput Elem Out))
  | cur, [] => pure (some cur)
  | cur, .goLeft w sib :: rest =>
    if x < w then do
      let h ← ProbOracleComp.query (a, cur)
      evalLastInputAuxComp a x (.node w h sib) rest
    else pure none
  | cur, .goRight w sib :: rest =>
    if w ≤ x then do
      let h ← ProbOracleComp.query (a, cur)
      evalLastInputAuxComp a x (.node w sib h) rest
    else pure none

/-- Oracle program extracting the final hash input of a witness `wit` for element `x`. -/
@[expose] noncomputable def evalLastInputComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) (wit : AccWitness Elem Out) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Option (AccInput Elem Out)) :=
  evalLastInputAuxComp a x (.leaf wit.lo wit.hi) wit.steps

/-- Query bound for `evalLastInputAuxComp`: at most `steps.length` oracle queries. -/
private theorem isQueryBounded_evalLastInputAuxComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) (cur : AccInput Elem Out) (steps : List (AccStep Elem Out)) :
    (evalLastInputAuxComp a x cur steps).IsQueryBounded steps.length := by
  induction steps generalizing cur with
  | nil => exact .pure _ 0
  | cons s rest ih =>
    cases s with
    | goLeft w sib =>
      rw [List.length_cons]
      unfold evalLastInputAuxComp
      by_cases hlt : x < w
      · rw [ite_eq_left hlt]
        simpa only [Nat.add_comm] using (IsQueryBounded.query (a, cur)).bind (m := rest.length)
          fun h => ih (.node w h sib)
      · rw [ite_eq_right hlt]
        exact .pure none _
    | goRight w sib =>
      rw [List.length_cons]
      unfold evalLastInputAuxComp
      by_cases hle : w ≤ x
      · rw [ite_eq_left hle]
        simpa only [Nat.add_comm] using (IsQueryBounded.query (a, cur)).bind (m := rest.length)
          fun h => ih (.node w sib h)
      · rw [ite_eq_right hle]
        exact .pure none _

/-- Query bound for `evalLastInputComp`: at most `wit.steps.length` oracle queries. -/
theorem isQueryBounded_evalLastInputComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) (wit : AccWitness Elem Out) :
    (evalLastInputComp a x wit).IsQueryBounded wit.steps.length :=
  isQueryBounded_evalLastInputAuxComp a x (.leaf wit.lo wit.hi) wit.steps

/-- Running `evalLastInputAuxComp` against oracle `H` and then hashing the returned input equals
`evalSteps` on `H (a, cur)`. -/
private theorem run_evalLastInputAuxComp_bind {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (cur : AccInput Elem Out) (steps : List (AccStep Elem Out)) (f : Option Out → Bool),
      ((evalLastInputAuxComp a x cur steps >>= fun opt =>
          match opt with
          | none => pure (f none)
          | some u => do
            let d ← ProbOracleComp.query (a, u)
            pure (f (some d))).run fun q => pure (H q)) =
        pure (f (evalSteps a H x (H (a, cur)) steps))
  | cur, [], f => by
    simp [evalLastInputAuxComp, evalSteps, run_query]
  | cur, .goLeft w sib :: rest, f => by
    unfold evalLastInputAuxComp evalSteps
    by_cases hlt : x < w
    · rw [ite_eq_left hlt, ite_eq_left hlt, bind_assoc, run_bind, run_query, pure_bind]
      exact run_evalLastInputAuxComp_bind a H x (.node w (H (a, cur)) sib) rest f
    · rw [ite_eq_right hlt, ite_eq_right hlt, run_bind, run_pure, pure_bind]
      rfl
  | cur, .goRight w sib :: rest, f => by
    unfold evalLastInputAuxComp evalSteps
    by_cases hle : w ≤ x
    · rw [ite_eq_left hle, ite_eq_left hle, bind_assoc, run_bind, run_query, pure_bind]
      exact run_evalLastInputAuxComp_bind a H x (.node w sib (H (a, cur))) rest f
    · rw [ite_eq_right hle, ite_eq_right hle, run_bind, run_pure, pure_bind]
      rfl

/-- Depth-bounded oracle-program membership verifier. Rejects witnesses with
`maxDepth < wit.steps.length`, making at most `maxDepth + 1` oracle queries. -/
@[expose] noncomputable def verifyMemBoundedComp {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ) (a : Salt) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) : ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool :=
  if wit.steps.length ≤ maxDepth ∧ wit.lo = (x : WithBot Elem) then do
    let opt ← evalLastInputComp a x wit
    match opt with
    | none => return false
    | some u =>
      let d ← ProbOracleComp.query (a, u)
      return decide (d = root)
  else return false

/-- Depth-bounded oracle-program non-membership verifier. Rejects witnesses with
`maxDepth < wit.steps.length`, making at most `maxDepth + 1` oracle queries. -/
@[expose] noncomputable def verifyNonMemBoundedComp {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ) (a : Salt) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) : ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool :=
  if wit.steps.length ≤ maxDepth ∧ wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi then do
    let opt ← evalLastInputComp a x wit
    match opt with
    | none => return false
    | some u =>
      let d ← ProbOracleComp.query (a, u)
      return decide (d = root)
  else return false

private noncomputable def verifyGuardedBoundedComp {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ) (a : Salt) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) (guard : Prop) [Decidable guard] :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool :=
  if wit.steps.length ≤ maxDepth ∧ guard then do
    let opt ← evalLastInputComp a x wit
    match opt with
    | none => return false
    | some u =>
      let d ← ProbOracleComp.query (a, u)
      return decide (d = root)
  else return false

private theorem isQueryBounded_verifyGuardedComp {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ) (a : Salt) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) (guard : Prop) [Decidable guard] :
    (verifyGuardedBoundedComp maxDepth a root x wit guard).IsQueryBounded (maxDepth + 1) := by
  unfold verifyGuardedBoundedComp
  split_ifs with h
  · refine ((isQueryBounded_evalLastInputComp a x wit).bind (m := 1) fun opt => ?_).mono (by omega)
    cases opt with
    | none => exact .pure false 1
    | some u => exact (IsQueryBounded.query (a, u)).bind fun _ => .pure _ 0
  · exact .pure false _

private theorem run_verifyGuardedComp {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (maxDepth : ℕ) (a : Salt) (H : Salt × AccInput Elem Out → Out) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) (guard : Prop) [Decidable guard] :
    ((verifyGuardedBoundedComp maxDepth a root x wit guard).run fun q => pure (H q)) =
      pure (decide (wit.steps.length ≤ maxDepth) &&
        (decide guard &&
          (evalSteps a H x (H (a, .leaf wit.lo wit.hi)) wit.steps == some root))) := by
  unfold verifyGuardedBoundedComp evalLastInputComp
  by_cases hlen : wit.steps.length ≤ maxDepth
  · by_cases hg : guard
    · rw [ite_eq_left ⟨hlen, hg⟩]
      have h := run_evalLastInputAuxComp_bind a H x (.leaf wit.lo wit.hi) wit.steps
        (fun opt => opt == some root)
      have heq : (fun opt : Option (AccInput Elem Out) =>
            match opt with
            | none => (pure false : ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool)
            | some u => ProbOracleComp.query (a, u) >>= fun d => pure (decide (d = root))) =
          fun opt =>
            match opt with
            | none => pure ((none : Option Out) == some root)
            | some u => ProbOracleComp.query (a, u) >>= fun d => pure ((some d) == some root) := by
        funext opt
        cases opt with
        | none => rfl
        | some u =>
          refine congrArg (ProbOracleComp.query (a, u) >>= ·) ?_
          funext d
          exact congrArg pure (Bool.eq_iff_iff.mpr (by simp))
      refine (congrArg
        (fun k => ((evalLastInputAuxComp a x (.leaf wit.lo wit.hi) wit.steps >>= k).run
          fun q => pure (H q))) heq).trans ?_
      rw [h]
      simp [hlen, hg]
    · simp [hlen, hg, run_pure]
  · simp [hlen, run_pure]

/-- `verifyMemBoundedComp maxDepth` makes at most `maxDepth + 1` oracle queries. -/
theorem isQueryBounded_verifyMemBoundedComp {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ) (a : Salt) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) :
    (verifyMemBoundedComp maxDepth a root x wit).IsQueryBounded (maxDepth + 1) := by
  have h := isQueryBounded_verifyGuardedComp maxDepth a root x wit (wit.lo = (x : WithBot Elem))
  unfold verifyGuardedBoundedComp at h
  unfold verifyMemBoundedComp
  convert h
  next opt => cases opt <;> rfl

/-- `verifyNonMemBoundedComp maxDepth` makes at most `maxDepth + 1` oracle queries. -/
theorem isQueryBounded_verifyNonMemBoundedComp {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ) (a : Salt) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) :
    (verifyNonMemBoundedComp maxDepth a root x wit).IsQueryBounded (maxDepth + 1) := by
  have h := isQueryBounded_verifyGuardedComp maxDepth a root x wit
    (wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi)
  unfold verifyGuardedBoundedComp at h
  unfold verifyNonMemBoundedComp
  convert h
  next opt => cases opt <;> rfl

/-- Running `verifyMemBoundedComp` against a fixed oracle `H` agrees with `verifyMemPure` when
the witness length is within `maxDepth`, and returns `false` otherwise. -/
theorem run_verifyMemBoundedComp {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (maxDepth : ℕ) (a : Salt) (H : Salt × AccInput Elem Out → Out) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) :
    ((verifyMemBoundedComp maxDepth a root x wit).run fun q => pure (H q)) =
      pure (decide (wit.steps.length ≤ maxDepth) && verifyMemPure a H root x wit) := by
  have h := run_verifyGuardedComp maxDepth a H root x wit (wit.lo = (x : WithBot Elem))
  unfold verifyGuardedBoundedComp at h
  unfold verifyMemBoundedComp verifyMemPure
  convert h
  next opt => cases opt <;> rfl

/-- Running `verifyNonMemBoundedComp` against a fixed oracle `H` agrees with `verifyNonMemPure`
when the witness length is within `maxDepth`, and returns `false` otherwise. -/
theorem run_verifyNonMemBoundedComp {Salt Elem Out : Type} [LinearOrder Elem] [DecidableEq Out]
    (maxDepth : ℕ) (a : Salt) (H : Salt × AccInput Elem Out → Out) (root : Out) (x : Elem)
    (wit : AccWitness Elem Out) :
    ((verifyNonMemBoundedComp maxDepth a root x wit).run fun q => pure (H q)) =
      pure (decide (wit.steps.length ≤ maxDepth) && verifyNonMemPure a H root x wit) := by
  have h := run_verifyGuardedComp maxDepth a H root x wit
    (wit.lo < (x : WithBot Elem) ∧ (x : WithTop Elem) < wit.hi)
  unfold verifyGuardedBoundedComp at h
  unfold verifyNonMemBoundedComp verifyNonMemPure
  convert h
  next opt => cases opt <;> rfl

/-- Oracle program tracing authentication steps upward from `cur` into an `AccOpen`. -/
@[expose] noncomputable def traceStepsAuxComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) :
    AccOpen Elem Out → List (AccStep Elem Out) →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Option (AccOpen Elem Out))
  | cur, [] => pure (some cur)
  | cur, .goLeft w sib :: rest =>
    if x < w then do
      let d ← ProbOracleComp.query (a, .node w cur.root sib)
      traceStepsAuxComp a x (.stepLeft w cur.root sib d cur) rest
    else pure none
  | cur, .goRight w sib :: rest =>
    if w ≤ x then do
      let d ← ProbOracleComp.query (a, .node w sib cur.root)
      traceStepsAuxComp a x (.stepRight w sib cur.root d cur) rest
    else pure none

/-- Oracle program tracing a witness `wit` into an `AccOpen`. -/
@[expose] noncomputable def traceWitnessComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) (wit : AccWitness Elem Out) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Option (AccOpen Elem Out)) := do
  let d ← ProbOracleComp.query (a, .leaf wit.lo wit.hi)
  traceStepsAuxComp a x (.leaf wit.lo wit.hi d) wit.steps

/-- Query bound for `traceStepsAuxComp`. -/
private theorem isQueryBounded_traceStepsAuxComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) (cur : AccOpen Elem Out) (steps : List (AccStep Elem Out)) :
    (traceStepsAuxComp a x cur steps).IsQueryBounded steps.length := by
  induction steps generalizing cur with
  | nil => exact .pure _ 0
  | cons s rest ih =>
    cases s with
    | goLeft w sib =>
      rw [List.length_cons]
      unfold traceStepsAuxComp
      by_cases hlt : x < w
      · rw [ite_eq_left hlt]
        simpa only [Nat.add_comm] using
          (IsQueryBounded.query (a, AccInput.node w cur.root sib)).bind (m := rest.length)
            fun d => ih (.stepLeft w cur.root sib d cur)
      · rw [ite_eq_right hlt]
        exact .pure none _
    | goRight w sib =>
      rw [List.length_cons]
      unfold traceStepsAuxComp
      by_cases hle : w ≤ x
      · rw [ite_eq_left hle]
        simpa only [Nat.add_comm] using
          (IsQueryBounded.query (a, AccInput.node w sib cur.root)).bind (m := rest.length)
            fun d => ih (.stepRight w sib cur.root d cur)
      · rw [ite_eq_right hle]
        exact .pure none _

/-- Query bound for `traceWitnessComp`: at most `wit.steps.length + 1` oracle queries. -/
theorem isQueryBounded_traceWitnessComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) (wit : AccWitness Elem Out) :
    (traceWitnessComp a x wit).IsQueryBounded (wit.steps.length + 1) := by
  unfold traceWitnessComp
  exact ((IsQueryBounded.query (a, AccInput.leaf wit.lo wit.hi)).bind fun d =>
    isQueryBounded_traceStepsAuxComp a x (.leaf wit.lo wit.hi d) wit.steps).mono
    (by omega)

/-- Running `traceStepsAuxComp` against a fixed oracle `H` returns `pure (traceStepsAux ...)`. -/
private theorem run_traceStepsAuxComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (cur : AccOpen Elem Out) (steps : List (AccStep Elem Out)),
      ((traceStepsAuxComp a x cur steps).run fun q => pure (H q)) =
        pure (traceStepsAux a H x cur steps)
  | _, [] => by simp [traceStepsAuxComp, traceStepsAux, run_pure]
  | cur, .goLeft w sib :: rest => by
    unfold traceStepsAuxComp traceStepsAux
    by_cases hlt : x < w
    · rw [ite_eq_left hlt, ite_eq_left hlt, run_bind, run_query, pure_bind]
      exact run_traceStepsAuxComp a H x _ rest
    · rw [ite_eq_right hlt, ite_eq_right hlt, run_pure]
  | cur, .goRight w sib :: rest => by
    unfold traceStepsAuxComp traceStepsAux
    by_cases hle : w ≤ x
    · rw [ite_eq_left hle, ite_eq_left hle, run_bind, run_query, pure_bind]
      exact run_traceStepsAuxComp a H x _ rest
    · rw [ite_eq_right hle, ite_eq_right hle, run_pure]

/-- Running `traceWitnessComp` against a fixed oracle `H` returns `pure (traceWitness ...)`. -/
theorem run_traceWitnessComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) (wit : AccWitness Elem Out) :
    ((traceWitnessComp a x wit).run fun q => pure (H q)) = pure (traceWitness a H x wit) := by
  unfold traceWitnessComp traceWitness
  rw [run_bind, run_query, pure_bind]
  exact run_traceStepsAuxComp a H x _ wit.steps

/-- Oracle-program evaluator for an `AccTree`. -/
@[expose] noncomputable def evalTreeComp {Salt Elem Out : Type}
    (a : Salt) : AccTree Elem → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Out
  | .leaf lo hi => ProbOracleComp.query (a, .leaf lo hi)
  | .branch w L R => do
    let hl ← evalTreeComp a L
    let hr ← evalTreeComp a R
    ProbOracleComp.query (a, .node w hl hr)

/-- Query bound for `evalTreeComp`: at most `t.size` oracle queries. -/
theorem isQueryBounded_evalTreeComp {Salt Elem Out : Type} (a : Salt) :
    ∀ (t : AccTree Elem), (evalTreeComp (Out := Out) a t).IsQueryBounded t.size
  | .leaf lo hi => IsQueryBounded.query (a, AccInput.leaf lo hi)
  | .branch w L R => by
    unfold evalTreeComp AccTree.size
    exact ((isQueryBounded_evalTreeComp a L).bind fun hl =>
      (isQueryBounded_evalTreeComp a R).bind fun hr =>
        IsQueryBounded.query (a, AccInput.node w hl hr)).mono (by omega)

/-- Running `evalTreeComp` against a fixed oracle `H` returns `pure (evalTree a H t)`. -/
theorem run_evalTreeComp {Salt Elem Out : Type}
    (a : Salt) (H : Salt × AccInput Elem Out → Out) :
    ∀ (t : AccTree Elem), ((evalTreeComp a t).run fun q => pure (H q)) = pure (evalTree a H t)
  | .leaf lo hi => by simp [evalTreeComp, evalTree, run_query]
  | .branch w L R => by
    simp [evalTreeComp, evalTree, run_bind, run_query, run_evalTreeComp a H L,
      run_evalTreeComp a H R]

/-- Oracle-program counterpart of `openTree`. -/
@[expose] noncomputable def openTreeComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) :
    AccTree Elem → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (AccOpen Elem Out)
  | .leaf lo hi => do
    let d ← ProbOracleComp.query (a, .leaf lo hi)
    return .leaf lo hi d
  | .branch w L R =>
    if x < w then do
      let oL ← openTreeComp a x L
      let hR ← evalTreeComp a R
      let d ← ProbOracleComp.query (a, .node w oL.root hR)
      return .stepLeft w oL.root hR d oL
    else do
      let hL ← evalTreeComp a L
      let oR ← openTreeComp a x R
      let d ← ProbOracleComp.query (a, .node w hL oR.root)
      return .stepRight w hL oR.root d oR

/-- Query bound for `openTreeComp`: at most `t.size` oracle queries. -/
theorem isQueryBounded_openTreeComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (x : Elem) :
    ∀ (t : AccTree Elem), (openTreeComp (Out := Out) a x t).IsQueryBounded t.size
  | .leaf lo hi => by
    unfold openTreeComp AccTree.size
    exact (IsQueryBounded.query (a, AccInput.leaf lo hi)).bind fun _ => .pure _ 0
  | .branch w L R => by
    unfold openTreeComp AccTree.size
    split_ifs
    · exact ((isQueryBounded_openTreeComp a x L).bind fun oL =>
        (isQueryBounded_evalTreeComp a R).bind fun hR =>
          (IsQueryBounded.query (a, AccInput.node w oL.root hR)).bind fun _ => .pure _ 0).mono
        (by omega)
    · exact ((isQueryBounded_evalTreeComp a L).bind fun hL =>
        (isQueryBounded_openTreeComp a x R).bind fun oR =>
          (IsQueryBounded.query (a, AccInput.node w hL oR.root)).bind fun _ => .pure _ 0).mono
        (by omega)

/-- Running `openTreeComp` against a fixed oracle `H` yields `pure (openTree a H x t)`. -/
theorem run_openTreeComp {Salt Elem Out : Type} [LinearOrder Elem]
    (a : Salt) (H : Salt × AccInput Elem Out → Out) (x : Elem) :
    ∀ (t : AccTree Elem), ((openTreeComp a x t).run fun q => pure (H q)) = pure (openTree a H x t)
  | .leaf lo hi => by simp [openTreeComp, openTree, run_query]
  | .branch w L R => by
    unfold openTreeComp openTree
    split_ifs
    · simp [run_bind, run_query, run_openTreeComp a H x L, run_evalTreeComp a H R]
    · simp [run_bind, run_query, run_evalTreeComp a H L, run_openTreeComp a H x R]

end Cslib.Crypto.AIROM.SaltedAccumulator
