/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Case analysis for strict polynomial-time probabilistic programs

An efficiently computed optional value selects a branch that retains the original input.
For a sum paired with the input, each branch receives its own payload. Both
rules allow empty payload types.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Branch on an efficiently computed option, retaining the input in a closed program. -/
@[fun_prop]
theorem IsPPTOn.optionElim {Caller α β : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    {opt : Caller → Option α}
    (hopt : ComputableInPolyTime opt encIn (encSilentOption encA))
    {onNone : Caller → ProbComp β} {onSome : Caller → α → ProbComp β}
    (hNone : IsPPTOn encIn encOut onNone)
    (hSome : IsPPTOn (encProd encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsPPTOn encIn encOut (fun a => (opt a).elim (onNone a) (onSome a)) := by
  apply IsOraclePPTOn.isPPTOn
  exact (IsOraclePPTOn.optionElim hopt
    (onSome := fun a x => ProbOracleComp.sample (onSome a x))
    (hNone.isOraclePPTOn (Operation := Empty)) hSome.isOraclePPTOn).of_eq
    fun a => by cases opt a <;> rfl

/-- Eliminate the sum component of an encoded pair, giving each branch the other component. -/
theorem IsPPTOn.sumElimSnd {Caller α β γ : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encOut : γ ↪ List Bool}
    {inlFn : Caller × α → ProbComp γ}
    {inrFn : Caller × β → ProbComp γ}
    (hInl : IsPPTOn (encProd encIn encA) encOut inlFn)
    (hInr : IsPPTOn (encProd encIn encB) encOut inrFn) :
    IsPPTOn (encProd encIn (encSum encA encB)) encOut fun p =>
      Sum.elim (fun v => inlFn (p.1, v)) (fun v => inrFn (p.1, v)) p.2 := by
  apply IsOraclePPTOn.isPPTOn
  exact (IsOraclePPTOn.sumElimSnd (hInl.isOraclePPTOn (Operation := Empty))
    hInr.isOraclePPTOn).of_eq fun ⟨_, s⟩ => by cases s <;> rfl

end Cslib.Probability
