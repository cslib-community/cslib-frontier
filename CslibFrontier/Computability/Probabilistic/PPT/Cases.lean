/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Case analysis for strict polynomial-time probabilistic programs

An efficiently computed optional value selects a branch that retains the original input.
For a sum paired with the input, each branch receives its own payload. Both
rules allow empty payload types.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Branch on an efficiently computed option, retaining the input in an oracle program. -/
theorem IsOraclePPTOn.optionElimWithInput {Operation Caller α β : Type} [DecidableEq Operation]
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    {opt : Caller → Option α}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    {onNone : Caller → WordOracleComp Operation β}
    {onSome : Caller → α → WordOracleComp Operation β}
    (hNone : IsOraclePPTOn encIn encOut onNone)
    (hSome : IsOraclePPTOn (encProd encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match opt a with
      | none => onNone a
      | some x => onSome a x := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨dflt⟩⟩
  · refine hNone.congr fun a State oracle st => ?_
    cases hx : opt a with
    | none => rfl
    | some x => exact isEmptyElim x
  have hcond : IsOraclePPTOn encIn encOut fun a =>
      if (opt a).isSome then onSome a ((opt a).getD dflt) else onNone a :=
    IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hopt)
      (hSome.preprocess
        (ComputableInPolyTime.id'.prod
          (ComputableInPolyTime.optionGetDWithInput hopt (ComputableInPolyTime.const dflt))))
      hNone
  refine hcond.congr fun a State oracle s => ?_
  cases h : opt a <;> simp

/-- Branch on an efficiently computed option, retaining the input in a closed program. -/
theorem IsPPTOn.optionElimWithInput {Caller α β : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    {opt : Caller → Option α}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    {onNone : Caller → ProbComp β} {onSome : Caller → α → ProbComp β}
    (hNone : IsPPTOn encIn encOut onNone)
    (hSome : IsPPTOn (encProd encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsPPTOn encIn encOut fun a => match opt a with
      | none => onNone a
      | some x => onSome a x := by
  apply IsOraclePPTOn.isPPTOn
  refine (IsOraclePPTOn.optionElimWithInput hopt
    (onSome := fun a x => ProbOracleComp.sample (onSome a x))
    (hNone.isOraclePPTOn (Operation := Empty)) hSome.isOraclePPTOn).congr ?_
  intro a State oracle st
  cases hx : opt a <;> rfl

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
  rcases isEmpty_or_nonempty α with hα | ⟨⟨fallback⟩⟩
  · have hright : ComputableInPolyTime (Sum.elim (fun x : α => isEmptyElim x) id)
        (encSum encA encB) encB :=
      ComputableInPolyTime.sumElim (.of_finite _) .id'
    refine (hInr.preprocess ((ComputableInPolyTime.fst encIn (encSum encA encB)).prod
      (hright.comp (ComputableInPolyTime.snd _ _)))).congr ?_
    rintro ⟨c, x | y⟩
    · exact isEmptyElim x
    · rfl
  have h := IsPPTOn.optionElimWithInput
    (opt := fun p : Caller × (α ⊕ β) => p.2.getRight?)
    (onNone := fun p => inlFn (p.1, p.2.getLeft?.getD fallback))
    (onSome := fun p y => inrFn (p.1, y))
    (encIn := encProd encIn (encSum encA encB)) (encA := encB)
    (by fun_prop) (hInl.preprocess (by fun_prop)) (hInr.preprocess (by fun_prop))
  exact h.congr fun ⟨_, s⟩ => by cases s <;> rfl

end Cslib.Probability
