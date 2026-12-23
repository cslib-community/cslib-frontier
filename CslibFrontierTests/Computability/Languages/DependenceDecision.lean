/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.DependenceDecision
import CslibFrontier.Computability.Languages.Code.ImplicationalConditions
meta import CslibFrontier.Computability.Languages.Code.DependenceDecision

/-!
# Executable checks for the Theorem 9.2 decision procedure

Runs `PointedPredicate.IsInvariant.decidableNotMemAccepts` (Jürgensen–Konstantinidis,
Theorem 9.2) for the dependence systems of p-infix codes (condition `I_pi`) and of s-infix codes
(condition `I_si`) on small DFAs over `Bool`. Each branch of the procedure is exercised: the empty
language (independent for both), `0*1` and `1*0` (p-infix codes that are not s-infix codes),
`01*` (an s-infix code), `0⁺` (neither; non-erasing syntactic morphism, decided on the transition
monoid) and the words containing `1` (neither; the syntactic morphism erases `0`).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.DependenceDecision

open Cslib.Language

/-- A DFA for `0*1`: state `0` reads zeros, `1` accepts, `2` is a sink. -/
def zeroStarOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 0) else 2, 0, {1}⟩

/-- A DFA for `1*0`. -/
def oneStarZero : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 0 else 1) else 2, 0, {1}⟩

/-- A DFA for `01*`. -/
def zeroOneStar : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 ∧ !b then 1 else if q = 1 ∧ b then 1 else 2, 0, {1}⟩

/-- A DFA for `0⁺`. -/
def zeroPlus : DFA Bool (Fin 3) :=
  ⟨fun q b => if b ∨ q = 2 then 2 else 1, 0, {1}⟩

/-- A DFA for the words containing `1`. -/
def containsOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if b ∨ q = 1 then 1 else 0, 0, {1}⟩

/-- A DFA accepting nothing. -/
def emptyLang : DFA Bool (Fin 3) :=
  ⟨fun _ _ => 0, 0, {1}⟩

instance : DecidablePred (· ∈ zeroStarOne.accept) := fun q => inferInstanceAs (Decidable (q = 1))
instance : DecidablePred (· ∈ oneStarZero.accept) := fun q => inferInstanceAs (Decidable (q = 1))
instance : DecidablePred (· ∈ zeroOneStar.accept) := fun q => inferInstanceAs (Decidable (q = 1))
instance : DecidablePred (· ∈ zeroPlus.accept) := fun q => inferInstanceAs (Decidable (q = 1))
instance : DecidablePred (· ∈ containsOne.accept) := fun q => inferInstanceAs (Decidable (q = 1))
instance : DecidablePred (· ∈ emptyLang.accept) := fun q => inferInstanceAs (Decidable (q = 1))

/-- None of the DFAs above accepts the empty word: the start state `0` is not accepting. -/
theorem startNotAccept : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide

/-- The condition `I_pi` is decidable on finite pointed monoids. -/
def decPInfix (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
    [DecidablePred (· ∈ A)] : Decidable (pInfixCondition N A) :=
  inferInstanceAs (Decidable (∀ u ∈ A, ∀ x y : N, x * u * y ∈ A → y = 1))

/-- The condition `I_si` is decidable on finite pointed monoids. -/
def decSInfix (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
    [DecidablePred (· ∈ A)] : Decidable (sInfixCondition N A) :=
  inferInstanceAs (Decidable (∀ u ∈ A, ∀ x y : N, x * u * y ∈ A → x = 1))

/-- Theorem 9.2 for the dependence system of p-infix codes. -/
def decPInfixAccepts {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q)
    [DecidablePred (· ∈ M.accept)] (h0 : [] ∉ M.accepts) :
    Decidable (M.accepts ∉ {L : Language Bool | ¬IsPInfix L}) :=
  isInvariant_pInfixCondition.decidableNotMemAccepts decPInfix
    (fun _ _ => not_not.trans pInfixCondition_iff.symm)
    (fun _ _ hu hL => homSyntacticMonoid_nonErasing_of_isPrefixFree
      (not_not.mp hL).isPrefixFree hu) M h0

/-- Theorem 9.2 for the dependence system of s-infix codes. -/
def decSInfixAccepts {Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA Bool Q)
    [DecidablePred (· ∈ M.accept)] (h0 : [] ∉ M.accepts) :
    Decidable (M.accepts ∉ {L : Language Bool | ¬IsSInfix L}) :=
  isInvariant_sInfixCondition.decidableNotMemAccepts decSInfix
    (fun _ _ => not_not.trans sInfixCondition_iff.symm)
    (fun _ _ hu hL => homSyntacticMonoid_nonErasing_of_isSuffixFree
      (not_not.mp hL).isSuffixFree hu) M h0

#guard (decPInfixAccepts emptyLang startNotAccept).decide
#guard (decPInfixAccepts zeroStarOne startNotAccept).decide
#guard (decPInfixAccepts oneStarZero startNotAccept).decide
#guard !(decPInfixAccepts zeroPlus startNotAccept).decide
#guard !(decPInfixAccepts containsOne startNotAccept).decide

#guard (decSInfixAccepts emptyLang startNotAccept).decide
#guard (decSInfixAccepts zeroOneStar startNotAccept).decide
#guard !(decSInfixAccepts zeroStarOne startNotAccept).decide
#guard !(decSInfixAccepts zeroPlus startNotAccept).decide
#guard !(decSInfixAccepts containsOne startNotAccept).decide

-- The words containing `1` take the erasing branch: the syntactic morphism erases `0`.
#guard !decide (∀ w, containsOne.accepts.homSyntacticMonoid w = 1 → w = 1)
#guard decide (∀ w, zeroPlus.accepts.homSyntacticMonoid w = 1 → w = 1)

end CslibFrontierTests.DependenceDecision
