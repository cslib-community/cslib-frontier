/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.CombinatoryLogic.LambdaInterpretation
public import Cslib.Languages.CombinatoryLogic.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.MultiApp

/-!
# Bracket abstraction with lambda-term arguments

An SKI polynomial can be interpreted at arbitrary locally closed lambda terms. The existing
bracket-abstraction compiler remains correct for these arguments: interpreting its compiled
combinator and applying it to the arguments beta-reduces to the polynomial's interpretation.
The arguments may contain free variables and need not arise from SKI expressions.

This connects the combinatory completeness construction of [Selinger2013], Theorem 5.1 and
Remark 5.3, to the existing locally nameless reduction relation. It reuses `Polynomial.elimVar`
and `Polynomial.toSKI`; the new results concern their interpretation in lambda calculus.

## Main definitions

* `Polynomial.interpretLambda`: interpret an SKI polynomial at arbitrary lambda-term arguments.

## Main results

* `Polynomial.elimVar_interpretLambda`: eliminating one variable implements substitution of
  an arbitrary locally closed lambda argument.
* `Polynomial.toSKI_toLambda`: the bracket-abstraction compiler is correct for lambda arguments.

## References

* [Selinger2013], Theorem 5.1 and Remark 5.3.
-/

public section

namespace Cslib.SKI.Polynomial

open LambdaCalculus.LocallyNameless.Untyped Term

universe u

variable {Var : Type u}

/-- Interpret a polynomial by replacing its holes with the given lambda terms. -/
@[expose] def interpretLambda {n : Nat} (p : SKI.Polynomial n) (args : List (Term Var))
    (length : args.length = n) : Term Var :=
  match p with
  | .term c => c.toLambda
  | .var i => args[i]
  | .app p q => Term.app (interpretLambda p args length) (interpretLambda q args length)

/-- Polynomial interpretation agrees with SKI evaluation on interpreted SKI arguments. -/
theorem interpretLambda_eval {n : Nat} (p : SKI.Polynomial n) (args : List SKI)
    (length : args.length = n) :
    interpretLambda (Var := Var) p (args.map SKI.toLambda) (by simpa using length) =
      (p.eval args length).toLambda := by
  induction p with
  | term c => rfl
  | var i => simp [interpretLambda, eval]
  | app p q ihp ihq => simp [interpretLambda, eval, SKI.toLambda, ihp, ihq]

/-- Interpreting locally closed arguments yields a locally closed lambda term. -/
theorem interpretLambda_lc {n : Nat} (p : SKI.Polynomial n) {args : List (Term Var)}
    (length : args.length = n) (closed : ∀ t ∈ args, t.LC) :
    (interpretLambda p args length).LC := by
  induction p with
  | term c => exact c.toLambda_lc
  | var i => exact closed _ (List.getElem_mem ..)
  | app p q ihp ihq => exact .app ihp ihq

variable [HasFresh Var]

/-- Eliminating the last hole correctly substitutes an arbitrary locally closed lambda term. -/
theorem elimVar_interpretLambda {n : Nat} (p : SKI.Polynomial (n + 1))
    {args : List (Term Var)} (length : args.length = n) (closed : ∀ t ∈ args, t.LC)
    (z : Term Var) (hz : z.LC) :
    Relation.ReflTransGen FullBeta ((interpretLambda p.elimVar args length).app z)
      (interpretLambda p (args ++ [z]) (by simp [length])) := by
  induction p with
  | term c =>
    simpa only [elimVar, interpretLambda] using
      (SKI.toLambda_K_app c.toLambda z c.toLambda_lc hz).to_reflTransGen
  | var i =>
    rw [elimVar]
    split_ifs with hi
    · have h : (args ++ [z])[i]'(by simpa [length] using i.isLt) = args[↑i] := by grind
      simp_rw [interpretLambda, h, Fin.getElem_fin, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
      exact (SKI.toLambda_K_app _ z (closed _ (List.getElem_mem ..)) hz).to_reflTransGen
    · replace hi := Nat.eq_of_lt_succ_of_not_lt i.isLt hi
      have app_length : (args ++ [z]).length = n + 1 := by simpa
      have h : (args ++ [z])[n]'(by rw [app_length]; exact Nat.lt_add_one n) = z := by
        rw [List.getElem_append_right] <;> simp [length]
      simp_rw [interpretLambda, Fin.getElem_fin, hi, h]
      exact .single (SKI.toLambda_I_app z hz)
  | app p q ihp ihq =>
    let a := interpretLambda p.elimVar args length
    let b := interpretLambda q.elimVar args length
    have ha : a.LC := p.elimVar.interpretLambda_lc length closed
    have hb : b.LC := q.elimVar.interpretLambda_lc length closed
    have extended_closed : ∀ t ∈ args ++ [z], t.LC :=
      List.forall_mem_append.mpr ⟨closed, List.forall_mem_singleton.mpr hz⟩
    change Relation.ReflTransGen FullBeta (((S.toLambda.app a).app b).app z) _
    refine (SKI.toLambda_S_app a b z ha hb hz).to_reflTransGen.trans ?_
    refine (FullBeta.redex_app_l_cong ihp (.app hb hz)).trans ?_
    exact FullBeta.redex_app_r_cong ihq (p.interpretLambda_lc _ extended_closed)

/-- Compiled bracket abstraction implements the polynomial on arbitrary lambda arguments. -/
theorem toSKI_toLambda {n : Nat} (p : SKI.Polynomial n) (args : List (Term Var))
    (length : args.length = n) (closed : ∀ t ∈ args, t.LC) :
    Relation.ReflTransGen FullBeta (p.toSKI.toLambda.multiApp args)
      (interpretLambda p args length) := by
  induction n generalizing args with
  | zero =>
    have he : args = [] := List.length_eq_zero_iff.mp length
    subst args
    rw [multiApp, toSKI, varFreeToSKI]
    rw [← interpretLambda_eval p [] rfl]
    rfl
  | succ n ih =>
    obtain ⟨ys, z, rfl⟩ : ∃ ys z, args = ys ++ [z] := by
      rcases List.eq_nil_or_concat args with he | ⟨ys, z, he⟩
      · simp [he] at length
      · exact ⟨ys, z, by simpa only [List.concat_eq_append] using he⟩
    have hys : ys.length = n := by simpa using length
    have hclosed : ∀ t ∈ ys, t.LC := fun t ht => closed t (List.mem_append_left _ ht)
    have hz : z.LC := closed z (by simp)
    rw [toSKI, multiApp_tail]
    exact (FullBeta.redex_app_l_cong (ih p.elimVar ys hys hclosed) hz).trans
      (p.elimVar_interpretLambda hys hclosed z hz)

end Cslib.SKI.Polynomial
