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
* `Polynomial.ofLambda?`: translate a lambda term with bound indices below `n` and no free
  variables into an `SKI.Polynomial n` via `Polynomial.elimVar`.
* `SKI.ofLambda?`: translate a closed, locally closed lambda term into an `SKI` combinator.

## Main results

* `Polynomial.elimVar_interpretLambda`: eliminating one variable implements substitution of
  an arbitrary locally closed lambda argument.
* `Polynomial.toSKI_toLambda`: the bracket-abstraction compiler is correct for lambda arguments.
* `Polynomial.ofLambda?_isSome_iff`: `Polynomial.ofLambda? n t` succeeds iff `LcAt n t` and
  `t.fv = ∅`.
* `SKI.ofLambda?_isSome_iff`: `SKI.ofLambda? t` succeeds iff `t.LC` and `t.fv = ∅`.
* `SKI.toLambda_ofLambda?`: for every compiled closed term `c`, `c.toLambda` full beta-reduces
  to the original lambda term `t`.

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

omit [HasFresh Var] in
/-- Translate a lambda term with bound indices below `n` and no free variables to an `n`-variable
SKI polynomial, mapping de Bruijn index `i` to de Bruijn level `n - 1 - i` so that `elimVar`
binds the innermost abstraction. Returns `none` on free variables or dangling bound indices. -/
@[expose] def ofLambda? (n : Nat) : Term Var → Option (SKI.Polynomial n)
  | .bvar i => if h : i < n then some (.var ⟨n - 1 - i, by omega⟩) else none
  | .fvar _ => none
  | .abs body => (ofLambda? (n + 1) body).map elimVar
  | .app f a => do
      let pf ← ofLambda? n f
      let pa ← ofLambda? n a
      some (.app pf pa)

omit [HasFresh Var] in
/-- `ofLambda? n t` succeeds precisely when all bound indices of `t` lie below `n` and `t` has no
free variables. -/
theorem ofLambda?_isSome_iff [DecidableEq Var] (n : Nat) (t : Term Var) :
    (ofLambda? n t).isSome ↔ LcAt n t ∧ t.fv = ∅ := by
  induction t generalizing n with
  | bvar i =>
    by_cases h : i < n <;> simp [ofLambda?, h]
  | fvar x => simp [ofLambda?]
  | abs body ih =>
    simpa [ofLambda?, Option.isSome_map] using ih (n + 1)
  | app f a ihf iha =>
    have hf' := ihf n
    have ha' := iha n
    cases hf : ofLambda? n f <;> cases ha : ofLambda? n a <;>
      simp_all [ofLambda?, Finset.union_eq_empty]

omit [HasFresh Var] in
private def openAt (args : List (Term Var)) (k : Nat) : Term Var → Term Var
  | .bvar i =>
      if h : k ≤ i ∧ i < k + args.length then
        args[k + args.length - 1 - i]'(by omega)
      else
        .bvar i
  | .fvar x => .fvar x
  | .abs body => .abs (openAt args (k + 1) body)
  | .app f a => .app (openAt args k f) (openAt args k a)

omit [HasFresh Var] in
private theorem openAt_nil (k : Nat) (t : Term Var) : openAt [] k t = t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openAt, List.length_nil, Nat.add_zero]
    split_ifs <;> [omega; rfl]
  | fvar _ => rfl
  | abs body ih => exact congrArg Term.abs (ih (k + 1))
  | app f a ihf iha => exact congrArg₂ Term.app (ihf k) (iha k)

private theorem openRec_openAt (args : List (Term Var)) (closed : ∀ u ∈ args, u.LC)
    (z : Term Var) (k : Nat) (t : Term Var) :
    openRec k z (openAt args (k + 1) t) = openAt (args ++ [z]) k t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openAt, List.length_append, List.length_singleton]
    by_cases h₁ : k + 1 ≤ i ∧ i < k + 1 + args.length
    · rw [dite_eq_left h₁, dite_eq_left (by omega),
        open_lc k z _ (closed _ (List.getElem_mem ..)), List.getElem_append_left (by omega)]
      congr 1
      omega
    · rw [dite_eq_right h₁, openRec_bvar]
      by_cases hki : k = i
      · subst hki
        rw [ite_eq_left rfl, dite_eq_left (by omega)]
        simp
      · rw [ite_eq_right hki, dite_eq_right (by omega)]
  | fvar _ => rfl
  | abs body ih => simp only [openAt, openRec, ih (k + 1)]
  | app f a ihf iha => simp only [openAt, openRec, ihf k, iha k]

private theorem elimVar_interpretLambda_abs {n : Nat} (p : SKI.Polynomial (n + 1))
    {args : List (Term Var)} (length : args.length = n) (closed : ∀ t ∈ args, t.LC) :
    ∃ body : Term Var,
      Relation.ReflTransGen FullBeta (interpretLambda p.elimVar args length) body.abs ∧
      ∀ x : Var, Relation.ReflTransGen FullBeta (body ^ fvar x)
        (interpretLambda p (args ++ [fvar x]) (by simp [length])) := by
  cases p with
  | term c =>
    refine ⟨c.toLambda, .single (.base (.beta (SKI.toLambda_lc K) c.toLambda_lc)), fun x => ?_⟩
    simpa [open', interpretLambda, open_lc 0 (fvar x) c.toLambda c.toLambda_lc] using .refl
  | var i =>
    by_cases hi : (i : Nat) < n
    · have hi' : i.val < args.length := length.symm ▸ hi
      have hlc : args[i.val].LC := closed _ (List.getElem_mem ..)
      refine ⟨args[i.val], ?_, fun x => ?_⟩
      · simp only [elimVar, hi, ↓reduceDIte, interpretLambda, Fin.getElem_fin, Fin.val_ofNat,
          Nat.mod_eq_of_lt hi]
        exact .single (.base (.beta (SKI.toLambda_lc K) hlc))
      · simpa [open', interpretLambda, List.getElem_append_left hi', open_lc 0 (fvar x) _ hlc]
          using .refl
    · have heq : (i : Nat) = n := Nat.eq_of_lt_succ_of_not_lt i.isLt hi
      refine ⟨.bvar 0, by simpa [elimVar, hi, interpretLambda, SKI.toLambda] using .refl,
        fun x => by simpa [open', openRec, interpretLambda, heq, ← length] using .refl⟩
  | app p q =>
    let a := interpretLambda p.elimVar args length
    let b := interpretLambda q.elimVar args length
    have ha : a.LC := p.elimVar.interpretLambda_lc length closed
    have hb : b.LC := q.elimVar.interpretLambda_lc length closed
    refine ⟨.app (.app a (.bvar 0)) (.app b (.bvar 0)),
      (SKI.toLambda_S_app_two a b ha hb).to_reflTransGen, fun x => ?_⟩
    simp only [open', openRec, open_lc 0 (fvar x) a ha, open_lc 0 (fvar x) b hb, ↓reduceIte]
    have hclosed' : ∀ u ∈ args ++ [fvar x], u.LC :=
      List.forall_mem_append.mpr ⟨closed, List.forall_mem_singleton.mpr (.fvar x)⟩
    exact (FullBeta.redex_app_l_cong (p.elimVar_interpretLambda length closed (fvar x) (.fvar x))
      (.app hb (.fvar x))).trans
      (FullBeta.redex_app_r_cong (q.elimVar_interpretLambda length closed (fvar x) (.fvar x))
        (p.interpretLambda_lc _ hclosed'))

private theorem ofLambda?_interpretLambda {n : Nat} {t : Term Var} {p : SKI.Polynomial n}
    (ht : ofLambda? n t = some p) {args : List (Term Var)} (length : args.length = n)
    (closed : ∀ u ∈ args, u.LC) :
    Relation.ReflTransGen FullBeta (interpretLambda p args length) (openAt args 0 t) := by
  classical
  induction t generalizing n args with
  | bvar i =>
    simp only [ofLambda?] at ht
    split_ifs at ht with hi
    cases ht
    simp only [interpretLambda, Fin.getElem_fin, openAt, Nat.zero_add, length]
    rw [dite_eq_left ⟨Nat.zero_le i, hi⟩]
  | fvar _ => cases ht
  | abs body ih =>
    simp only [ofLambda?, Option.map_eq_some_iff] at ht
    rcases ht with ⟨q, hq, rfl⟩
    obtain ⟨b, hb₁, hb₂⟩ := elimVar_interpretLambda_abs q length closed
    refine hb₁.trans (FullBeta.redex_abs_cong ∅ fun x _ => ?_)
    have hclosed' : ∀ u ∈ args ++ [fvar x], u.LC :=
      List.forall_mem_append.mpr ⟨closed, List.forall_mem_singleton.mpr (.fvar x)⟩
    have hrec := ih hq (args := args ++ [fvar x]) (by simp [length]) hclosed'
    rw [show (openAt args 1 body) ^ fvar x = openAt (args ++ [fvar x]) 0 body from
      openRec_openAt args closed (fvar x) 0 body]
    exact (hb₂ x).trans hrec
  | app f a ihf iha =>
    simp only [ofLambda?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
    rcases ht with ⟨pf, hpf, pa, hpa, hseq⟩
    cases hseq
    have hf := ihf hpf length closed
    have ha := iha hpa length closed
    have hflc : (openAt args 0 f).LC := by
      rcases FullBeta.steps_lc_or_rfl hf with ⟨_, h⟩ | heq
      · exact h
      · exact heq ▸ pf.interpretLambda_lc length closed
    exact (FullBeta.redex_app_l_cong hf (pa.interpretLambda_lc length closed)).trans
      (FullBeta.redex_app_r_cong ha hflc)

end Cslib.SKI.Polynomial

namespace Cslib.SKI

open LambdaCalculus.LocallyNameless.Untyped Term

universe u

variable {Var : Type u}

/-- Translate a closed, locally closed lambda term into an `SKI` combinator via iterated bracket
abstraction (`Polynomial.elimVar`). Returns `none` if the term has free variables or dangling
bound indices. -/
@[expose] def ofLambda? (t : Term Var) : Option SKI :=
  (Polynomial.ofLambda? 0 t).map Polynomial.varFreeToSKI

/-- `SKI.ofLambda? t` succeeds precisely when `t` is locally closed and has no free variables. -/
theorem ofLambda?_isSome_iff [DecidableEq Var] [HasFresh Var] (t : Term Var) :
    (ofLambda? t).isSome ↔ t.LC ∧ t.fv = ∅ := by
  simp only [ofLambda?, Option.isSome_map, Polynomial.ofLambda?_isSome_iff, lcAt_iff_LC]

/-- Forward `λ → SKI → λ` round-trip: interpreting the compiled combinator of a closed lambda term
full beta-reduces back to the original term. -/
theorem toLambda_ofLambda? [HasFresh Var] {t : Term Var} {c : SKI} (h : ofLambda? t = some c) :
    Relation.ReflTransGen FullBeta (c.toLambda : Term Var) t := by
  simp only [ofLambda?, Option.map_eq_some_iff] at h
  rcases h with ⟨p, hp, rfl⟩
  have hred := Polynomial.ofLambda?_interpretLambda hp (args := []) rfl (by simp)
  have heval : p.interpretLambda ([] : List (Term Var)) rfl = p.varFreeToSKI.toLambda :=
    Polynomial.interpretLambda_eval p [] rfl
  rwa [heval, Polynomial.openAt_nil] at hred

end Cslib.SKI
