/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.CombinatoryLogic.LambdaBracketAbstraction

open Cslib LambdaCalculus.LocallyNameless.Untyped Term

-- The arguments are free lambda variables, and their ordering is observable in the result.
example :
    let p : SKI.Polynomial 2 := .app (.var 1) (.var 0)
    Relation.ReflTransGen FullBeta
      ((p.toSKI.toLambda : Term Nat).multiApp [fvar 7, fvar 11])
      (app (fvar 11) (fvar 7)) := by
  intro p
  simpa [p, SKI.Polynomial.interpretLambda] using
    p.toSKI_toLambda [fvar 7, fvar 11] rfl (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact .fvar _)

-- Negative witnesses: free variables and dangling bound indices are rejected.
example : SKI.ofLambda? (fvar (0 : Nat)) = none := rfl
example : SKI.ofLambda? (bvar 0 : Term Nat) = none := rfl

-- Positive witness: compiling `λx. x x` yields a combinator reducing back to `λx. x x`.
example : ∃ c : SKI, SKI.ofLambda? ((app (bvar 0) (bvar 0)).abs : Term Nat) = some c ∧
    Relation.ReflTransGen FullBeta (c.toLambda : Term Nat) (app (bvar 0) (bvar 0)).abs := by
  have h : (SKI.ofLambda? ((app (bvar 0) (bvar 0)).abs : Term Nat)).isSome := by
    rw [SKI.ofLambda?_isSome_iff]
    exact ⟨.abs ∅ _ fun x _ => .app (.fvar x) (.fvar x), by simp⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  exact ⟨c, hc, SKI.toLambda_ofLambda? hc⟩

-- Extensional `I`, `K`, `S` weak-reduction laws for `ofLambda? ∘ toLambda` via `toSKI_correct`.
open scoped SKI in
example (x : SKI) :
    ∃ c, SKI.ofLambda? (SKI.I.toLambda : Term Nat) = some c ∧ (c ⬝ x) ↠ x :=
  ⟨.I, rfl, SKI.MRed.I x⟩

open scoped SKI in
example (x y : SKI) :
    ∃ c, SKI.ofLambda? (SKI.K.toLambda : Term Nat) = some c ∧ (c ⬝ x ⬝ y) ↠ x :=
  ⟨(&0 : SKI.Polynomial 2).toSKI, rfl,
    (&0 : SKI.Polynomial 2).toSKI_correct [x, y] rfl⟩

open scoped SKI in
example (x y z : SKI) :
    ∃ c, SKI.ofLambda? (SKI.S.toLambda : Term Nat) = some c ∧
      (c ⬝ x ⬝ y ⬝ z) ↠ x ⬝ z ⬝ (y ⬝ z) :=
  ⟨((&0 ⬝' &2) ⬝' (&1 ⬝' &2) : SKI.Polynomial 3).toSKI, rfl,
    ((&0 ⬝' &2) ⬝' (&1 ⬝' &2) : SKI.Polynomial 3).toSKI_correct [x, y, z] rfl⟩
