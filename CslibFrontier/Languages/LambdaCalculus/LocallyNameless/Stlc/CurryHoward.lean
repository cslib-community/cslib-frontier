/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic

/-!
# Hilbert-style implicational provability and STLC inhabitation

This module defines Hilbert-style `S`/`K` provability (`HilbertProvable`) over simple types
`Stlc.Ty Base` (the implicational fragment of intuitionistic propositional logic), proves the
deduction theorem, and establishes the propositional equivalence (`↔`) between `Stlc.Typing`
inhabitation and `HilbertProvable` for every well-formed context. This states a
provability/inhabitation equivalence, not a bijection or isomorphism between proof derivations and
lambda terms.

## Main definitions

* `HilbertProvable`: Hilbert-style provability from the `K` and `S` axiom schemas and modus ponens.

## Main results

* `HilbertProvable.deduction`: the deduction theorem for `HilbertProvable`.
* `inhabited_iff_hilbertProvable`: in any well-formed context `Γ`, a simple type `τ` is inhabited
  by a typed lambda term iff `τ` is Hilbert-provable from `Γ.map Sigma.snd`.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped Untyped.Term Context Ty

universe u v

variable {Var : Type u} {Base : Type v}

/-- Hilbert-style `S`/`K` provability for the implicational fragment over `Ty Base`. -/
inductive HilbertProvable (Δ : List (Ty Base)) : Ty Base → Prop where
  /-- Assumption from the context. -/
  | hyp {τ : Ty Base} : τ ∈ Δ → HilbertProvable Δ τ
  /-- The `K` axiom schema `φ → ψ → φ`. -/
  | axK (φ ψ : Ty Base) : HilbertProvable Δ (φ ⤳ ψ ⤳ φ)
  /-- The `S` axiom schema `(φ → ψ → χ) → (φ → ψ) → φ → χ`. -/
  | axS (φ ψ χ : Ty Base) :
      HilbertProvable Δ ((φ ⤳ ψ ⤳ χ) ⤳ (φ ⤳ ψ) ⤳ φ ⤳ χ)
  /-- Modus ponens. -/
  | mp {φ ψ : Ty Base} :
      HilbertProvable Δ (φ ⤳ ψ) → HilbertProvable Δ φ → HilbertProvable Δ ψ

/-- Deduction theorem for Hilbert-style `S`/`K` implicational provability. -/
theorem HilbertProvable.deduction {Δ : List (Ty Base)} {σ τ : Ty Base}
    (h : HilbertProvable (σ :: Δ) τ) : HilbertProvable Δ (σ ⤳ τ) := by
  induction h with
  | hyp hmem =>
    rcases List.mem_cons.mp hmem with heq | hmem'
    · rw [heq]
      exact .mp (.mp (.axS σ (σ ⤳ σ) σ) (.axK σ (σ ⤳ σ))) (.axK σ σ)
    · exact .mp (.axK _ σ) (.hyp hmem')
  | axK φ ψ => exact .mp (.axK _ σ) (.axK φ ψ)
  | axS φ ψ χ => exact .mp (.axK _ σ) (.axS φ ψ χ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axS σ _ _) ih₁) ih₂

private theorem wf_cons [DecidableEq Var] {Γ : Context Var (Ty Base)} {x : Var} {σ : Ty Base}
    (hx : x ∉ Γ.dom) (hΓ : HasWellFormed.wf Γ) : HasWellFormed.wf (⟨x, σ⟩ :: Γ) := by
  rw [haswellformed_def, List.nodupKeys_cons]
  exact ⟨by simpa [Context.dom] using hx, hΓ⟩

private theorem typing_K {Γ : Context Var (Ty Base)} (hΓ : HasWellFormed.wf Γ) (φ ψ : Ty Base) :
    Γ ⊢ (bvar 1).abs.abs ∶ (φ ⤳ ψ ⤳ φ) := by
  classical
  refine .abs Γ.dom fun x hx => ?_
  have hΓx : HasWellFormed.wf (⟨x, φ⟩ :: Γ) := wf_cons hx hΓ
  refine .abs (Context.dom (⟨x, φ⟩ :: Γ)) fun y hy => ?_
  exact .var (wf_cons hy hΓx) (by simp)

private theorem typing_S {Γ : Context Var (Ty Base)} (hΓ : HasWellFormed.wf Γ) (φ ψ χ : Ty Base) :
    Γ ⊢ (app (app (bvar 2) (bvar 0)) (app (bvar 1) (bvar 0))).abs.abs.abs ∶
      ((φ ⤳ ψ ⤳ χ) ⤳ (φ ⤳ ψ) ⤳ φ ⤳ χ) := by
  classical
  refine .abs Γ.dom fun x hx => ?_
  have hΓx : HasWellFormed.wf (⟨x, φ ⤳ ψ ⤳ χ⟩ :: Γ) := wf_cons hx hΓ
  refine .abs (Context.dom (⟨x, φ ⤳ ψ ⤳ χ⟩ :: Γ)) fun y hy => ?_
  have hΓxy : HasWellFormed.wf (⟨y, φ ⤳ ψ⟩ :: ⟨x, φ ⤳ ψ ⤳ χ⟩ :: Γ) := wf_cons hy hΓx
  refine .abs (Context.dom (⟨y, φ ⤳ ψ⟩ :: ⟨x, φ ⤳ ψ ⤳ χ⟩ :: Γ)) fun z hz => ?_
  have hΓxyz : HasWellFormed.wf (⟨z, φ⟩ :: ⟨y, φ ⤳ ψ⟩ :: ⟨x, φ ⤳ ψ ⤳ χ⟩ :: Γ) := wf_cons hz hΓxy
  exact .app (σ := ψ)
    (.app (σ := φ) (.var hΓxyz (by simp)) (.var hΓxyz (by simp)))
    (.app (σ := φ) (.var hΓxyz (by simp)) (.var hΓxyz (by simp)))

/-- In any well-formed context `Γ`, a simple type `τ` is inhabited in STLC if and only if `τ` is
provable in the Hilbert-style `S`/`K` system from the types of `Γ`. -/
theorem inhabited_iff_hilbertProvable [HasFresh Var] {Γ : Context Var (Ty Base)}
    (hΓ : HasWellFormed.wf Γ) (τ : Ty Base) :
    (∃ t : Term Var, Γ ⊢ t ∶ τ) ↔ HilbertProvable (Γ.map Sigma.snd) τ := by
  constructor
  · rintro ⟨t, ht⟩
    clear hΓ
    induction ht with
    | var _ hm => exact .hyp (List.mem_map_of_mem (f := Sigma.snd) hm)
    | abs L _ ih =>
      obtain ⟨x, hx⟩ := fresh_exists L
      exact (ih x hx).deduction
    | app _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · intro hp
    induction hp with
    | hyp hm =>
      obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hm
      exact ⟨.fvar x, .var hΓ hx⟩
    | axK φ ψ => exact ⟨_, typing_K hΓ φ ψ⟩
    | axS φ ψ χ => exact ⟨_, typing_S hΓ φ ψ χ⟩
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨f, hf⟩ := ih₁
      obtain ⟨a, ha⟩ := ih₂
      exact ⟨f.app a, .app hf ha⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc
