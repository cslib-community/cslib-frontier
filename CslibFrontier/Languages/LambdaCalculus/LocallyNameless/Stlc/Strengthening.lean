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
# Context support and strengthening for simply typed terms

A typing derivation depends only on the declarations for the term's free variables.
`Typing.recontextualize` transports a derivation to any well-formed context retaining those
declarations. In particular, `Typing.strengthen` removes an unused assumption. These results use
the existing locally nameless syntax and cofinite typing rules.

## Main results

* `Typing.wf`: every typing context has distinct variable names.
* `Typing.fv_subset_dom`: every free term variable is declared in the context.
* `Typing.recontextualize`: changing unused declarations preserves typing.
* `Typing.strengthen`: an unused leading declaration can be deleted.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped Untyped.Term Context

universe u v

variable {Var : Type u} {Base : Type v} [DecidableEq Var] [HasFresh Var]
  {Γ Δ : Context Var (Ty Base)} {t : Term Var} {τ : Ty Base}

namespace Typing

omit [DecidableEq Var] in
/-- A typing derivation has a well-formed context. -/
theorem wf (h : Γ ⊢ t ∶ τ) : HasWellFormed.wf Γ := by
  induction h with
  | var h _ => exact h
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := fresh_exists L
    exact List.nodupKeys_of_nodupKeys_cons (ih x hx)
  | app _ _ ih _ => exact ih

/-- All free variables of a typed term occur in its typing context. -/
theorem fv_subset_dom (h : Γ ⊢ t ∶ τ) : t.fv ⊆ Γ.dom := by
  induction h with
  | var _ hm => grind
  | @abs σ Γ t τ L _ ih =>
    intro y hy
    obtain ⟨x, hx⟩ := fresh_exists (L ∪ {y})
    have hi := ih x (show x ∉ L by grind)
    have ho := open_preserve_not_fvar 0 t (fvar x)
    grind
  | app _ _ ih₁ ih₂ => grind

omit [HasFresh Var] in
/-- Typing depends only on the declarations for free variables of the term. -/
theorem recontextualize (h : Γ ⊢ t ∶ τ) (ok : HasWellFormed.wf Δ)
    (agree : ∀ {x σ}, ⟨x, σ⟩ ∈ Γ → x ∈ t.fv → ⟨x, σ⟩ ∈ Δ) : Δ ⊢ t ∶ τ := by
  induction h generalizing Δ with
  | var _ hm => exact .var ok (agree hm (by simp))
  | @abs σ Γ t τ L _ ih =>
    apply Typing.abs (L ∪ Context.dom Γ ∪ Δ.dom)
    intro x hx
    apply ih x (show x ∉ L by grind)
    · simpa only [haswellformed_def, List.nodupKeys_cons, dom, List.mem_toFinset] using
        And.intro (show x ∉ Δ.keys by grind) ok
    · intro y ρ hm hy
      rcases List.mem_cons.mp hm with heq | hm
      · exact List.mem_cons.mpr (.inl heq)
      · apply List.mem_cons_of_mem
        apply agree hm
        have ho := open_preserve_not_fvar 0 t (fvar x)
        have hxΓ : x ∉ Context.dom Γ := by grind
        have hyΓ : y ∈ Context.dom Γ := by grind
        grind
  | app _ _ ih₁ ih₂ =>
    apply Typing.app (ih₁ ok ?_) (ih₂ ok ?_) <;> intros <;> grind

omit [HasFresh Var] in
/-- An assumption whose variable is absent from the term can be removed. -/
theorem strengthen {x : Var} {σ : Ty Base} (h : ⟨x, σ⟩ :: Γ ⊢ t ∶ τ)
    (fresh : x ∉ t.fv) : Γ ⊢ t ∶ τ := by
  suffices ∀ {Γ' Δ t τ}, Γ' ⊢ t ∶ τ → Γ' = Δ ++ ⟨x, σ⟩ :: Γ → x ∉ t.fv → Δ ++ Γ ⊢ t ∶ τ from
    this (Δ := []) h rfl fresh
  intro Γ' Δ t τ h' hΓ hfresh
  induction h' generalizing Δ with
  | var ok hm =>
    subst hΓ
    exact .var (ok.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)) (by grind)
  | @abs τ₁ Γ' t τ₂ L _ ih =>
    subst hΓ
    apply Typing.abs (L ∪ {x})
    intro z hz
    have ho := open_preserve_not_fvar 0 t (fvar z)
    exact ih z (by grind) (Δ := ⟨z, τ₁⟩ :: Δ) rfl (by grind)
  | app _ _ ih₁ ih₂ =>
    exact .app (ih₁ hΓ (by grind)) (ih₂ hΓ (by grind))

end Typing

end Cslib.LambdaCalculus.LocallyNameless.Stlc
