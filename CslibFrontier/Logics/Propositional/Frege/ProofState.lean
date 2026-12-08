/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Shared depth-bounded proof-state tracker

Reusable proof-construction infrastructure shared across bounded-depth Frege modules (this module
provides supporting definitions and basic extension lemmas rather than a standalone cited result):

* `Cslib.Logic.PL.DepthProofState`: generic depth-bounded proof-state tracker (`.empty`, `.push`,
  `.Extends`, `.Extends.refl`, `.Extends.trans`, `.Extends.mono`, `.extends_push`).
-/

public section

namespace Cslib.Logic.PL

section DepthProofState

variable {F : Type*} {IsProof : List F → List F → Prop}
  {depth : F → ℕ} {proofSize : List F → ℕ} {Γ : List F} {d : ℕ}

/-- Tracked depth-bounded proof state generic over proof predicate, depth, and proof size. -/
structure DepthProofState (IsProof : List F → List F → Prop)
    (depth : F → ℕ) (proofSize : List F → ℕ) (Γ : List F) (d : ℕ) where
  /-- Accumulated proof lines in reverse derivation order. -/
  lines : List F
  /-- Proof validity certificate for `lines` from hypotheses `Γ`. -/
  proof : IsProof Γ lines
  /-- Depth bound `depth f ≤ d` for every formula `f` in `lines`. -/
  depth_le : ∀ f ∈ lines, depth f ≤ d

/-- Initial empty `DepthProofState` witnessed by an empty proof `hnil`. -/
@[expose] def DepthProofState.empty (hnil : IsProof Γ []) :
    DepthProofState IsProof depth proofSize Γ d :=
  ⟨[], hnil, fun _ h => by cases h⟩

/-- Push one depth-bounded formula `f` onto a `DepthProofState`. -/
@[expose] def DepthProofState.push (st : DepthProofState IsProof depth proofSize Γ d)
    (f : F) (hp : IsProof Γ (f :: st.lines)) (hd : depth f ≤ d) :
    DepthProofState IsProof depth proofSize Γ d :=
  ⟨f :: st.lines, hp, fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hd) (st.depth_le g)⟩

/-- Monotonic extension of a `DepthProofState` preserving existing lines and bounding added size. -/
@[expose] def DepthProofState.Extends
    (s t : DepthProofState IsProof depth proofSize Γ d) (budget : ℕ) : Prop :=
  s.lines ⊆ t.lines ∧ proofSize t.lines ≤ proofSize s.lines + budget

/-- Reflexivity of `DepthProofState.Extends` with zero budget. -/
theorem DepthProofState.Extends.refl (s : DepthProofState IsProof depth proofSize Γ d) :
    s.Extends s 0 :=
  ⟨fun _ h => h, by omega⟩

/-- Transitivity of `DepthProofState.Extends`, adding budgets. -/
theorem DepthProofState.Extends.trans {s t u : DepthProofState IsProof depth proofSize Γ d}
    {b₁ b₂ : ℕ} (h₁ : s.Extends t b₁) (h₂ : t.Extends u b₂) : s.Extends u (b₁ + b₂) :=
  ⟨fun _ hx => h₂.1 (h₁.1 hx), by have := h₁.2; have := h₂.2; omega⟩

/-- Monotonicity of `DepthProofState.Extends` in the size budget. -/
theorem DepthProofState.Extends.mono {s t : DepthProofState IsProof depth proofSize Γ d}
    {b₁ b₂ : ℕ} (h : s.Extends t b₁) (hb : b₁ ≤ b₂) : s.Extends t b₂ :=
  ⟨h.1, by have := h.2; omega⟩

/-- Pushing a formula `f` of added size `s` extends a `DepthProofState` with budget `s`. -/
theorem DepthProofState.extends_push {s : ℕ} (st : DepthProofState IsProof depth proofSize Γ d)
    (f : F) (hp : IsProof Γ (f :: st.lines)) (hd : depth f ≤ d)
    (hcons : proofSize (f :: st.lines) = s + proofSize st.lines) :
    st.Extends (st.push f hp hd) s :=
  ⟨fun _ h => List.mem_cons_of_mem f h, by simp only [DepthProofState.push, hcons]; omega⟩

end DepthProofState

end Cslib.Logic.PL
