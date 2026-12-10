/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness

/-!
# Shared proof-state trackers, monotonic proof extensions, and tautology templates

Reusable proof-construction primitives shared across propositional Frege, Extended Frege (`EF`),
and bounded-depth `AC⁰`/`TC⁰`-Frege modules:

* `Cslib.Logic.PL.DepthProofState`: generic depth-bounded proof-state tracker (`.empty`, `.push`,
  `.Extends`, `.Extends.refl`, `.Extends.trans`, `.Extends.mono`, `.extends_push`).
* `Cslib.Logic.PL.ProofExt`: named-field monotonic proof-extension record (`proof`, `subset`,
  `size_le`) with `.refl`, `.trans`, `.mono`, `.cons`, `.appendFrege`, and `.detachImps`.
* `Cslib.Logic.PL.Frege.tautProof`, `Cslib.Logic.PL.Frege.tautProof_spec`,
  `Cslib.Logic.PL.Frege.tautSize`, `Cslib.Logic.PL.Frege.detachSize`: canonical closed `Frege`
  tautology proofs and `k`-ary detachment size bounds.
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

/-- Monotonic proof extension `L ⊆ L'` witnessing `IsProof L'` with added size at most `budget`. -/
structure ProofExt {F : Type*} (IsProof : List F → Prop) (size : List F → ℕ)
    (L L' : List F) (budget : ℕ) : Prop where
  /-- Proof validity certificate for the extended line list `L'`. -/
  proof : IsProof L'
  /-- Inclusion of all previously derived lines `L` inside `L'`. -/
  subset : L ⊆ L'
  /-- Additive size bound `size L' ≤ size L + budget`. -/
  size_le : size L' ≤ size L + budget

/-- Reflexivity of `ProofExt` with zero budget. -/
theorem ProofExt.refl {F : Type*} {IsProof : List F → Prop} {size : List F → ℕ}
    {L : List F} (hL : IsProof L) : ProofExt IsProof size L L 0 :=
  ⟨hL, List.Subset.refl _, by omega⟩

/-- Transitivity of `ProofExt`, adding budgets. -/
theorem ProofExt.trans {F : Type*} {IsProof : List F → Prop} {size : List F → ℕ}
    {L₁ L₂ L₃ : List F} {b₁ b₂ : ℕ}
    (h₁ : ProofExt IsProof size L₁ L₂ b₁) (h₂ : ProofExt IsProof size L₂ L₃ b₂) :
    ProofExt IsProof size L₁ L₃ (b₁ + b₂) :=
  ⟨h₂.proof, fun _ hx => h₂.subset (h₁.subset hx), by have := h₁.size_le; have := h₂.size_le; omega⟩

/-- Monotonicity of `ProofExt` in the size budget. -/
theorem ProofExt.mono {F : Type*} {IsProof : List F → Prop} {size : List F → ℕ}
    {L L' : List F} {b₁ b₂ : ℕ}
    (h : ProofExt IsProof size L L' b₁) (hb : b₁ ≤ b₂) : ProofExt IsProof size L L' b₂ :=
  ⟨h.proof, h.subset, by have := h.size_le; omega⟩

/-- Prepending a single derived formula `f` yields a `ProofExt` with budget `s`. -/
theorem ProofExt.cons {F : Type*} {IsProof : List F → Prop} {size : List F → ℕ}
    {L : List F} {f : F} {s : ℕ}
    (hp : IsProof (f :: L)) (hsz : size (f :: L) ≤ size L + s) :
    ProofExt IsProof size L (f :: L) s :=
  ⟨hp, fun _ hx => List.mem_cons_of_mem f hx, hsz⟩

/-- Prepend a closed `Frege` derivation `M` onto any proof `L` closed under axioms and MP. -/
theorem ProofExt.appendFrege {V : Type*} {IsProof : List (Frege.Formula V) → Prop}
    (hax : ∀ {L ψ}, IsProof L → Frege.IsAxiom ψ → IsProof (ψ :: L))
    (hmp : ∀ {L ψ χ}, IsProof L → ψ ∈ L → Frege.Formula.imp ψ χ ∈ L → IsProof (χ :: L))
    {L M : List (Frege.Formula V)} (hL : IsProof L) (hM : Frege.IsProof [] M) :
    ProofExt IsProof Frege.proofSize L (M ++ L) (Frege.proofSize M) := by
  have hproof : IsProof (M ++ L) := by
    induction hM with
    | nil => exact hL
    | hyp _ h => cases h
    | ax _ ha ih => exact hax ih ha
    | mp _ h1 h2 ih => exact hmp ih (List.mem_append_left L h1) (List.mem_append_left L h2)
  exact ⟨hproof, fun _ hx => List.mem_append_right M hx,
    by simp only [Frege.proofSize_append]; omega⟩

/-- A closed `Frege` proof witnessing a `Fin k` propositional tautology. -/
noncomputable def Frege.tautProof {k : ℕ} (T : Frege.Formula (Fin k))
    (hT : ∀ σ : Fin k → Bool, T.eval σ = true) : List (Frege.Formula (Fin k)) :=
  (Frege.exists_isProof_iff_forall_eval (Γ := []).2 fun σ _ => hT σ).choose

/-- `Frege.tautProof T hT` is a closed `Frege` proof containing `T`. -/
theorem Frege.tautProof_spec {k : ℕ} (T : Frege.Formula (Fin k))
    (hT : ∀ σ : Fin k → Bool, T.eval σ = true) :
    Frege.IsProof [] (Frege.tautProof T hT) ∧ T ∈ Frege.tautProof T hT :=
  (Frege.exists_isProof_iff_forall_eval (Γ := []).2 fun σ _ => hT σ).choose_spec

/-- Total `Frege.proofSize` of the canonical closed proof `Frege.tautProof T hT`. -/
@[expose] noncomputable def Frege.tautSize {k : ℕ} (T : Frege.Formula (Fin k))
    (hT : ∀ σ : Fin k → Bool, T.eval σ = true) : ℕ :=
  Frege.proofSize (Frege.tautProof T hT)

/-- Coefficient bounding intermediate line sizes when detaching `ps` from
`Frege.Formula.imps ps Q`. -/
@[expose] def Frege.detachSize {V : Type*} : List (Frege.Formula V) → Frege.Formula V → ℕ
  | [], _ => 0
  | _ :: ps, Q => (Frege.Formula.imps ps Q).size + Frege.detachSize ps Q

private theorem size_subst_le {α β : Type*} {f : α → Frege.Formula β} {M : ℕ}
    (hM : 1 ≤ M) (hf : ∀ a, (f a).size ≤ M) (φ : Frege.Formula α) :
    (φ.subst f).size ≤ φ.size * M := by
  induction φ with
  | atom a =>
    simp only [Proposition.subst, Proposition.size, Nat.one_mul]
    exact hf a
  | falsum =>
    simp only [Proposition.subst, Proposition.size, Nat.one_mul]
    exact hM
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Frege.subst_and, Frege.subst_or, Frege.subst_imp, Proposition.size, Nat.add_mul,
      Nat.one_mul]
    omega

/-- Iteratively detach substituted premises `ps` from `(Frege.Formula.imps ps Q).subst f ∈ L`. -/
theorem ProofExt.detachImps {V : Type*} {IsProof : List (Frege.Formula V) → Prop}
    (hmp : ∀ {L ψ χ}, IsProof L → ψ ∈ L → Frege.Formula.imp ψ χ ∈ L → IsProof (χ :: L))
    {k M : ℕ} (hM : 1 ≤ M) {L : List (Frege.Formula V)} (hL : IsProof L)
    (f : Fin k → Frege.Formula V) (hf : ∀ i, (f i).size ≤ M)
    (ps : List (Frege.Formula (Fin k))) (Q : Frege.Formula (Fin k))
    (himp : (Frege.Formula.imps ps Q).subst f ∈ L) (hps : ∀ P ∈ ps, P.subst f ∈ L) :
    ∃ L', ProofExt IsProof Frege.proofSize L L' (Frege.detachSize ps Q * M) ∧ Q.subst f ∈ L' := by
  induction ps generalizing L with
  | nil => exact ⟨L, (ProofExt.refl hL).mono (Nat.zero_le _), himp⟩
  | cons P ps ih =>
    have hsz1 : ((Frege.Formula.imps ps Q).subst f).size ≤ (Frege.Formula.imps ps Q).size * M :=
      size_subst_le hM hf (Frege.Formula.imps ps Q)
    have e1 : ProofExt IsProof Frege.proofSize L ((Frege.Formula.imps ps Q).subst f :: L)
        ((Frege.Formula.imps ps Q).size * M) :=
      ProofExt.cons (hmp hL (hps P List.mem_cons_self) himp)
        (by simp only [Frege.proofSize_cons]; omega)
    obtain ⟨L', e2, hQ⟩ := ih e1.proof List.mem_cons_self
      (fun P' hP' => e1.subset (hps P' (List.mem_cons_of_mem P hP')))
    exact ⟨L', (e1.trans e2).mono (by simp only [Frege.detachSize, Nat.add_mul]; omega), hQ⟩

end Cslib.Logic.PL
