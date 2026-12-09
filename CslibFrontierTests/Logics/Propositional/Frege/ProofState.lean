/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Frege.ProofState

/-!
# Client tests for `CslibFrontier.Logics.Propositional.Frege.ProofState`

Exercises `DepthProofState`, `ProofExt`, `Frege.tautProof` / `Frege.tautSize`, and
`Frege.detachSize` / `ProofExt.detachImps` on concrete propositional Frege instances from a strict
`module` client.
-/

namespace CslibFrontierTests.Logics.Propositional.Frege.ProofState

open Cslib.Logic.PL
open Cslib.Logic.PL.Frege

/-- `DepthProofState.empty`, `.push`, `.extends_push`, `.Extends.refl`, `.trans`, and `.mono` on a
concrete single-line Frege proof with formula-size bound `d = 5`. -/
example :
    let φ₁ : Formula ℕ := Formula.imp (Formula.var 0) (Formula.imp (Formula.var 1) (Formula.var 0))
    let s₀ : DepthProofState (Frege.IsProof (V := ℕ)) Proposition.size Frege.proofSize [] 5 :=
      DepthProofState.empty Frege.IsProof.nil
    let s₁ := s₀.push φ₁ (s₀.proof.ax (Frege.IsAxiom.k _ _)) (by decide)
    s₀.Extends s₁ 6 := by
  intro φ₁ s₀ s₁
  have e0 : s₀.Extends s₀ 0 := DepthProofState.Extends.refl s₀
  have e1 : s₀.Extends s₁ φ₁.size :=
    s₀.extends_push φ₁ (s₀.proof.ax (Frege.IsAxiom.k _ _)) (by decide) rfl
  exact (e0.trans e1).mono (by decide)

/-- `Frege.tautProof`, `Frege.tautProof_spec`, `Frege.tautSize`, and `ProofExt.appendFrege` on the
concrete `Fin 1` tautology `x₀ → x₀`. -/
example :
    let T : Formula (Fin 1) := Formula.imp (Formula.var 0) (Formula.var 0)
    have hT : ∀ σ : Fin 1 → Bool, T.eval σ = true := fun σ => by
      simp only [T, Proposition.eval_imp_bool, Proposition.eval_atom_bool]
      cases σ 0 <;> rfl
    ProofExt (Frege.IsProof []) Frege.proofSize [] (Frege.tautProof T hT) (Frege.tautSize T hT) ∧
      T ∈ Frege.tautProof T hT := by
  intro T hT
  have hspec := Frege.tautProof_spec T hT
  have hext := ProofExt.appendFrege (V := Fin 1) (IsProof := Frege.IsProof [])
    (fun h ha => h.ax ha) (fun h h1 h2 => h.mp h1 h2) Frege.IsProof.nil hspec.1
  simpa only [List.append_nil, Frege.tautSize] using And.intro hext hspec.2

/-- Exact evaluation of `Frege.detachSize` on a two-premise implication template. -/
example :
    Frege.detachSize [Formula.var (0 : Fin 2), Formula.var 1] (Formula.var 0) = 4 := rfl

/-- `ProofExt.detachImps` detaching two substituted premises from a substituted `K` axiom with
explicit symbol-size bound `4 * 3 = 12`. -/
example :
    let A : Formula ℕ := Proposition.and (Formula.var 0) (Formula.var 1)
    let B : Formula ℕ := Formula.var 2
    let f : Fin 2 → Formula ℕ := fun i => if i = 0 then A else B
    let ps : List (Formula (Fin 2)) := [Formula.var 0, Formula.var 1]
    let Q : Formula (Fin 2) := Formula.var 0
    let Γ : List (Formula ℕ) := [A, B]
    let L : List (Formula ℕ) := [(Formula.imps ps Q).subst f, A, B]
    ∃ L', ProofExt (Frege.IsProof Γ) Frege.proofSize L L' 12 ∧ A ∈ L' := by
  intro A B f ps Q Γ L
  have hL : Frege.IsProof Γ L :=
    ((Frege.IsProof.nil.hyp (by simp [Γ])).hyp (by simp [Γ])).ax (Frege.IsAxiom.k A B)
  have hf : ∀ i : Fin 2, (f i).size ≤ 3 := fun i => by
    cases i using Fin.cases with
    | zero => decide
    | succ j =>
      cases j using Fin.cases with
      | zero => decide
      | succ k => exact Fin.elim0 k
  have hps : ∀ P ∈ ps, P.subst f ∈ L := by
    intro P hP
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> simp [L, f, Proposition.subst]
  exact ProofExt.detachImps (IsProof := Frege.IsProof Γ) (fun h h1 h2 => h.mp h1 h2)
    (M := 3) (by omega) hL f hf ps Q List.mem_cons_self hps

end CslibFrontierTests.Logics.Propositional.Frege.ProofState
