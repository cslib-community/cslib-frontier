/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Shadow

/-!
# Cited Res(⊕) exchange: `Sources`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
open Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin
variable {I J : Type} {w b d t s m : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)} {Q : Set (Message I b)}
  {D R : Domain I b} {U : Finset I}
open Cslib.Communication.Lifting
variable [Fintype I]

open Classical in
/-- The false set of any one available premise, never a bank intersection. -/
def Pool (H : I → Finset J) (Γ : Set (Term I b)) (Q : Set (Message I b)) :=
  {R : Domain I b | (∃ T, Available H Γ T ∧ R = {z | Holds T z}) ∨
    ∃ q ∈ Q, R = (region q)ᶜ}

omit [Fintype I] in
open Classical in
theorem false_flat (q : Message I b) : Flat (region q)ᶜ := by
  refine ⟨q.toList.map (fun e => e.toAffineForm.eval),?_,?_⟩
  · intro f hf
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    exact e.toAffineForm.eval_mem_lowDegree
  intro x
  simp [region,LinClause.Holds,LinEq.Holds]
open Classical in
theorem pool_flat (h : R ∈ Pool H Γ Q) : Flat R := by
  rcases h with ⟨T,_,rfl⟩ | ⟨q,_,rfl⟩
  · let c : Clause (Bit I b) := T.toList.map fun l => (l.1,!l.2)
    have e : {z | Holds T z} = (region (clauseToLinClause c))ᶜ := by
      ext z
      simp only [region,Set.mem_compl_iff,Set.mem_ofPred_eq,holds_clauseToLinClause_iff,
        Clause.eval_eq_true_iff,c,List.mem_map,mem_toList,Holds]
      simp
    rw [e]
    exact false_flat _
  exact false_flat q

open Classical in
/-- Single-source weakening under the path and the temporary test. -/
def Inputs (H : I → Finset J) (Γ : Set (Term I b)) (Q : Set (Message I b))
    (D : Domain I b) :=
  {B : Domain I b | (D ⊆ B) ∨ ∃ R ∈ Pool H Γ Q, ∀ z ∈ D, z ∉ B → z ∈ R}
open Classical in
/-- Admissible input polynomials on the domain `D`: those that vanish on `D`, and those that
vanish on the points of `D` outside the false set of one premise in `Pool`. -/
def Polynomial {K : Type} [Field K] (H : I → Finset J) (Γ : Set (Term I b))
    (Q : Set (Message I b)) (D : Domain I b)
    (p : MvPolynomial (Literal (Bit I b)) K) :=
  (∀ z ∈ D, MvPolynomial.eval (Literal.toPolyAssignment K z) p = 0) ∨
    ∃ R ∈ Pool H Γ Q, ∀ z ∈ D, z ∉ R → MvPolynomial.eval (Literal.toPolyAssignment K z) p = 0
open Classical in
/-- `R` is the false set of a premise in `Pool` and contains the input `(x, y)`. -/
def Answer (H : I → Finset J) (Γ : Set (Term I b)) (Q : Set (Message I b))
    (x : Address I b → Bool) (y : Data I b → Bool) (R : Domain I b) :=
  R ∈ Pool H Γ Q ∧ Sum.elim x y ∈ R
open Classical in
/-- Triangle-DAG programs of size `s`, correct on inputs in `D`, that receive the address
bits and the data bits on the two sides and output a premise of `Pool` that the input
falsifies. -/
abbrev Counter (H : I → Finset J) (Γ : Set (Term I b)) (Q : Set (Message I b))
    (D : Domain I b) (s : ℕ) :=
  Conditional.Program (fun x y => Sum.elim x y ∈ D) (Answer H Γ Q) s

open Classical in
/-- Every hit on this path is already unsafe on the path plus one fixed
small set of additional columns. The hit itself can involve every raw bit. -/
def Rejects (F : Set (Pattern I d)) (ρ : I → Mode) (P : Term I b)
    (R : Domain I b) (U : Finset I) :=
  ∀ v, Holds P (place ρ v) → place ρ v ∈ R →
    (∀ a ∈ F, a.vars ⊆ SwitchedIndex.scope P ∪ U → ¬ matchesOn a (bit v)) → False
open Classical in
/-- Every message in `Q` satisfies `Rejects` on the path `P` with its false set and at most
`t` extra columns. -/
def Kept (F : Set (Pattern I d)) (ρ : I → Mode) (P : Term I b)
    (Q : Set (Message I b)) (t : ℕ) :=
  ∀ q ∈ Q, ∃ U : Finset I, #U ≤ t ∧ Rejects F ρ P (region q)ᶜ U

omit [Fintype I] in
open Classical in
theorem Kept.next (h : Kept F ρ P Q t) (l : Literal (Bit I b)) : Kept F ρ (insert l P) Q t := by
  intro q hq
  obtain ⟨V,sm,no⟩ := h q hq
  refine ⟨V,sm,fun v hp hit good => no v (fun j hj => hp _ (mem_insert_of_mem hj)) hit ?_⟩
  intro a ha sub
  exact good a ha (sub.trans (union_subset_union (image_subset_image
    (subset_insert _ _)) Subset.rfl))
open Classical in
/-- Every false set in `Pool` satisfies `Rejects` on the path `P` with at most `t` extra
columns. -/
def Localized (H : I → Finset J) (Γ : Set (Term I b)) (Q : Set (Message I b))
    (F : Set (Pattern I d)) (ρ : I → Mode) (P : Term I b) (t : ℕ) :=
  ∀ R ∈ Pool H Γ Q, ∃ U : Finset I, #U ≤ t ∧ Rejects F ρ P R U
open Classical in
theorem localized (prior : Prior H Γ F ρ P t) (kept : Kept F ρ P Q t) :
    Localized H Γ Q F ρ P t := by
  rintro R (⟨T,av,rfl⟩|⟨q,hq,rfl⟩)
  · obtain ⟨short,bad⟩ := prior T av
    by_cases sm : #(SwitchedIndex.scope T) ≤ t
    · refine ⟨SwitchedIndex.scope T,sm,fun v hp hit good => bad ⟨v,fun l hl =>
        (mem_union.mp hl).elim (hp l) (hit l),?_⟩⟩
      rwa [SwitchedIndex.scope,image_union]
    exact ⟨∅,by simp,fun v _ hit _ => sm (short v hit)⟩
  exact kept q hq

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
