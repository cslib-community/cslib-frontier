/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import
CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.PersistentFamily

/-!
# Cited Res(⊕) exchange: `Interfaces`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Cslib.Communication.Lifting
variable [Fintype I] {D : Domain I b}

open Classical in
/-- The blockwise notation is exhaustive. Any raw support and either
right-hand side can be published as a single equation. -/
theorem arbitrary_equation (S : Finset (Bit I b)) (r : K₂) :
    ∃ q : Equation I b, q.set = {z | dot S z = r} := by
  let mem (l : Bit I b) : Bool := decide (l ∈ S)
  let q : Equation I b := {
    selector := fun i => mem (.inl (i, none))
    addr := fun i c => univ.filter fun j => mem (.inl (i,some (c, j)))
    data := fun i c => univ.filter fun j => mem (.inr (i,c,j))
    rhs := r }
  refine ⟨q,?_⟩
  ext z
  have eq : dot S z = ∑ l : Bit I b, if mem l then bitVal K₂ (z l) else 0 := by
    rw [← sum_filter (fun l => mem l = true) (fun l => bitVal K₂ (z l))]
    simp [dot,mem]
  simp only [Equation.set,Set.mem_ofPred_eq,eq]
  apply iff_of_eq
  congr 1
  unfold Bit Address Data
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Equation.part,q,dot,sum_filter,Fintype.sum_option,
    Fintype.sum_prod_type,Fintype.sum_bool]
  ring
open Classical in
theorem affine_equation (L : AffineForm (Bit I b)) :
    ∃ q : Equation I b, q.set = Z L.eval := by
  obtain ⟨q,h⟩ := arbitrary_equation L.support (-L.const)
  refine ⟨q,?_⟩
  rw [h]
  ext z
  simp only [Z,Set.mem_ofPred_eq,AffineForm.eval,dot,eq_neg_iff_add_eq_zero]

open Classical in
/-- Every public consequence is free as an assumption. In particular a
bank equation and every GF(2) linear combination can be read repeatedly. -/
theorem from_domain {A : Domain I b} (h : D ⊆ A) : A ∈ Assumptions H Γ D :=
  ⟨∅,fun _ hz no => (no (h hz)).elim⟩
open Classical in
theorem field_domain {K : Type} [Field K] {p : MvPolynomial (Literal (Bit I b)) K}
    (h : ∀ z ∈ D, MvPolynomial.eval (Literal.toPolyAssignment K z) p = 0) :
    InputPoly H Γ D p := .inl h
open Classical in
theorem cp {init : Set (Domain I b)} {lines : Fin s → Domain I b} {L : Fin s → Ineq (Bit I b)}
    (ok : init ⊆ Assumptions H Γ D) (pr : IsSemanticRefutation init lines)
    (form : ∀ j, lines j = {z | (L j).Holds z}) : Proof w H Γ D s := by
  apply Proof.count
  suffices Nonempty (TriangleDag
      (fun x y T => Sum.elim x y ∈ D → Answer H Γ x y T) s) from
    Conditional.Program.ofTotal this.some
  apply exists_triangleDag_of_tagged_inequalities pr form
  intro A h
  obtain ⟨T,ht⟩ := ok h
  exact ⟨T,fun x y no hz => ht _ hz no⟩
open Classical in
theorem trace {c : Clause (Bit I b)} (h : c ∈ traceCNF H b) :
    {z | Clause.eval z c = true} ∈ Assumptions H Γ D := by
  obtain ⟨T,ht⟩ := trace_initial (Γ := Γ) (P := ∅) (C := ∅) h
  exact ⟨T,fun z _ no => ht z no (by simp [Holds]) (by simp [Holds])⟩
open Classical in
theorem earlier_clause (mem : T ∈ Γ) : {z | ¬Holds T z} ∈ Assumptions H Γ D :=
  ⟨T,fun _ _ h => ⟨.inl mem,by simpa using h⟩⟩


omit [Fintype I] in
open Classical in
private theorem promote_term (T : PiSigma (Bit I b)) :
    PiSigmaPi.eval (T.map AffineForm.eval) = T.eval := by
  induction T with
  | nil => rfl
  | cons L T ih =>
    simp only [List.map_cons,PiSigmaPi.eval,List.prod_cons] at ih ⊢
    rw [ih]
    rfl

open Classical in
/-- An affine-product certificate on this same lift has exactly the same cost. -/
theorem of_affine (pos : 0 < w) {l : ℕ} (π : Fin l → SigmaPiSigma (Bit I b))
    (valid : IsSemanticRefutation (Assumptions H Γ D) (fun j => {x | (π j).eval x = 0})) :
    Proof w H Γ D (productTerms π).ncard := by
  let up (g : SigmaPiSigma (Bit I b)) : SigmaPiSigmaPi (Bit I b) :=
    g.map (fun T => T.map AffineForm.eval)
  have terms : topProductTerms (fun j => up (π j)) = productTerms π := by
    ext f
    constructor
    · rintro ⟨nz,j,T,ht,eq⟩
      obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
      exact ⟨nz,j,U,hu,(promote_term U).symm.trans eq⟩
    · rintro ⟨nz,j,U,hu,eq⟩
      exact ⟨nz,j,_,List.mem_map_of_mem hu,(promote_term U).trans eq⟩
  rw [← terms]
  refine .alg _ ?_ ?_
  · intro j T ht f hf
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨L,_,rfl⟩ := List.mem_map.mp hf
    exact lowDegree_mono (show 1 ≤ w from pos) L.eval_mem_lowDegree
  · have eq (g : SigmaPiSigma (Bit I b)) : (up g).eval = g.eval := by
      induction g with
      | nil => rfl
      | cons T g ih =>
        simp only [up,List.map_cons,SigmaPiSigmaPi.eval_cons,promote_term] at ih ⊢
        rw [ih]
        simp
    simp only [Z,eq]
    exact valid

open Classical in
/-- Frontier's DAG-like semantic resolution over parities is admitted at
every publication, counting at most the original number of lines. -/
theorem of_semantic_xor (pos : 0 < w) {φ : CNF (Bit I b)} {l : ℕ}
    {L : Fin l → ResLin.LinClause (Bit I b) (ZMod 2)}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Assumptions H Γ D)
    (proof : ResLin.IsSemanticXorRefutation φ L) :
    ∃ t ≤ l, Proof w H Γ D t := by
  let π : Fin l → SigmaPiSigma (Bit I b) := fun i => ([(L i).toPiSigma] : SigmaPiSigma (Bit I b))
  refine ⟨_,proof.isSemanticRefutation_toPiSigma.2,of_affine pos π ?_⟩
  have eq (j) : {x | SigmaPiSigma.eval (π j) x = 0} = {x | (L j).Holds x} := by
    ext x; simp [π,ResLin.LinClause.eval_toPiSigma_eq_zero_iff]
  simp only [eq]
  refine ⟨fun j => ?_,proof.2⟩
  rcases proof.1 j with ⟨c,hc,rfl'⟩ | rest
  · exact Or.inl (rfl' ▸ legal c hc)
  exact Or.inr rest

open Classical in
/-- Syntactic resolution over parities embeds via Frontier's simulation. -/
theorem of_res_xor (pos : 0 < w) [DecidableEq (Bit I b)] {φ : CNF (Bit I b)} {s : ℕ}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Assumptions H Γ D)
    (proof : ResLin.RefutableInSize (ResLin.cnfToLinClauses (R := ZMod 2) φ) s) :
    ∃ t ≤ s, Proof w H Γ D t := by
  obtain ⟨l,le,L,h⟩ := proof.exists_isSemanticXorRefutation
  obtain ⟨t,lt,cert⟩ := of_semantic_xor pos legal h
  exact ⟨t,lt.trans le,cert⟩


end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
