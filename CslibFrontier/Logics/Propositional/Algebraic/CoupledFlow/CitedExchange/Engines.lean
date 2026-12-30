/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Tree
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.SemanticExchange
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResXorSimulation

/-!
# Cited Res(⊕) exchange: `Engines`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Classical in
theorem cp {φ : CNF (Bit I b)} (ok : LocalCNF H Γ P C φ)
    {D : Fin s → Set (Bit I b → Bool)} {L : Fin s → Ineq (Bit I b)}
    (ref : IsSemanticRefutation ((fun J : Ineq (Bit I b) => {σ | J.Holds σ}) '' φ.toIneqs) D)
    (lines : ∀ j, D j = {σ | (L j).Holds σ}) : Cert w H Γ P C s :=
  .old (Ticket.of_semantic ok ref lines)
open Classical in
theorem pcr {K : Type} [Field K] {G ls : List (MvPolynomial (Literal (Bit I b)) K)}
    (input : ∀ f ∈ G, Premise H Γ P C f) (proof : PC.IsProof G ls) (one : 1 ∈ ls) :
    Cert w H Γ P C (PC.size ls) := .old (.pcr input proof one)

open Classical in
/-- A unit from the query path or the falsifying assignment. -/
theorem unit_input (l : Literal (Bit I b)) (h : l ∈ P ∨ l ∈ C) :
    {z : Bit I b → Bool | z l.1 = l.2} ∈ Initial H Γ P C :=
  ⟨∅,fun _ bad hp hc => (bad (h.elim (hp _) (hc _))).elim⟩
open Classical in
theorem earlier (mem : T ∈ Γ) : {z | ¬Holds T z} ∈ Initial H Γ P C :=
  ⟨T,fun _ h _ _ => ⟨.inl mem,by simpa using h⟩⟩
open Classical in
theorem trace_initial {c : Clause (Bit I b)} (mem : c ∈ traceCNF H b) :
    {z | Clause.eval z c = true} ∈ Initial H Γ P C :=
  clause_input trace_local mem

open Classical in
/-- An affine-product line as a depth-four line whose factors are its affine forms. -/
def promote (g : SigmaPiSigma (Bit I b)) : SigmaPiSigmaPi (Bit I b) :=
  g.map fun T => T.map AffineForm.eval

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

omit [Fintype I] in
open Classical in
theorem eval_promote (g : SigmaPiSigma (Bit I b)) : (promote g).eval = g.eval := by
  induction g with
  | nil => rfl
  | cons T g ih =>
    simp only [promote,List.map_cons,SigmaPiSigmaPi.eval_cons,promote_term] at ih ⊢
    rw [ih]
    simp

omit [Fintype I] in
open Classical in
/-- The factors of a promoted line are affine, so of degree at most any positive `w`. -/
theorem degree_promote (pos : 0 < w) (g : SigmaPiSigma (Bit I b)) : Degree w (promote g) := by
  intro T ht f hf
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨L,_,rfl⟩ := List.mem_map.mp hf
  exact lowDegree_mono (show 1 ≤ w from pos) L.eval_mem_lowDegree

omit [Fintype I] in
open Classical in
/-- Promotion keeps the product functions, so it keeps the cost. -/
theorem topProductTerms_promote {l : ℕ} (π : Fin l → SigmaPiSigma (Bit I b)) :
    topProductTerms (fun j => promote (π j)) = productTerms π := by
  ext f
  constructor
  · rintro ⟨nz,j,T,ht,eq⟩
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    exact ⟨nz,j,U,hu,(promote_term U).symm.trans eq⟩
  · rintro ⟨nz,j,U,hu,eq⟩
    exact ⟨nz,j,_,List.mem_map_of_mem hu,(promote_term U).trans eq⟩

omit [Fintype I] in
open Classical in
/-- A semantic resolution-over-parities refutation of a CNF whose clauses are admissible
assumptions, read as an affine-product refutation with one product per line. -/
theorem semantic_xor_affine {A : Set (Set (Bit I b → Bool))} {φ : CNF (Bit I b)} {l : ℕ}
    {L : Fin l → ResLin.LinClause (Bit I b) (ZMod 2)}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ A)
    (proof : ResLin.IsSemanticXorRefutation φ L) :
    let π : Fin l → SigmaPiSigma (Bit I b) := fun i => [(L i).toPiSigma]
    (productTerms π).ncard ≤ l ∧ IsSemanticRefutation A (fun j => {x | (π j).eval x = 0}) := by
  intro π
  refine ⟨proof.isSemanticRefutation_toPiSigma.2, ?_⟩
  have eq (j) : {x | SigmaPiSigma.eval (π j) x = 0} = {x | (L j).Holds x} := by
    ext x; simp [π,ResLin.LinClause.eval_toPiSigma_eq_zero_iff]
  simp only [eq]
  refine ⟨fun j => ?_,proof.2⟩
  rcases proof.1 j with ⟨c,hc,rfl'⟩ | rest
  · exact Or.inl (rfl' ▸ legal c hc)
  exact Or.inr rest

open Classical in
/-- An affine-product certificate on this same lift has exactly the same cost. -/
theorem of_affine (pos : 0 < w) {l : ℕ} (π : Fin l → SigmaPiSigma (Bit I b))
    (valid : IsSemanticRefutation (Initial H Γ P C) (fun j => {x | (π j).eval x = 0})) :
    Cert w H Γ P C (productTerms π).ncard := by
  rw [← topProductTerms_promote]
  exact .alg _ (fun j => degree_promote pos _) (by simpa only [Z,eval_promote] using valid)

open Classical in
/-- Frontier's DAG-like semantic resolution over parities is admitted at
every publication, counting at most the original number of lines. -/
theorem of_semantic_xor (pos : 0 < w) {φ : CNF (Bit I b)} {l : ℕ}
    {L : Fin l → ResLin.LinClause (Bit I b) (ZMod 2)}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Initial H Γ P C)
    (proof : ResLin.IsSemanticXorRefutation φ L) :
    ∃ t ≤ l, Cert w H Γ P C t :=
  let ⟨le,ref⟩ := semantic_xor_affine legal proof
  ⟨_,le,of_affine pos _ ref⟩

open Classical in
/-- Syntactic resolution over parities embeds via Frontier's simulation. -/
theorem of_res_xor (pos : 0 < w) [DecidableEq (Bit I b)] {φ : CNF (Bit I b)} {s : ℕ}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Initial H Γ P C)
    (proof : ResLin.RefutableInSize (ResLin.cnfToLinClauses (R := ZMod 2) φ) s) :
    ∃ t ≤ s, Cert w H Γ P C t := by
  obtain ⟨l,le,L,h⟩ := proof.exists_isSemanticXorRefutation
  obtain ⟨t,lt,cert⟩ := of_semantic_xor pos legal h
  exact ⟨t,lt.trans le,cert⟩


end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
