/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Citations
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResXorSimulation
import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Engines
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Interfaces

/-!
# Cited Res(⊕) exchange: `CitedInterfaces`
-/

public section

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
variable {ok : Policy I b}

open Classical in
/-- The CP interface labels a leaf by the *one* false premise it witnesses. -/
theorem cp {init : Set (Domain I b)} {lines : Fin s → Domain I b} {L : Fin s → Ineq (Bit I b)}
    (ok : init ⊆ Inputs H Γ Q D) (pr : IsSemanticRefutation init lines)
    (form : ∀ j, lines j = {z | (L j).Holds z}) : Cert w H Γ Q D s := by
  apply Cert.count
  suffices Nonempty (TriangleDag
      (fun x y T => Sum.elim x y ∈ D → Answer H Γ Q x y T) s) from
    Conditional.Program.ofTotal this.some
  apply exists_triangleDag_of_tagged_inequalities pr form
  intro A h
  rcases ok h with good|⟨R,mem,sub⟩
  · exact ⟨∅,fun _ _ miss hz => (miss (good hz)).elim⟩
  exact ⟨R,fun _ _ miss hz => ⟨mem,sub _ hz miss⟩⟩
open Classical in
theorem poly_cite {K : Type} [Field K] {p : MvPolynomial (Literal (Bit I b)) K}
    {q : Message I b} (mem : q ∈ Q)
    (h : ∀ z ∈ D, q.Holds z → MvPolynomial.eval (Literal.toPolyAssignment K z) p = 0) :
    Polynomial H Γ Q D p :=
  .inr ⟨_,.inr ⟨q,mem,rfl⟩,fun z hz no => h z hz (not_not.mp no)⟩
open Classical in
theorem trace {c : Clause (Bit I b)} (mem : c ∈ traceCNF H b) :
    {z | Clause.eval z c = true} ∈ Inputs H Γ Q D := by
  obtain ⟨T,ht⟩ := Persistent.trace (Γ := Γ) (D := D) mem
  by_cases av : Available H Γ T
  · exact .inr ⟨_,.inl ⟨T,av,rfl⟩,fun z hz no => (ht z hz no).2⟩
  exact .inl (fun z hz => by by_contra miss; exact av (ht z hz miss).1)
open Classical in
theorem earlier_clause (mem : T ∈ Γ) : {z | ¬Holds T z} ∈ Inputs H Γ Q D :=
  .inr ⟨_,.inl ⟨T,.inl mem,rfl⟩,fun _ _ no => not_not.mp no⟩

open Classical in
/-- An affine-product certificate on this same lift has exactly the same cost. -/
theorem of_affine (pos : 0 < w) {l : ℕ} (π : Fin l → SigmaPiSigma (Bit I b))
    (valid : IsSemanticRefutation (Inputs H Γ Q D) (fun j => {x | (π j).eval x = 0})) :
    Cert w H Γ Q D (productTerms π).ncard := by
  rw [← topProductTerms_promote]
  exact .alg _ (fun j => degree_promote pos _) (by simpa only [Z,eval_promote] using valid)

open Classical in
/-- Frontier's DAG-like semantic resolution over parities is admitted at
every publication, counting at most the original number of lines. -/
theorem of_semantic_xor (pos : 0 < w) {φ : CNF (Bit I b)} {l : ℕ}
    {L : Fin l → ResLin.LinClause (Bit I b) (ZMod 2)}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Inputs H Γ Q D)
    (proof : ResLin.IsSemanticXorRefutation φ L) :
    ∃ t ≤ l, Cert w H Γ Q D t :=
  let ⟨le,ref⟩ := semantic_xor_affine legal proof
  ⟨_,le,of_affine pos _ ref⟩

open Classical in
/-- Syntactic resolution over parities embeds via Frontier's simulation. -/
theorem of_res_xor (pos : 0 < w) [DecidableEq (Bit I b)] {φ : CNF (Bit I b)} {s : ℕ}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Inputs H Γ Q D)
    (proof : ResLin.RefutableInSize (ResLin.cnfToLinClauses (R := ZMod 2) φ) s) :
    ∃ t ≤ s, Cert w H Γ Q D t := by
  obtain ⟨l,le,L,h⟩ := proof.exists_isSemanticXorRefutation
  obtain ⟨t,lt,cert⟩ := of_semantic_xor pos legal h
  exact ⟨t,lt.trans le,cert⟩



open Classical in
/-- Semantic Res(⊕) lines can use arbitrary earlier linear clauses themselves
as premises. No expansion into an ordinary CNF is required. -/
theorem of_cited_xor (pos : 0 < w) {l : ℕ} (L : Fin l → Message I b)
    (proof : IsSemanticRefutation (Inputs H Γ Q D) (fun j => region (L j))) :
    ∃ t ≤ l, Cert w H Γ Q D t := by
  let π : Fin l → SigmaPiSigma (Bit I b) := fun i => [(L i).toPiSigma]
  have sub : productTerms π ⊆ Set.range (fun j => (L j).toPiSigma.eval) := by
    rintro f ⟨_,i,T,mem,rfl⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨i,rfl⟩
  have bound : (productTerms π).ncard ≤ l := by
    apply (Set.ncard_le_ncard sub).trans
    have le := Set.ncard_image_le (f := fun j => (L j).toPiSigma.eval) (Set.toFinite Set.univ)
    simpa only [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] using le
  refine ⟨_,bound,of_affine pos π ?_⟩
  have eq (j) : {x | SigmaPiSigma.eval (π j) x = 0} = region (L j) := by
    ext x; simp [π,region,ResLin.LinClause.eval_toPiSigma_eq_zero_iff]
  simp only [eq]
  exact proof

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
