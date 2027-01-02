/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Publish
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Interfaces

/-!
# Cited Res(⊕) exchange: `Collapse`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Cslib.Communication.Lifting
variable [Fintype I] {D : Domain I b}

variable {V : Type} [Fintype V]

open Classical in
/-- Mask by the parity of the entire cube, with one constant offset. -/
def mask (V : Type) [Fintype V] (r : K₂) : LinEq V K₂ :=
  ⟨Finsupp.equivFunOnFinite.symm (fun _ => 1),r⟩
open Classical in
/-- The unsatisfiable linear equation `0 = 1`. -/
def oneEq (V : Type) : LinEq V K₂ := ⟨0,1⟩

variable [DecidableEq V]

open Classical in
/-- On the half where the mask is zero, impose c. On the other
half accept automatically. No extension variables are introduced. -/
def piece (c : Clause V) (r : K₂) : LinClause V K₂ :=
  insert (mask V r + oneEq V)
    (c.map fun l => mask V r + LinEq.lit l.1 l.2).toFinset
open Classical in
theorem piece_iff (z : V → Bool) (c : Clause V) (r : K₂) :
    (piece c r).Holds z ↔ (mask V r).eval z ≠ 0 ∨ c.eval z = true := by
  by_cases zero : (mask V r).eval z = 0
  · have one : (oneEq V).eval z = 1 := by simp [oneEq,LinEq.eval]
    simp only [piece,LinClause.Holds,mem_insert, List.mem_toFinset, List.mem_map,zero,
      ne_eq, not_true_eq_false, false_or, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨e,he,h⟩
      rcases he with rfl | ⟨l,hl,rfl⟩
      · simp [LinEq.Holds,LinEq.eval_add,one,zero] at h
      · refine ⟨l,hl,(LinEq.holds_lit_iff (R := K₂) z l.1 l.2).mp ?_⟩
        simpa only [LinEq.Holds,LinEq.eval_add,zero,zero_add] using h
    · rintro ⟨l,hl,eq⟩
      refine ⟨_,.inr ⟨l,hl,rfl⟩,?_⟩
      simpa only [LinEq.Holds,LinEq.eval_add,zero,zero_add] using
        (LinEq.holds_lit_iff (R := K₂) z l.1 l.2).mpr eq
  have e : (mask V r).eval z = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ zero
  refine iff_of_true ⟨_,mem_insert_self _ _,?_⟩ (.inl zero)
  have one : (oneEq V).eval z = 1 := by simp [oneEq,LinEq.eval]
  rw [LinEq.Holds,LinEq.eval_add,e,one]
  decide
open Classical in
private theorem split_iff (z : V → Bool) (c : Clause V) :
    (piece c 0).Holds z ∧ (piece c 1).Holds z ↔ c.eval z = true := by
  rw [piece_iff,piece_iff]
  have e : (mask V 1).eval z = 1 + (mask V 0).eval z := by simp [mask,LinEq.eval]
  rw [e]
  have either := (by decide : ∀ a : ZMod 2, a = 0 ∨ 1 + a = 0) ((mask V 0).eval z)
  tauto
open Classical in
private theorem piece_length (c : Clause V) (r : K₂) : #(piece c r) ≤ c.length + 1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right ((List.toFinset_card_le _).trans (by rw [List.length_map])) _

open Classical in
/-- All equations in the split version mention at least L-1 of L variables. -/
def dense (q : Message I b) := ∀ e ∈ q, Fintype.card (Bit I b) ≤ #e.coeff.support + 1
open Classical in
private theorem piece_dense (c : Clause (Bit I b)) (r : K₂) : dense (piece c r) := by
  intro e he
  have all (v : Bit I b) : (mask (Bit I b) r).coeff v = 1 := by simp [mask]
  simp only [piece,mem_insert,List.mem_toFinset] at he
  rcases he with rfl | hm
  · have sub : univ ⊆ (mask (Bit I b) r + oneEq (Bit I b)).coeff.support := by
      intro i _
      simp [Finsupp.mem_support_iff,oneEq,all]
    simpa using (card_le_card sub).trans (Nat.le_succ _)
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
  let f := mask (Bit I b) r + (LinEq.lit l.1 l.2 : LinEq (Bit I b) K₂)
  have sub : univ ⊆ insert l.1 f.coeff.support := by
    intro i _
    by_cases h : i = l.1
    · exact mem_insert.mpr (.inl h)
    apply mem_insert_of_mem
    rw [Finsupp.mem_support_iff]
    cases e : l.2 <;> simp [f,LinEq.lit,all,e,h]
  rw [← card_univ]
  exact (card_le_card sub).trans (card_insert_le _ _)
open Classical in
/-- The policy that allows every message. -/
def anyClause (_ : Message I b) := True

open Classical in
/-- One PCR line suffices whenever a single input is violated throughout
the test domain. This includes the case where the domain is empty. -/
theorem one_line (empty : ∅ ∈ Assumptions H Γ D) : Persistent.Proof w H Γ D 1 := by
  have h : PremiseOn H Γ D (1 : MvPolynomial (Literal (Bit I b)) ℚ) := by
    obtain ⟨T,ht⟩ := empty
    by_cases av : Available H Γ T
    · refine .inr ⟨T,av,1,fun z hz => ?_⟩
      rw [ite_eq_left (ht z hz (Set.notMem_empty _)).2,map_one]
    exact .inl fun z hz => (av (ht z hz (Set.notMem_empty _)).1).elim
  have pr : PC.IsProof [1] [1] (V := Literal (Bit I b)) (R := ℚ) :=
    .mem .nil List.mem_cons_self
  have p := Persistent.Proof.poly (w := w) (fun f hf =>
    (List.mem_singleton.mp hf).symm ▸ h) pr List.mem_cons_self
  simpa only [PC.size_cons,PC.size_nil,MvPolynomial.support_one,card_singleton] using p
open Classical in
private theorem copy_one {c : Clause (Bit I b)} (ok : c ∈ traceCNF H b)
    {q : Message I b} (weak : ∀ z, c.eval z = true → q.Holds z) :
    Persistent.Proof w H Γ (onPath ∅ D \ region q) 1 := by
  apply one_line
  obtain ⟨T,hT⟩ := Persistent.trace (Γ := Γ) (D := Set.univ) ok
  exact ⟨T,fun z hz _ => hT z (Set.mem_univ _) (fun he => hz.2 (weak z he))⟩
open Classical in
private theorem finish (dead : ∀ z, z ∈ D → False) {ok : Policy I b} :
    Game ok w H ∅ ∅ D 3 := by
  have cert : Persistent.Proof w H ∅ (onPath (∅ ∪ (∅ : Term I b)) D) 1 :=
    one_line ⟨∅,fun z hz _ => (dead z hz.1).elim⟩
  exact .clause cert (.stop (Set.mem_insert_self _ _))

open Classical in
/-- Exact ordinary clauses translated through Frontier's LinClause API. -/
theorem copy_all (unsat : ¬ (traceCNF H b).Satisfiable) :
    Game anyClause w H (∅ : Term I b) ∅ Set.univ (3 * (traceCNF H b).length + 3) := by
  have go (F : CNF (Bit I b)) (sub : F ⊆ traceCNF H b)
      (D : Domain I b) (bad : ∀ z ∈ D, ∀ h : CNF.eval z F = true, False) :
      Game anyClause w H (∅ : Term I b) ∅ D (3 * F.length + 3) := by
    induction F generalizing D with
    | nil => exact finish fun z h => bad z h (by simp [CNF.eval])
    | cons c F ih =>
      let q := clauseToLinClause (R := K₂) c
      have eq (z) : q.Holds z ↔ c.eval z = true := holds_clauseToLinClause_iff _ _
      rw [List.length_cons,show 3 * (F.length + 1) + 3 = 1 + 2+(3 * F.length + 3) by omega]
      refine .send q trivial (copy_one (sub List.mem_cons_self) (fun z => (eq z).mpr))
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _ ?_)
      intro z hz h
      apply bad z hz.1
      rw [CNF.eval_eq_true_iff,List.forall_mem_cons]
      exact ⟨(eq z).mp hz.2,(CNF.eval_eq_true_iff _ _).mp h⟩
  exact go _ (List.Subset.refl _) _ fun z _ h => unsat ⟨z,h⟩

open Classical in
/-- Two dense parity disjunctions suffice per input clause. This rules
out the support-size fix even when ordinary clauses cannot use the domain. -/
theorem dense_copy {k : ℕ} (width : ∀ c ∈ traceCNF H b, c.length ≤ k)
    (unsat : ¬ (traceCNF H b).Satisfiable) :
    Game (fun q => dense q ∧ #q ≤ k + 1) w H (∅ : Term I b) ∅ Set.univ (6 *
      (traceCNF H b).length + 3) := by
  have go (F : CNF (Bit I b)) (sub : F ⊆ traceCNF H b)
      (D : Domain I b) (bad : ∀ z ∈ D, CNF.eval z F = true → False) :
      Game (fun q => dense q ∧ #q ≤ k + 1) w H (∅ : Term I b) ∅ D (6 * F.length + 3) := by
    induction F generalizing D with
    | nil => exact finish fun z h => bad z h (by simp [CNF.eval])
    | cons c F ih =>
      have step (r : K₂) (E : Domain I b) :
          Persistent.Proof w H ∅ (onPath ∅ E \ region (piece c r)) 1 :=
        copy_one (sub List.mem_cons_self) (fun z h => (piece_iff z c r).mpr (.inr h))
      rw [List.length_cons,show 6 * (F.length + 1) + 3 = 1 + 2+(1 + 2+(6 * F.length + 3)) by omega]
      have size (r : K₂) := (piece_length c r).trans
        (Nat.add_le_add_right (width c (sub List.mem_cons_self)) 1)
      refine .send _ ⟨piece_dense c 0,size 0⟩ (step 0 _)
        (.send _ ⟨piece_dense c 1,size 1⟩ (step 1 _)
          (ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _ ?_))
      intro z hz h
      apply bad z hz.1.1
      rw [CNF.eval_eq_true_iff,List.forall_mem_cons]
      exact ⟨(split_iff z c).mp ⟨hz.1.2,hz.2⟩,(CNF.eval_eq_true_iff _ _).mp h⟩
  exact go _ (List.Subset.refl _) _ fun z _ h => unsat ⟨z,h⟩

open Classical in
/-- Explicit comparison in the number of lifted propositional variables.
The cubic base has no cover and b is arbitrary. -/
theorem polynomial_upper (hc : Cubic H) (no : ¬ ∃ x, Cover H x) (b w : ℕ) :
    ∃ s ≤ 384 * Fintype.card (Bit I b)^3 + 3,
      Game (fun q => dense q ∧ #q ≤ 3 * (b + 2) + 1) w H (∅ : Term I b) ∅ Set.univ s := by
  have bad : ¬(traceCNF H b).Satisfiable := fun ⟨z,hz⟩ => no ⟨_,(traceCNF_eval hc z).mp hz⟩
  refine ⟨_,?_,dense_copy (traceCNF_bounds hc b).2 bad⟩
  have bound := (traceCNF_bounds hc b).1
  have var : Fintype.card I * 2^b ≤ Fintype.card (Bit I b) := by
    rw [card_bit]
    exact Nat.mul_le_mul_left _ (by omega)
  calc
    _ ≤ 6 * (Fintype.card I * (4 * 2^b)^3) + 3 := by gcongr
    _ = 384 * (Fintype.card I * (2^b)^3) + 3 := by ring
    _ ≤ 384 * (Fintype.card I ^ 3 * (2^b)^3) + 3 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.le_self_pow (by decide) _))) _
    _ ≤ _ := by rw [← mul_pow]; gcongr

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
