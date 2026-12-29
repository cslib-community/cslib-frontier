/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedPCR

/-!
# Cited Res(⊕) exchange: `CitedCounting`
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
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {Q : Set (Message I (b + 1))}
  {D R : Domain I (b + 1)} {U : Finset I}
open Cslib.Communication.Lifting
variable [Fintype I]

variable {n : ℕ}
open Classical in
private def Rel (e : Fin n ≃ I) (f : Frame F ρ P D t m) (H : I →
  Finset J) (Γ : Set (Term I (b + 1))) (Q : Set (Message I (b + 1)))
    (x : Fin n → Fin 2) (T : Domain I (b + 1)) :=
  T ∈ Pool H Γ Q ∧ ∃ u, f.apply u ∈ T ∧ ∀ i, bit u (e i) = finTwoEquiv (x i)
open Classical in
private theorem bound_scope {O : Type} {S : (Fin n → Fin 2) → O → Prop}
    {U : Finset (Fin n)} {x : Fin n → Fin 2} (h : Narrow S t U x) : #U ≤ t := by
  cases h with
  | answer h => exact h
  | branch h => exact h

open Classical in
/-- At a binary cover step realize the union of both child scopes.
At a leaf realize the entire scope of the reported term. -/
private theorem not_narrow (e : Fin n ≃ I) (f : Frame F ρ P D t m)
    (st : Stable H F) (hd : 4 * t ≤ d) (prior : Localized H Γ Q F ρ P t)
    (p : Fin n → Fin 2) :
    ¬ Narrow (Rel e f H Γ Q) (t-1) ∅ p := by
  have sz := f.small
  have go {U : Finset (Fin n)} {z : Fin n → Fin 2} (h : Narrow (Rel e f H Γ Q) (t-1) U z) :
      ∀ a : Pattern I d, a ∉ F → ExtendsP f.a a →
        (∀ i ∈ U, e i ∈ a.vars ∧ a.bits (e i) = finTwoEquiv (z i)) → False := by
    induction h with
    | @answer U z _ T sound =>
      intro a ha ext agree
      obtain ⟨av,u,hit,_⟩ := sound z (fun _ _ => rfl)
      obtain ⟨W,sm,bad⟩ := prior T av
      obtain ⟨x,hx⟩ := realizePattern st ha (f.a.vars ∪ W)
        ((card_union_le _ _).trans (by omega))
      have zx (i) (hi : i ∈ U) : finTwoEquiv.symm (x (e i)) = z i :=
        finTwoEquiv.symm_apply_eq.mpr ((hx.1 _ (agree i hi).1).trans (agree i hi).2)
      obtain ⟨_,v,hv,bits⟩ := sound (fun i => finTwoEquiv.symm (x (e i))) zx
      have out : bit v = x := by
        funext i
        simpa using bits (e.symm i)
      apply bad _ (f.pins v) hv
      have pins : matchesOn f.a x := fun i hi => (hx.1 i (ext.1 hi)).trans (ext.2 i hi)
      rw [f.output _ pins out]
      exact fun _ hc sub => hx.2.2 _ hc (sub.trans (union_subset_union f.sub Subset.rfl))
    | @branch U z _ T q cover child ih =>
      intro a ha ext agree
      let S (i : Fin 2) := (T i).image e
      have small (i) : #(S i) ≤ t := card_image_le.trans
        ((bound_scope (child i)).trans (Nat.sub_le _ _))
      let V := f.a.vars ∪ S 0 ∪ S 1
      have sm : #V ≤ d := (card_union_le _ _).trans (by
        have := card_union_le f.a.vars (S 0)
        have := small 0
        have := small 1
        omega)
      obtain ⟨x,hx⟩ := realizePattern st ha V (by omega)
      obtain ⟨i,hi⟩ := cover (fun j => finTwoEquiv.symm (x (e j))) (fun j hj =>
        finTwoEquiv.symm_apply_eq.mpr ((hx.1 _ (agree j hj).1).trans (agree j hj).2))
      have sub : f.a.vars ⊆ V := subset_union_left.trans subset_union_left
      have incl : S i ⊆ V := by
        fin_cases i
        · exact subset_union_right.trans subset_union_left
        · exact subset_union_right
      refine ih i ⟨V,sm,x⟩ (fun bad => hx.2.2 _ bad Subset.rfl (fun _ _ => rfl))
        ⟨sub,fun j hj => (hx.1 _ (ext.1 hj)).trans (ext.2 j hj)⟩ ?_
      exact fun j hj => ⟨incl (mem_image_of_mem e hj),finTwoEquiv.symm_apply_eq.mp (hi j hj)⟩
  exact fun h => go h _ f.safe ⟨Subset.rfl,fun _ _ => rfl⟩ (by simp)
open Classical in
private theorem lift_dag (e : Fin n ≃ I) (f : Frame F ρ P D t m) (pr : Cited.Counter H Γ Q D s) :
    Nonempty (TriangleDag (Cslib.Communication.Lifting.lift (m := 2^m) (Rel e f H Γ Q)) s) := by
  let X (x : Fin n → Addr m) (i : I) := (f.L i).A (x (e.symm i))
  let Y (y : Fin n → Addr m → Fin 2) (i : I) := (f.L i).B (fun j => finTwoEquiv (y (e.symm i) j))
  let A (x) := left ρ (fun i => if i ∈ f.a.vars then (f.v i).1 else X x i)
  let B (y) := right ρ (fun i => if i ∈ f.a.vars then (f.v i).2 else Y y i)
  let u (x : Fin n → Addr m) (y : Fin n → Addr m → Fin 2) (i : I) : Block m :=
    (x (e.symm i), fun j => finTwoEquiv (y (e.symm i) j))
  have eq (x y) : Sum.elim (A x) (B y) = f.apply (u x y) := by
    simp [A,B,X,Y,u,Frame.apply,Frame.words,place,patch,Grid.run,apply_ite]
  have dom (x y) : Sum.elim (A x) (B y) ∈ D := (eq x y).symm ▸ f.allowed (u x y)
  refine ⟨⟨fun j x => (pr.score j).alice (A x), fun j y => (pr.score j).bob (B y),
    pr.root,fun x y => pr.top _ _ (dom x y),fun j => ?_⟩⟩
  rcases pr.step j with ⟨T,leaf⟩ | ⟨k,l,step⟩
  · refine .inl ⟨T,fun x y h => ?_⟩
    obtain ⟨av,hit⟩ := leaf _ _ (dom x y) h
    rw [eq] at hit
    exact ⟨av,u x y,hit,fun i => by simp [u,bit,ind]⟩
  exact .inr ⟨k,l,fun x y => step _ _ (dom x y)⟩
open Classical in
theorem counter_step (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2 (Fintype.card I) ≤ m ∧ m ≤ addrLen
      (Fintype.card I))
    (prior : Localized H Γ Q F ρ P t) (f : Frame F ρ P D t m)
    (pr : Cited.Counter H Γ Q D s) : 2^t ≤ s := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨dag⟩ := lift_dag e f pr
  let n := Fintype.card I
  have ge : 2 ≤ n := by unfold n; omega
  have lt : t ≤ n := by unfold n; omega
  have lower := nonbinary_lifting (by omega : 0 < n) (by positivity : 0 < 2^m)
    (by decide : 0 < 2) (by omega : 0 < t) (fun _ => 0)
    (not_narrow e f st hd prior _) dag
  let R := 72 * 2 * t * (Nat.log 2 (2^m*n) + 1)
  have bound : 4^t * R^t ≤ 2 * s*R^t := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (Persistent.slack ge lt hb) _).trans lower
  have positive : 0 < R := by unfold R; positivity
  have le := Nat.le_of_mul_le_mul_right bound (pow_pos positive t)
  have step : 2 * 2^t ≤ 4^t := by
    rw [show (4 : ℕ) = 2*2 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  exact Nat.le_of_mul_le_mul_left (step.trans le) (by decide)

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
