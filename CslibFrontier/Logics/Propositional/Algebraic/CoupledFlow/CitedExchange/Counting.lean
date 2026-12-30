/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Family
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Field
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Nonbinary

/-!
# Cited Res(⊕) exchange: `Counting`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s m : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {D : Domain I (b + 1)}

open Cslib.Communication.Lifting

variable [Fintype I] {n : ℕ}

open Classical in
/-- A counting certificate may condition *every* step on the public
domain and on the negation of the proposed publication. -/
def Answer (H : I → Finset J) (Γ : Set (Term I b))
    (x : Address I b → Bool) (y : Data I b → Bool) (T : Term I b) :=
  Available H Γ T ∧ Holds T (Sum.elim x y)
open Classical in
/-- Triangle-DAG programs of size `s`, correct on inputs in `D`, that receive the address
bits and the data bits on the two sides and output an available term that holds on the
input. -/
abbrev Counter (H : I → Finset J) (Γ : Set (Term I b)) (D : Domain I b) (s : ℕ) :=
  Conditional.Program (fun x y => Sum.elim x y ∈ D) (Answer H Γ) s
open Classical in
private def Rel {O : Type} (e : Fin n ≃ I) (f : Frame F ρ P D t m) (ok : O → Prop)
    (sat : O → Domain I (b + 1)) (x : Fin n → Fin 2) (o : O) :=
  ok o ∧ ∃ u, f.apply u ∈ sat o ∧ ∀ i, bit u (e i) = finTwoEquiv (x i)
open Classical in
private theorem bound_scope {O : Type} {S : (Fin n → Fin 2) → O → Prop}
    {U : Finset (Fin n)} {x : Fin n → Fin 2} (h : Narrow S t U x) : #U ≤ t := by
  cases h <;> assumption

open Classical in
/-- At a binary cover step realize the union of both child scopes.
At a leaf realize the extra columns that reject the reported set. -/
private theorem not_narrow {O : Type} {ok : O → Prop} {sat : O → Domain I (b + 1)}
    (e : Fin n ≃ I) (f : Frame F ρ P D t m) (st : Stable H F) (hd : 4 * t ≤ d)
    (loc : ∀ o, ok o → ∃ U : Finset I, #U ≤ t ∧ Rejects F ρ P (sat o) U)
    (p : Fin n → Fin 2) :
    ¬ Narrow (Rel e f ok sat) (t-1) ∅ p := by
  have sz := f.small
  have go {U : Finset (Fin n)} {z : Fin n → Fin 2} (h : Narrow (Rel e f ok sat) (t-1) U z) :
      ∀ a : Pattern I d, a ∉ F → ExtendsP f.a a →
        (∀ i ∈ U, e i ∈ a.vars ∧ a.bits (e i) = finTwoEquiv (z i)) → False := by
    induction h with
    | @answer U z _ T sound =>
      intro a ha ext agree
      obtain ⟨av,u,hit,_⟩ := sound z (fun _ _ => rfl)
      obtain ⟨W,sm,bad⟩ := loc T av
      obtain ⟨x,hx⟩ := realizePattern st ha (f.a.vars ∪ W)
        ((card_union_le _ _).trans (by omega))
      have zx (i) (hi : i ∈ U) : finTwoEquiv.symm (x (e i)) = z i :=
        finTwoEquiv.symm_apply_eq.mpr ((hx.1 _ (agree i hi).1).trans (agree i hi).2)
      obtain ⟨_,v,hv,bits⟩ := sound (fun i => finTwoEquiv.symm (x (e i))) zx
      have out : bit v = x := funext fun i => by simpa using bits (e.symm i)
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
      have sm : #V ≤ d := (card_union_le _ _).trans
        (by linarith [card_union_le f.a.vars (S 0), small 0, small 1])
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
omit [Fintype I] in
open Classical in
private theorem lift_dag {O : Type} {ok : O → Prop} {sat : O → Domain I (b + 1)}
    (e : Fin n ≃ I) (f : Frame F ρ P D t m)
    (pr : Conditional.Program (fun x y => Sum.elim x y ∈ D)
      (fun x y o => ok o ∧ Sum.elim x y ∈ sat o) s) :
    Nonempty (TriangleDag (Cslib.Communication.Lifting.lift (m := 2^m) (Rel e f ok sat)) s) := by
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
/-- The nonbinary lifting estimate works with a shorter address. -/
private theorem slack (hn : 2 ≤ n) (ht : t ≤ n) (hb : 24 * Nat.clog 2 n ≤ b ∧ b ≤ addrLen n) :
    4 * (72 * 2 * t * (Nat.log 2 (2^b*n) + 1)) ≤ 2^b := by
  let k := Nat.clog 2 n
  have kp : 1 ≤ k := Nat.clog_pos (by decide) hn
  have kk : k ≤ 2^k := Nat.lt_two_pow_self.le
  have nk : n ≤ 2^k := Nat.le_pow_clog (by decide) n
  have be : 24 * k ≤ b ∧ b ≤ 1000 * k := hb
  have small : 2^b*n < 2^(b+k + 1) := by
    rw [pow_succ,pow_add]
    have p : 0 < 2^b * (2 : ℕ)^k := by positivity
    have := Nat.mul_le_mul_left (2^b) nk
    omega
  have lg : Nat.log 2 (2^b*n) < b+k + 1 :=
    Nat.log_lt_of_lt_pow (by have : 0 < n := (by omega); positivity) small
  calc
    _ ≤ 4 * (72 * 2 * 2^k * (1002 * 2^k)) := by gcongr <;> omega
    _ = 577152 * (2^k * 2^k) := by ring
    _ ≤ 2 ^ 20 * (2^k * 2^k) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(20+(k+k)) := by rw [pow_add,pow_add]
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
open Classical in
/-- A counting certificate whose admissible answers report sets that are rejected on the path
with at most `t` extra columns has size at least `2 ^ t`. -/
theorem counter_step_of {O : Type} {ok : O → Prop} {sat : O → Domain I (b + 1)}
    (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2 (Fintype.card I) ≤ m ∧ m ≤ addrLen
      (Fintype.card I))
    (loc : ∀ o, ok o → ∃ U : Finset I, #U ≤ t ∧ Rejects F ρ P (sat o) U)
    (f : Frame F ρ P D t m)
    (pr : Conditional.Program (fun x y => Sum.elim x y ∈ D)
      (fun x y o => ok o ∧ Sum.elim x y ∈ sat o) s) : 2^t ≤ s := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨dag⟩ := lift_dag e f pr
  let n := Fintype.card I
  have ge : 2 ≤ n := by unfold n; omega
  have lt : t ≤ n := by unfold n; omega
  have lower := nonbinary_lifting (by omega : 0 < n) (by positivity : 0 < 2^m)
    (by decide : 0 < 2) (by omega : 0 < t) (fun _ => 0)
    (not_narrow e f st hd loc _) dag
  let R := 72 * 2 * t * (Nat.log 2 (2^m*n) + 1)
  have bound : 4^t * R^t ≤ 2 * s*R^t := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (slack ge lt hb) _).trans lower
  have positive : 0 < R := by unfold R; positivity
  have le := Nat.le_of_mul_le_mul_right bound (pow_pos positive t)
  have step : 2 * 2^t ≤ 4^t := by
    rw [show (4 : ℕ) = 2*2 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  exact Nat.le_of_mul_le_mul_left (step.trans le) (by decide)

open Classical in
theorem counter_step (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (hn : 4 * t ≤ Fintype.card I) (hb : 24 * Nat.clog 2 (Fintype.card I) ≤ m ∧ m ≤ addrLen
      (Fintype.card I))
    (prior : Prior H Γ F ρ P t) (f : Frame F ρ P D t m)
    (pr : Counter H Γ D s) : 2^t ≤ s :=
  counter_step_of (ok := Available H Γ) (sat := fun T => {z | Holds T z}) st hd hr hn hb
    (fun _ av => rejects_of_prior prior av) f pr

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
