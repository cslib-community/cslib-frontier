/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Fixed

/-!
# Cited Res(⊕) exchange: `Fiber`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}

open Classical in
/-- A binary linear form with arbitrary support. -/
def dot {V : Type} (S : Finset V) (x : V → Bool) : K₂ :=
  ∑ j ∈ S, bitVal K₂ (x j)
open Classical in
private def asBool (c : K₂) := decide (c = 1)
open Classical in
private theorem asBool_val (c : K₂) : bitVal K₂ (asBool c) = c := by
  exact (by decide : ∀ a : ZMod 2, bitVal K₂ (asBool a) = a) c
open Classical in
private def put (p : Fin (b + 1)) (v : Bool) (x : Fin b → Bool) : Fin (b + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) p v x
open Classical in
private theorem put_inj (p : Fin (b + 1)) (f : (Fin b → Bool) → Bool) :
    Function.Injective (fun x => put p (f x) x) := by
  intro x y he
  funext j
  simpa only [put,Fin.insertNth_apply_succAbove] using congrFun he (p.succAbove j)
open Classical in
private theorem put_lin (p : Fin (b + 1)) (f : (Fin b → Bool) → Bool)
    (hf : (fun x => bitVal K₂ (f x)) ∈ lowDegree K₂ (Fin b) 1) (j : Fin (b + 1)) :
    (fun x => bitVal K₂ (put p (f x) x j)) ∈ lowDegree K₂ (Fin b) 1 := by
  induction j using Fin.succAboveCases p with
  | x => simpa only [put,Fin.insertNth_apply_same] using hf
  | p j => simpa only [put,Fin.insertNth_apply_succAbove] using (bitVal_mem_lowDegree (R := K₂) j)
open Classical in
private theorem fix_dot {V : Type} [DecidableEq V] {S : Finset V} {p : V} (hp : p ∈ S)
    (x y : V → Bool) (c : K₂)
    (other : ∀ j, j ≠ p → y j = x j)
    (atp : y p = asBool (c - dot (S.erase p) x)) : dot S y = c := by
  unfold dot
  rw [← sum_erase_add _ _ hp,atp,asBool_val]
  have e : ∑ j ∈ S.erase p, bitVal K₂ (y j) = dot (S.erase p) x :=
    sum_congr rfl fun j hj => by rw [other j (mem_erase.mp hj).1]
  rw [e,add_sub_cancel]

open Classical in
/-- Every nonconstant address form has affine fibers parameterized by b bits. -/
private theorem address_fiber {S : Finset (Fin (b + 1))} (non : S.Nonempty) (c : K₂) :
    ∃ e : (Fin b → Bool) → Fin (b + 1) → Bool, Function.Injective e ∧
      (∀ j, (fun x => bitVal K₂ (e x j)) ∈ lowDegree K₂ (Fin b) 1) ∧
      ∀ x, dot S (e x) = c := by
  obtain ⟨p,hp⟩ := non
  let v (x : Fin b → Bool) := put p false x
  let f (x : Fin b → Bool) := asBool (c - dot (S.erase p) (v x))
  refine ⟨_,put_inj p f,put_lin p f ?_,fun x => ?_⟩
  · have le := sum_mem_lowDegree (S.erase p)
      (f := fun j x => bitVal K₂ (v x j)) (fun j _ =>
        put_lin p (fun _ => false) (const_mem_lowDegree 1 _) j)
    have h := Submodule.sub_mem _ (const_mem_lowDegree 1 c) le
    simpa only [f,asBool_val,dot,Pi.sub_def,Finset.sum_apply] using h
  · refine fix_dot hp (v x) _ _ ?_ (by simp only [put,Fin.insertNth_apply_same,f])
    intro j
    induction j using Fin.succAboveCases p with
    | x => simp
    | p i => simp only [put,v,Fin.insertNth_apply_succAbove,implies_true]
open Classical in
/-- Addresses of a table with `b` address bits. -/
abbrev Addr (b : ℕ) := Fin (2^b)
open Classical in
/-- A data table indexed by addresses. -/
abbrev DataWord (b : ℕ) := Addr b → Bool

open Classical in
/-- A full smaller index gadget inside the old block. Alice and Bob can
apply the embedding independently. Address bits remain affine. -/
structure Grid (b big : ℕ) where
  /-- Embedding of the addresses. -/
  A : Addr b → Addr big
  /-- Embedding of the data tables. -/
  B : DataWord b → DataWord big
  read : ∀ x y, B y (A x) = y x
  linear : ∀ j, (fun x => bitVal K₂ ((BitString.equivFin big).symm (A
    (BitString.equivFin b x)) j)) ∈
    lowDegree K₂ (Fin b) 1
open Classical in
/-- Embed a block of the smaller gadget into the larger one. -/
def Grid.run {B : ℕ} (s : Grid b B) (v : Block b) : Block B := (s.A v.1,s.B v.2)
open Classical in
/-- A grid from `b` address bits into `b + 1`. -/
abbrev Slice (b : ℕ) := Grid b (b + 1)
open Classical in
/-- The sum over `K₂` of the address bits in `S` and the table entries in `D` of the
block `v`. -/
def score (S : Finset (Fin b)) (D : Finset (Addr b)) (v : Block b) :=
  dot S ((BitString.equivFin b).symm v.1) + dot D v.2
open Classical in
private theorem table_fiber {D : Finset (Addr (b + 1))} {p : Addr (b + 1)} (hp : p ∈ D)
    {A : Addr b → Addr (b + 1)} (inj : Function.Injective A) (miss : ∀ x, A x ≠ p) (c : K₂) :
    ∃ B : DataWord b → DataWord (b + 1), (∀ x y, B y (A x) = y x) ∧
      ∀ y, dot D (B y) = c := by
  let raw (y : DataWord b) := Function.extend A y (fun _ => false)
  let B (y : DataWord b) := Function.update (raw y) p (asBool (c - dot (D.erase p) (raw y)))
  refine ⟨B,fun x y => ?_,fun y => ?_⟩
  · unfold B raw
    rw [Function.update_of_ne (miss x),inj.extend_apply]
  exact fix_dot hp (raw y) _ c (fun j h => Function.update_of_ne h _ _) (by simp [B])

open Classical in
/-- Fixing one arbitrary parity to any attainable value loses one address
bit. If data has a marked position, keep it outside the address image
to repair the requested parity using the table alone. -/
theorem fiber_slice (S : Finset (Fin (b + 1))) (D : Finset (Addr (b + 1))) (v : Block (b + 1)) :
    ∃ s : Slice b, ∀ u, score S D (s.run u) = score S D v := by
  obtain ⟨p,hp⟩ : ∃ p : Addr (b + 1), D.Nonempty → p ∈ D := by
    by_cases h : D.Nonempty
    · exact ⟨_, fun _ => h.choose_spec⟩
    exact ⟨v.1,fun c => (h c).elim⟩
  let z := (BitString.equivFin (b + 1)).symm p
  let c := if D.Nonempty then dot S z + 1 else score S D v
  obtain ⟨e,inj,lin,r,hr,miss,empty⟩ :
      ∃ e : (Fin b → Bool) → Fin (b + 1) → Bool, Function.Injective e ∧
        (∀ j, (fun x => bitVal K₂ (e x j)) ∈ lowDegree K₂ (Fin b) 1) ∧
        ∃ r : K₂, (∀ x, dot S (e x) = r) ∧
          (D.Nonempty → ∀ x, e x ≠ z) ∧ (¬D.Nonempty → r = score S D v) := by
    by_cases h : S.Nonempty
    · obtain ⟨e,inj,lin,he⟩ := address_fiber h c
      refine ⟨e,inj,lin,c,he,?_,fun hd => by simp [c,hd]⟩
      intro hd x eq
      have hh := he x
      rw [eq] at hh
      simp [c,hd] at hh
    · let j : Fin (b + 1) := 0
      let f (_ : Fin b → Bool) := !(z j)
      have se := not_nonempty_iff_eq_empty.mp h
      refine ⟨_,put_inj j f,put_lin j f (const_mem_lowDegree 1 (bitVal K₂ (!(z j)))),0,
        by simp [se,dot],?_,?_⟩
      · intro _ x eq
        have h := congrFun eq j
        simp only [put,Fin.insertNth_apply_same,f] at h
        cases e : z j <;> simp [e] at h
      · intro hd
        simp [score,se,not_nonempty_iff_eq_empty.mp hd,dot]
  let A (x : Addr b) := BitString.equivFin _ (e ((BitString.equivFin b).symm x))
  have ai : Function.Injective A := (BitString.equivFin _).injective.comp
    (inj.comp (BitString.equivFin b).symm.injective)
  obtain ⟨B,readB,correct⟩ : ∃ B : DataWord b → DataWord (b + 1),
      (∀ x y, B y (A x) = y x) ∧ ∀ y, dot D (B y) = score S D v - r := by
    by_cases h : D.Nonempty
    · apply table_fiber (hp h) ai
      intro x hx
      apply miss h ((BitString.equivFin b).symm x)
      exact (BitString.equivFin _).eq_symm_apply.mpr hx
    · exact ⟨fun y => Function.extend A y (fun _ => false),fun x y => ai.extend_apply _ _ _,
        by simp [empty h,not_nonempty_iff_eq_empty.mp h,dot]⟩
  refine ⟨⟨A,B,readB,?_⟩,?_⟩
  · intro j
    simpa only [A,Equiv.symm_apply_apply] using lin j
  intro u
  change dot S ((BitString.equivFin _).symm (A u.1)) + dot D (B u.2) = _
  rw [correct]
  simp only [A,Equiv.symm_apply_apply,hr,add_sub_cancel]

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
