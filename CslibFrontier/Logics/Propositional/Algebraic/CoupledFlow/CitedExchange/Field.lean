/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Algebra

/-!
# Cited Res(⊕) exchange: `Field`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s m : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I (b + 1)} {Γ : Set (Term I (b + 1))} {D : Domain I (b + 1)}


open MvPolynomial
variable [Fintype I] {K : Type} [Field K]

open Classical in
/-- On the parity slice, PCR still sees no more than a pair of words
per free base column. This proof works in arbitrary characteristic. -/
theorem field_step (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (prior : Prior H Γ F ρ P t) (f : Frame F ρ P D t m)
    {G ls : List (MvPolynomial (Literal (Bit I (b + 1))) K)}
    (input : ∀ p ∈ G, InputPoly H Γ D p) (pr : PC.IsProof G ls) (one : 1 ∈ ls)
    (short : ∀ T ∈ footprint ls, Short ρ t T) : False := by
  let z (x : I → Bool) := f.apply (plain m x)
  let pair (i : I) (y : Bool) := f.words (plain m (fun _ => y)) i
  have pe (x : I → Bool) : z x = place ρ (fun i => pair i (x i)) := by
    rfl
  have low (p) (hp : p ∈ ls) :
      (fun x => eval (Literal.toPolyAssignment K (z x)) p) ∈ lowDegree K I t := by
    simp only [pe]
    exact low_on_pairs pair (fun m hm => short _ (in_footprint hp hm))
  have move {T : Term I (b + 1)} {x y : I → Bool}
      (hit : Holds T (z x)) (e : ∀ i ∈ SwitchedIndex.scope T, x i = y i) : Holds T (z y) := by
    rw [pe] at hit ⊢
    exact transfer hit fun i hi => by rw [e i hi]
  apply f.safe
  refine projected_of_local st (r := t) (by omega) (k := 0) (by omega)
    (.start (B := []) pr) one z (by simp) low ?_ ?_
  · intro l
    apply local_low (U := {owner l.1}) (by simp)
    intro x y he
    rw [pe,pe,eval_X,eval_X]
    have eq := local_bit ρ (fun i => pair i (x i)) (fun i => pair i (y i)) l.1
      (by rw [he _ (mem_singleton_self _)])
    simp [Literal.toPolyAssignment,Literal.eval,eq]
  intro p hp hl
  have deg := low p hl
  rw [lowDegree_eq_map_restrictTotalDegree] at deg
  obtain ⟨g,hg,e⟩ := deg
  have small := (mem_restrictTotalDegree _ _ _).mp hg
  refine ⟨g,?_,by omega,fun A mem => mem_cubeDerivable_of_mem (e ▸ mem)
    (lowDegree_mono (by omega : t ≤ d) (low p hl))⟩
  have ev (x : I → Bool) :
      eval (fieldBit K ∘ x) g = eval (Literal.toPolyAssignment K (z x)) p := by
    have hh := congrFun (show evalCubeHom I K g = _ from e) x
    rw [evalCubeHom_apply] at hh
    exact hh
  rcases input p hp with hz | ⟨T,ht,u,hu⟩
  · have h (x) := (ev x).trans (hz _ (f.allowed _))
    exact ⟨∅, by simp, fun x y _ => (h x).trans (h y).symm, fun x _ => h x⟩
  have val (x) : eval (fieldBit K ∘ x) g = if Holds T (z x) then u else 0 :=
    (ev x).trans (hu _ (f.allowed _))
  by_cases h : ∃ x, Holds T (z x)
  · obtain ⟨x,hx⟩ := h
    have sm := (prior T ht).1 _ hx
    refine ⟨f.a.vars ∪ SwitchedIndex.scope T,
      (card_union_le _ _).trans (by have := f.small; omega), ?_, ?_⟩
    · intro x y he
      rw [val,val]
      exact if_congr ⟨(move · fun i hi => he _ (mem_union_right _ hi)),
        (move · fun i hi => (he _ (mem_union_right _ hi)).symm)⟩ rfl rfl
    intro x hx'
    rw [val,ite_eq_right]
    intro bad
    apply (prior T ht).2
    apply f.clash bad
    rw [f.output _ hx'.1 rfl]
    exact hx'.2.2
  push Not at h
  exact ⟨∅, by simp, fun x y _ => by rw [val,val,ite_eq_right (h x),ite_eq_right (h y)],
    fun x _ => by rw [val,ite_eq_right (h x)]⟩

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
