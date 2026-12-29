/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Adapter
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Basis
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Cited Res(⊕) exchange: `Project`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}


section
variable {K : Type} [Field K]
open MvPolynomial

open Classical in
/-- All functions vanishing on the legal views of a small base scope. -/
def Local (K : Type) [Field K] (H : I → Finset J) (F : Set (Pattern I d)) (b : Pattern I d) :
    Set ((I → Bool) → K) :=
  {f | ∃ U : Finset I, #U ≤ d ∧ DependsOn f U ∧ ∀ x, Allowed H F b U x → f x = 0}
open Classical in
theorem local_hard (st : Stable H F) {b : Pattern I d} (ok : b ∉ F) (hd : 0 < d) :
    (1 : (I → Bool) → K) ∉ cubeDerivable (Local K H F b) d := by
  classical
  intro der
  let L := Local K H F b
  obtain ⟨S,sub,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset L).mp
    (IsNoetherian.noetherian (R := K) (Submodule.span K L))
  have pick (i : ↥S) : ∃ f : MvPolynomial I K, Input H F b f ∧
      f.totalDegree ≤ d ∧ evalCubeHom I K f = i.val := by
    obtain ⟨U,hu,dep,van⟩ := sub i.property
    have low := local_low hu (fun _ _ h => dep h)
    rw [lowDegree_eq_map_restrictTotalDegree] at low
    obtain ⟨p,hp,e⟩ := low
    have ev : evalCubeHom I K p = i.val := e
    have point (x) : eval (fieldBit K ∘ x) p = i.val x := by
      rw [← ev, evalCubeHom_apply]
      rfl
    refine ⟨p, ⟨U,by omega,?_,?_⟩,(mem_restrictTotalDegree _ _ _).mp hp,ev⟩
    · intro x y he
      rw [point,point]; exact dep he
    · intro x hx
      rw [point]; exact van x hx
  choose g hg using pick
  let ps := S.attach.toList.map g
  let A := evalCubeHom I K '' {f | f ∈ ps}
  have le : cubeDerivable L d ≤ cubeDerivable A d := by
    refine cubeDerivable_le (fun f hf _ => ?_) (fun i p hp h => bitVal_mul_mem_cubeDerivable hp h)
    have mem : f ∈ Submodule.span K (S : Set ((I → Bool) → K)) := by
      rw [← span]; exact Submodule.subset_span hf
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (S : Set ((I → Bool) → K)) ≤
      cubeDerivable A d) mem
    intro t ht
    let i : ↥S := ⟨t,ht⟩
    obtain ⟨U,hu,dep,_⟩ := sub ht
    exact mem_cubeDerivable_of_mem ⟨g i,List.mem_map.mpr ⟨i,by simp,rfl⟩,(hg i).2.2⟩
      (local_low hu (fun _ _ h => dep h))
  apply ok
  apply st
  refine Reject.pc K (ps ++ Algebraic.boolAxioms I K) ?_
    ((PC.RefutableInDegree.of_one_mem_cubeDerivable ?_ (le der)).mono (List.Subset.refl _)
      (by omega))
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (hg i).1
    obtain ⟨i,rfl⟩ := Algebraic.mem_boolAxioms.mp h
    exact boolean_input hd i
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact (hg i).2.1.trans (by omega)



end

open Classical in
/-- Only the first 2w+1 address bits vary. -/
def addr (z : Word w I) (i : I) (j : Fin b) :=
  if h : j.val < Majority.bits w then z (i,⟨j.val,h⟩) else false

open Classical in
/-- Store the truth table of majority in the surviving table. -/
def active (hb : Majority.bits w ≤ b) (z : Word w I) (i : I) : Block b :=
  (equivFin b (addr z i), fun k =>
    majority (Majority.bits w) fun j => (equivFin b).symm k (Fin.castLE hb j))

omit [Fintype I] in
open Classical in
theorem active_bit (hb : Majority.bits w ≤ b) (z : Word w I) :
    bit (active hb z) = decode z := by
  funext i
  simp only [bit,active,Equiv.symm_apply_apply,decode]
  congr 1
  funext j
  simp only [addr,Fin.val_castLE,dite_eq_left j.isLt]

open Classical in
/-- On the blocks forcing the path and the falsified clause keep the whole witness. -/
def ψ (hb : Majority.bits w ≤ b) (ρ : I → Mode) (a : Pattern I d) (v : I → Block b)
    (z : Word w I) := place ρ (patch a v (active hb z))

omit [Fintype I] in
open Classical in
theorem section_bit (hb : Majority.bits w ≤ b) {v : I → Block b} (eq : a.bits = bit v)
    {x : I → Bool} (hx : matchesOn a x) {S : Finset (Raw w I)} (good : Good S)
    (R : Finset (Raw w I)) :
    bit (patch a v (active hb (pick S R x))) = x := by
  funext i
  by_cases hi : i ∈ a.vars
  · rw [hx i hi,eq]; simp [bit,patch,hi]
  · have e := congrFun ((active_bit hb (pick S R x)).trans (decode_pick good R x)) i
    simpa only [bit,patch,ite_eq_right hi] using e

omit [Fintype I] in
open Classical in
theorem ψ_degree (hb : Majority.bits w ≤ b) (ρ : I → Mode) (a : Pattern I d) (v : I → Block b)
    (i : Bit I b) :
    (fun z => bitVal K₂ (ψ hb ρ a v z i)) ∈ lowDegree K₂ (Raw w I) 1 := by
  rcases i with ⟨i,_ | ⟨c,j⟩⟩ | ⟨i,c,k⟩
  · simp only [ψ,place,Sum.elim_inl,left]
    exact const_mem_lowDegree _ _
  · by_cases sel : c = (ρ i).1
    · by_cases fixed : i ∈ a.vars
      · simp only [ψ,place,Sum.elim_inl,left,sel,ite_true,patch,fixed]
        exact const_mem_lowDegree _ _
      · simp only [ψ,place,Sum.elim_inl,left,sel,ite_true,patch,ite_eq_right fixed,active,
          Equiv.symm_apply_apply,addr]
        by_cases small : j.val < Majority.bits w
        · simp only [dite_eq_left small]
          exact bitVal_mem_lowDegree _
        · simp only [dite_eq_right small]
          exact const_mem_lowDegree _ _
    · simp only [ψ,place,Sum.elim_inl,left,ite_eq_right sel]
      exact const_mem_lowDegree _ _
  · by_cases fixed : i ∈ a.vars
    · simp only [ψ,place,Sum.elim_inr,right,patch,ite_eq_left fixed]
      exact const_mem_lowDegree _ _
    · simp only [ψ,place,Sum.elim_inr,right,patch,ite_eq_right fixed,active]
      exact const_mem_lowDegree _ _

omit [Fintype I] in
open Classical in
theorem ψ_agree (hb : Majority.bits w ≤ b) (ρ : I → Mode) (a : Pattern I d) (v : I → Block b)
    {z y : Word w I} (he : ∀ i ∈ SwitchedIndex.scope T, ∀ j, z (i, j) = y (i, j)) :
    Holds T (ψ hb ρ a v z) → Holds T (ψ hb ρ a v y) := by
  intro hit
  apply transfer hit
  intro i hi
  have eq : addr (b := b) z i = addr y i := by
    funext j
    simp [addr,he i hi]
  simp [patch,active,eq]

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
