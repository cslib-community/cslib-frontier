/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Derive
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Project
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Local
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate

/-!
# Cited Res(⊕) exchange: `Guards`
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


open Classical in
/-- On the pinned domain each failed input must witness a fixed earlier
clause or a single local row violation. Impossible inputs are harmless. -/
def Initial (H : I → Finset J) (Γ : Set (Term I b)) (P C : Term I b) :=
  {B : Set (Bit I b → Bool) | ∃ T, ∀ z, z ∉ B → Holds P z → Holds C z →
    Available H Γ T ∧ Holds T z}
open Classical in
theorem clause_input {φ : CNF (Bit I b)} (ok : LocalCNF H Γ P C φ) {c : Clause (Bit I b)}
    (hc : c ∈ φ) : {x | Clause.eval x c = true} ∈ Initial H Γ P C := by
  obtain ⟨T,hT⟩ := ok c hc
  exact ⟨T,fun z bad => hT z (by simpa using bad)⟩

open Classical in
/-- Characteristic functions of exactly the terms after projection. -/
def guard (ψ : Word w I → Bit I b → Bool) (T : Term I b) (z : Word w I) : K₂ :=
  if Holds T (ψ z) then 1 else 0
open Classical in
/-- The zero function together with the guards of the available terms. -/
def Exact (H : I → Finset J) (Γ : Set (Term I b)) (ψ : Word w I → Bit I b → Bool) :=
  insert 0 (guard ψ '' {T | Available H Γ T})

omit [Fintype I] in
open Classical in
theorem guard_product {φ : Word w I → Bit I b → Bool}
    (lin : ∀ i, (fun z => bitVal K₂ (φ z i)) ∈ lowDegree K₂ (Raw w I) 1)
    (pos : 0 < w) (T : Term I b) :
    ∃ p : PiSigmaPi (Raw w I), p.eval = guard φ T ∧
      ∀ f ∈ p, f ∈ lowDegree K₂ (Raw w I) w := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[], by ext; simp [guard,Holds,PiSigmaPi.eval],by simp⟩
  | insert l T _ ih =>
    obtain ⟨p,hp,deg⟩ := ih
    let f (z : Word w I) : K₂ := if φ z l.1 = l.2 then 1 else 0
    refine ⟨f :: p,?_,?_⟩
    · simp only [PiSigmaPi.eval,List.prod_cons] at hp ⊢
      rw [hp]
      funext z
      simp only [Pi.mul_apply,guard,f,Holds,forall_mem_insert]
      split_ifs <;> simp_all
    rw [List.forall_mem_cons]
    refine ⟨lowDegree_mono (show 1 ≤ w from pos) ?_,deg⟩
    cases e : l.2
    · have eq : f = (fun _ => 1) - (fun z => bitVal K₂ (φ z l.1)) := by
        funext z
        cases h : φ z l.1 <;> simp [f,e,bitVal,h]
      rw [eq]
      exact Submodule.sub_mem _ (const_mem_lowDegree _ _) (lin _)
    · have eq : f = (fun z => bitVal K₂ (φ z l.1)) := by simp [f,e,bitVal]
      rw [eq]
      exact lin _
open Classical in
theorem simple (hb : Majority.bits w ≤ b) (pos : 0 < w) (v : I → Block b)
    (g : Fn (Raw w I)) (hg : g ∈ Exact H Γ (ψ hb ρ a v)) (U : Set (Fn (Raw w I))) (mem : g ∈ U) :
    Repr w U g := by
  rcases hg with rfl | ⟨T,_,rfl⟩
  · exact ⟨[],by simp [Uses,Degree],rfl⟩
  obtain ⟨p,e,deg⟩ := guard_product (ψ_degree hb ρ a v) pos T
  exact ⟨[p], ⟨by simpa [Degree] using deg,by simp [e,mem]⟩,by simp [e]⟩
open Classical in
theorem input_cover {φ : Word w I → Bit I b → Bool}
    (pins : ∀ z, Holds (P ∪ C) (φ z)) :
    ∀ B ∈ Set.preimage φ '' Initial H Γ P C, ∃ f ∈ Exact H Γ φ, Z f ⊆ B := by
  rintro _ ⟨B,⟨T,hT⟩,rfl⟩
  have hit (x) (bad : φ x ∉ B) := hT _ bad
    (fun l h => pins x l (mem_union_left _ h)) (fun l h => pins x l (mem_union_right _ h))
  by_cases ok : Available H Γ T
  · refine ⟨guard φ T, Set.mem_insert_of_mem _ ⟨T,ok,rfl⟩,fun x hx => ?_⟩
    by_contra miss
    simp [Z,guard,(hit x miss).2] at hx
  exact ⟨0, Set.mem_insert_self _ _,fun x _ => by by_contra miss; exact ok (hit x miss).1⟩

open Classical in
/-- A term with a nonzero guard holds somewhere, so it is short when every available term that
holds under the projection is short. -/
theorem guard_short {φ : Word w I → Bit I b → Bool}
    (short : ∀ T, Available H Γ T → ∀ z, Holds T (φ z) → #(SwitchedIndex.scope T) ≤ t)
    (hT : Available H Γ T) (ne : guard φ T ≠ 0) : #(SwitchedIndex.scope T) ≤ t := by
  by_contra miss
  apply ne
  funext x
  exact ite_eq_right (fun h => miss (short T hT _ h))

open Classical in
/-- Guards of short available terms have low degree when the projection reads each term only
through the copies of the blocks it mentions. -/
theorem exact_low {φ : Word w I → Bit I b → Bool}
    (short : ∀ T, Available H Γ T → ∀ z, Holds T (φ z) → #(SwitchedIndex.scope T) ≤ t)
    (same : ∀ (T : Term I b) (z y : Word w I),
      (∀ i ∈ SwitchedIndex.scope T, ∀ j, z (i, j) = y (i, j)) → Holds T (φ z) → Holds T (φ y)) :
    ∀ g ∈ Exact H Γ φ, g ∈ lowDegree K₂ (Raw w I) (3 * t * Majority.bits w) := by
  intro g hg
  by_cases zero : g = 0
  · rw [zero]; exact Submodule.zero_mem _
  obtain ⟨T,hT,rfl⟩ := (Set.mem_insert_iff.mp hg).resolve_left zero
  refine mem_lowDegree_of_dependsOn
    (S := SwitchedIndex.scope T ×ˢ (univ : Finset (Fin (Majority.bits w)))) (fun x y he => ?_) ?_
  swap
  · rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ ((guard_short short hT zero).trans (by omega))
  have s := same T x y (fun i hi j => he (i, j) (mem_product.mpr ⟨hi,mem_univ _⟩))
  have r := same T y x (fun i hi j => (he (i, j) (mem_product.mpr ⟨hi,mem_univ _⟩)).symm)
  exact if_congr ⟨s,r⟩ rfl rfl

open Classical in
/-- Shortness gives degree. Non-liveness gives legality under all majority sections. -/
theorem licensed (hb : Majority.bits w ≤ b) (v : I → Block b)
    (sz : #a.vars ≤ 2 * t) (hd : 4 * t ≤ d) (av : a.vars = SwitchedIndex.scope (P ∪ C))
    (eq : a.bits = bit v) (hit : Holds (P ∪ C) (place ρ v))
    (prior : ∀ T, Available H Γ T → Short ρ t T ∧ ¬ Live F ρ (P ∪ T)) :
    let G := Exact H Γ (ψ hb ρ a v)
    (∀ g ∈ G, g ∈ lowDegree K₂ (Raw w I) (3 * t*Majority.bits w)) ∧
    Projects G (Local K₂ H F a) := by
  intro G
  have short (T) (hT : Available H Γ T) (z) (h : Holds T (ψ hb ρ a v z)) :=
    (prior T hT).1 _ h
  refine ⟨exact_low short fun T _ _ he => ψ_agree (T := T) hb ρ a v he, ?_⟩
  · intro S good R g hg
    by_cases zero : g = 0
    · subst g
      exact ⟨∅,by simp,fun _ _ _ => rfl,fun _ _ => rfl⟩
    obtain ⟨T,hT,rfl⟩ := (Set.mem_insert_iff.mp hg).resolve_left zero
    have ts := guard_short short hT zero
    refine ⟨a.vars ∪ SwitchedIndex.scope T,(card_union_le _ _).trans (by omega),?_,?_⟩
    · intro x y he
      have e (i) (hi : i ∈ SwitchedIndex.scope T) (j) : pick S R x (i, j) = pick S R y (i, j) := by
        simp [pick,he i (mem_union_right _ hi)]
      exact if_congr ⟨ψ_agree hb ρ a v e,ψ_agree hb ρ a v (fun i h j => (e i h j).symm)⟩ rfl rfl
    intro x hx
    apply ite_eq_right
    intro ht
    let u := patch a v (active hb (pick S R x))
    have whole : Holds (P ∪ C) (place ρ u) :=
      transfer hit fun i hi => by simp [u,patch,av,hi]
    apply (prior T hT).2
    refine ⟨u,fun l hl => (mem_union.mp hl).elim
      (fun h => whole l (mem_union_left _ h)) (ht l),?_⟩
    have eu : bit u = x := section_bit hb eq hx.1 good R
    rw [eu]
    intro c hc sub
    apply hx.2.2 c hc (sub.trans ?_)
    rw [av,SwitchedIndex.scope,image_union,SwitchedIndex.scope,image_union]
    exact union_subset_union subset_union_left Subset.rfl

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
