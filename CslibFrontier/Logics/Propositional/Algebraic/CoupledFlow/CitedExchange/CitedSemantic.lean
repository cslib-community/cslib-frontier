/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Sources
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Basis
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Semantic

/-!
# Cited Res(⊕) exchange: `CitedSemantic`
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

open Classical in
/-- For testing an earlier premise only its existential projection to
the rejecting scope is needed. -/
private def shadow (S : Finset I) (A : Set (Word w I)) :=
  {z : Word w I | ∃ y ∈ A, ∀ i ∈ S, ∀ j, z (i, j) = y (i, j)}

omit [Fintype I] in
open Classical in
private theorem shadow_congr {S : Finset I} {A : Set (Word w I)} {x y : Word w I}
    (e : ∀ i ∈ S, ∀ j, x (i, j) = y (i, j)) : x ∈ shadow S A → y ∈ shadow S A := by
  rintro ⟨z,hz,he⟩
  exact ⟨z,hz,fun i hi j => (e i hi j).symm.trans (he i hi j)⟩
omit [Fintype I] in
open Classical in
private theorem shadow_flat [Finite I] (S : Finset I) {A : Set (Word w I)} (h : Flat A) :
    Flat (shadow S A) := by
  let := Fintype.ofFinite I
  let V := (univ : Finset (Raw w I)).filter (fun l => l.1 ∉ S)
  convert h.drop V using 1
  ext x
  constructor
  · rintro ⟨z,hz,e⟩
    exact ⟨z,hz,fun i hi => e _ (by simpa [V] using hi) _⟩
  · rintro ⟨z,hz,e⟩
    exact ⟨z,hz,fun i hi j => e _ (by simp [V,hi])⟩

open Classical in
/-- All short projected axioms licensed by the public invariant. -/
private def Laws (F : Set (Pattern I d)) (a : Pattern I d) (t w : ℕ) : Set (Fn (Raw w I)) :=
  {g | g ∈ lowDegree K₂ (Raw w I) (3 * t*Majority.bits w) ∧
    (∀ S : Finset (Raw w I), Good S → ∀ T, (fun x => g (pick S T x)) ∈ Local K₂ H F a) ∧
    ∀ B, g ∈ B → Repr w B g}
open Classical in
private theorem law_cover (f : Frame F ρ P D t m) (pos : 0 < w)
    (wide : Majority.bits w ≤ m) (hd : 4 * t ≤ d) (prior : Localized H Γ Q F ρ P t) :
    ∀ A ∈ Set.preimage (f.project wide) '' Inputs H Γ Q D,
      ∃ g ∈ Laws (H := H) F f.a t w, Z g ⊆ A := by
  rintro _ ⟨B,hB,rfl⟩
  rcases hB with trivial | ⟨R,mem,sub⟩
  · refine ⟨0,⟨Submodule.zero_mem _,fun _ _ _ =>
      ⟨∅,by simp,fun _ _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => ⟨[],by simp [Uses,Degree],rfl⟩⟩,
      fun z _ => trivial (f.allowed _)⟩
  obtain ⟨V,sm,bad⟩ := prior R mem
  obtain ⟨p,hp,e⟩ := (shadow_flat V ((pool_flat mem).pre (f.linear wide))).indicator
  have cmp (x y : Word w I) (he : ∀ i ∈ V, ∀ j, x (i, j) = y (i, j)) :
      p.eval x = p.eval y := by
    have same : p.eval x ≠ 0 ↔ p.eval y ≠ 0 := by
      rw [e,e]
      exact ⟨shadow_congr he,shadow_congr (fun i hi j => (he i hi j).symm)⟩
    by_cases h : p.eval x = 0
    · exact h.trans (not_ne_iff.mp (mt same.mpr (not_not.mpr h))).symm
    exact ((by decide : ∀ v : ZMod 2, v ≠ 0 →
      v = 1) _ h).trans ((by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ (same.mp h)).symm
  refine ⟨p.eval,⟨?_,?_,?_⟩,?_⟩
  · refine mem_lowDegree_of_dependsOn (S := V ×ˢ (univ : Finset (Fin (Majority.bits w))))
      (fun x y h => cmp x y (fun i hi j => h _ (mem_product.mpr ⟨hi,mem_univ _⟩))) ?_
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro S good T
    refine ⟨f.a.vars ∪ V,(card_union_le _ _).trans (by have := f.small; omega),?_,?_⟩
    · intro x y he
      apply cmp
      intro i hi j
      simp [pick,he i (mem_union_right _ hi)]
    intro x hx
    by_contra miss
    obtain ⟨y,hit,agree⟩ := (e _).mp miss
    apply bad _ (f.pins (active wide y)) hit
    intro c hc incl matchEq
    apply hx.2.2 c hc (incl.trans (union_subset_union f.sub Subset.rfl))
    intro i hi
    have out := f.output (active wide (pick S T x)) hx.1
      ((active_bit wide _).trans (decode_pick good T x))
    have same : f.words (active wide (pick S T x)) i = f.words (active wide y) i := by
      rcases mem_union.mp (incl hi) with path | inside
      · simp [Frame.words,patch,f.sub path]
      apply f.agree
      have eq : addr (b := m) (pick S T x) i = addr y i := by
        funext j
        simp [addr,agree i inside]
      simp [active,eq]
    exact (congrFun out i).symm.trans (by rw [bit,same]; exact matchEq _ hi)
  · intro B mem'
    exact ⟨[p],⟨by
      intro T h
      obtain rfl := List.mem_singleton.mp h
      exact fun _ ht => lowDegree_mono (show 1 ≤ w from pos) (hp _ ht),
      by simp [mem']⟩,by simp⟩
  intro z hz
  by_contra miss
  exact (e z).mpr ⟨z,sub _ (f.allowed _) miss,fun _ _ _ => rfl⟩ hz
open Classical in
theorem semantic (st : Stable H F) (pos : 0 < w)
    (wide : Majority.bits w ≤ m) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (prior : Localized H Γ Q F ρ P t)
    {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Bit I (b + 1))) (hw : ∀ i, Degree w (π i))
    (valid : IsSemanticRefutation (Inputs H Γ Q D) fun j => Z (π j).eval)
    (frame : Frame F ρ P D t m) :
    Real.exp (loss w * Majority.mass w (Fintype.card I) t) ≤ 4 * (topProductTerms π).ncard := by
  let φ := frame.project wide
  let L := fun i => pullbackSigmaPiSigmaPi φ (π i)
  have der : IsSemanticRefutation (Set.preimage φ '' Inputs H Γ Q D)
      (fun i => Z (L i).eval) := by
    simp only [L,Z,eval_pullbackSigmaPiSigmaPi]
    exact valid.preimage φ
  have room := (scale_min w t).trans hd
  let G := Laws (H := H) F frame.a t w
  have proj : Projects G (Local K₂ H F frame.a) := fun S good T g hg => hg.2.1 S good T
  have low : ∀ g ∈ G, g ∈ lowDegree K₂ (Raw w I) (3 * t*Majority.bits w) := fun _ h => h.1
  obtain ⟨m,σ,degree,ref,cost⟩ := strengthen L
    (restrict_degree φ π (frame.linear wide) hw) der (law_cover frame pos wide (by omega) prior)
    (fun g hg => hg.2.2)
  have lower := term_bound pos proj (local_hard st frame.safe) low hd hn
    σ degree ref
  refine lower.trans ?_
  have le := cost.trans (Nat.mul_le_mul_left 2 (ncard_topProductTerms_pullback_le φ π))
  exact_mod_cast (show 2 * (topProductTerms σ).ncard ≤ 4 * (topProductTerms π).ncard by omega)


end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
