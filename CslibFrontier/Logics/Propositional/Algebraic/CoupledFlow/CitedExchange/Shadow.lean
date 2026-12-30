/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Count
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SigmaPiSigmaPiSize
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Derive

/-!
# Cited Res(⊕) exchange: `Shadow`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined

variable {V U : Type}

open Classical in
/-- Sets cut out by simultaneous requirements that affine factors equal one. -/
def Flat (A : Set (V → Bool)) :=
  ∃ p : PiSigmaPi V, (∀ f ∈ p, f ∈ lowDegree K₂ V 1) ∧
    ∀ x, x ∈ A ↔ ∀ f ∈ p, f x ≠ 0

variable {A : Set (V → Bool)}
open Classical in
theorem Flat.pre {φ : (U → Bool) → V → Bool} (h : Flat A)
    (le : ∀ i, (fun x => bitVal K₂ (φ x i)) ∈ lowDegree K₂ U 1) :
    Flat (φ ⁻¹' A) := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨p.map (fun f => f ∘ φ),?_,fun x => ?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact comp_mem_lowDegree le (hp _ hg)
  simpa only [Set.mem_preimage,List.forall_mem_map,Function.comp_apply] using e (φ x)
open Classical in
theorem Flat.indicator (h : Flat A) :
    ∃ p : PiSigmaPi V, (∀ f ∈ p, f ∈ lowDegree K₂ V 1) ∧
      ∀ x, p.eval x ≠ 0 ↔ x ∈ A := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨p,hp,fun x => ?_⟩
  rw [e]
  clear hp e
  induction p with
  | nil => simp [PiSigmaPi.eval]
  | cons f p ih =>
    simp only [PiSigmaPi.eval,List.prod_cons,Pi.mul_apply,mul_ne_zero_iff,
      List.forall_mem_cons] at ih ⊢
    rw [ih]

variable [DecidableEq V]
open Classical in
private theorem diff {f : Fn V} (h : f ∈ lowDegree K₂ V 1) (i : V) (x y : V → Bool) :
    f (Function.update x i true) - f (Function.update x i false) =
    f (Function.update y i true) - f (Function.update y i false) := by
  unfold lowDegree at h
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S,hS,rfl⟩ := hg
    change #S ≤ 1 at hS
    rcases Nat.eq_zero_or_pos #S with he|he
    · rw [card_eq_zero.mp he,BitString.monomial_empty]
      rfl
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show #S = 1 by omega)
    rw [BitString.monomial_singleton]
    by_cases h : j = i
    · simp [h]
    simp [Function.update_of_ne h]
  | zero => rfl
  | add g l _ _ hg hl =>
    simp only [Pi.add_apply,add_sub_add_comm,hg,hl]
  | smul a g _ h => simp only [Pi.smul_apply,← smul_sub,h]
open Classical in
private theorem pin_low (i : V) (a : (V → Bool) → Bool)
    (le : (fun x => bitVal K₂ (a x)) ∈ lowDegree K₂ V 1) (j : V) :
    (fun x => bitVal K₂ (Function.update x i (a x) j)) ∈ lowDegree K₂ V 1 := by
  by_cases h : j = i
  · simpa only [h,Function.update_self] using le
  simp only [Function.update_of_ne h]
  exact bitVal_mem_lowDegree _

open Classical in
/-- Eliminate a single coordinate by solving any nontrivial pivot equation. -/
private theorem Flat.forget (h : Flat A) (i : V) :
    Flat {x | ∃ b, Function.update x i b ∈ A} := by
  obtain ⟨p,hp,e⟩ := h
  by_cases dep : ∃ f ∈ p, ∃ y, f (Function.update y i true) ≠ f (Function.update y i false)
  · obtain ⟨f,hf,y,hy⟩ := dep
    let a (x : V → Bool) := decide (f (Function.update x i false) = 0)
    have low : (fun x => bitVal K₂ (a x)) ∈ lowDegree K₂ V 1 := by
      have l := comp_mem_lowDegree (pin_low i (fun _ => false) (const_mem_lowDegree _ _)) (hp f hf)
      have ee : (fun x => bitVal K₂ (a x)) =
          (fun _ => (1 : K₂)) - (fun x => f (Function.update x i false)) := by
        funext x
        exact (by decide : ∀ v : ZMod 2, bitVal K₂ (decide (v = 0)) = 1 - v) _
      rw [ee]
      exact Submodule.sub_mem _ (const_mem_lowDegree _ _) l
    have eq : {x | ∃ b, Function.update x i b ∈ A} =
        (fun x => Function.update x i (a x)) ⁻¹' A := by
      ext x
      constructor
      · rintro ⟨b,hb⟩
        have nz := (e _).mp hb f hf
        have change := (diff (hp _ hf) i x y).trans
          ((by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ (sub_ne_zero.mpr hy))
        have ab : a x = b := by
          cases b
          · simp [a,nz]
          · have u := (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ nz
            rw [u] at change
            simp [a,sub_eq_self.mp change]
        simpa only [Set.mem_preimage,ab] using hb
      exact fun ha => ⟨_,ha⟩
    rw [eq]
    exact Flat.pre ⟨p,hp,e⟩ (pin_low i a low)
  push Not at dep
  have eq : {x | ∃ b, Function.update x i b ∈ A} =
      (fun x => Function.update x i false) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨b,hb⟩
      apply (e _).mpr
      intro f hf
      cases b
      · exact (e _).mp hb _ hf
      rw [← dep f hf x]
      exact (e _).mp hb _ hf
    exact fun h => ⟨_,h⟩
  rw [eq]
  exact Flat.pre ⟨p,hp,e⟩ (pin_low i (fun _ => false) (const_mem_lowDegree _ _))

omit [DecidableEq V] in
open Classical in
/-- The projection of a flat is still one product of affine forms. -/
theorem Flat.drop (h : Flat A) (S : Finset V) :
    Flat {x | ∃ y ∈ A, ∀ i ∉ S, x i = y i} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have eq : {x | ∃ y ∈ A, ∀ i ∉ (∅ : Finset V), x i = y i} = A := by
      ext x
      exact ⟨fun ⟨y,hy,e⟩ => (show x = y from funext fun i => e i (by simp)) ▸ hy,
        fun hx => ⟨x,hx,fun _ _ => rfl⟩⟩
    rwa [eq]
  | insert j S hj ih =>
    convert ih.forget j using 1
    ext x
    constructor
    · rintro ⟨y,h,e⟩
      refine ⟨y j,y,h,fun i hi => ?_⟩
      by_cases ne : i = j
      · simp [ne]
      rw [Function.update_of_ne ne]
      exact e _ (by simp [ne,hi])
    · rintro ⟨b,y,h,e⟩
      refine ⟨y,h,fun i hi => ?_⟩
      have ne : i ≠ j := fun h => hi (h ▸ mem_insert_self _ _)
      simpa only [Function.update_of_ne ne] using e i (fun h => hi (mem_insert_of_mem h))

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
