/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Fiber
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cited Res(⊕) exchange: `Cosets`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
open Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined ResLin

open Module
variable {b m r : ℕ} {ι κ : Type}
open Classical in
/-- A Boolean vector read in `K₂`. -/
def vector (z : ι → Bool) : ι → K₂ := fun i => bitVal K₂ (z i)
open Classical in
/-- A vector over `K₂` read as a Boolean vector. -/
def binary (v : ι → K₂) : ι → Bool := fun i => decide (v i = 1)
open Classical in
@[simp] theorem vector_binary (v : ι → K₂) : vector (binary v) = v := by
  funext i
  exact (by decide : ∀ a : ZMod 2, bitVal K₂ (decide (a = 1)) = a) _
open Classical in
@[simp] theorem binary_vector (z : ι → Bool) : binary (vector z) = z := by
  funext i
  exact (by decide : ∀ b : Bool, decide (bitVal K₂ b = 1) = b) _

open Classical in
/-- Among more pairwise disjoint address sets than the table rank,
one set can carry arbitrary data while the table measurements stay fixed. -/
theorem free_table (M : (Addr b → K₂) →ₗ[K₂] (κ → K₂))
    (cap : finrank K₂ M.range ≤ r)
    (A : Fin (r + 1) → Addr m → Addr b)
    (sep : ∀ i j x y, A i x = A j y → i = j ∧ x = y)
    (base : DataWord b) :
    ∃ i, ∃ B : DataWord m → DataWord b,
      (∀ x y, B y (A i x) = y x) ∧ ∀ y, M (vector (B y)) = M (vector base) := by
  suffices ∃ i, ∀ u : Addr m → K₂, ∃ v : Addr b → K₂, M v = 0 ∧ ∀ x, v (A i x) = u x by
    obtain ⟨i,h⟩ := this
    choose v hz eq using h
    let shift (y : DataWord m) (x : Addr m) := vector y x - vector base (A i x)
    refine ⟨i,fun y => binary (v (shift y) + vector base),?_,?_⟩
    · intro x y
      have e : (v (shift y) + vector base) (A i x) = vector y x := by
        rw [Pi.add_apply,eq]
        exact sub_add_cancel _ _
      exact (congrArg (fun c : K₂ => decide (c = 1)) e).trans (congrFun (binary_vector y) x)
    · intro y
      simp only [vector_binary,map_add,hz,zero_add]
  by_contra! h
  choose u bad using h
  let f (i : Fin (r + 1)) : Addr b → K₂ := Function.extend (A i) (u i) (fun _ => 0)
  have ind : LinearIndependent K₂ (fun i => M.rangeRestrict (f i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra ne
    have one : c i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ ne
    let v := ∑ j, c j • f j
    have hv : M v = 0 := by
      change M.range.subtype (M.rangeRestrict v) = 0
      unfold v
      rw [map_sum]
      simp only [map_smul,hc,map_zero]
    obtain ⟨x,hx⟩ := bad i v hv
    apply hx
    unfold v
    simp only [Finset.sum_apply]
    rw [sum_eq_single i]
    · rw [one,one_smul]
      have inj : Function.Injective (A i) := fun x y he => (sep i i x y he).2
      exact inj.extend_apply _ _ _
    · intro j _ nj
      rw [Pi.smul_apply,show f j (A i x) = 0 from
        Function.extend_apply' (f :=
          A j) (u j) (fun _ => 0) _ (by rintro ⟨y,e⟩; exact nj (sep _ _ _ _ e).1),smul_zero]
    simp
  have large := ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at large
  omega
open Classical in
private theorem linear_coord {k : ℕ}
    (E : (Fin m ⊕ Fin k → K₂) →ₗ[K₂] (Fin b → K₂))
    (tag : Fin k → K₂) (v : Fin b → K₂) (j : Fin b) :
    (fun z : Fin m → Bool => (v + E (Sum.elim (vector z) tag)) j) ∈
      lowDegree K₂ (Fin m) 1 := by
  let g (i : Fin m) : Fin m ⊕ Fin k → K₂ := Pi.single (.inl i) (1 : K₂)
  let c : Fin m ⊕ Fin k → K₂ := Sum.elim (fun _ => 0) tag
  have eq (z : Fin m → Bool) : Sum.elim (vector z) tag = c + ∑ i, vector z i • g i := by
    funext l
    cases l with
    | inl a =>
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,c,Sum.elim_inl,zero_add]
      rw [sum_eq_single a]
      · simp [g]
      · intro i _ ne
        simp [g,Ne.symm ne]
      simp
    | inr j => simp [g,c,Finset.sum_apply]
  have low := sum_mem_lowDegree univ (f := fun i z => vector z i * E (g i) j)
    (a := 1) (fun i _ => by
      simpa only [Pi.smul_def,smul_eq_mul,mul_comm,vector] using
        (lowDegree K₂ (Fin m) 1).smul_mem (E (g i) j) (bitVal_mem_lowDegree i))
  have h := (lowDegree K₂ (Fin m) 1).add_mem (const_mem_lowDegree 1 (v j + E c j)) low
  simp only [eq,map_add,map_sum,map_smul,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
    smul_eq_mul]
  simpa only [Pi.add_def,Finset.sum_apply,add_assoc] using h

open Classical in
/-- Address constraints cost rank bits. A further k bits provide
2 ^ k disjoint images to choose from, one of which carries arbitrary data. -/
theorem grid_of_ranks (X : (Fin b → K₂) →ₗ[K₂] (κ → K₂))
    (Y : (Addr b → K₂) →ₗ[K₂] (κ → K₂)) {k : ℕ}
    (room : m + k + finrank K₂ X.range ≤ b)
    (tabs : finrank K₂ Y.range < 2 ^ k) (v : Block b) :
    ∃ G : Grid m b, ∀ u,
      X (vector ((BitString.equivFin b).symm (G.run u).1)) =
        X (vector ((BitString.equivFin b).symm v.1)) ∧
      Y (vector (G.run u).2) = Y (vector v.2) := by
  let r := finrank K₂ Y.range
  have dim := X.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  obtain ⟨index⟩ : Nonempty ((Fin m ⊕ Fin k) ↪ Fin (finrank K₂ X.ker)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨tag⟩ : Nonempty (Fin (r + 1) ↪ (Fin k → K₂)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact tabs
  let basis := (Module.finBasis K₂ X.ker) ∘ index
  let E := X.ker.subtype.comp (Fintype.linearCombination K₂ basis)
  have inj : Function.Injective E :=
    X.ker.subtype_injective.comp
      (((Module.finBasis K₂ X.ker).linearIndependent.comp index
index.injective).fintypeLinearCombination_injective)
  let a := vector ((BitString.equivFin b).symm v.1)
  let code (i : Fin (r + 1)) (x : Addr m) :=
    Sum.elim (vector ((BitString.equivFin m).symm x)) (tag i)
  let A (i : Fin (r + 1)) (x : Addr m) := BitString.equivFin b (binary (a + E (code i x)))
  have sep (i j) (x y) (h : A i x = A j y) : i = j ∧ x = y := by
    have e := congrArg vector ((BitString.equivFin b).injective h)
    simp only [vector_binary] at e
    have hh := inj (add_left_cancel e)
    refine ⟨tag.injective (funext fun l => congrFun hh (.inr l)),?_⟩
    have he : vector ((BitString.equivFin m).symm x) =
        vector ((BitString.equivFin m).symm y) := funext fun l => congrFun hh (.inl l)
    simpa using congrArg binary he
  obtain ⟨i,B,hit,data⟩ := free_table Y (le_refl r) A sep v.2
  refine ⟨⟨A i,B,hit,?_⟩,fun u => ⟨?_,data _⟩⟩
  · intro j
    simp only [A,code,Equiv.symm_apply_apply]
    change (fun z => vector (binary (a + E (Sum.elim (vector z) (tag i)))) j) ∈ _
    simp only [vector_binary]
    exact linear_coord E (tag i) a j
  · simp only [Grid.run,A,Equiv.symm_apply_apply,vector_binary,map_add]
    have zero : X (E (code i u.1)) = 0 :=
      LinearMap.mem_ker.mp ((Fintype.linearCombination K₂ basis) (code i u.1)).property
    rw [zero,add_zero]

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.AffineBank
