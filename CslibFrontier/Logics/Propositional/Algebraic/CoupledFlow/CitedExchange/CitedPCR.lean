/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.CitedSemantic

/-!
# Cited Res(⊕) exchange: `CitedPCR`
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

open MvPolynomial
variable {K : Type} [Field K]

open Classical in
/-- Pull a cited polynomial back to the base. Its nonzero set may be global.
A smaller indicator of the projected nonzero set acts as a local multiplier. -/
theorem local_factor (a : Pattern I d) (F : Set (Pattern I d)) {S : Finset I}
    {p : (I → Bool) → K} (deg : p ∈ lowDegree K I t) (cap : #S + t ≤ d)
    (bad : ∀ x, Allowed H F a S x → ∀ y, p y ≠ 0 → (∀ i ∈ S, y i = x i) → False) :
    ∃ g : MvPolynomial I K, Input H F a g ∧ g.totalDegree ≤ d ∧
      ∀ A, evalCubeHom I K g ∈ A → p ∈ cubeDerivable A d := by
  let hit (x : I → Bool) := ∃ y, p y ≠ 0 ∧ ∀ i ∈ S, y i = x i
  let u (x : I → Bool) : K := if hit x then 1 else 0
  have move {x y : I → Bool} (he : ∀ i ∈ S, x i = y i) : hit x → hit y :=
    fun ⟨z,hz,h⟩ => ⟨z,hz,fun i hi => (h i hi).trans (he i hi)⟩
  have dep (x y : I → Bool) (he : ∀ i ∈ S, x i = y i) : u x = u y :=
    if_congr ⟨move he,move (fun i h => (he i h).symm)⟩ rfl rfl
  have low := local_low (le_refl #S) dep
  have rep := low
  rw [lowDegree_eq_map_restrictTotalDegree] at rep
  obtain ⟨g,hg,e⟩ := rep
  have size := (mem_restrictTotalDegree _ _ _).mp hg
  have ev (x) : eval (fieldBit K ∘ x) g = u x := by
    have hh := congrFun (show evalCubeHom I K g = u from e) x
    rw [evalCubeHom_apply] at hh
    exact hh
  refine ⟨g,⟨S,by omega,fun x y h => by rw [ev,ev]; exact dep x y h,?_⟩,by omega,?_⟩
  · intro x hx
    rw [ev]
    refine ite_eq_right ?_
    rintro ⟨y,hy,eq⟩
    exact bad x hx y hy eq
  intro A h
  have base : u ∈ cubeDerivable A d :=
    mem_cubeDerivable_of_mem (by rwa [show evalCubeHom I K g = u from e] at h)
      (lowDegree_mono (by omega : #S ≤ d) low)
  have he : p * u = p := by
    funext x
    by_cases zero : p x = 0
    · simp [zero]
    have yes : hit x := ⟨x,zero,fun _ _ => rfl⟩
    simp [u,yes]
  exact he ▸ (mul_mem_cubeDerivable base low deg cap : p * u ∈ cubeDerivable A d)
open Classical in
theorem field_step (st : Stable H F) (hd : 4 * t ≤ d) (hr : 3 ≤ t)
    (prior : Localized H Γ Q F ρ P t) (f : Frame F ρ P D t m)
    {G ls : List (MvPolynomial (Literal (Bit I (b + 1))) K)}
    (input : ∀ p ∈ G, Polynomial H Γ Q D p) (pr : PC.IsProof G ls) (one : 1 ∈ ls)
    (short : ∀ T ∈ footprint ls, Short ρ t T) : False := by
  let z (x : I → Bool) := f.apply (plain m x)
  let pair (i : I) (y : Bool) := f.words (plain m (fun _ => y)) i
  have pe (x : I → Bool) : z x = place ρ (fun i => pair i (x i)) := by
    rfl
  have low (p) (hp : p ∈ ls) :
      (fun x => eval (Literal.toPolyAssignment K (z x)) p) ∈ lowDegree K I t := by
    simp only [pe]
    exact low_on_pairs pair (fun m hm => short _ (in_footprint hp hm))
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
  have sm := f.small
  rcases input p hp with hz | ⟨R,mem,h⟩
  · exact local_factor f.a F (S := ∅) (low p hl) (by simp; omega)
      (fun _ _ y ne _ => ne (hz _ (f.allowed _)))
  obtain ⟨V,sz,bad⟩ := prior R mem
  apply local_factor f.a F (S := f.a.vars ∪ V) (low p hl)
    (by have := card_union_le f.a.vars V; omega)
  intro x hx y ne eq
  have hit : z y ∈ R := by
    by_contra miss
    exact ne (h _ (f.allowed _) miss)
  apply bad _ (f.pins (plain m y)) hit
  rw [f.output _ (x := y) (fun i hi => (eq i (mem_union_left _ hi)).trans (hx.1 i hi)) rfl]
  intro c hc sub same
  have incl := sub.trans (union_subset_union f.sub Subset.rfl)
  exact hx.2.2 _ hc incl (fun i hi => (eq _ (incl hi)).symm.trans (same _ hi))

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Cited
