/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Public

/-!
# Cited Res(⊕) exchange: `Algebra`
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


variable [Fintype I]
open Classical in
/-- Admissible semantic assumptions on `D`: sets that contain every point of `D` except
points on which one available term holds. -/
def Assumptions (H : I → Finset J) (Γ : Set (Term I b)) (D : Domain I b) :=
  {B : Domain I b | ∃ T, ∀ z ∈ D, z ∉ B → Available H Γ T ∧ Holds T z}
open Classical in
/-- Admissible input polynomials on `D`: those that vanish on `D`, and those that agree on
`D` with a constant times the indicator of an available term. -/
def InputPoly {K : Type} [Field K] (H : I → Finset J) (Γ : Set (Term I b)) (D : Domain I b)
    (p : MvPolynomial (Literal (Bit I b)) K) :=
  (∀ z ∈ D, MvPolynomial.eval (Literal.toPolyAssignment K z) p = 0) ∨
    ∃ T, Available H Γ T ∧ ∃ c : K, ∀ z ∈ D,
      MvPolynomial.eval (Literal.toPolyAssignment K z) p = if Holds T z then c else 0
open Classical in
/-- Every available term is short and is not live together with the path `P`. -/
def Prior (H : I → Finset J) (Γ : Set (Term I b)) (F : Set (Pattern I d))
    (ρ : I → Mode) (P : Term I b) (t : ℕ) :=
  ∀ T, Available H Γ T → Short ρ t T ∧ ¬ Live F ρ (P ∪ T)

namespace Frame
variable (f : Frame F ρ P D t m)
open Classical in
/-- The raw assignment of the frame for the blocks that `active` builds from the lifted
word `z`. -/
def project (hb : Majority.bits w ≤ m) (z : Word w I) := f.apply (active hb z)

omit [Fintype I] in
open Classical in
theorem linear (hb : Majority.bits w ≤ m) (l : Bit I (b + 1)) :
    (fun z => bitVal K₂ (f.project hb z l)) ∈ lowDegree K₂ (Raw w I) 1 := by
  rcases l with ⟨i,_ | ⟨c,j⟩⟩ | ⟨i,c,k⟩
  · simp only [project,apply,place,Sum.elim_inl,left]
    exact const_mem_lowDegree _ _
  · by_cases sel : c = (ρ i).1
    · by_cases fixed : i ∈ f.a.vars
      · simp only [project,apply,place,Sum.elim_inl,left,sel,ite_true,words,patch,fixed]
        exact const_mem_lowDegree _ _
      · simp only [project,apply,place,Sum.elim_inl,left,sel,ite_true,words,patch,
          ite_eq_right fixed,Grid.run,active]
        refine comp_mem_lowDegree (φ := fun z : Word w I => addr z i) ?_ ((f.L i).linear j)
        intro k
        by_cases small : k.val < Majority.bits w
        · simp only [addr,dite_eq_left small]
          exact bitVal_mem_lowDegree _
        · simp only [addr,dite_eq_right small]
          exact const_mem_lowDegree _ _
    · simp only [project,apply,place,Sum.elim_inl,left,ite_eq_right sel]
      exact const_mem_lowDegree _ _
  · by_cases fixed : i ∈ f.a.vars
    · simp only [project,apply,place,Sum.elim_inr,right,words,patch,ite_eq_left fixed]
      exact const_mem_lowDegree _ _
    · simp only [project,apply,place,Sum.elim_inr,right,words,patch,ite_eq_right fixed,
        Grid.run,active]
      exact const_mem_lowDegree _ _

omit [Fintype I] in
open Classical in
theorem same (hb : Majority.bits w ≤ m) {z y : Word w I}
    (he : ∀ i ∈ SwitchedIndex.scope T, ∀ j, z (i, j) = y (i, j)) :
    Holds T (f.project hb z) → Holds T (f.project hb y) := by
  intro hit
  apply transfer hit
  intro i hi
  apply f.agree
  have eq : addr (b := m) z i = addr y i := by
    funext j
    simp [addr,he i hi]
  simp [active,eq]
open Classical in
theorem exact_source (hb : Majority.bits w ≤ m) (pos : 0 < w)
    (g : Fn (Raw w I)) (hg : g ∈ Exact H Γ (f.project hb)) (U : Set (Fn (Raw w I))) (mem : g ∈ U) :
    Repr w U g := by
  rcases hg with rfl | ⟨T,_,rfl⟩
  · exact ⟨[],by simp [Uses,Degree],rfl⟩
  obtain ⟨p,e,deg⟩ := guard_product (f.linear hb) pos T
  exact ⟨[p], ⟨by simpa [Degree] using deg,by simp [e,mem]⟩,by simp [e]⟩
open Classical in
theorem cover (hb : Majority.bits w ≤ m) :
    ∀ B ∈ Set.preimage (f.project hb) '' Assumptions H Γ D,
      ∃ g ∈ Exact H Γ (f.project hb), Z g ⊆ B := by
  rintro _ ⟨B,⟨T,hT⟩,rfl⟩
  have hit (x) (bad : f.project hb x ∉ B) := hT _ (f.allowed _) bad
  by_cases ok : Available H Γ T
  · refine ⟨guard (f.project hb) T, Set.mem_insert_of_mem _ ⟨T,ok,rfl⟩,fun x hx => ?_⟩
    by_contra miss
    have h : Holds T (f.project hb x) := (hit x miss).2
    simp [Z,Combined.guard,h] at hx
  exact ⟨0, Set.mem_insert _ _,fun x _ => by by_contra miss; exact ok (hit x miss).1⟩
open Classical in
theorem license (hb : Majority.bits w ≤ m) (hd : 4 * t ≤ d) (prior : Prior H Γ F ρ P t) :
    let G := Exact H Γ (f.project hb)
    (∀ g ∈ G, g ∈ lowDegree K₂ (Raw w I) (3 * t*Majority.bits w)) ∧
    Projects G (Local K₂ H F f.a) := by
  have sz := f.small
  intro G
  have loc (T) (hT : Available H Γ T)
      (ne : guard (f.project hb) T ≠ 0) : #(SwitchedIndex.scope T) ≤ t := by
    by_contra miss
    apply ne
    funext x
    exact ite_eq_right (fun h => miss ((prior T hT).1 _ h))
  constructor
  · intro g hg
    by_cases zero : g = 0
    · rw [zero]; exact Submodule.zero_mem _
    obtain ⟨T,hT,rfl⟩ := (Set.mem_insert_iff.mp hg).resolve_left zero
    refine local_low (U := SwitchedIndex.scope T ×ˢ (univ : Finset (Fin (Majority.bits w)))) ?_ ?_
    · rw [card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ ((loc T hT zero).trans (by omega))
    intro x y he
    have s := f.same (T := T) hb (z := x) (y := y)
      (fun i hi j => he (i, j) (mem_product.mpr ⟨hi,mem_univ _⟩))
    have r := f.same (T := T) hb (z := y) (y := x)
      (fun i hi j => (he (i, j) (mem_product.mpr ⟨hi,mem_univ _⟩)).symm)
    exact if_congr ⟨s,r⟩ rfl rfl
  · intro S good R g hg
    by_cases zero : g = 0
    · subst g
      exact ⟨∅,by simp,fun _ _ _ => rfl,fun _ _ => rfl⟩
    obtain ⟨T,hT,rfl⟩ := (Set.mem_insert_iff.mp hg).resolve_left zero
    have ts := loc T hT zero
    refine ⟨f.a.vars ∪ SwitchedIndex.scope T,(card_union_le _ _).trans (by omega),?_,?_⟩
    · intro x y he
      have e (i) (hi : i ∈ SwitchedIndex.scope T) (j) : pick S R x (i, j) = pick S R y (i, j) := by
        simp [pick,he i (mem_union_right _ hi)]
      exact if_congr ⟨f.same hb e,f.same hb (fun i h j => (e i h j).symm)⟩ rfl rfl
    intro x hx
    apply ite_eq_right
    intro ht
    apply (prior T hT).2
    apply f.clash ht
    rw [f.output _ hx.1 ((active_bit hb _).trans (decode_pick good R x))]
    exact hx.2.2
open Classical in
theorem semantic (st : Stable H F) (pos : 0 < w)
    (wide : Majority.bits w ≤ m) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (prior : Prior H Γ F ρ P t)
    {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Bit I (b + 1))) (hw : ∀ i, Degree w (π i))
    (valid : IsSemanticRefutation (Assumptions H Γ D) fun j => Z (π j).eval)
    (frame : Frame F ρ P D t m) :
    Real.exp (loss w * Majority.mass w (Fintype.card I) t) ≤ 4 * (topProductTerms π).ncard := by
  let φ := frame.project wide
  let L := fun i => restrictLine φ (π i)
  have der : IsSemanticRefutation (Set.preimage φ '' Assumptions H Γ D)
      (fun i => Z (L i).eval) := by
    simp only [L,restrictLine_eval,Z,Function.comp_apply]
    exact valid.preimage φ
  have room := (scale_min w t).trans hd
  obtain ⟨low,proj⟩ := frame.license wide (by omega) prior
  obtain ⟨m,σ,degree,ref,cost⟩ := strengthen L
    (restrict_degree φ π (frame.linear wide) hw) der (frame.cover wide)
    (frame.exact_source wide pos)
  have lower := term_bound pos proj (local_hard st frame.safe (by omega)) low hd (by omega) hn
    σ degree ref
  refine lower.trans ?_
  have le := cost.trans (Nat.mul_le_mul_left 2 (restrict_cost φ π))
  exact_mod_cast (show 2 * (topProductTerms σ).ncard ≤ 4 * (topProductTerms π).ncard by omega)

end Frame
end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
