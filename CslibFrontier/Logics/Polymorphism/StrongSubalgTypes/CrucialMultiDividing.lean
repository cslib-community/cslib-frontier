/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.Parallelogram
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes

import CslibFrontier.Logics.Polymorphism.StrongSubalg
import CslibFrontier.Logics.Polymorphism.StrongSubalg.Chain

/-!
# Parallelogram Cruciality, Box Projections, and Subdirect Bridge Extraction

This module establishes universal-algebraic properties of critical and subdirect product relations
in finite Taylor idempotent algebras `IdemAlg sig α` under typed global strong and multi-dividing
reductions:

1. **Box projections and coordinate step restriction** (`isGlobalStrongSubalg_box_proj`,
   `isTypedStrongStep_coord_inter`, `exists_globalStrong_congClass_subset`): global strong
   coordinate boxes restrict and project to global strong subalgebras on subdirect products,
   coordinatewise typed strong steps pull back and restrict cleanly, and every congruence-saturated
   global strong subalgebra contains a globally strong congruence class.
2. **Parallelogram and coordinate-congruence typing for crucial multi-dividing reductions**
   (`isParallelogram_and_conAt_of_crucial_multiDividing`): any critical relation crucial for a
   uniform linear or PC multi-dividing reduction `D₂ ≤_MT D₁ ≪ D` meeting `R ∩ box D₁` satisfies
   `HasParallelogram`, and every coordinate congruence `conAt R i` is irreducible of the same type
   with `D₁ i ×ˢ D₁ i ⊆ irredCongCover (conAt R i)`.
3. **Subdirect dividing-step projection and linear bridge extraction**
   (`dividingStep_coord_image_typed`, `linear_bridge_of_box_sep`): a linear or PC dividing step on
   one coordinate of a subdirect product separated from a global strong set at another coordinate
   induces a matching-type dividing step on the target projection and (in the linear case) a
   congruence bridge whose diagonal trace covers the coordinate projection of the relation.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isGlobalStrongSubalg_box_proj`
* `Cslib.Logic.Polymorphism.IdemAlg.isTypedStrongStep_coord_inter`
* `Cslib.Logic.Polymorphism.IdemAlg.isParallelogram_and_conAt_of_crucial_multiDividing`
* `Cslib.Logic.Polymorphism.IdemAlg.linear_bridge_of_box_sep`
* `Cslib.Logic.Polymorphism.IdemAlg.dividingStep_coord_image_typed`
* `Cslib.Logic.Polymorphism.IdemAlg.exists_globalStrong_congClass_subset`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.Logic Cslib.Logic.Polymorphism

universe u v w

public section

/-- A nonempty box of globally strong coordinate subalgebras intersected with a subdirect product
relation `R` is globally strong in `R`, and each coordinate projection of that intersection is
globally strong in its factor algebra. -/
theorem isGlobalStrongSubalg_box_proj {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    {D : ∀ i, Set (α i)} (hD : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (D i))
    (hne : ({t : R | ∀ i, t.val i ∈ D i} : Set R).Nonempty) :
    hR.subtypeAlg.IsGlobalStrongSubalg Set.univ {t : R | ∀ i, t.val i ∈ D i} ∧
    ∀ j₀, (A j₀).IsGlobalStrongSubalg Set.univ
      ((fun t : R => t.val j₀) '' {t : R | ∀ i, t.val i ∈ D i}) := by
  have hbox : hR.subtypeAlg.IsGlobalStrongSubalg Set.univ {t : R | ∀ i, t.val i ∈ D i} := by
    have h := isGlobalStrongSubalg_inter_subdirectPi A ht hR hsd (B := fun _ => Set.univ)
      (fun i => .refl ⟨hne.choose.val i, trivial⟩ (isSubalg_univ _)) hD hne
    rwa [show {t : R | ∀ i : ι, t.val i ∈ Set.univ} = Set.univ from
      Set.eq_univ_of_forall fun _ _ => trivial] at h
  refine ⟨hbox, fun j₀ => ?_⟩
  have hsurj : Function.Surjective (fun t : R => t.val j₀) := fun a =>
    let ⟨t, htR, hta⟩ := hsd j₀ a
    ⟨⟨t, htR⟩, hta⟩
  simpa only [Set.image_univ, hsurj.range_eq] using
    isGlobalStrongSubalg_image_of_surjHom ((hasTaylorTerm_pi_of_finite A ht).subtype hR)
      (fun t : R => t.val j₀) (fun _ _ => rfl) hsurj
      (.refl ⟨hne.choose, trivial⟩ (isSubalg_univ _)) hbox

/-- Pull a coordinatewise typed global strong step `C <_{k(σ)} B` back along projection `j` of a
subdirect product `R` and restrict it to a global strong subalgebra `F ⊆ π_j⁻¹ B` of `R`. -/
theorem isTypedStrongStep_coord_inter {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    (j : ι) {k : StrongStepKind} {σ : SetRel (α j) (α j)} {B C : Set (α j)}
    (hB : (A j).IsGlobalStrongSubalg Set.univ B) (hBC : (A j).IsTypedStrongStep k σ B C)
    {F : Set R} (hF : hR.subtypeAlg.IsGlobalStrongSubalg Set.univ F)
    (hFB : ∀ t ∈ F, t.val j ∈ B)
    (hne : ∃ t ∈ F, t.val j ∈ C) (hout : ∃ t ∈ F, t.val j ∉ C) :
    hR.subtypeAlg.IsTypedStrongStep k {q : R × R | (q.1.val j, q.2.val j) ∈ σ} F
      ((fun t : R => t.val j) ⁻¹' C ∩ F) := by
  have htR := (hasTaylorTerm_pi_of_finite A ht).subtype hR
  have hsurj : Function.Surjective (fun t : R => t.val j) := fun a =>
    let ⟨t, ht', ha⟩ := hsd j a
    ⟨⟨t, ht'⟩, ha⟩
  exact isTypedStrongStep_inter_strong htR
    (isGlobalStrongSubalg_preimage_of_surjHom (A := hR.subtypeAlg) (A' := A j)
      (fun t : R => t.val j) (fun _ _ => rfl) hsurj hB)
    (isTypedStrongStep_preimage_of_surjHom htR (ht j) (fun t : R => t.val j) (fun _ _ => rfl)
      hsurj hBC)
    hF hFB (hne.imp fun _ ⟨htF, htC⟩ => ⟨htC, htF⟩) hout

end

/-! ### Internal decomposition for `isParallelogram_and_conAt_of_crucial_multiDividing` -/

/-- A subdirect relation crucial for a multi-dividing reduction `D₂ ≤_MT D₁ ≪ D` (meeting
`R ∩ box D₁`) has the parallelogram property (via `inter_multiDividing_nonempty_of_rectClosure`
applied directly to coordinate-bipartition projections). -/
theorem hasParallelogram_of_crucial_multiDividing {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    (P : ∀ i, SetRel (α i) (α i) → Prop)
    {D₁ D₂ : ∀ i, Set (α i)}
    (hD₁ : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (D₁ i))
    (hD₂ : ∀ i, (A i).IsMultiDividing (P i) (D₁ i) (D₂ i))
    (hD₁ne : (R ∩ {t | ∀ i, t i ∈ D₁ i}).Nonempty)
    (hemp : (R ∩ {t | ∀ i, t i ∈ D₂ i}) = ∅)
    (hcruc : ∀ R' : Set (∀ i, α i), (IdemAlg.pi A).IsSubalg R' → R ⊂ R' →
      (R' ∩ {t | ∀ i, t i ∈ D₂ i}).Nonempty) :
    HasParallelogram R := by
  intro S a b c d ha hb hc hS hSc
  by_contra hd
  let proj (T : Set ι) (t : ∀ i, α i) : ∀ i : T, α i.val := fun i => t i.val
  let U (T : Set ι) : Set (∀ i : T, α i.val) := proj T '' R
  have hU (T : Set ι) : (IdemAlg.pi fun i : T => A i.val).IsSubalg (U T) :=
    hR.image (proj T) fun _ _ => rfl
  have hsdT (T : Set ι) : IsSubdirectPi (U T) := fun i x =>
    let ⟨t, htR, hti⟩ := hsd i.val x
    ⟨proj T t, ⟨t, htR, rfl⟩, hti⟩
  let R_U : SetRel (U S) (U Sᶜ) := {q | ∃ t ∈ R, proj S t = q.1.val ∧ proj Sᶜ t = q.2.val}
  have hRU : ((hU S).subtypeAlg.prod (hU Sᶜ).subtypeAlg).IsSubalg R_U := fun _ f x hx => by
    choose t htR ht₁ ht₂ using hx
    exact ⟨(IdemAlg.pi A).op f t, hR.op_mem f t htR,
      funext fun i => congrArg ((A i.val).op f) (funext fun k => congrFun (ht₁ k) i),
      funext fun i => congrArg ((A i.val).op f) (funext fun k => congrFun (ht₂ k) i)⟩
  have hsdU : IsSubdirect R_U :=
    ⟨fun ⟨_, t, htR, rfl⟩ => ⟨⟨proj Sᶜ t, t, htR, rfl⟩, t, htR, rfl, rfl⟩,
     fun ⟨_, t, htR, rfl⟩ => ⟨⟨proj S t, t, htR, rfl⟩, t, htR, rfl, rfl⟩⟩
  let Rc : SetRel (U S) (U Sᶜ) := (linkedRel R_U).comp R_U
  have hRc : ((hU S).subtypeAlg.prod (hU Sᶜ).subtypeAlg).IsSubalg Rc :=
    isSubalg_comp (isCong_linkedRel hRU hsdU.1).2 hRU
  let R' : Set (∀ i, α i) :=
    {t | ∃ (h₁ : proj S t ∈ U S) (h₂ : proj Sᶜ t ∈ U Sᶜ), (⟨proj S t, h₁⟩, ⟨proj Sᶜ t, h₂⟩) ∈ Rc}
  have hR' : (IdemAlg.pi A).IsSubalg R' := fun _ f x hx => by
    choose h₁ h₂ hrc using hx
    exact ⟨(hU S).op_mem f (fun k => proj S (x k)) h₁,
      (hU Sᶜ).op_mem f (fun k => proj Sᶜ (x k)) h₂,
      hRc.op_mem f (fun k => (⟨proj S (x k), h₁ k⟩, ⟨proj Sᶜ (x k), h₂ k⟩)) hrc⟩
  have hRR' : R ⊆ R' := fun t ht =>
    ⟨⟨t, ht, rfl⟩, ⟨t, ht, rfl⟩, ⟨proj S t, t, ht, rfl⟩, linkedRel_refl R_U _, t, ht, rfl, rfl⟩
  have hdR' : d ∈ R' := by
    have hp₁a : proj S c = proj S a := funext fun i => (hS i.val i.property).1
    have hp₁d : proj S d = proj S b := funext fun i => (hS i.val i.property).2
    have hp₂c : proj Sᶜ c = proj Sᶜ b := funext fun i => (hSc i.val i.property).1
    have hp₂d : proj Sᶜ d = proj Sᶜ a := funext fun i => (hSc i.val i.property).2
    exact ⟨⟨b, hb, hp₁d.symm⟩, ⟨a, ha, hp₂d.symm⟩,
      ⟨proj S a, a, ha, rfl⟩, ⟨1, ⟨proj S d, b, hb, hp₁d.symm⟩, rfl, ⟨proj Sᶜ b, b, hb, rfl⟩,
        ⟨b, hb, hp₁d.symm, rfl⟩, ⟨c, hc, hp₁a, hp₂c⟩⟩,
      a, ha, rfl, hp₂d.symm⟩
  obtain ⟨t, ⟨ht₁, ht₂, htRc⟩, htD₂⟩ :=
    hcruc R' hR' (Set.ssubset_iff_subset_ne.mpr ⟨hRR', fun heq => hd (heq ▸ hdR')⟩)
  have mkSide (T : Set ι) (hneT : ({q : U T | ∀ i : T, q.val i ∈ D₂ i.val}).Nonempty) :
      (hU T).subtypeAlg.IsGlobalStrongSubalg Set.univ {q | ∀ i : T, q.val i ∈ D₁ i.val} ∧
      (hU T).subtypeAlg.IsMultiDividing (fun _ => True)
        {q | ∀ i : T, q.val i ∈ D₁ i.val} {q | ∀ i : T, q.val i ∈ D₂ i.val} := by
    obtain ⟨q, hq⟩ := hneT
    have hE := isGlobalStrongSubalg_inter_subdirectPi (fun i : T => A i.val) (fun i => ht i.val)
      (hU T) (hsdT T) (B := fun _ => Set.univ)
      (fun i => .refl (hD₁ i.val).nonempty_left (isSubalg_univ _)) (fun i => hD₁ i.val)
      ⟨q, fun i =>
        (isMultiDividing_isGlobalStrongSubalg (ht i.val) (hD₁ i.val) (hD₂ i.val)).subset (hq i)⟩
    rw [show {q : U T | ∀ i : T, q.val i ∈ Set.univ} = Set.univ from
      Set.eq_univ_of_forall fun _ _ => trivial] at hE
    exact ⟨hE, isMultiDividing_inter_subdirectPi (fun i : T => A i.val) (fun i => ht i.val)
      (hU T) (hsdT T) (PR := fun _ => True) (fun _ _ _ => trivial)
      (fun i => hD₁ i.val) (fun i => hD₂ i.val) ⟨q, hq⟩⟩
  obtain ⟨hE₁gs, hC₁⟩ := mkSide S ⟨⟨proj S t, ht₁⟩, fun i => htD₂ i.val⟩
  obtain ⟨hE₂gs, hC₂⟩ := mkSide Sᶜ ⟨⟨proj Sᶜ t, ht₂⟩, fun i => htD₂ i.val⟩
  obtain ⟨t₀, ht₀R, ht₀D₁⟩ := hD₁ne
  have htT (T : Set ι) :=
    (hasTaylorTerm_pi_of_finite (fun i : T => A i.val) (fun i => ht i.val)).subtype (hU T)
  obtain ⟨⟨⟨u₁, _⟩, ⟨u₂, _⟩⟩, ⟨r, hrR, hr₁, hr₂⟩, h₁D₂, h₂D₂⟩ :=
    inter_multiDividing_nonempty_of_rectClosure (htT S) (htT Sᶜ)
      hRU hsdU hE₁gs hE₂gs hC₁ hC₂
      ⟨(⟨proj S t₀, t₀, ht₀R, rfl⟩, ⟨proj Sᶜ t₀, t₀, ht₀R, rfl⟩), ⟨t₀, ht₀R, rfl, rfl⟩,
        fun i => ht₀D₁ i.val, fun i => ht₀D₁ i.val⟩
      ⟨(⟨proj S t, ht₁⟩, ⟨proj Sᶜ t, ht₂⟩), htRc, fun i => htD₂ i.val, fun i => htD₂ i.val⟩
  refine Set.eq_empty_iff_forall_notMem.mp hemp r ⟨hrR, fun i => (Classical.em (i ∈ S)).elim ?_ ?_⟩
  · exact fun hi => (congrArg (· ∈ D₂ i) (congrFun hr₁ ⟨i, hi⟩)).mpr (h₁D₂ ⟨i, hi⟩)
  · exact fun hi => (congrArg (· ∈ D₂ i) (congrFun hr₂ ⟨i, hi⟩)).mpr (h₂D₂ ⟨i, hi⟩)

/-- Given a separating multi-dividing reduction `F ≤_P E` (with `D₂ i ⊆ F`) against the projected
shadow `B₂` of a relaxation `D₂' ⊇ D₂` on a rectangular coordinate `i` of a crucial subdirect
meet-irreducible relation `R`, `conAt R i` is irreducible of type `P` and its cover contains
`E ×ˢ E`. -/
theorem conAt_typed_and_cover_of_separating {sig : AlgSig.{w}} {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i))
    {R : Set (∀ i, α i)} (hsub : IsSubdirectPi R) (hmir : IsMeetIrredSubalg (IdemAlg.pi A) R)
    (isLin : Bool) {D₂ D₂' : ∀ i, Set (α i)} (hD₂_sub : ∀ j, D₂ j ⊆ D₂' j)
    (hcruc : ∀ R' : Set (∀ i, α i), (IdemAlg.pi A).IsSubalg R' → R ⊂ R' →
      (R' ∩ {t | ∀ i, t i ∈ D₂ i}).Nonempty)
    (i : ι) [Finite (α i)] (hti : (A i).HasTaylorTerm) (hrect : IsRectangularAt R i)
    {E F : Set (α i)} (hE : (A i).IsGlobalStrongSubalg Set.univ E)
    (hF : (A i).IsMultiDividing (if isLin then (A i).IsLinearCong else (A i).IsPCCong) E F)
    (hD₂F : D₂ i ⊆ F)
    (hB₂_gs : (A i).IsGlobalStrongSubalg Set.univ
      {a | ∃ t ∈ R, t i = a ∧ ∀ j, j ≠ i → t j ∈ D₂' j})
    (hmeet : (E ∩ {a | ∃ t ∈ R, t i = a ∧ ∀ j, j ≠ i → t j ∈ D₂' j}).Nonempty)
    (hdisj : F ∩ {a | ∃ t ∈ R, t i = a ∧ ∀ j, j ≠ i → t j ∈ D₂' j} = ∅) :
    (A i).IsIrredCong (conAt R i) ∧
    (if isLin then (A i).IsLinearCong (conAt R i) else (A i).IsPCCong (conAt R i)) ∧
    E ×ˢ E ⊆ (A i).irredCongCover (conAt R i) := by
  let P : SetRel (α i) (α i) → Prop := if isLin then (A i).IsLinearCong else (A i).IsPCCong
  obtain ⟨hσ, hσ_iff⟩ := isCong_conAt_of_isRectangularAt A hmir.1 (hsub i) hrect
  let B₂ : Set (α i) := {a | ∃ t ∈ R, t i = a ∧ ∀ j, j ≠ i → t j ∈ D₂' j}
  let Rθ (θ : SetRel (α i) (α i)) : Set (∀ j, α j) :=
    relClose R fun j => if hj : j = i then hj ▸ θ else SetRel.id
  have hRθ_sub {θ} (hθ : (A i).IsCong θ) : (IdemAlg.pi A).IsSubalg (Rθ θ) :=
    isSubalg_relClose hmir.1 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [↓reduceDIte] using hθ.2
      · simp only [hj, ↓reduceDIte]
        exact fun _ f x hx => congrArg ((A j).op f) (funext hx)
  have hRθ_sup {θ} (hθ : (A i).IsCong θ) : R ⊆ Rθ θ := subset_relClose fun j a => by
    rcases eq_or_ne j i with rfl | hj
    · simpa only [↓reduceDIte] using hθ.1.refl a
    · simp only [hj, ↓reduceDIte]
      rfl
  have hupd_Rθ {θ} {t : ∀ j, α j} {a b : α i} (ha : Function.update t i a ∈ R)
      (hab : (a, b) ∈ θ) : Function.update t i b ∈ Rθ θ :=
    ⟨Function.update t i a, ha, fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa only [↓reduceDIte, Function.update_self] using hab
      · simp only [hj, ↓reduceDIte, Function.update_of_ne hj]
        rfl⟩
  have hPeq : P = (A i).IsLinearCong ∨ P = (A i).IsPCCong ∨ P = fun _ => True := by
    cases isLin <;> simp [P]
  have hsep : ∀ x ∈ F, ∀ b ∈ B₂, (x, b) ∉ conAt R i := fun x hx b ⟨t, htR, htb, htj⟩ hcb =>
    Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hx, Function.update t i x,
      (hcb t).mpr (by rw [← htb, Function.update_eq_self]; exact htR),
      Function.update_self i x t,
      fun j hj => by simpa only [Function.update_of_ne hj] using htj j hj⟩
  have hmax : ∀ θ, (A i).IsCong θ → conAt R i ⊆ θ → (∀ x ∈ F, ∀ b ∈ B₂, (x, b) ∉ θ) →
      θ = conAt R i := fun θ hθ hle hsp => by_contra fun hne => by
    have hss : R ⊂ Rθ θ := Set.ssubset_iff_subset_ne.mpr ⟨hRθ_sup hθ, fun heq => hne <|
      Set.Subset.antisymm (fun ⟨a, b⟩ hab _ =>
        ⟨fun ha => heq.symm ▸ hupd_Rθ ha hab, fun hb => heq.symm ▸ hupd_Rθ hb (hθ.1.symm hab)⟩)
        hle⟩
    obtain ⟨u, ⟨v, hvR, hvu⟩, huD⟩ := hcruc (Rθ θ) (hRθ_sub hθ) hss
    exact hsp (u i) (hD₂F (huD i)) (v i) ⟨v, hvR, rfl, fun j hj => hD₂_sub j
      ((SetRel.mem_id.mp (by simpa only [hj, ↓reduceDIte] using hvu j)) ▸ huD j)⟩
      (hθ.1.symm (by simpa only [↓reduceDIte] using hvu i))
  obtain ⟨sc, ⟨ω₀, hω₀⟩, hsc, hcon_eq⟩ :=
    maximal_separating_cong_eq_sInter hti hPeq hE hB₂_gs hF hmeet hσ hsep hmax
  have hveq {ω : SetRel (α i) (α i)} {u v : ∀ j, α j}
      (hvu : ∀ j, (v j, u j) ∈ if hj : j = i then hj ▸ ω else SetRel.id) :
      v = Function.update u i (v i) := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact SetRel.mem_id.mp (by simpa only [hj, ↓reduceDIte] using hvu j)
  obtain ⟨ω, hω, hReq⟩ := hmir.exists_mem_finset_eq sc Rθ (fun ω hω => hRθ_sub (hsc ω hω).1.1)
    fun u => ⟨fun hu ω hω => hRθ_sup (hsc ω hω).1.1 hu, fun hall => by
      obtain ⟨v₀, hv₀R, hv₀u⟩ := hall ω₀ hω₀
      have hrel : (v₀ i, u i) ∈ conAt R i := hcon_eq.symm ▸ Set.mem_iInter₂.mpr fun ω hω => by
        obtain ⟨v, hvR, hvu⟩ := hall ω hω
        have hvv : (v₀ i, v i) ∈ conAt R i :=
          (hσ_iff _ _).mpr ⟨u, hveq hv₀u ▸ hv₀R, hveq hvu ▸ hvR⟩
        exact (hsc ω hω).1.1.1.trans (Set.mem_iInter₂.mp (hcon_eq ▸ hvv) ω hω)
          (by simpa only [↓reduceDIte] using hvu i)
      exact Function.update_eq_self i u ▸ (hrel u).mp (hveq hv₀u ▸ hv₀R)⟩
  have hcon_ω : conAt R i = ω := Set.Subset.antisymm
    (fun _ hp => Set.mem_iInter₂.mp (hcon_eq ▸ hp) ω hω)
    (fun ⟨_, _⟩ hab _ => ⟨fun ha => hReq.symm ▸ hupd_Rθ ha hab,
      fun hb => hReq.symm ▸ hupd_Rθ hb ((hsc ω hω).1.1.1.symm hab)⟩)
  rw [hcon_ω]
  refine ⟨(hsc ω hω).1, ?_, (hsc ω hω).2.2⟩
  have hPω := (hsc ω hω).2.1
  cases isLin <;> exact hPω

/-- Extract an inclusion-minimal finite set `T` of dividing congruences from a multi-dividing
reduction `D₂ ≤_P D₁` that keeps `R ∩ box(T) = ∅`, together with per-element removal witnesses. -/
theorem exists_min_empty_multiDividing_box {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i))
    (P : ∀ i, SetRel (α i) (α i) → Prop) {R : Set (∀ i, α i)}
    {D₁ D₂ : ∀ i, Set (α i)}
    (hD₂ : ∀ i, (A i).IsMultiDividing (P i) (D₁ i) (D₂ i))
    (hemp : (R ∩ {t | ∀ i, t i ∈ D₂ i}) = ∅) :
    ∃ (c : ∀ j, α j) (T : Finset (Σ j : ι, SetRel (α j) (α j))),
      (∀ j, c j ∈ D₁ j) ∧ (∀ p ∈ T, P p.1 p.2 ∧ (A p.1).IsDividingCong p.2 (D₁ p.1)) ∧
      let D₂' : ∀ j, Set (α j) := fun j => {a ∈ D₁ j | ∀ ω, ⟨j, ω⟩ ∈ T → (c j, a) ∈ ω}
      (∀ j, D₂ j ⊆ D₂' j) ∧ (∀ j, (A j).IsMultiDividing (P j) (D₁ j) (D₂' j)) ∧
      R ∩ {t | ∀ j, t j ∈ D₂' j} = ∅ ∧
      ∀ p ∈ T, ∃ t ∈ R, (∀ j, t j ∈ D₁ j) ∧
        (∀ q ∈ T, q ≠ p → (c q.1, t q.1) ∈ q.2) ∧ (c p.1, t p.1) ∉ p.2 := by
  classical
  let _ := Fintype.ofFinite ι
  choose hD₁ c hc s hs hD₂_eq using hD₂
  let U : Finset (Σ j : ι, SetRel (α j) (α j)) := Finset.univ.sigma s
  let box (T : Finset (Σ j : ι, SetRel (α j) (α j))) (j : ι) : Set (α j) :=
    {a ∈ D₁ j | ∀ ω, ⟨j, ω⟩ ∈ T → (c j, a) ∈ ω}
  have hbox_empty : R ∩ {t | ∀ j, t j ∈ box U j} = ∅ := by
    convert hemp using 2
    ext t
    simp only [Set.mem_ofPred_eq, hD₂_eq, box, U, Finset.mem_sigma, Finset.mem_univ, true_and]
  obtain ⟨T, hTmem, hTmin⟩ := (U.powerset.filter fun T => R ∩ {t | ∀ j, t j ∈ box T j} = ∅)
    |>.exists_minimal
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hbox_empty⟩⟩
  obtain ⟨hTpow, hTe⟩ := Finset.mem_filter.mp hTmem
  have hTU : T ⊆ U := Finset.mem_powerset.mp hTpow
  refine ⟨c, T, hc, fun p hp => hs p.1 p.2 (Finset.mem_sigma.mp (hTU hp)).2,
    fun j a ha =>
      let ha' := (Set.ext_iff.mp (hD₂_eq j) a).mp ha
      ⟨ha'.1, fun ω hω => ha'.2 ω (Finset.mem_sigma.mp (hTU hω)).2⟩,
    fun j => ⟨hD₁ j, c j, hc j, (s j).filter (fun ω => ⟨j, ω⟩ ∈ T),
      fun ω hω => hs j ω (Finset.mem_filter.mp hω).1,
      Set.ext fun a => ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ω hω => h2 ω (Finset.mem_filter.mp hω).2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun ω hω =>
          h2 ω (Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp (hTU hω)).2, hω⟩)⟩⟩⟩,
    hTe, fun p hp => ?_⟩
  have hne : (R ∩ {t | ∀ j, t j ∈ box (T.erase p) j}).Nonempty := by_contra fun h =>
    absurd (hTmin (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p T).trans hTU),
       Set.not_nonempty_iff_eq_empty.mp h⟩) (Finset.erase_subset p T))
      fun hsub => Finset.notMem_erase p T (hsub hp)
  obtain ⟨t, htR, htbox⟩ := hne
  exact ⟨t, htR, fun j => (htbox j).1,
    fun q hq hqp => (htbox q.1).2 q.2 (Finset.mem_erase.mpr ⟨hqp, hq⟩), fun hcp =>
    Set.eq_empty_iff_forall_notMem.mp hTe t ⟨htR, fun j => ⟨(htbox j).1, fun ω hω =>
      if h : (⟨j, ω⟩ : Σ j, SetRel (α j) (α j)) = p then by
        rcases p with ⟨pj, pω⟩
        cases h
        exact hcp
      else (htbox j).2 ω (Finset.mem_erase.mpr ⟨h, hω⟩)⟩⟩⟩

/-- When `D₁ i` misses the projected shadow `B₂` of a minimal empty multi-dividing box `T`, the
first step `F < E` along `D₁ i ≪ Set.univ` losing intersection with `B₂` is a typed dividing step
of the matching kind `isLin`. -/
theorem conAt_dividingStep_of_disjoint {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    (isLin : Bool) {D₁ : ∀ i, Set (α i)}
    (hD₁ : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (D₁ i))
    (hD₁ne : (R ∩ {t | ∀ j, t j ∈ D₁ j}).Nonempty)
    (c : ∀ j, α j) (hc : ∀ j, c j ∈ D₁ j)
    (T : Finset (Σ j : ι, SetRel (α j) (α j))) (hTne : T.Nonempty)
    (hTp : ∀ p ∈ T, (if isLin then (A p.1).IsLinearCong p.2 else (A p.1).IsPCCong p.2) ∧
      (A p.1).IsDividingCong p.2 (D₁ p.1))
    (hT_wit : ∀ p ∈ T, ∃ t ∈ R, (∀ j, t j ∈ D₁ j) ∧
      (∀ q ∈ T, q ≠ p → (c q.1, t q.1) ∈ q.2) ∧ (c p.1, t p.1) ∉ p.2)
    (i : ι)
    (hB₂_ne : ({a | ∃ t ∈ R, t i = a ∧
      ∀ j, j ≠ i → t j ∈ D₁ j ∧ ∀ ω, ⟨j, ω⟩ ∈ T → (c j, t j) ∈ ω}).Nonempty)
    (hmeet : ¬ (D₁ i ∩ {a | ∃ t ∈ R, t i = a ∧
      ∀ j, j ≠ i → t j ∈ D₁ j ∧ ∀ ω, ⟨j, ω⟩ ∈ T → (c j, t j) ∈ ω}).Nonempty) :
    let B₂ : Set (α i) := {a | ∃ t ∈ R, t i = a ∧
      ∀ j, j ≠ i → t j ∈ D₁ j ∧ ∀ ω, ⟨j, ω⟩ ∈ T → (c j, t j) ∈ ω}
    ∃ E F : Set (α i), (A i).IsGlobalStrongSubalg Set.univ E ∧
      (A i).IsMultiDividing (if isLin then (A i).IsLinearCong else (A i).IsPCCong) E F ∧
      D₁ i ⊆ F ∧ (E ∩ B₂).Nonempty ∧ F ∩ B₂ = ∅ := by
  classical
  let B₂ : Set (α i) := {a | ∃ t ∈ R, t i = a ∧
    ∀ j, j ≠ i → t j ∈ D₁ j ∧ ∀ ω, ⟨j, ω⟩ ∈ T → (c j, t j) ∈ ω}
  have hT_ne_i {p} (hp : p ∈ T) : p.1 ≠ i := fun hpi => by
    obtain ⟨t, htR, htd, hto, _⟩ := hT_wit p hp
    exact hmeet ⟨t i, htd i, t, htR, rfl, fun j hj => ⟨htd j, fun ω hω =>
      hto ⟨j, ω⟩ hω fun heq => hj ((congrArg Sigma.fst heq).trans hpi)⟩⟩
  obtain ⟨_, _, hch⟩ := (hD₁ i).exists_chain
  obtain ⟨E, F, hE, hFD₁, hEF, hEB₂, hFB₂, _⟩ := hch.exists_first_fail
    (P := fun X => (X ∩ B₂).Nonempty) (by simpa only [Set.univ_inter] using hB₂_ne) hmeet
  obtain ⟨a_e, ha_eE, t_e, ht_eR, ht_ei, ht_ej⟩ := hEB₂
  have ht_eE : t_e i ∈ E := ht_ei ▸ ha_eE
  obtain ⟨t₁, ht₁R, ht₁d⟩ := hD₁ne
  have htR : hR.subtypeAlg.HasTaylorTerm := (hasTaylorTerm_pi_of_finite A ht).subtype hR
  have hπ : Function.Surjective (fun t : R => t.val i) := fun a =>
    let ⟨t, htR', hta⟩ := hsd i a
    ⟨⟨t, htR'⟩, hta⟩
  let DM (j : ι) : Set (α j) := if j = i then Set.univ else D₁ j
  let M : Set R := {t : R | ∀ j, t.val j ∈ DM j}
  have hM_mem {t : R} (ht' : ∀ j, j ≠ i → t.val j ∈ D₁ j) : t ∈ M := fun j => by
    by_cases hj : j = i
    · simp only [DM, hj, ↓reduceIte, Set.mem_univ]
    · simpa only [DM, hj, ↓reduceIte] using ht' j hj
  have hM_gs : hR.subtypeAlg.IsGlobalStrongSubalg Set.univ M :=
    (isGlobalStrongSubalg_box_proj A ht hR hsd (D := DM) (fun j => by
      by_cases hj : j = i
      · subst j
        simpa only [DM, ↓reduceIte] using
          IsGlobalStrongSubalg.refl (A := A i) ⟨t₁ i, trivial⟩ (isSubalg_univ _)
      · simpa only [DM, hj, ↓reduceIte] using hD₁ j) ⟨⟨t₁, ht₁R⟩, hM_mem fun j _ => ht₁d j⟩).1
  have ht_eM : (⟨t_e, ht_eR⟩ : R) ∈ M := hM_mem fun j hj => (ht_ej j hj).1
  have hEM_gs := hM_gs.trans (isGlobalStrongSubalg_inter_right htR
    (isGlobalStrongSubalg_preimage_of_surjHom (A := hR.subtypeAlg) (A' := A i)
      (fun t : R => t.val i) (fun _ _ => rfl) hπ hE) hM_gs ⟨⟨t_e, ht_eR⟩, ht_eE, ht_eM⟩)
  obtain ⟨k₀, τ₀, hstep₀⟩ := isGlobalStrongStep_iff_exists_isTypedStrongStep.mp hEF
  let kp : StrongStepKind := if isLin then .linear else .pc
  let kf : Option ↥T → StrongStepKind := Option.elim' k₀ (fun _ => kp)
  let σf : Option ↥T → SetRel R R := Option.elim' {q | (q.1.val i, q.2.val i) ∈ τ₀}
    fun p => {q | (q.1.val p.val.1, q.2.val p.val.1) ∈ p.val.2}
  let Bf : Option ↥T → Set R := Option.elim' ((fun t : R => t.val i) ⁻¹' E ∩ M) (fun _ => M)
  let Cf : Option ↥T → Set R := Option.elim'
    ((fun t : R => t.val i) ⁻¹' F ∩ ((fun t : R => t.val i) ⁻¹' E ∩ M))
    fun p => (fun t : R => t.val p.val.1) ⁻¹'
      {a ∈ D₁ p.val.1 | (c p.val.1, a) ∈ p.val.2} ∩ M
  have hCf_step : ∀ x, hR.subtypeAlg.IsTypedStrongStep (kf x) (σf x) (Bf x) (Cf x)
    | none => isTypedStrongStep_coord_inter A ht hR hsd i hE hstep₀ hEM_gs (fun _ ht' => ht'.1)
        ⟨⟨t₁, ht₁R⟩, ⟨hEF.2.2.1.subset (hFD₁.subset (ht₁d i)), hM_mem fun j _ => ht₁d j⟩,
          hFD₁.subset (ht₁d i)⟩
        ⟨⟨t_e, ht_eR⟩, ⟨ht_eE, ht_eM⟩, fun hf => hFB₂ ⟨a_e, ht_ei ▸ hf, t_e, ht_eR, ht_ei, ht_ej⟩⟩
    | some p => by
        obtain ⟨hPp, hdivp⟩ := hTp p.val p.property
        have hsp : (A p.val.1).IsDividingStep p.val.2 (D₁ p.val.1)
            {a ∈ D₁ p.val.1 | (c p.val.1, a) ∈ p.val.2} := ⟨hdivp, c p.val.1, hc p.val.1, rfl⟩
        have hts : (A p.val.1).IsTypedStrongStep kp p.val.2 (D₁ p.val.1)
            {a ∈ D₁ p.val.1 | (c p.val.1, a) ∈ p.val.2} :=
          let hg := hsp.toGlobalStrongStep
          ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, by cases isLin <;> exact ⟨hPp, hsp⟩⟩
        obtain ⟨tw, htwR, htwd, _, htw_no⟩ := hT_wit p.val p.property
        have hne_i := hT_ne_i p.property
        exact isTypedStrongStep_coord_inter A ht hR hsd p.val.1 (hD₁ p.val.1) hts hM_gs
          (fun t htM => by simpa only [DM, hne_i, ↓reduceIte] using htM p.val.1)
          ⟨⟨t_e, ht_eR⟩, ht_eM, (ht_ej p.val.1 hne_i).1, (ht_ej p.val.1 hne_i).2 p.val.2 p.property⟩
          ⟨⟨tw, htwR⟩, hM_mem fun j _ => htwd j, fun h => htw_no h.2⟩
  obtain ⟨p₀, hp₀⟩ := hTne
  have hk_eq : k₀ = kp := by
    rcases disjoint_typedStrongStep_classify htR (Option.rec hEM_gs fun _ => hM_gs) hCf_step
        (Set.eq_empty_iff_forall_notMem.mpr fun t ht' =>
          hFB₂ ⟨t.val i, (Set.mem_iInter.mp ht' none).1, t.val, t.property, rfl, fun j hj =>
            ⟨by simpa only [DM, hj, ↓reduceIte] using (Set.mem_iInter.mp ht' none).2.2 j,
             fun ω hω => (Set.mem_iInter.mp ht' (some ⟨⟨j, ω⟩, hω⟩)).1.2⟩⟩)
        (fun
          | none => ⟨⟨t_e, ht_eR⟩, ⟨ht_eE, ht_eM⟩, Set.mem_iInter₂.mpr fun
              | none, h => (h rfl).elim
              | some p, _ => ⟨⟨(ht_ej p.val.1 (hT_ne_i p.property)).1,
                  (ht_ej p.val.1 (hT_ne_i p.property)).2 p.val.2 p.property⟩, ht_eM⟩⟩
          | some p => by
              obtain ⟨tw, htwR, htwd, htwo, _⟩ := hT_wit p.val p.property
              exact ⟨⟨tw, htwR⟩, hM_mem fun j _ => htwd j, Set.mem_iInter₂.mpr fun
                | none, _ => ⟨hFD₁.subset (htwd i), hEF.2.2.1.subset (hFD₁.subset (htwd i)),
                    hM_mem fun j _ => htwd j⟩
                | some q, hne => ⟨⟨htwd q.val.1, htwo q.val q.property fun e =>
                    hne (congrArg some (Subtype.ext e))⟩, hM_mem fun j _ => htwd j⟩⟩) with
      h | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact (h none).trans (h (some ⟨p₀, hp₀⟩)).symm
  obtain ⟨_, _, _, _, hkd⟩ := hstep₀
  rw [hk_eq] at hkd
  have ⟨hPτ₀, hdivτ₀, a₀, ha₀, hFeq⟩ :
      (if isLin then (A i).IsLinearCong τ₀ else (A i).IsPCCong τ₀) ∧
      (A i).IsDividingStep τ₀ E F := by cases isLin <;> exact hkd
  exact ⟨E, F, hE, ⟨hE.isSubalg_right, a₀, ha₀, {τ₀},
      fun ω hω => Finset.mem_singleton.mp hω ▸ ⟨by cases isLin <;> exact hPτ₀, hdivτ₀⟩,
      hFeq.trans (Set.ext fun _ => by
        simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq])⟩,
    hFD₁.subset, ⟨a_e, ha_eE, t_e, ht_eR, ht_ei, ht_ej⟩, Set.not_nonempty_iff_eq_empty.mp hFB₂⟩

/-- For a critical relation `R` crucial for a uniform linear or PC multi-dividing reduction
`D₂ ≤_MT D₁ ≪ D` (meeting `R ∩ box D₁`) and rectangular at coordinate `i`, `conAt R i` is
irreducible of the matching type and satisfies `D₁ i ×ˢ D₁ i ⊆ irredCongCover (conAt R i)`. -/
theorem conAt_typed_and_cover_of_crucial_multiDividing {sig : AlgSig.{w}} {ι : Type u}
    [Finite ι] [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hcrit : IsCriticalRel A R)
    (isLin : Bool) {D₁ D₂ : ∀ i, Set (α i)}
    (hD₁ : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (D₁ i))
    (hD₂ : ∀ i, (A i).IsMultiDividing (if isLin then (A i).IsLinearCong else (A i).IsPCCong)
      (D₁ i) (D₂ i))
    (hD₁ne : (R ∩ {t | ∀ j, t j ∈ D₁ j}).Nonempty)
    (hemp : (R ∩ {t | ∀ i, t i ∈ D₂ i}) = ∅)
    (hcruc : ∀ R' : Set (∀ i, α i), (IdemAlg.pi A).IsSubalg R' → R ⊂ R' →
      (R' ∩ {t | ∀ i, t i ∈ D₂ i}).Nonempty)
    (i : ι) (hrect : IsRectangularAt R i) :
    (A i).IsIrredCong (conAt R i) ∧
    (if isLin then (A i).IsLinearCong (conAt R i) else (A i).IsPCCong (conAt R i)) ∧
    D₁ i ×ˢ D₁ i ⊆ (A i).irredCongCover (conAt R i) := by
  classical
  have hB₂_ne : ({a | ∃ t ∈ R, t i = a ∧ ∀ j, j ≠ i → t j ∈ D₂ j}).Nonempty := by
    let R' : Set (∀ j, α j) := {t | ∃ a, Function.update t i a ∈ R}
    have hR' : (IdemAlg.pi A).IsSubalg R' := fun _ f x hx => by
      choose a ha using hx
      exact ⟨(A i).op f a, update_pi_op A f x i a ▸ hcrit.2.1.1.op_mem f _ ha⟩
    obtain ⟨⟨a, b⟩, hab⟩ := Set.nonempty_compl.mpr (hcrit.2.2 i)
    have hss : R ⊂ R' := Set.ssubset_iff_subset_ne.mpr
      ⟨fun t ht => ⟨t i, by rwa [Function.update_eq_self]⟩, fun heq => hab fun t =>
        ⟨fun h => heq.symm ▸ ⟨a, by rwa [Function.update_idem]⟩,
         fun h => heq.symm ▸ ⟨b, by rwa [Function.update_idem]⟩⟩⟩
    obtain ⟨u, ⟨a₀, huR⟩, huD⟩ := hcruc R' hR' hss
    exact ⟨a₀, Function.update u i a₀, huR, Function.update_self i a₀ u,
      fun j hj => by simpa only [Function.update_of_ne hj] using huD j⟩
  obtain ⟨c, T, hc, hTp, hD₂_sub, hD₂'_md, hTe, hT_wit⟩ :=
    exists_min_empty_multiDividing_box A
      (fun j => if isLin then (A j).IsLinearCong else (A j).IsPCCong) hD₂ hemp
  let D₂' (j : ι) : Set (α j) := {a ∈ D₁ j | ∀ ω, ⟨j, ω⟩ ∈ T → (c j, a) ∈ ω}
  have hD₂'_gs (j : ι) : (A j).IsGlobalStrongSubalg Set.univ (D₂' j) :=
    (hD₁ j).trans (isMultiDividing_isGlobalStrongSubalg (ht j) (hD₁ j) (hD₂'_md j))
  obtain ⟨a₀, t₀, ht₀R, ht₀i, ht₀j⟩ := hB₂_ne
  let B₂ : Set (α i) := {a | ∃ t ∈ R, t i = a ∧ ∀ j, j ≠ i → t j ∈ D₂' j}
  have hB₂'_ne : B₂.Nonempty := ⟨a₀, t₀, ht₀R, ht₀i, fun j hj => hD₂_sub j (ht₀j j hj)⟩
  let DW (j : ι) : Set (α j) := if j = i then Set.univ else D₂' j
  have hB₂_eq : (fun t : R => t.val i) '' {t : R | ∀ j, t.val j ∈ DW j} = B₂ :=
    Set.ext fun _ =>
      ⟨fun ⟨t, ht', ha⟩ => ⟨t.val, t.property, ha, fun j hj => by
        simpa only [DW, hj, ↓reduceIte] using ht' j⟩,
       fun ⟨t, htR, ha, htj⟩ => ⟨⟨t, htR⟩, fun j => by
        by_cases hj : j = i
        · simp only [DW, hj, ↓reduceIte, Set.mem_univ]
        · simpa only [DW, hj, ↓reduceIte] using htj j hj, ha⟩⟩
  have hB₂'_gs : (A i).IsGlobalStrongSubalg Set.univ B₂ :=
    hB₂_eq ▸ (isGlobalStrongSubalg_box_proj A ht hcrit.2.1.1 hcrit.1 (D := DW) (fun j => by
      by_cases hj : j = i
      · subst j
        simpa only [DW, ↓reduceIte] using
          IsGlobalStrongSubalg.refl (A := A i) ⟨t₀ i, trivial⟩ (isSubalg_univ _)
      · simpa only [DW, hj, ↓reduceIte] using hD₂'_gs j)
      ⟨⟨t₀, ht₀R⟩, fun j => by
        by_cases hj : j = i
        · simp only [DW, hj, ↓reduceIte, Set.mem_univ]
        · simpa only [DW, hj, ↓reduceIte] using hD₂_sub j (ht₀j j hj)⟩).2 i
  by_cases hmeet : (D₁ i ∩ B₂).Nonempty
  · exact conAt_typed_and_cover_of_separating A hcrit.1 hcrit.2.1 isLin hD₂_sub hcruc i (ht i)
      hrect (hD₁ i) (hD₂'_md i) (hD₂_sub i) hB₂'_gs hmeet
      (Set.eq_empty_iff_forall_notMem.mpr fun a ⟨ha, t, htR, hti, htj⟩ =>
        Set.eq_empty_iff_forall_notMem.mp hTe t ⟨htR, fun j => by
          rcases eq_or_ne j i with rfl | hj
          · exact hti ▸ ha
          · exact htj j hj⟩)
  have hTne : T.Nonempty := by_contra fun hTe' => by
    obtain ⟨t, htR, htj⟩ := hD₁ne
    exact Set.eq_empty_iff_forall_notMem.mp hTe t ⟨htR, fun j => ⟨htj j, fun _ h => by
      simp [Finset.not_nonempty_iff_eq_empty.mp hTe'] at h⟩⟩
  obtain ⟨E, F, hE, hF_md, hD₁F, hEB₂, hFB₂⟩ :=
    conAt_dividingStep_of_disjoint A ht hcrit.2.1.1 hcrit.1 isLin hD₁ hD₁ne c hc T hTne
      (fun p hp => by
        have h := hTp p hp
        cases isLin <;> exact h)
      hT_wit i hB₂'_ne hmeet
  obtain ⟨hirr, htype, hcovE⟩ := conAt_typed_and_cover_of_separating A hcrit.1 hcrit.2.1 isLin
    hD₂_sub hcruc i (ht i) hrect hE hF_md
    ((isMultiDividing_isGlobalStrongSubalg (ht i) (hD₁ i) (hD₂ i)).subset.trans hD₁F)
    hB₂'_gs hEB₂ hFB₂
  have hD₁E : D₁ i ⊆ E := hD₁F.trans (isMultiDividing_isGlobalStrongSubalg (ht i) hE hF_md).subset
  exact ⟨hirr, htype, (Set.prod_mono hD₁E hD₁E).trans hcovE⟩

public section

/-- A critical relation crucial for a uniform linear or PC multi-dividing reduction
`D₂ ≤_MT D₁ ≪ D` (meeting `R ∩ box D₁`) has the parallelogram property, and every `conAt R i` is
irreducible of the same type with `D₁ i ×ˢ D₁ i ⊆ irredCongCover (conAt R i)`. -/
theorem isParallelogram_and_conAt_of_crucial_multiDividing {sig : AlgSig.{w}} {ι : Type u}
    [Finite ι] [DecidableEq ι] {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hcrit : IsCriticalRel A R)
    (isLin : Bool) {D₁ D₂ : ∀ i, Set (α i)}
    (hD₁ : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (D₁ i))
    (hD₂ : ∀ i, (A i).IsMultiDividing (if isLin then (A i).IsLinearCong else (A i).IsPCCong)
      (D₁ i) (D₂ i))
    (hD₁ne : (R ∩ {t | ∀ j, t j ∈ D₁ j}).Nonempty)
    (hemp : (R ∩ {t | ∀ i, t i ∈ D₂ i}) = ∅)
    (hcruc : ∀ R' : Set (∀ i, α i), (IdemAlg.pi A).IsSubalg R' → R ⊂ R' →
      (R' ∩ {t | ∀ i, t i ∈ D₂ i}).Nonempty) :
    HasParallelogram R ∧
    ∀ i : ι,
      (A i).IsIrredCong (conAt R i) ∧
      (if isLin then (A i).IsLinearCong (conAt R i) else (A i).IsPCCong (conAt R i)) ∧
      D₁ i ×ˢ D₁ i ⊆ (A i).irredCongCover (conAt R i) := by
  have hpar := hasParallelogram_of_crucial_multiDividing A ht hcrit.2.1.1 hcrit.1 _ hD₁ hD₂
    hD₁ne hemp hcruc
  exact ⟨hpar, fun i => conAt_typed_and_cover_of_crucial_multiDividing A ht hcrit isLin hD₁ hD₂
    hD₁ne hemp hcruc i (isRectangularAt_of_hasParallelogram hpar i)⟩

/-- Linear bridge extraction inside a subdirect product `R'` carrying a linear typed strong step
`Gbox <_{νy} Db` whose `j₂`-projection `R₀` lies inside one `irredCongCover ω`-block and separates
`Gbox` from the `ω`-class of `t₁.val j₂`. -/
theorem linear_bridge_of_box_sep {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ j, Finite (α j)]
    (A : ∀ j, IdemAlg sig (α j)) (ht : ∀ j, (A j).HasTaylorTerm)
    {R' : Set (∀ j, α j)} (hR' : (IdemAlg.pi A).IsSubalg R') (hsd : IsSubdirectPi R')
    (j₁ j₂ : ι) {ν : SetRel (α j₁) (α j₁)} {ω : SetRel (α j₂) (α j₂)}
    (hωlin : (A j₂).IsLinearCong ω)
    {Db Gbox : Set R'} (hDb : hR'.subtypeAlg.IsGlobalStrongSubalg Set.univ Db)
    (hGbox : hR'.subtypeAlg.IsTypedStrongStep .linear {q | (q.1.val j₁, q.2.val j₁) ∈ ν} Db Gbox)
    (hR₀cov : ((fun t : R' => t.val j₂) '' Db) ×ˢ ((fun t : R' => t.val j₂) '' Db) ⊆
      (A j₂).irredCongCover ω)
    {t₁ : R'} (ht₁ : t₁ ∈ Db) (hmiss : ∀ t ∈ Gbox, (t₁.val j₂, t.val j₂) ∉ ω) :
    ∃ δ : SetRel (α j₁ × α j₁) (α j₂ × α j₂), IsCongBridge (A j₁) (A j₂) ν ω δ ∧
      ∀ t ∈ R', (t j₁, t j₂) ∈ bridgeDiag δ := by
  let R₀ := (fun t : R' => t.val j₂) '' Db
  have hirr := hωlin.1
  have htR' := (hasTaylorTerm_pi_of_finite A ht).subtype hR'
  have hsurj (j : ι) : Function.Surjective (fun t : R' => t.val j) := fun a =>
    let ⟨t, ht', ha⟩ := hsd j a
    ⟨⟨t, ht'⟩, ha⟩
  have hν_irr : (A j₁).IsIrredCong ν :=
    isIrredCong_of_preimage_surjHom (A' := A j₁) (fun t : R' => t.val j₁) (fun _ _ => rfl)
      (hsurj j₁) hGbox.2.2.2.2.1.1
  have hR₀ : (A j₂).IsGlobalStrongSubalg Set.univ R₀ := by
    simpa only [Set.image_univ, (hsurj j₂).range_eq] using
      isGlobalStrongSubalg_image_of_surjHom htR' (fun t : R' => t.val j₂) (fun _ _ => rfl)
        (hsurj j₂) (.refl ⟨t₁, trivial⟩ (isSubalg_univ _)) hDb
  obtain ⟨t₂, ht₂⟩ := hGbox.2.1
  have hωR₀ := hirr.1.restrict hR₀.isSubalg_right
  have haf : hωR₀.quotAlg.IsAbsFree :=
    isAbsFree_of_surjHom (A := (isSubalg_univ _).subtypeAlg) Subtype.val (fun _ _ => rfl)
      (fun x => ⟨⟨x, trivial⟩, rfl⟩)
      (isHereditarilyAbsFree_block (ht j₂) hωlin hR₀.isSubalg_right hR₀cov Set.univ
        (isSubalg_univ _))
  have hdivω : (A j₂).IsDividingCong ω R₀ :=
    ⟨hirr, hR₀cov, ⟨t₁.val j₂, ⟨t₁, ht₁, rfl⟩, t₂.val j₂, ⟨t₂, hGbox.2.2.1.subset ht₂, rfl⟩,
        hmiss t₂ ht₂⟩,
      hR₀.isSubalg_right, hωR₀,
      fun T hne hnu ⟨t, ht'⟩ => haf T hne hnu ⟨2, t, ht'⟩,
      fun T hne hnu hc' => haf T hne hnu hc'.1⟩
  have hstep₀ : (A j₂).IsDividingStep ω R₀ {a ∈ R₀ | (t₁.val j₂, a) ∈ ω} :=
    ⟨hdivω, t₁.val j₂, ⟨t₁, ht₁, rfl⟩, rfl⟩
  let Ebox : Set R' := (fun t : R' => t.val j₂) ⁻¹' {a ∈ R₀ | (t₁.val j₂, a) ∈ ω} ∩ Db
  have hE_ts : (A j₂).IsTypedStrongStep .linear ω R₀ {a ∈ R₀ | (t₁.val j₂, a) ∈ ω} :=
    let hg := hstep₀.toGlobalStrongStep
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hωlin, hstep₀⟩
  have hEstep := isTypedStrongStep_coord_inter A ht hR' hsd j₂ hR₀ hE_ts hDb
    (fun t htD => ⟨t, htD, rfl⟩) ⟨t₁, ht₁, ⟨t₁, ht₁, rfl⟩, hirr.1.1.refl _⟩
    ⟨t₂, hGbox.2.2.1.subset ht₂, fun h => hmiss t₂ ht₂ h.2⟩
  rcases disjoint_typedStrongStep_classify (ι := Bool) htR' (k := fun _ => .linear)
      (σ := fun b => cond b {q | (q.1.val j₁, q.2.val j₁) ∈ ν} {q | (q.1.val j₂, q.2.val j₂) ∈ ω})
      (B := fun _ => Db) (C := fun b => cond b Gbox Ebox) (fun _ => hDb)
      (fun | true => hGbox | false => hEstep)
      (Set.eq_empty_iff_forall_notMem.mpr fun t ht' =>
        hmiss t (Set.mem_iInter.mp ht' true) (Set.mem_iInter.mp ht' false).1.2)
      (fun
        | true => ⟨t₁, ht₁, Set.mem_iInter₂.mpr fun
            | true, h => (h rfl).elim | false, _ => ⟨⟨⟨t₁, ht₁, rfl⟩, hirr.1.1.refl _⟩, ht₁⟩⟩
        | false => ⟨t₂, hGbox.2.2.1.subset ht₂, Set.mem_iInter₂.mpr fun
            | true, _ => ht₂ | false, h => (h rfl).elim⟩) with
    h | ⟨_, hbr⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
  · cases h true
  · obtain ⟨δS, hδS, hdiagS⟩ := hbr true false
    obtain ⟨δ, hδ, hcov⟩ := push_congBridge_of_surjHom hν_irr hirr
      (fun t : R' => t.val j₁) (fun _ _ => rfl) (hsurj j₁)
      (fun t : R' => t.val j₂) (fun _ _ => rfl) (hsurj j₂) hδS
      (fun c => hdiagS.symm ▸ ⟨c, hν_irr.1.1.refl _, hirr.1.1.refl _⟩)
    exact ⟨δ, hδ, fun t ht' => hcov ⟨t, ht'⟩⟩
  · cases h true
  · cases h true

/-- Push a typed dividing step `Gbox <_{νy} Db` (with `k ∈ {.linear, .pc}`) along coordinate
projection `j₂` of a subdirect product `R'` when `π_{j₂} '' Gbox` is disjoint from a global strong
subalgebra `E` meeting `π_{j₂} '' Db`, yielding a matching-type dividing step on `π_{j₂} '' Db`. -/
theorem dividingStep_coord_image_typed {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ j, Finite (α j)]
    (A : ∀ j, IdemAlg sig (α j)) (ht : ∀ j, (A j).HasTaylorTerm)
    {R' : Set (∀ j, α j)} (hR' : (IdemAlg.pi A).IsSubalg R') (hsd : IsSubdirectPi R')
    (j₁ j₂ : ι) {k : StrongStepKind} (hk : k = .linear ∨ k = .pc)
    {ν : SetRel (α j₁) (α j₁)}
    (hν_kind : (k = .linear → (A j₁).IsLinearCong ν) ∧ (k = .pc → (A j₁).IsPCCong ν))
    {Db Gbox : Set R'} (hDb : hR'.subtypeAlg.IsGlobalStrongSubalg Set.univ Db)
    (hdiv : hR'.subtypeAlg.IsDividingStep {q | (q.1.val j₁, q.2.val j₁) ∈ ν} Db Gbox)
    {E : Set (α j₂)} (hE : (A j₂).IsGlobalStrongSubalg Set.univ E)
    (hR₁_disj : ∀ a ∈ (fun t : R' => t.val j₂) '' Gbox, a ∉ E)
    (hmeet : ((fun t : R' => t.val j₂) '' Db ∩ E).Nonempty) :
    ∃ τ : SetRel (α j₂) (α j₂),
      cond (StrongStepKind.casesOn k false false false true false)
        (A j₂).IsLinearCong (A j₂).IsPCCong τ ∧
      (A j₂).IsDividingStep τ ((fun t : R' => t.val j₂) '' Db)
        ((fun t : R' => t.val j₂) '' Gbox) := by
  have htR' := (hasTaylorTerm_pi_of_finite A ht).subtype hR'
  have hsurj (j : ι) : Function.Surjective (fun t : R' => t.val j) := fun a =>
    let ⟨t, ht', ha⟩ := hsd j a
    ⟨⟨t, ht'⟩, ha⟩
  have hν_irr : (A j₁).IsIrredCong ν :=
    hk.elim (fun h => (hν_kind.1 h).1) (fun h => (hν_kind.2 h).1)
  obtain ⟨a₀, ha₀R, ha₀E⟩ := hmeet
  have ⟨t₀, ht₀, _⟩ := ha₀R
  have hR₀ : (A j₂).IsGlobalStrongSubalg Set.univ ((fun t : R' => t.val j₂) '' Db) := by
    simpa only [Set.image_univ, (hsurj j₂).range_eq] using
      isGlobalStrongSubalg_image_of_surjHom htR' (fun t : R' => t.val j₂) (fun _ _ => rfl)
        (hsurj j₂) (.refl ⟨t₀, trivial⟩ (isSubalg_univ _)) hDb
  obtain ⟨δ', τ, hδ', hker, _, hτiff, hτstep, η, hη⟩ :=
    (isDividingStep_image_of_surjHom_or_bridge htR' (fun t : R' => t.val j₂)
      (fun _ _ => rfl) (hsurj j₂) hDb hdiv).resolve_left (fun hcoll =>
        hR₁_disj a₀ (hcoll ▸ ha₀R) ha₀E)
      |>.resolve_left fun ⟨_, G₀, _, hG₀ne, hG₀sub, hG₀ba, hG₀c⟩ =>
        let ⟨b, hbG, hbE⟩ := nonempty_inter_of_binAbs_central (ht j₂) hR₀ hE
          ⟨a₀, ha₀R, ha₀E⟩ hR₀.isSubalg_right hG₀ne hG₀ba hG₀c
        hR₁_disj b.val (hG₀sub hbG) hbE
  have hδ'_eq : δ' = {q | (q.1.val j₂, q.2.val j₂) ∈ τ} := Set.ext fun ⟨q₁, q₂⟩ =>
    ⟨fun h => (hτiff _).mpr ⟨q₁, q₂, rfl, rfl, h⟩, fun h =>
      let ⟨_, _, h1, h2, hu⟩ := (hτiff _).mp h
      hδ'.1.trans (hker _ _ h1.symm) (hδ'.1.trans hu (hker _ _ h2))⟩
  have hδ'_irr := hδ'_eq ▸ hτstep.1.1.preimage_of_surjHom (A := hR'.subtypeAlg)
    (fun t : R' => t.val j₂) (fun _ _ => rfl) (hsurj j₂)
  have hbrτ := isCongBridge_of_surjHom (A := hR'.subtypeAlg) (fun t : R' => t.val j₂)
    (fun _ _ => rfl) (hsurj j₂) hτstep.1.1.1 hτstep.1.1.2.1
  have hbrν := isCongBridge_of_surjHom (A := hR'.subtypeAlg) (fun t : R' => t.val j₁)
    (fun _ _ => rfl) (hsurj j₁) hν_irr.1 hν_irr.2.1
  refine ⟨τ, ?_, hτstep⟩
  rcases hk with rfl | rfl
  · exact isLinearCong_of_isCongBridge htR' (isLinearCong_of_isCongBridge htR'
      (isLinearCong_of_isCongBridge (ht j₁) (hν_kind.1 rfl)
        (hν_irr.preimage_of_surjHom _ (fun _ _ => rfl) (hsurj j₁)) hbrν.symm)
      hδ'_irr hη.symm) hτstep.1.1 (hδ'_eq ▸ hbrτ)
  · exact ⟨hτstep.1.1, fun hl => (hν_kind.2 rfl).2 (isLinearCong_of_isCongBridge htR'
      (isLinearCong_of_isCongBridge htR'
        (isLinearCong_of_isCongBridge (ht j₂) hl hδ'_irr (hδ'_eq ▸ hbrτ.symm))
        (hν_irr.preimage_of_surjHom _ (fun _ _ => rfl) (hsurj j₁)) hη) hν_irr hbrν)⟩

/-- Every `ω`-saturated global strong subalgebra `S ≪ A` of a finite Taylor algebra `A` contains
an `ω`-equivalence class that is itself globally strong in `A`. -/
theorem exists_globalStrong_congClass_subset {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) {ω : SetRel α α} (hω : A.IsCong ω)
    {S : Set α} (hS : A.IsGlobalStrongSubalg Set.univ S)
    (hSsat : ∀ a ∈ S, ∀ b, (a, b) ∈ ω → b ∈ S) :
    ∃ e₀ ∈ S, A.IsGlobalStrongSubalg Set.univ {a | (e₀, a) ∈ ω} := by
  obtain ⟨E, ⟨hE_all, hES, hEsat⟩, hEmin⟩ :=
    (InvImage.wf Set.ncard Nat.lt_wfRel.wf).has_min
      {X : Set α | A.IsGlobalStrongSubalg Set.univ X ∧ X ⊆ S ∧
        ∀ a ∈ X, ∀ b, (a, b) ∈ ω → b ∈ X}
      ⟨S, hS, .rfl, hSsat⟩
  obtain ⟨e₀, he₀E⟩ := hE_all.nonempty_right
  have hE_cls : ∀ a ∈ E, ∀ b ∈ E, (a, b) ∈ ω := by_contra fun hnot => by
    push Not at hnot
    obtain ⟨a, haE, b, hbE, hab⟩ := hnot
    let q : α → Quotient hω.setoid := Quotient.mk hω.setoid
    have hq : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → α),
        q (A.op g x) = hω.quotAlg.op g (q ∘ x) :=
      fun g x => (hω.quotAlg_op_mk g x).symm
    have hqs : Function.Surjective q := Quotient.mk_surjective
    have hqE_gs : hω.quotAlg.IsGlobalStrongSubalg Set.univ (q '' E) := by
      simpa only [Set.image_univ, hqs.range_eq] using isGlobalStrongSubalg_image_of_surjHom
        ht q hq hqs (.refl ⟨a, trivial⟩ (isSubalg_univ _)) hE_all
    have hq_card : 2 ≤ (q '' E).ncard :=
      (Set.ncard_pair (fun e => hab (Quotient.exact (s := hω.setoid) e))).symm.trans_le
        (Set.ncard_le_ncard (Set.pair_subset ⟨a, haE, rfl⟩ ⟨b, hbE, rfl⟩) (Set.toFinite _))
    obtain ⟨hqEs, C, hCne, hCss, hCkind⟩ :=
      exists_globalStrongStep_of_two_le_card (hasTaylorTerm_quotient ht hω) hqE_gs hq_card
    have hstepQ : hω.quotAlg.IsGlobalStrongStep (q '' E) C := by
      rcases hCkind with hba | hc | ⟨_, hdiv⟩
      · exact ⟨hqEs, hCne, hCss, fun n f x hx =>
          hba.choose_spec.1 n f (fun i => ⟨x i, hCss.subset (hx i)⟩) hx, Or.inl hba⟩
      · exact ⟨hqEs, hCne, hCss, fun n f x hx =>
          hc.1.choose_spec.choose_spec.1 n f (fun i => ⟨x i, hCss.subset (hx i)⟩) hx,
          .inr (.inl hc)⟩
      · exact hdiv.toGlobalStrongStep
    have hpre_eq : q ⁻¹' (q '' E) = E := Set.ext fun x =>
      ⟨fun ⟨y, hyE, hyx⟩ => hEsat y hyE x (Quotient.exact (s := hω.setoid) hyx),
       fun h => ⟨x, h, rfl⟩⟩
    obtain ⟨_, ⟨u, huE, rfl⟩, huC⟩ := Set.exists_of_ssubset hCss
    have hssE : q ⁻¹' C ⊂ E := Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ hx => hpre_eq.subset (hCss.subset hx),
       fun e => huC (Set.mem_preimage.mp (e.symm ▸ huE))⟩
    exact hEmin (q ⁻¹' C)
      ⟨hE_all.trans (hpre_eq ▸ isGlobalStrongSubalg_preimage_of_surjHom q hq hqs
          hstepQ.toGlobalStrongSubalg), hssE.subset.trans hES,
       fun x hx y hxy =>
         Set.mem_preimage.mpr ((congrArg (· ∈ C) (Quotient.sound hxy : q x = q y)).mp hx)⟩
      (Set.ncard_lt_ncard hssE (Set.toFinite _))
  exact ⟨e₀, hES he₀E,
    (Set.ext fun a => ⟨hEsat e₀ he₀E a, hE_cls e₀ he₀E a⟩ : {a | (e₀, a) ∈ ω} = E).symm ▸ hE_all⟩

end

end Cslib.Logic.Polymorphism.IdemAlg
