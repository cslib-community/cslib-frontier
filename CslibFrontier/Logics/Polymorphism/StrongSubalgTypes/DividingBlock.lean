/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes

import CslibFrontier.Logics.Polymorphism.StrongSubalg

/-!
# Typed Multi-Dividing Blocks and Subdirect Product Projections

This module provides universal-algebraic infrastructure for typed multi-dividing reductions
(`IsMultiDividing` restricted to a uniform congruence type `IsLinearCong` or `IsPCCong`) on finite
Taylor idempotent algebras `IdemAlg sig α`:

1. **Canonical dividing blocks** (`divBlock`, `divBlock_spec`, `divBlock_strict`,
   `divBlock_isLinearCong_univ`): the intersection `divBlock A P B z` of all `P`-dividing
   congruence classes on `B` containing `z` is a `P`-multi-dividing reduction of `B`, is strictly
   contained in `B` whenever `B` admits a `P`-dividing congruence, and coincides on `Set.univ` for
   `P = A.IsLinearCong` on a special-WNU algebra with the `minLinearCong A` equivalence class of
   `z`.
2. **Subdirect projections of pinned multi-dividing boxes**
   (`isSubdirect_inter_multiDividing_typed`): a nonempty subdirect product intersection of pinned
   uniform linear/PC multi-dividing boxes inside S-free global strong coordinates projects
   surjectively onto every coordinate block.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.divBlock`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.divBlock_spec`
* `Cslib.Logic.Polymorphism.IdemAlg.divBlock_strict`
* `Cslib.Logic.Polymorphism.IdemAlg.divBlock_isLinearCong_univ`
* `Cslib.Logic.Polymorphism.IdemAlg.isSubdirect_inter_multiDividing_typed`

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

/-- Surjective homomorphic images of an S-free global strong subalgebra `B` preserve typed
multi-dividing reductions whose congruence predicate `P` depends only on `IsLinearCong`. -/
theorem isMultiDividing_image_of_surjHom_typed {sig : AlgSig.{w}} {α : Type u} {β : Type v}
    [Finite α] [Finite β] {A : IdemAlg sig α} {D : IdemAlg sig β}
    (ha : A.HasTaylorTerm)
    (f : α → β) (hf : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → α),
      f (A.op g x) = D.op g (f ∘ x)) (sur : Function.Surjective f)
    {Q : Prop → Prop} {P : SetRel β β → Prop}
    (kind : ∀ τ, D.IsIrredCong τ → (P τ ↔ Q (D.IsLinearCong τ)))
    {B C : Set α} (hB : A.IsGlobalStrongSubalg Set.univ B)
    (hfree : (hB.isSubalg_right.image f hf).subtypeAlg.IsSFree)
    (hm : A.IsMultiDividing (fun σ => Q (A.IsLinearCong σ)) B C) :
    D.IsMultiDividing P (f '' B) (f '' C) := by
  have hd : D.HasTaylorTerm := ha.of_surjHom f hf sur
  have h : D.IsMultiDividing (fun τ => D.IsIrredCong τ → P τ) (f '' B) (f '' C) := by
    apply isMultiDividing_image_of_surjHom ha f hf sur _ hB (hB.isSubalg_right.image f hf) hfree hm
    rintro σ ω hs hp ho hk ⟨δ, hδ⟩ ht
    have he : {p : α × α | (f p.1, f p.2) ∈
        {q : β × β | ∃ a b, f a = q.1 ∧ f b = q.2 ∧ (a, b) ∈ ω}} = ω :=
      Set.ext fun _ => ⟨fun ⟨_, _, hx, hy, hxy⟩ => ho.1.1.trans (ho.1.1.symm (hk _ _ hx))
        (ho.1.1.trans hxy (hk _ _ hy)), fun h => ⟨_, _, rfl, rfl, h⟩⟩
    have g := isCongBridge_of_surjHom f hf sur ht.1 ht.2.1
    rw [he] at g
    apply (kind _ ht).mpr
    exact (congrArg Q (propext ((isLinearCong_iff_of_isCongBridge ha ha ho hs hδ).symm.trans
      (isLinearCong_iff_of_isCongBridge ha hd ho ht g)))).mp hp
  obtain ⟨hb, z, hz, s, hs, he⟩ := h
  exact ⟨hb, z, hz, s, fun τ hτ => ⟨(hs τ hτ).1 (hs τ hτ).2.1, (hs τ hτ).2⟩, he⟩

public section

/-- Intersection of all `P`-dividing congruence equivalence classes of `z` inside `B`. -/
@[expose] def divBlock {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (P : SetRel α α → Prop) (B : Set α) (z : α) : Set α :=
  {a ∈ B | ∀ σ, P σ → A.IsDividingCong σ B → (z, a) ∈ σ}

/-- On a finite algebra `A`, `divBlock A P B z` is a `P`-multi-dividing reduction of `B`
containing `z` and lying inside a single equivalence class of every `P`-dividing congruence on
`B`. -/
theorem divBlock_spec {sig : AlgSig.{w}} {α : Type u} [Finite α] {A : IdemAlg sig α}
    (P : SetRel α α → Prop) {B : Set α} (hB : A.IsSubalg B) {z : α} (hz : z ∈ B) :
    A.IsMultiDividing P B (divBlock A P B z) ∧ z ∈ divBlock A P B z ∧
    ∀ σ, P σ → A.IsDividingCong σ B →
      ∀ a ∈ divBlock A P B z, ∀ b ∈ divBlock A P B z, (a, b) ∈ σ := by
  classical
  let S := {σ | P σ ∧ A.IsDividingCong σ B}
  refine ⟨⟨hB, z, hz, (Set.toFinite S).toFinset, fun _ h => (Set.Finite.mem_toFinset _).mp h,
    ?_⟩, ⟨hz, fun _ _ d => d.1.1.1.refl _⟩, fun σ p d _ ha _ hb =>
      d.1.1.1.trans (d.1.1.1.symm (ha.2 σ p d)) (hb.2 σ p d)⟩
  ext a
  simp only [divBlock, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, S, and_imp]

/-- Whenever `B` admits a `P`-dividing congruence `σ`, `divBlock A P B z` is strictly contained in
`B`. -/
theorem divBlock_strict {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {P : SetRel α α → Prop} {B : Set α} {σ : SetRel α α} (p : P σ)
    (h : A.IsDividingCong σ B) (z : α) : divBlock A P B z ⊂ B := by
  obtain ⟨a, ha, b, hb, hn⟩ := h.2.2.1
  exact ⟨fun _ hx => hx.1, fun sub => hn (h.1.1.1.trans (h.1.1.1.symm ((sub ha).2 σ p h))
    ((sub hb).2 σ p h))⟩

/-- On a special-WNU algebra, the linear dividing block of `z` inside `Set.univ` is precisely the
`minLinearCong A` equivalence class of `z`. -/
theorem divBlock_isLinearCong_univ {m : ℕ} [NeZero m] {α : Type u} {A : IdemAlg (wnuSig m) α}
    (hw : A.IsSpecialWNUTerm (wnuTerm m)) (z : α) :
    divBlock A A.IsLinearCong Set.univ z = {a | (z, a) ∈ minLinearCong A} := by
  rw [← iInter_isLinearCong_cover_univ hw]
  ext a
  refine ⟨fun h => Set.mem_iInter₂.mpr fun σ ⟨hl, hu⟩ =>
      h.2 σ hl (isDividingCong_univ_of_isLinearCong_cover_univ hw hl hu),
    fun h => ⟨trivial, fun σ hl hd => Set.mem_iInter₂.mp h σ ⟨hl,
      Set.eq_univ_of_forall fun _ => hd.2.1 ⟨trivial, trivial⟩⟩⟩⟩

/-- If a subdirect relation `R` meets a pinned uniform linear/PC multi-dividing box `C ≤_P B`
inside S-free global strong coordinates `B` on which `R ∩ box B` projects onto every `B i`, then
`R ∩ box C` projects onto every `C i`. -/
theorem isSubdirect_inter_multiDividing_typed {sig : AlgSig.{w}} {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg sig (α i)) (ht : ∀ i, (A i).HasTaylorTerm)
    {R : Set (∀ i, α i)} (hR : (pi A).IsSubalg R) (hsd : IsSubdirectPi R)
    {B C : ∀ i, Set (α i)} (hB : ∀ i, (A i).IsGlobalStrongSubalg Set.univ (B i))
    (hb : ∀ i, ∀ a ∈ B i, ∃ t ∈ R, (∀ j, t j ∈ B j) ∧ t i = a)
    (free : ∀ i, (hB i).isSubalg_right.subtypeAlg.IsSFree)
    {P : ∀ i, SetRel (α i) (α i) → Prop} (Q : Prop → Prop)
    (kind : ∀ i σ, P i σ ↔ (A i).IsIrredCong σ ∧ Q ((A i).IsLinearCong σ))
    (hm : ∀ i, (A i).IsMultiDividing (P i) (B i) (C i))
    (pin : ∀ i σ, P i σ → (A i).IsDividingCong σ (B i) →
      ∀ a ∈ C i, ∀ b ∈ C i, (a, b) ∈ σ)
    (hne : ({t : R | ∀ i, t.val i ∈ C i} : Set R).Nonempty) :
    ∀ i, ∀ a ∈ C i, ∃ t ∈ R, (∀ j, t j ∈ C j) ∧ t i = a := by
  let f (i : ι) (t : R) := t.val i
  have sur (i : ι) : Function.Surjective (f i) := fun a =>
    let ⟨t, h, e⟩ := hsd i a; ⟨⟨t, h⟩, e⟩
  have hf (i : ι) : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → R),
      f i (hR.subtypeAlg.op g x) = (A i).op g (f i ∘ x) := fun _ _ => rfl
  have tr := (hasTaylorTerm_pi_of_finite A ht).subtype hR
  have lift := isMultiDividing_inter_subdirectPi A ht hR hsd
    (PR := fun σ => Q (hR.subtypeAlg.IsLinearCong σ)) (fun i σ p => by
      obtain ⟨h, q⟩ := (kind i σ).mp p
      have br := isCongBridge_of_surjHom (f i) (hf i) (sur i) h.1 h.2.1
      have ir := h.preimage_of_surjHom (f i) (hf i) (sur i)
      exact (congrArg Q (propext (isLinearCong_iff_of_isCongBridge tr (ht i) ir h br))).mpr q)
    hB hm hne
  have incl (j : ι) := (isMultiDividing_isGlobalStrongSubalg (ht j) (hB j) (hm j)).subset
  have nb : ({t : R | ∀ j, t.val j ∈ B j} : Set R).Nonempty :=
    let ⟨t, h⟩ := hne; ⟨t, fun j => incl j (h j)⟩
  have gs := isGlobalStrongSubalg_inter_subdirectPi A ht hR hsd
    (B := fun _ => Set.univ) (fun j => .refl (hB j).nonempty_left (isSubalg_univ _)) hB nb
  simp only [Set.mem_univ, implies_true, Set.ofPred_true] at gs
  intro i a ha
  have eq : f i '' {t : R | ∀ j, t.val j ∈ B j} = B i := Set.ext fun b =>
    ⟨fun ⟨t, h, e⟩ => e ▸ show f i t ∈ B i from h i, fun h =>
      let ⟨t, hr, ht', he⟩ := hb i b h; ⟨⟨t, hr⟩, ht', he⟩⟩
  have fr : (gs.isSubalg_right.image (f i) (hf i)).subtypeAlg.IsSFree := by
    have hgo : ∀ (S : Set (α i)) (hS : (A i).IsSubalg S), S = B i → hS.subtypeAlg.IsSFree := by
      rintro _ _ rfl; exact free i
    exact hgo _ _ eq
  have im := isMultiDividing_image_of_surjHom_typed tr (f i) (hf i) (sur i) (P := P i)
    (fun σ h => (kind i σ).trans (and_iff_right h)) gs fr lift
  rw [eq] at im
  obtain ⟨_, z, _, s, hs, he⟩ := im
  obtain ⟨t, ht'⟩ := hne
  have htmem := he.subset (Set.mem_image_of_mem (f i) ht')
  obtain ⟨y, hy, ey⟩ := he.symm.subset (show a ∈ _ from ⟨incl i ha, fun σ hσ =>
    (hs σ hσ).2.1.1.1.trans (htmem.2 σ hσ) (pin i σ (hs σ hσ).1 (hs σ hσ).2 _ (ht' i) a ha)⟩)
  exact ⟨y.val, y.property, hy, ey⟩

end

/-! ### Boundary and non-vacuity witnesses -/

/-- Boundary witness for `divBlock`: when `P` holds for no congruence, `divBlock A P B z = B`. -/
private example {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α) (B : Set α) (z : α) :
    divBlock A (fun _ => False) B z = B :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ hf => hf.elim⟩⟩

/-- Non-vacuity witness for `divBlock`: on the ternary-sum affine algebra over `ZMod 2`,
`divBlock A A.IsLinearCong Set.univ 0 = {0}` is strictly contained in `Set.univ`. -/
private example :
    let A := zmodSumWNUAlg 3 2 (by decide)
    divBlock A A.IsLinearCong Set.univ 0 ⊂ Set.univ := by
  intro A
  have hpl : (isCong_id A).quotAlg.IsPrimeLinearWNU :=
    ⟨by decide, 2, Nat.prime_two, ((isCong_id A).equivOfEqId rfl).symm,
      fun q => (isCong_id A).equivOfEqId_symm_op rfl (wnuOp 3) q⟩
  have hsp : A.IsSpecialWNUTerm (wnuTerm 3) :=
    ⟨⟨by decide, fun a b i j => by
        fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> decide⟩,
     fun a b i => by fin_cases a <;> fin_cases b <;> fin_cases i <;> decide⟩
  rw [divBlock_isLinearCong_univ hsp 0]
  refine Set.ssubset_univ_iff.mpr fun hU => ?_
  have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ minLinearCong A :=
    show (1 : ZMod 2) ∈ {a | ((0 : ZMod 2), a) ∈ minLinearCong A} from
      hU.symm ▸ Set.mem_univ (1 : ZMod 2)
  exact (by decide : (0 : ZMod 2) ≠ 1) (Set.mem_iInter₂.mp h01 SetRel.id ⟨isCong_id A, hpl⟩)

end Cslib.Logic.Polymorphism.IdemAlg
