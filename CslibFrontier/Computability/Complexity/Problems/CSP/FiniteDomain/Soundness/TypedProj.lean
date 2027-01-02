/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Expanded
public import CslibFrontier.Logics.Polymorphism.Rectangularity

import CslibFrontier.Logics.Polymorphism.StrongSubalg
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.DividingBlock

/-!
# Typed Multi-Dividing Projections and Minimal-Linear Fibre Reductions

Internal support module for finite-domain CSP reduction soundness providing type-preserving
multi-dividing projection lemmas (`typed_box_descent` and `minLinear_fibre_reduction`) built on
the universal-algebraic dividing-block API in
`CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.DividingBlock`.

## Main definitions

* `Cslib.Complexity.FinCSP.Hits`
* `Cslib.Complexity.FinCSP.Meets`

## Main results

* `Cslib.Complexity.FinCSP.typed_box_descent`
* `Cslib.Complexity.FinCSP.minLinear_fibre_reduction`
* `Cslib.Complexity.FinCSP.not_hits_of_not_meets_witness`
* `Cslib.Complexity.FinCSP.constraints_length_eq_one_of_not_meets`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

universe u v w

public section

/-- Constraint `c ∈ I.constraints` contains a domain tuple landing in box `D`. -/
@[expose] def Hits {d : ℕ} {I : MultiSortedCSP} (wf : I.WellFormed d)
    (D : Fin I.numVars → Set (Fin d)) (c : MultiConstraint) (hc : c ∈ I.constraints) : Prop :=
  ∃ t ∈ c.domRelSet d I, ∀ i : Fin c.scope.length,
    (t i).val ∈ D ⟨_, (wf.2.2 c hc).1 _ (List.getElem_mem i.isLt)⟩

/-- Every constraint of `I` (including nullary constraints) intersects box `D`. -/
@[expose] def Meets {d : ℕ} {I : MultiSortedCSP} (wf : I.WellFormed d)
    (D : Fin I.numVars → Set (Fin d)) : Prop :=
  ∀ c, ∀ hc : c ∈ I.constraints, Hits wf D c hc

end

private theorem consistent_of_divBlock {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (h1 : I.Is1Consistent d) (hp : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hi hp x).HasTaylorTerm)
    {B C : Fin I.numVars → Set (Fin d)} (hB : IsOneConsistentFamily d I B)
    (gs : ∀ x, (I.domWNUAlg d w hi hp x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ B x})
    (free : ∀ x, (gs x).isSubalg_right.subtypeAlg.IsSFree)
    (P : ∀ x : Fin I.numVars, SetRel (I.domSet d x.val) (I.domSet d x.val) → Prop)
    (Q : Prop → Prop) (kind : ∀ x σ, P x σ ↔ (I.domWNUAlg d w hi hp x).IsIrredCong σ ∧
      Q ((I.domWNUAlg d w hi hp x).IsLinearCong σ))
    (z : ∀ x : Fin I.numVars, I.domSet d x.val) (hz : ∀ x, (z x).val ∈ B x)
    (sub : ∀ x, C x ⊆ I.domSet d x.val)
    (he : ∀ x, {a : I.domSet d x.val | a.val ∈ C x} =
      divBlock (I.domWNUAlg d w hi hp x) (P x) {a | a.val ∈ B x} (z x))
    (meet : Meets wf C) : IsGlobalStrongReduction I w hi hp C := by
  let A := I.domWNUAlg d w hi hp
  let D (x : Fin I.numVars) := {a : I.domSet d x.val | a.val ∈ C x}
  have spec x := divBlock_spec (P x) (gs x).isSubalg_right (show z x ∈ _ from hz x)
  have hm x : (A x).IsMultiDividing (P x) {a | a.val ∈ B x} (D x) := by
    unfold D; rw [he]; exact (spec x).1
  have loc : I.isLocallyNonempty = true := (I.isLocallyNonempty_iff wf).mpr
    ⟨fun x => ⟨_, (z x).property⟩, fun c hc => let ⟨t, h, _⟩ := meet c hc; ⟨_, h⟩⟩
  have fixed := (arcRound_eq_self_iff_isOneConsistent wf loc hB.1 hB.2.1).mpr hB
  have ne (x) : (C x).Nonempty := ⟨_, (he x).symm.subset (spec x).2.1⟩
  refine ⟨(arcRound_eq_self_iff_isOneConsistent wf loc ne sub).mp ?_, fun x =>
    (gs x).trans (isMultiDividing_isGlobalStrongSubalg (ht x) (gs x) (hm x))⟩
  refine funext fun x => Set.Subset.antisymm (Set.inter_subset_left.trans Set.inter_subset_left) ?_
  intro a ha
  refine ⟨⟨ha, sub x ha⟩, fun c hc i ei => ?_⟩
  let v (j : Fin c.scope.length) : Fin I.numVars :=
    ⟨_, (wf.2.2 c hc).1 _ (List.getElem_mem j.isLt)⟩
  have e : v i = x := Fin.ext ei
  subst x
  have hr : (pi fun j => A (v j)).IsSubalg (c.domRelSet d I) := by
    rintro n ⟨hn⟩ u hu; subst n; exact hp.2 c hc (fun l j => (u l j).val) hu
  have sd : IsSubdirectPi (c.domRelSet d I) := fun j b =>
    let ⟨t, h, e'⟩ := h1.2 c hc j b.val b.property
    ⟨fun k => ⟨t k, (h1.1 c hc t h).1 k⟩, h, Subtype.ext e'⟩
  obtain ⟨t, h, ht'⟩ := meet c hc
  have r := isSubdirect_inter_multiDividing_typed (fun j => A (v j)) (fun j => ht (v j)) hr sd
    (fun j => gs (v j))
    (fun j b hb => by
      have hb' : b.val ∈ arcRound d I B (v j) := fixed.symm ▸ (show b.val ∈ B (v j) from hb)
      obtain ⟨u, hu, eu, hd, _⟩ := hb'.2 c hc j rfl
      exact ⟨fun k => ⟨u k, (hd k).1⟩, hu, fun k => (hd k).2.choose_spec, Subtype.ext eu⟩)
    (fun j => free (v j)) (P := fun j => P (v j)) (C := fun j => D (v j))
    Q (fun j => kind (v j)) (fun j => hm (v j)) (fun j σ p d' a' ha' b' hb' =>
      (spec (v j)).2.2 σ p d' a' ((he _).subset ha') b' ((he _).subset hb')) ⟨⟨t, h⟩, ht'⟩
  obtain ⟨u, hu, hd, heq⟩ := r i ⟨a, sub (v i) ha⟩ ha
  exact ⟨fun j => (u j).val, hu, congrArg Subtype.val heq,
    fun j => ⟨(u j).property, (v j).isLt, hd j⟩, (h1.1 c hc _ hu).2⟩

public section

/-- Given a dividing congruence `σ` on `B y` and an anchor assignment `s` inside an S-free global
strong reduction `B`, construct a strictly smaller uniform linear or PC multi-dividing box `C ⊆ B`
containing `s` that either misses some constraint or is again a global strong reduction. -/
theorem typed_box_descent {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (h1 : I.Is1Consistent d) (hp : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hi hp x).HasTaylorTerm)
    {B : Fin I.numVars → Set (Fin d)} (hB : IsGlobalStrongReduction I w hi hp B)
    (free : ∀ x, (hB.2 x).isSubalg_right.subtypeAlg.IsSFree)
    (s : Fin I.numVars → Fin d) (hs : ∀ x, s x ∈ B x)
    (y : Fin I.numVars) {σ : SetRel (I.domSet d y.val) (I.domSet d y.val)}
    (div : (I.domWNUAlg d w hi hp y).IsDividingCong σ {a | a.val ∈ B y}) :
    let A := I.domWNUAlg d w hi hp
    ∃ (isLin : Bool) (C : Fin I.numVars → Set (Fin d)),
      (∀ x, s x ∈ C x ∧ C x ⊆ B x) ∧
      totalBoxCard C < totalBoxCard B ∧
      (∀ x, (A x).IsMultiDividing (if isLin then (A x).IsLinearCong else (A x).IsPCCong)
        {a | a.val ∈ B x} {a | a.val ∈ C x}) ∧
      (¬ Meets wf C ∨ IsGlobalStrongReduction I w hi hp C) := by
  classical
  intro A
  let isLin : Bool := decide ((A y).IsLinearCong σ)
  let P := fun x => if isLin then (A x).IsLinearCong else (A x).IsPCCong
  let Q := if isLin then @id Prop else Not
  have kind (x τ) : P x τ ↔ (A x).IsIrredCong τ ∧ Q ((A x).IsLinearCong τ) := by
    by_cases l : (A y).IsLinearCong σ
    · simp only [isLin, decide_eq_true l, P, Q, ↓reduceIte, id_eq]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    · simp only [isLin, decide_eq_false l, Bool.false_eq_true, P, Q, ↓reduceIte]; rfl
  have p : P y σ := by
    by_cases l : (A y).IsLinearCong σ
    · simpa only [isLin, decide_eq_true l, P, ↓reduceIte] using l
    · simpa only [isLin, decide_eq_false l, Bool.false_eq_true, P, ↓reduceIte] using ⟨div.1, l⟩
  let D (x : Fin I.numVars) := {a : I.domSet d x.val | a.val ∈ B x}
  let z (x : Fin I.numVars) : I.domSet d x.val := ⟨s x, hB.1.2.1 x (hs x)⟩
  let C (x) := Subtype.val '' divBlock (A x) (P x) (D x) (z x)
  have spec x := divBlock_spec (P x) (hB.2 x).isSubalg_right (show z x ∈ D x from hs x)
  have eq (x) : {a : I.domSet d x.val | a.val ∈ C x} = divBlock (A x) (P x) (D x) (z x) :=
    Set.preimage_image_eq _ Subtype.val_injective
  have incl (x) : C x ⊆ B x := fun _ ⟨a, ha, e⟩ => e ▸ show a.val ∈ B x from ha.1
  have lt : C y ⊂ B y := ⟨incl y, fun h => (divBlock_strict p div (z y)).2 fun a ha =>
    (eq y).subset (show a.val ∈ C y from h ha)⟩
  refine ⟨isLin, C, fun x => ⟨⟨z x, (spec x).2.1, rfl⟩, incl x⟩,
    Finset.sum_lt_sum (fun x _ => Set.ncard_le_ncard (incl x) (Set.toFinite _))
      ⟨y, Finset.mem_univ y, Set.ncard_lt_ncard lt (Set.toFinite _)⟩,
    fun x => by rw [eq]; exact (spec x).1,
    or_iff_not_imp_left.mpr fun h => consistent_of_divBlock hi wf h1 hp ht hB.1 hB.2 free P Q kind
      z hs (fun x => (incl x).trans (hB.1.2.1 x)) eq (not_not.mp h)⟩

/-- Any minimal-linear quotient fibre `q` either misses some constraint of `I` or defines a
1-consistent global strong reduction of `I`. -/
theorem minLinear_fibre_reduction {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hi : ∀ a, w (fun _ => a) = a)
    (wf : I.WellFormed d) (h1 : I.Is1Consistent d) (hp : I.HasPolymorphism d w)
    (hw : ∀ x, (I.domWNUAlg d w hi hp x).IsSpecialWNUTerm (wnuTerm m))
    (hb : ∀ x, (I.domWNUAlg d w hi hp x).IsBinAbsFree)
    (q : ∀ x, Quotient (isCong_minLinearCong (I.domWNUAlg d w hi hp x)).setoid) :
    let C := fun x : Fin I.numVars => {a | ∃ ha : a ∈ I.domSet d x.val,
      Quotient.mk (isCong_minLinearCong (I.domWNUAlg d w hi hp x)).setoid ⟨a, ha⟩ = q x}
    ¬ Meets wf C ∨ IsGlobalStrongReduction I w hi hp C := by
  intro C
  by_cases meet : Meets wf C
  · right
    let A := I.domWNUAlg d w hi hp
    let z (x : Fin I.numVars) := (q x).out
    have loc : I.isLocallyNonempty = true := (I.isLocallyNonempty_iff wf).mpr
      ⟨fun x => ⟨_, (z x).property⟩, fun c h => let ⟨_, ht, _⟩ := meet c h; ⟨_, ht⟩⟩
    let B := fun x : Fin I.numVars => I.domSet d x.val
    have un (x) : {a : I.domSet d x.val | a.val ∈ B x} = Set.univ :=
      Set.eq_univ_of_forall fun a => a.property
    have gs (x) : (A x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ B x} := by
      rw [un]; exact .refl ⟨z x, trivial⟩ (isSubalg_univ _)
    have free (x) : (gs x).isSubalg_right.subtypeAlg.IsSFree := by
      let f (a : I.domSet d x.val) : {a : I.domSet d x.val | a.val ∈ B x} := ⟨a, a.property⟩
      have ba : (gs x).isSubalg_right.subtypeAlg.IsBinAbsFree :=
        (hb x).of_surjHom f (fun _ _ => rfl) (fun a => ⟨a.val, rfl⟩)
      exact fun D hn ne h => ba D hn ne h.1
    refine consistent_of_divBlock hi wf h1 hp (fun x => (hw x).hasTaylorTerm)
      (isOneConsistentFamily_top wf loc h1) gs free
      (fun x => (A x).IsLinearCong) id (fun _ _ => ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩)
      z (fun x => (z x).property) (fun _ _ h => h.choose) ?_ meet
    intro x
    change _ = divBlock (A x) _ {a | a.val ∈ B x} (z x)
    rw [un, divBlock_isLinearCong_univ (hw x)]
    ext a
    have e : Quotient.mk (isCong_minLinearCong (A x)).setoid (z x) = q x := Quotient.out_eq _
    exact ⟨fun ⟨_, h⟩ => Quotient.exact (e.trans h.symm),
      fun h => ⟨a.property, (Quotient.sound h).symm.trans e⟩⟩
  · exact Or.inl meet

/-- If `C` fails `Meets wf C` and `s ∈ box C` satisfies all constraints except `k`, then `C` misses
constraint `k`. -/
theorem not_hits_of_not_meets_witness {d : ℕ} {I : MultiSortedCSP} {wf : I.WellFormed d}
    {C : Fin I.numVars → Set (Fin d)} (miss : ¬ Meets wf C)
    {k : Fin I.constraints.length} {s : Fin I.numVars → Fin d}
    (hs : ∀ x, s x ∈ C x) (hd : ∀ x, s x ∈ I.domSet d x.val)
    (rest : ∀ j : Fin I.constraints.length, j ≠ k →
      (fun i : Fin I.constraints[j].scope.length =>
        s ⟨_, (wf.2.2 _ (List.getElem_mem j.isLt)).1 _ (List.getElem_mem i.isLt)⟩) ∈
        I.constraints[j].relSet d) :
    ¬ Hits wf C I.constraints[k.val] (List.getElem_mem k.isLt) := by
  intro hit
  apply miss
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  by_cases e : (⟨j, hj⟩ : Fin I.constraints.length) = k
  · subst k; exact hit
  · let v (i : Fin I.constraints[j].scope.length) : Fin I.numVars :=
      ⟨_, (wf.2.2 _ hc).1 _ (List.getElem_mem i.isLt)⟩
    exact ⟨fun i => ⟨s (v i), hd _⟩, rest ⟨j, hj⟩ e, fun i => hs (v i)⟩

/-- In a crucial box `C`, failing `Meets wf C` forces `I` to contain exactly one constraint. -/
theorem constraints_length_eq_one_of_not_meets {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hi : ∀ a, w (fun _ => a) = a}
    {wf : I.WellFormed d} {hp : I.HasPolymorphism d w}
    {C : Fin I.numVars → Set (Fin d)} (miss : ¬ Meets wf C)
    (cr : I.IsCrucialFor d w hi wf hp {s | ∀ x, s x ∈ C x}) :
    I.constraints.length = 1 := by
  have wit (k : Fin I.constraints.length) :=
    let cover := (cr.2 k).2.1.2.1.uniqueCover_spec
    (cr.2 k).2.2 _ cover.1 cover.2.1
  have eq (i j : Fin I.constraints.length) : i = j := by
    by_contra ne
    have wj := wit j
    let s := wj.choose
    have hs : ∀ x, s x ∈ C x := wj.choose_spec.1
    have hd : ∀ x, s x ∈ I.domSet d x.val := wj.choose_spec.2.choose
    let v (l : Fin I.constraints[i].scope.length) : Fin I.numVars :=
      ⟨_, (wf.2.2 _ (List.getElem_mem i.isLt)).1 _ (List.getElem_mem l.isLt)⟩
    have wi := wit i
    exact not_hits_of_not_meets_witness miss (k := i) (s := wi.choose) wi.choose_spec.1
      wi.choose_spec.2.choose wi.choose_spec.2.choose_spec.1
      ⟨fun l => ⟨s (v l), hd _⟩, wj.choose_spec.2.choose_spec.1 i ne, fun l => hs (v l)⟩
  have pos : I.constraints.length ≠ 0 := fun hz => miss fun c hc =>
    False.elim (by rw [List.length_eq_zero_iff.mp hz] at hc; exact (List.not_mem_nil hc).elim)
  by_contra h
  exact Nat.zero_ne_one (congrArg Fin.val (eq ⟨0, by omega⟩ ⟨1, by omega⟩))

end

end Cslib.Complexity.FinCSP
