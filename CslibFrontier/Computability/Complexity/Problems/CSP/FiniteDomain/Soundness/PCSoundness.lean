/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.MainInduction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Omega
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover

/-!
# Soundness of Polynomially Complete Congruence-Quotient Reductions

Internal support module for finite-domain CSP reduction soundness
(`soundness_pc_quotient_of_ne_univ`): on a well-formed, cycle-consistent, irreducible special-WNU
instance `I` whose domain algebra at `x₀` is binary-absorption-free and central-free, restricting
`x₀` to any equivalence class of a proper polynomially complete congruence quotient `σ` preserves
satisfiability. The proof selects an
inclusion-maximal feasible quotient-class set `ℬ_max` over 1-consistent, `w`-invariant instances
carrying both `IsExpandedCovering` and `HasWeakCovering` into `I`, applies `zhuk_strong_induction`
to a crucial weakening in a missed class's arc-consistency closure, and refutes both branch `(1b)`
(via `exists_bridge_of_subdirect_step`) and branch `(1c)` (via `subdirect_pc_addCommGroup_eq_univ`
on `(D_{x₀} / σ) × ZMod p`).

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.soundness_pc_quotient_of_ne_univ`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

universe u w

/-- Branch `(1b)` contradiction for `soundness_pc_quotient_of_ne_univ`: specializes
`no_pc_box_linear_weakening` to the full-domain box and the PC step `G <_{PC(σ)} D_{x₀}`. -/
theorem pc_soundness_branch_1b {d m : ℕ} [NeZero m] {I J J' : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpolyI : I.HasPolymorphism d w)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d) (hpolyJ : J.HasPolymorphism d w)
    (heJ : IsExpandedCovering d J I S)
    (hwfJ' : J'.WellFormed d) (h1J' : J'.Is1Consistent d) (hpolyJ' : J'.HasPolymorphism d w)
    (hweak : J'.IsWeakeningOf d J)
    (htJ' : ∀ x, (J'.domWNUAlg d w hw_idem hpolyJ' x).HasTaylorTerm)
    (x₀ : Fin I.numVars) {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (G : Set (Fin d)) (hGsub : G ⊆ I.domSet d x₀.val)
    (hGpc : (I.domWNUAlg d w hw_idem hpolyI x₀).IsPCCong σ)
    (hGdiv : (I.domWNUAlg d w hw_idem hpolyI x₀).IsDividingStep σ Set.univ {a | a.val ∈ G}) :
    let D_top := fun v : Fin J.numVars =>
      Function.update (fun y => I.domSet d y.val) x₀ G (S v)
    let D_bot := arcConsistentClosure d J D_top
    IsOneConsistentFamily d J D_bot →
    (J'.solutionSet d).Nonempty →
    J'.IsCrucialFor d w hw_idem hwfJ' hpolyJ' {τ | ∀ v, τ v ∈ D_bot (v.cast hweak.1)} →
    IsSubdirectSolutionSet d J' →
    IsConnectedLinearType J' w hw_idem hwfJ' hpolyJ' → False := by
  intro D_top D_bot hDbot hsolJ' hcr hsd hconn
  let D := fun x : Fin J.numVars => J.domSet d x.val
  have top := isOneConsistentFamily_top hwfJ
    (isLocallyNonempty_of_isOneConsistentFamily hwfJ hDbot) h1J
  have hD : IsGlobalStrongReduction J w hw_idem hpolyJ D := by
    refine ⟨top, fun x => ?_⟩
    rw [show {a : J.domSet d x.val | a.val ∈ D x} = Set.univ from
      Set.eq_univ_of_forall fun a => a.property]
    obtain ⟨a, ha⟩ := top.1 x
    exact .refl ⟨⟨a, ha⟩, trivial⟩ (isSubalg_univ _)
  have unchanged (x) (e : S x ≠ x₀) : D x = D_top x :=
    (heJ.1 x).trans (Function.update_of_ne e G (fun y => I.domSet d y.val)).symm
  refine no_pc_box_linear_weakening hw_idem hwfJ h1J hpolyJ hwfJ' h1J' hpolyJ' hweak htJ'
    (D_top := D_top) hD ?_ ?_ ?_ hDbot hcr hsd hconn
  · intro x
    by_cases e : S x = x₀
    · simpa only [D_top, D, heJ.1 x, e, Function.update_self] using hGsub
    exact (unchanged x e).symm.subset
  · intro x diff
    have e := Classical.byContradiction (fun h => diff (unchanged x h))
    have eq := (heJ.1 x).trans (congrArg (I.domSet d ·.val) e)
    have st := domWNUAlg_prop_of_domEq (hpolyI := hpolyI) (hpolyJ := hpolyJ) hw_idem eq
      (fun _ A => ∃ ξ, A.IsTypedStrongStep .pc ξ Set.univ {a | a.val ∈ G})
      ⟨σ, isTypedStrongStep_pc_of_isDividingStep hGpc hGdiv⟩
    rw [show {a : J.domSet d x.val | a.val ∈ D x} = Set.univ from
      Set.eq_univ_of_forall fun a => a.property]
    simpa only [D_top, e, Function.update_self] using st
  obtain ⟨t, ht⟩ := hsolJ'
  exact ⟨t, ht, fun v => ((MultiSortedCSP.isWeakeningOf_spec hweak).1 v.val).subset (ht.1 v)⟩

/-- Replace all copies of a duplicate-free constraint `cK₀ ∈ K₀.constraints` by a materialized
constraint `cK₀'` whose domain relation is a `w`-invariant superset `R_K₀ ⊇ cK₀.domRelSet d K₀`,
preserving well-formedness, 1-consistency, polymorphism invariance, and expanded/weak coverings. -/
theorem exists_replace_copy_enlarged {d m : ℕ} [NeZero m] {I K₀ : MultiSortedCSP}
    {SK : Fin K₀.numVars → Fin I.numVars} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfK₀ : K₀.WellFormed d) (h1K₀ : K₀.Is1Consistent d) (hpolyK₀ : K₀.HasPolymorphism d w)
    (heK₀ : IsExpandedCovering d K₀ I SK) (hwK₀ : HasWeakCovering d K₀ I SK)
    (cK₀ : MultiConstraint) (hcK₀ : cK₀ ∈ K₀.constraints) (hnodup : cK₀.scope.Nodup)
    (R_K₀ : Set (∀ i : Fin cK₀.scope.length, K₀.domSet d cK₀.scope[i.val]))
    (hR_sub : (IdemAlg.pi (cK₀.scopeAlg d K₀ w hw_idem hpolyK₀ (hwfK₀.2.2 cK₀ hcK₀).1)).IsSubalg
      R_K₀)
    (hsub_R : cK₀.domRelSet d K₀ ⊆ R_K₀) :
    let isCopy (c' : MultiConstraint) : Prop :=
      ∃ h : c'.scope = cK₀.scope, ∀ t : Fin cK₀.scope.length → Fin d,
        (fun i => t (i.cast (congrArg List.length h))) ∈ c'.relSet d ↔ t ∈ cK₀.relSet d
    ∃ (tsK₀ : List (List ℕ)) (cs' : List MultiConstraint),
      let cK₀' : MultiConstraint := ⟨cK₀.scope, tsK₀⟩
      let K' : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, cs'⟩
      cK₀' ∈ K'.constraints ∧
      (∀ t : Fin cK₀.scope.length → Fin d,
        t ∈ cK₀'.relSet d ↔
          ∃ ht : ∀ i, t i ∈ K₀.domSet d cK₀.scope[i.val], (fun i => ⟨t i, ht i⟩) ∈ R_K₀) ∧
      K'.WellFormed d ∧ K'.Is1Consistent d ∧ K'.HasPolymorphism d w ∧
      IsExpandedCovering d K' I SK ∧ HasWeakCovering d K' I SK ∧
      K₀.solutionSet d ⊆ K'.solutionSet d ∧
      (∀ τ ∈ K'.solutionSet d,
        (fun i : Fin cK₀.scope.length =>
          τ ⟨cK₀.scope[i.val], (hwfK₀.2.2 cK₀ hcK₀).1 _ (List.getElem_mem i.isLt)⟩) ∈
          cK₀.relSet d →
        τ ∈ K₀.solutionSet d) ∧
      (∀ τ : Fin K₀.numVars → Fin d,
        (∀ z, τ z ∈ K₀.domSet d z.val) →
        (fun i : Fin cK₀.scope.length =>
          τ ⟨cK₀.scope[i.val], (hwfK₀.2.2 cK₀ hcK₀).1 _ (List.getElem_mem i.isLt)⟩) ∈
          cK₀'.relSet d →
        (∀ c' ∈ K₀.constraints, ¬isCopy c' →
          ∃ h : ∀ i : Fin c'.scope.length, c'.scope[i.val] < K₀.numVars,
            (fun i => τ ⟨c'.scope[i.val], h i⟩) ∈ c'.relSet d) →
        τ ∈ K'.solutionSet d) := by
  classical
  have hscK₀ := (hwfK₀.2.2 cK₀ hcK₀).1
  have hscK₀_i (i : Fin cK₀.scope.length) : cK₀.scope[i.val] < K₀.numVars :=
    hscK₀ _ (List.getElem_mem i.isLt)
  let cK₀' : MultiConstraint := materializeConstraint d K₀ cK₀.scope R_K₀
  have hmat := materializeConstraint_spec (I := K₀) R_K₀
  have hwf_cK₀' : cK₀'.WellFormed d K₀.numVars := hmat.2.2 hscK₀
  have hrel_cK₀' := hmat.1
  let tsK₀ := cK₀'.tuples
  have hsub_rel : cK₀.relSet d ⊆ cK₀'.relSet d := fun t ht =>
    (hrel_cK₀' t).mpr ⟨(h1K₀.1 cK₀ hcK₀ t ht).1, hsub_R ht⟩
  let isCopy (c' : MultiConstraint) : Prop :=
    ∃ h : c'.scope = cK₀.scope, ∀ t : Fin cK₀.scope.length → Fin d,
      (fun i => t (i.cast (congrArg List.length h))) ∈ c'.relSet d ↔ t ∈ cK₀.relSet d
  let cs' := K₀.constraints.map fun c' => if isCopy c' then cK₀' else c'
  let K' : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, cs'⟩
  have hsplit {Q : MultiConstraint → Prop} (hK₀ : ∀ c' ∈ K₀.constraints, Q c')
      (hnew : Q cK₀') : ∀ c' ∈ K'.constraints, Q c' := fun _ hc' => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    split_ifs <;> [exact hnew; exact hK₀ c₀ hc₀]
  refine ⟨tsK₀, cs',
    List.mem_map.mpr ⟨cK₀, hcK₀, ite_eq_left ⟨rfl, fun _ => Iff.rfl⟩⟩, hrel_cK₀',
    ⟨hwfK₀.1, hwfK₀.2.1, hsplit hwfK₀.2.2 hwf_cK₀'⟩,
    ⟨hsplit h1K₀.1 fun t ht => ⟨((hrel_cK₀' t).mp ht).1, fun j₁ j₂ hj =>
        congrArg t (List.nodup_iff_injective_getElem.mp hnodup hj)⟩,
     hsplit h1K₀.2 fun j a ha =>
        let ⟨t, ht, htj⟩ := h1K₀.2 cK₀ hcK₀ j a ha
        ⟨t, hsub_rel ht, htj⟩⟩,
    ⟨hpolyK₀.1, hsplit hpolyK₀.2 fun xs hxs => (hrel_cK₀' _).mpr
      ⟨fun i => hpolyK₀.1 _ (hscK₀_i i) _ fun k => ((hrel_cK₀' (xs k)).mp (hxs k)).1 i,
        hR_sub.op_mem (wnuOp m) _ fun k => ((hrel_cK₀' (xs k)).mp (hxs k)).2⟩⟩,
    ⟨heK₀.1, hsplit heK₀.2 (by
      rcases heK₀.2 cK₀ hcK₀ with ⟨h, hinj, b, hb, g, hg, hr⟩ | ⟨h, z, hz, hr⟩
      · exact Or.inl ⟨h, hinj, b, hb, g, hg, fun t ht => hsub_rel (hr t ht)⟩
      · exact Or.inr ⟨h, z, hz, fun a ha => hsub_rel (hr a ha)⟩)⟩,
    ⟨hwK₀.1, hsplit hwK₀.2 (by
      obtain ⟨b, hb, g, hg, hr⟩ := hwK₀.2 cK₀ hcK₀
      exact ⟨b, hb, g, hg, fun t ht => hsub_rel (hr t ht)⟩)⟩,
    fun τ hτ => ⟨hτ.1, hsplit hτ.2 ⟨hscK₀_i, hsub_rel (hτ.2 cK₀ hcK₀).2⟩⟩,
    fun τ hτ hsat => ⟨hτ.1, fun c' hc' => by
      by_cases hcp : isCopy c'
      · obtain ⟨h_sc, h_rel⟩ := hcp
        refine ⟨fun i => (hwfK₀.2.2 c' hc').1 _ (List.getElem_mem i.isLt), ?_⟩
        cases c' with | mk s₁ t₁ =>
        dsimp only at h_sc h_rel ⊢
        subst s₁
        exact (h_rel _).mpr hsat
      · exact hτ.2 c' (List.mem_map.mpr ⟨c', hc', ite_eq_right hcp⟩)⟩,
    fun τ hdom hsat hrest => ⟨hdom, fun _ hc' => by
      obtain ⟨c', hc'mem, rfl⟩ := List.mem_map.mp hc'
      by_cases hcp : isCopy c'
      · rw [ite_eq_left hcp]
        exact ⟨hscK₀_i, hsat⟩
      · rw [ite_eq_right hcp]
        exact hrest c' hc'mem hcp⟩⟩

/-- Lift a `w`-invariant enlargement `R' ⊇ Θ.constraints[l].domRelSet d Θ` of a duplicate-free
constraint `l` of `Θ` across an injective embedding `ιΘ : Θ → K₀` by enlarging every copy of its
image constraint `cK₀ ∈ K₀.constraints`. -/
theorem exists_enlarged_bot_attachment {d m : ℕ} [NeZero m] {I Θ K₀ : MultiSortedCSP}
    {SK : Fin K₀.numVars → Fin I.numVars} {ιΘ : Fin Θ.numVars → Fin K₀.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfΘ : Θ.WellFormed d) (hpolyΘ : Θ.HasPolymorphism d w)
    (hwfK₀ : K₀.WellFormed d) (h1K₀ : K₀.Is1Consistent d) (hpolyK₀ : K₀.HasPolymorphism d w)
    (heK₀ : IsExpandedCovering d K₀ I SK) (hwK₀ : HasWeakCovering d K₀ I SK)
    (hinjΘ : Function.Injective ιΘ)
    (hdomΘK : ∀ y : Fin Θ.numVars, K₀.domSet d (ιΘ y).val = Θ.domSet d y.val)
    (l : Fin Θ.constraints.length) (hnodup : Θ.constraints[l].scope.Nodup)
    (cK₀ : MultiConstraint) (hcK₀ : cK₀ ∈ K₀.constraints)
    (hlen : cK₀.scope.length = Θ.constraints[l].scope.length)
    (hsc_eq : ∀ i : Fin Θ.constraints[l].scope.length,
      cK₀.scope[(i.cast hlen.symm).val] =
        (ιΘ ⟨Θ.constraints[l].scope[i.val],
          (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 _ (List.getElem_mem i.isLt)⟩).val)
    (hrelK₀ : ∀ t : Fin Θ.constraints[l].scope.length → Fin d,
      t ∈ Θ.constraints[l].relSet d ↔ (fun i : Fin cK₀.scope.length => t (i.cast hlen)) ∈
        cK₀.relSet d)
    (R' : Set (∀ i : Fin Θ.constraints[l].scope.length, Θ.domSet d Θ.constraints[l].scope[i.val]))
    (hR'sub : (IdemAlg.pi (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1)).IsSubalg R')
    (hRR' : Θ.constraints[l].domRelSet d Θ ⊆ R') :
    let c := Θ.constraints[l]
    let hcΘ := (hwfΘ.2.2 c (List.getElem_mem l.isLt)).1
    let scVar (i : Fin c.scope.length) : Fin Θ.numVars :=
      ⟨c.scope[i.val], hcΘ _ (List.getElem_mem i.isLt)⟩
    let isCopy (c' : MultiConstraint) : Prop :=
      ∃ h : c'.scope = cK₀.scope, ∀ t : Fin cK₀.scope.length → Fin d,
        (fun i => t (i.cast (congrArg List.length h))) ∈ c'.relSet d ↔ t ∈ cK₀.relSet d
    ∃ cs' : List MultiConstraint,
      let K' : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, cs'⟩
      K'.WellFormed d ∧ K'.Is1Consistent d ∧ K'.HasPolymorphism d w ∧
      IsExpandedCovering d K' I SK ∧ HasWeakCovering d K' I SK ∧
      K₀.solutionSet d ⊆ K'.solutionSet d ∧
      (∀ τ ∈ K'.solutionSet d,
        ∃ hdom : ∀ i, τ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val],
          (fun i => ⟨τ (ιΘ (scVar i)), hdom i⟩) ∈ R') ∧
      (∀ τ ∈ K'.solutionSet d,
        (∀ hdom : ∀ i, τ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val],
          (fun i => ⟨τ (ιΘ (scVar i)), hdom i⟩) ∈ c.domRelSet d Θ) →
        τ ∈ K₀.solutionSet d) ∧
      (∀ τ : Fin K₀.numVars → Fin d,
        (∀ z, τ z ∈ K₀.domSet d z.val) →
        (∃ hdom : ∀ i, τ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val],
          (fun i => ⟨τ (ιΘ (scVar i)), hdom i⟩) ∈ R') →
        (∀ c' ∈ K₀.constraints, ¬isCopy c' →
          ∃ h : ∀ i : Fin c'.scope.length, c'.scope[i.val] < K₀.numVars,
            (fun i => τ ⟨c'.scope[i.val], h i⟩) ∈ c'.relSet d) →
        τ ∈ K'.solutionSet d) := by
  intro c hcΘ scVar isCopy
  have hscK₀_i (i : Fin cK₀.scope.length) := (hwfK₀.2.2 cK₀ hcK₀).1 _ (List.getElem_mem i.isLt)
  have hτ_eq (τ : Fin K₀.numVars → Fin d) (i : Fin c.scope.length) :
      τ ⟨cK₀.scope[(i.cast hlen.symm).val], hscK₀_i (i.cast hlen.symm)⟩ = τ (ιΘ (scVar i)) :=
    congrArg τ (Fin.ext (hsc_eq i))
  have hnodup_K₀ : cK₀.scope.Nodup := List.nodup_iff_injective_getElem.mpr fun i j hij =>
    Fin.ext <| congrArg (Fin.val : Fin c.scope.length → ℕ) <|
      List.nodup_iff_injective_getElem.mp hnodup <| congrArg Fin.val <| hinjΘ <| Fin.ext <|
        (hsc_eq (i.cast hlen)).symm.trans (hij.trans (hsc_eq (j.cast hlen)))
  let R_K₀ : Set (∀ i : Fin cK₀.scope.length, K₀.domSet d cK₀.scope[i.val]) :=
    {t | (fun i : Fin c.scope.length => ⟨(t (i.cast hlen.symm)).val,
      (hdomΘK (scVar i)).subset (hsc_eq i ▸ (t (i.cast hlen.symm)).property)⟩) ∈ R'}
  obtain ⟨tsK₀, cs', hcK₀'_mem, hrel_cK₀', hwfK', h1K', hpolyK', heK', hwK', hK₀_sub, hK'_to_K₀,
    hmem_K'⟩ := exists_replace_copy_enlarged hw_idem hwfK₀ h1K₀ hpolyK₀ heK₀ hwK₀ cK₀ hcK₀
      hnodup_K₀ R_K₀
      (fun {n} g xs hxs => match n, g, xs, hxs with
        | _, ⟨rfl⟩, xs, hxs => hR'sub.op_mem (wnuOp m) (fun k i => ⟨(xs k (i.cast hlen.symm)).val,
            (hdomΘK (scVar i)).subset (hsc_eq i ▸ (xs k (i.cast hlen.symm)).property)⟩) hxs)
      (fun t ht => hRR' ((hrelK₀ (fun i => (t (i.cast hlen.symm)).val)).mpr ht))
  refine ⟨cs', hwfK', h1K', hpolyK', heK', hwK', hK₀_sub, fun τ hτ => ?_,
    fun τ hτ hsat => ?_, fun τ hdom ⟨hdomΘ, hR'⟩ hrest => ?_⟩
  · obtain ⟨hdomK, hR'⟩ := (hrel_cK₀' _).mp (hτ.2 _ hcK₀'_mem).2
    have hdomΘ (i : Fin c.scope.length) : τ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val] :=
      hτ_eq τ i ▸ ((congrArg (K₀.domSet d) (hsc_eq i)).trans (hdomΘK (scVar i))).subset
        (hdomK (i.cast hlen.symm))
    have ht_eq : (fun i : Fin c.scope.length =>
        (⟨τ ⟨cK₀.scope[(i.cast hlen.symm).val], (hτ.2 _ hcK₀'_mem).1 (i.cast hlen.symm)⟩,
          ((congrArg (K₀.domSet d) (hsc_eq i)).trans (hdomΘK (scVar i))).subset
            (hdomK (i.cast hlen.symm))⟩ :
          Θ.domSet d c.scope[i.val])) = fun i => ⟨τ (ιΘ (scVar i)), hdomΘ i⟩ :=
      funext fun i => Subtype.ext (hτ_eq τ i)
    exact ⟨hdomΘ, ht_eq ▸ hR'⟩
  · have hdomΘ (i : Fin c.scope.length) : τ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val] :=
      (hdomΘK (scVar i)).subset (hτ.1 (ιΘ (scVar i)))
    exact hK'_to_K₀ τ hτ ((funext fun i => hτ_eq τ (i.cast hlen) :
      (fun i : Fin cK₀.scope.length => τ ⟨cK₀.scope[i.val], hscK₀_i i⟩) =
        fun i => τ (ιΘ (scVar (i.cast hlen)))).symm ▸
      (hrelK₀ (fun i => τ (ιΘ (scVar i)))).mp (hsat hdomΘ))
  · refine hmem_K' τ hdom
      ((hrel_cK₀' _).mpr ⟨fun i => hdom ⟨cK₀.scope[i.val], hscK₀_i i⟩, ?_⟩) hrest
    have ht_eq : (fun i : Fin c.scope.length =>
        (⟨τ (ιΘ (scVar i)), hdomΘ i⟩ : Θ.domSet d c.scope[i.val])) =
        fun i => ⟨τ ⟨cK₀.scope[(i.cast hlen.symm).val], hscK₀_i (i.cast hlen.symm)⟩,
          ((congrArg (K₀.domSet d) (hsc_eq i)).trans (hdomΘK (scVar i))).subset
            (hdom ⟨cK₀.scope[(i.cast hlen.symm).val], hscK₀_i (i.cast hlen.symm)⟩)⟩ :=
      funext fun i => Subtype.ext (hτ_eq τ i).symm
    change (fun i : Fin Θ.constraints[l].scope.length => _) ∈ R'
    exact ht_eq ▸ hR'

/-- Branch `(1c)` subalgebra and witness assembly on the enlarged blocking attachment `K'`: given
`R_P ⊆ (D_{x₀}/σ) × ZMod p` induced by `K'`, shows `R_P` is a subalgebra of
`hσ.quotAlg × ZMod p` and hits `(q, 0)` whenever `J` hits `cls q`. -/
theorem pc_branch_1c_RP_props {d m p : ℕ} [NeZero m] {I J Θ K₀ : MultiSortedCSP}
    (cs' : List MultiConstraint)
    {S : Fin J.numVars → Fin I.numVars} {SΘ : Fin Θ.numVars → Fin J.numVars}
    {SK₀ : Fin K₀.numVars → Fin J.numVars} {ιΘ : Fin Θ.numVars → Fin K₀.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpolyI : I.HasPolymorphism d w) (hwfΘ : Θ.WellFormed d) (hpolyΘ : Θ.HasPolymorphism d w)
    (heΘ : IsExpandedCovering d Θ J SΘ) (heK₀J : IsExpandedCovering d K₀ J SK₀)
    (hSKΘ : ∀ y, SK₀ (ιΘ y) = SΘ y)
    (hwfK' : (⟨K₀.numVars, K₀.domains, cs'⟩ : MultiSortedCSP).WellFormed d)
    (hpolyK' : (⟨K₀.numVars, K₀.domains, cs'⟩ : MultiSortedCSP).HasPolymorphism d w)
    (hK₀_sub : K₀.solutionSet d ⊆ (⟨K₀.numVars, K₀.domains, cs'⟩ : MultiSortedCSP).solutionSet d)
    (hsolK₀_Θ : ∀ σ ∈ K₀.solutionSet d, (σ ∘ ιΘ) ∈ Θ.solutionSet d)
    (x₀ : Fin I.numVars) {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpolyI x₀).IsCong σ)
    (l : Fin Θ.constraints.length) (i₀ : Fin Θ.constraints[l].scope.length)
    (hcrit_c : IsCriticalRel (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1) (Θ.constraints[l].domRelSet d Θ))
    (hirr : (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).IsIrredCong
      (conAt (Θ.constraints[l].domRelSet d Θ) i₀))
    (hcov : (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).IsCong
      ((Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
        (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).irredCongCover
        (conAt (Θ.constraints[l].domRelSet d Θ) i₀)))
    (hdvd : p ∣ m - 1)
    (f : (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).irredCongCover
        (conAt (Θ.constraints[l].domRelSet d Θ) i₀) → ZMod p)
    (hf : ∀ u, f (hcov.2.subtypeAlg.op (wnuOp m) u) = ∑ k : Fin m, f (u k))
    (hf0 : ∀ x, f x = 0 ↔ x.val ∈ conAt (Θ.constraints[l].domRelSet d Θ) i₀) :
    let K' : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, cs'⟩
    let c := Θ.constraints[l]
    let hcΘ := (hwfΘ.2.2 c (List.getElem_mem l.isLt)).1
    let scVar (i : Fin c.scope.length) : Fin Θ.numVars :=
      ⟨c.scope[i.val], hcΘ _ (List.getElem_mem i.isLt)⟩
    let cls := fun q : Quotient hσ.setoid =>
      {a : Fin d | ∃ ha : a ∈ I.domSet d x₀.val, Quotient.mk hσ.setoid ⟨a, ha⟩ = q}
    let box := fun q : Quotient hσ.setoid => Function.update (fun y => I.domSet d y.val) x₀ (cls q)
    let R_P : SetRel (Quotient hσ.setoid) (ZMod p) :=
      {qb | ∃ τ ∈ K'.solutionSet d, (∀ z, τ z ∈ box qb.1 (S (SK₀ z))) ∧
        ∃ (hdom : ∀ i : Fin c.scope.length, τ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val])
          (a' : Θ.domSet d c.scope[i₀.val]),
          Function.update (fun i : Fin c.scope.length => ⟨τ (ιΘ (scVar i)), hdom i⟩) i₀ a' ∈
            c.domRelSet d Θ ∧
          ∃ hω : ((⟨τ (ιΘ (scVar i₀)), hdom i₀⟩ : Θ.domSet d c.scope[i₀.val]), a') ∈
            (c.scopeAlg d Θ w hw_idem hpolyΘ hcΘ i₀).irredCongCover (conAt (c.domRelSet d Θ) i₀),
            f ⟨(⟨τ (ιΘ (scVar i₀)), hdom i₀⟩, a'), hω⟩ = qb.2}
    (hσ.quotAlg.prod (zmodSumWNUAlg m p hdvd)).IsSubalg R_P ∧
    ∀ q, (J.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q (S v)}).Nonempty → (q, 0) ∈ R_P := by
  intro K' c hcΘ scVar cls box R_P
  have hdomΘK (y : Fin Θ.numVars) : K₀.domSet d (ιΘ y).val = Θ.domSet d y.val :=
    (heK₀J.1 (ιΘ y)).trans ((congrArg (J.domSet d ·.val) (hSKΘ y)).trans (heΘ.1 y).symm)
  refine ⟨?_, fun q ⟨ρ, hρJ, hρq⟩ => ?_⟩
  · rintro n ⟨hn⟩ xs hxs
    subst n
    choose τ hτ hτq hdom a' hupd hω hfxs using hxs
    have hτ' : (fun z => w fun k => τ k z) ∈ K'.solutionSet d :=
      ⟨fun z => hpolyK'.1 z.val z.isLt _ fun k => (hτ k).1 z,
       fun c' hc' => ⟨fun i => (hwfK'.2.2 c' hc').1 _ (List.getElem_mem i.isLt),
         hpolyK'.2 c' hc' _ fun k => ((hτ k).2 c' hc').2⟩⟩
    have hτ'q (z : Fin K₀.numVars) : w (fun k => τ k z) ∈
        box (hσ.quotAlg.op (wnuOp m) fun k => (xs k).1) (S (SK₀ z)) := by
      dsimp only [box]
      by_cases hz : S (SK₀ z) = x₀
      · rw [hz, Function.update_self]
        choose hzm hmk using fun k => by
          have h := hτq k z; dsimp only [box] at h; rwa [hz, Function.update_self] at h
        exact ⟨hpolyI.1 x₀.val x₀.isLt _ hzm,
          (hσ.quotAlg_op_mk (wnuOp m) fun k => ⟨τ k z, hzm k⟩).symm.trans
            (congrArg (hσ.quotAlg.op (wnuOp m)) (funext hmk))⟩
      · rw [Function.update_of_ne hz]
        exact hpolyI.1 _ (S (SK₀ z)).isLt _ fun k => by
          have h := hτq k z; dsimp only [box] at h; rwa [Function.update_of_ne hz] at h
    have hdom' (i : Fin c.scope.length) :
        w (fun k => τ k (ιΘ (scVar i))) ∈ Θ.domSet d c.scope[i.val] :=
      hpolyΘ.1 _ (scVar i).isLt _ fun k => hdom k i
    let a'_new := (c.scopeAlg d Θ w hw_idem hpolyΘ hcΘ i₀).op (wnuOp m) a'
    exact ⟨_, hτ', hτ'q, hdom', a'_new,
      (update_pi_op (c.scopeAlg d Θ w hw_idem hpolyΘ hcΘ) (wnuOp m)
        (fun k i => ⟨τ k (ιΘ (scVar i)), hdom k i⟩) i₀ a').symm ▸
        hcrit_c.2.1.1.op_mem (wnuOp m) _ hupd,
      hcov.2.op_mem (wnuOp m) (fun k => (⟨τ k (ιΘ (scVar i₀)), hdom k i₀⟩, a' k)) hω,
      (hf fun k => ⟨_, hω k⟩).trans (Finset.sum_congr rfl fun k _ => hfxs k)⟩
  · have hσ₀ : (ρ ∘ SK₀) ∈ K₀.solutionSet d := heK₀J.pull_solution hρJ
    have hdom (i : Fin c.scope.length) : (ρ ∘ SK₀) (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val] :=
      (hdomΘK (scVar i)).subset (hσ₀.1 (ιΘ (scVar i)))
    let t : ∀ i : Fin c.scope.length, Θ.domSet d c.scope[i.val] :=
      fun i => ⟨(ρ ∘ SK₀) (ιΘ (scVar i)), hdom i⟩
    have hR : t ∈ c.domRelSet d Θ := ((hsolK₀_Θ _ hσ₀).2 c (List.getElem_mem l.isLt)).2
    exact ⟨ρ ∘ SK₀, hK₀_sub hσ₀, fun z => hρq (SK₀ z), hdom, t i₀,
      (Function.update_eq_self i₀ t).symm ▸ hR,
      (irredCongCover_spec hirr).2.2.1.subset (hirr.1.1.refl _),
      (hf0 _).mpr (hirr.1.1.refl _)⟩

/-- Extract `(q₀, 0) ∈ R_P` from a subalgebra `R_P ⊆ (D_{x₀}/σ) × ZMod p` that projects onto
`D_{x₀}/σ`, hits `(q, 0)` whenever `J` hits `cls q`, and hits `(q₀, b₁)` for `b₁ ≠ 0`. -/
theorem pc_branch_1c_mem_zero {d m p : ℕ} [NeZero m] (hm : 2 ≤ m) (hp : p.Prime)
    (hdvd : p ∣ m - 1) {I J : MultiSortedCSP} {S : Fin J.numVars → Fin I.numVars}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpolyI : I.HasPolymorphism d w} (hsolI : (I.solutionSet d).Nonempty)
    (heJ : IsExpandedCovering d J I S) (x₀ : Fin I.numVars)
    {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpolyI x₀).IsCong σ)
    (hPC : hσ.quotAlg.IsPolynomiallyComplete) (q₀ : Quotient hσ.setoid)
    {R_P : SetRel (Quotient hσ.setoid) (ZMod p)}
    (hRP_sub : (hσ.quotAlg.prod (zmodSumWNUAlg m p hdvd)).IsSubalg R_P)
    (hhit_of_J : ∀ q, (J.solutionSet d ∩ {τ | ∀ v, τ v ∈ Function.update
      (fun y => I.domSet d y.val) x₀
        {a : Fin d | ∃ ha : a ∈ I.domSet d x₀.val, Quotient.mk hσ.setoid ⟨a, ha⟩ = q}
        (S v)}).Nonempty → (q, 0) ∈ R_P)
    (hall_q : ∀ q, ∃ b, (q, b) ∈ R_P)
    {b₁ : ZMod p} (hq₀b₁ : (q₀, b₁) ∈ R_P) (hb₁ : b₁ ≠ 0) : (q₀, (0 : ZMod p)) ∈ R_P := by
  obtain ⟨τI, hτI⟩ := hsolI
  have hsub := isSubdirect_zmodSum_of_zero_nonzero hm hp hdvd hRP_sub hall_q
    (hhit_of_J (Quotient.mk hσ.setoid ⟨τI x₀, hτI.1 x₀⟩) ⟨τI ∘ S, heJ.pull_solution hτI, fun v => by
      by_cases hv : S v = x₀
      · rw [hv, Function.update_self]
        exact ⟨by simpa only [Function.comp_apply, hv] using hτI.1 x₀,
          by simp only [Function.comp_apply, hv]⟩
      · rw [Function.update_of_ne hv]
        exact hτI.1 (S v)⟩) hq₀b₁ hb₁
  exact Set.eq_univ_iff_forall.mp
    (subdirect_pc_addCommGroup_eq_univ hPC (fun _ => rfl) hRP_sub hsub) (q₀, 0)

/-- Any `ω'`-relaxed cruciality witness `σ₁` for constraint `l` of `Θ` has nonzero `f`-value. -/
theorem pc_branch_1c_nonzero {d m p : ℕ} [NeZero m] {Θ : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hwfΘ : Θ.WellFormed d} {hpolyΘ : Θ.HasPolymorphism d w}
    {U : Set (Fin Θ.numVars → Fin d)} (hU : Θ.solutionSet d ∩ U = ∅)
    (l : Fin Θ.constraints.length) (i₀ : Fin Θ.constraints[l].scope.length)
    (hirr : (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).IsIrredCong
      (conAt (Θ.constraints[l].domRelSet d Θ) i₀))
    (f : (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).irredCongCover
        (conAt (Θ.constraints[l].domRelSet d Θ) i₀) → ZMod p)
    (hf0 : ∀ x, f x = 0 ↔ x.val ∈ conAt (Θ.constraints[l].domRelSet d Θ) i₀)
    {σ₁ : Fin Θ.numVars → Fin d} (hσ₁U : σ₁ ∈ U) (hσ₁dom : ∀ x, σ₁ x ∈ Θ.domSet d x.val)
    (hσ₁other : ∀ j : Fin Θ.constraints.length, j ≠ l →
      (fun i : Fin Θ.constraints[j].scope.length =>
        σ₁ ⟨Θ.constraints[j].scope[i.val],
          (hwfΘ.2.2 _ (List.getElem_mem j.isLt)).1 _ (List.getElem_mem i.isLt)⟩) ∈
        Θ.constraints[j].relSet d)
    (a₁' : Θ.domSet d Θ.constraints[l].scope[i₀.val])
    (ha₁'R : Function.update (fun i : Fin Θ.constraints[l].scope.length =>
      ⟨σ₁ ⟨Θ.constraints[l].scope[i.val],
        (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 _ (List.getElem_mem i.isLt)⟩, hσ₁dom _⟩)
      i₀ a₁' ∈ Θ.constraints[l].domRelSet d Θ)
    (ha₁'ω : (⟨σ₁ ⟨Θ.constraints[l].scope[i₀.val],
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩, hσ₁dom _⟩, a₁') ∈
      (Θ.constraints[l].scopeAlg d Θ w hw_idem hpolyΘ
        (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 i₀).irredCongCover
        (conAt (Θ.constraints[l].domRelSet d Θ) i₀)) :
    f ⟨_, ha₁'ω⟩ ≠ 0 := fun h0 => by
  let t : ∀ i : Fin Θ.constraints[l].scope.length, Θ.domSet d Θ.constraints[l].scope[i.val] :=
    fun i => ⟨σ₁ ⟨Θ.constraints[l].scope[i.val],
      (hwfΘ.2.2 _ (List.getElem_mem l.isLt)).1 _ (List.getElem_mem i.isLt)⟩, hσ₁dom _⟩
  have hsat_l : t ∈ Θ.constraints[l].domRelSet d Θ := by
    have h : Function.update t i₀ (t i₀) ∈ Θ.constraints[l].domRelSet d Θ :=
      ((hirr.1.1.symm ((hf0 _).mp h0)) t).mp ha₁'R
    rwa [Function.update_eq_self] at h
  exact Set.eq_empty_iff_forall_notMem.mp hU σ₁ ⟨⟨hσ₁dom, fun c' hc' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
    refine ⟨fun i => (hwfΘ.2.2 _ hc').1 _ (List.getElem_mem i.isLt), ?_⟩
    by_cases hjl : (⟨j, hj⟩ : Fin Θ.constraints.length) = l
    · cases hjl
      exact hsat_l
    · exact hσ₁other ⟨j, hj⟩ hjl⟩, hσ₁U⟩

/-- Branch `(1c)` contradiction for `soundness_pc_quotient_of_ne_univ`: splits a perfect-linear
coordinate of `Υ` in `bot(Θ)` via `ω*(x, x')`, uses maximality of `ℬ_max` to force all quotient
classes hit, and applies `subdirect_pc_addCommGroup_eq_univ` on `(D_{x₀} / σ) × ZMod p`. -/
theorem pc_soundness_branch_1c {d m : ℕ} [NeZero m] {I J Θ Υ : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {SΘ : Fin Θ.numVars → Fin J.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x, (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (wnuTerm m))
    (hsolI : (I.solutionSet d).Nonempty)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d) (hpolyJ : J.HasPolymorphism d w)
    (heJ : IsExpandedCovering d J I S) (hwJ : HasWeakCovering d J I S)
    (x₀ : Fin I.numVars)
    {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpolyI x₀).IsCong σ)
    (hPC : hσ.quotAlg.IsPolynomiallyComplete)
    (q₀ : Quotient hσ.setoid) :
    let cls := fun q : Quotient hσ.setoid => {a : Fin d | ∃ ha : a ∈ I.domSet d x₀.val,
      Quotient.mk hσ.setoid ⟨a, ha⟩ = q}
    (∀ (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars),
      K.WellFormed d → K.Is1Consistent d → K.HasPolymorphism d w →
      IsExpandedCovering d K I SK → HasWeakCovering d K I SK →
      (∀ q, (J.solutionSet d ∩ {τ | ∀ v, τ v ∈ Function.update (fun y => I.domSet d y.val)
        x₀ (cls q) (S v)}).Nonempty →
        (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ Function.update (fun y => I.domSet d y.val)
        x₀ (cls q) (SK v)}).Nonempty) →
      (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ Function.update (fun y => I.domSet d y.val)
        x₀ (cls q₀) (SK v)}).Nonempty →
      ∀ q, (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ Function.update (fun y => I.domSet d y.val)
        x₀ (cls q) (SK v)}).Nonempty) →
    let D_top := fun v : Fin J.numVars =>
      Function.update (fun y => I.domSet d y.val) x₀ (cls q₀) (S v)
    let D_bot := arcConsistentClosure d J D_top
    IsOneConsistentFamily d J D_bot →
    ∀ (hwfΘ : Θ.WellFormed d), Θ.Is1Consistent d →
    ∀ (hpolyΘ : Θ.HasPolymorphism d w), IsExpandedCovering d Θ J SΘ →
    Θ.IsCrucialFor d w hw_idem hwfΘ hpolyΘ {τ | ∀ v, τ v ∈ D_bot (SΘ v)} →
    ∀ (hwfΥ : Υ.WellFormed d) (hpolyΥ : Υ.HasPolymorphism d w),
      Υ.numVars = Θ.numVars → Υ.domains = Θ.domains →
      (∀ c ∈ Υ.constraints, c ∈ Θ.constraints) →
      Υ.IsCycleConsistent d → Υ.isLocallyNonempty = true →
      Υ.IsActiveLinked d → Υ.constraints ≠ [] →
      IsConnectedLinearType Υ w hw_idem hwfΥ hpolyΥ → False := by
  classical
  intro cls hmax D_top D_bot h1bot hwfΘ h1Θ hpolyΘ heΘ hcrΘ hwfΥ hpolyΥ hnΥ hdΥ hcΥ hccΥ
    hlocΥ hlinkΥ hneΥ hconnΥ
  have hspecΘ (x : Fin Θ.numVars) := isSpecialWNUTerm_domWNUAlg_of_domEq (hpolyJ := hpolyΘ)
    hw_idem ((heJ.comp heΘ).1 x) (hspecI (S (SΘ x)))
  obtain ⟨l, i₀, hrect, hirr, hcov, p, hp, f, hf, hf0⟩ :=
    exists_perfect_rect_of_subinstance (hwfJ := hwfΘ) (hpolyJ := hpolyΘ) hw_idem hspecΘ
      (fun k => (hcrΘ.2 k).2.1) hwfΥ hpolyΥ hnΥ hdΥ hcΥ hccΥ hlinkΥ hneΥ hlocΥ hconnΥ
  let c := Θ.constraints[l]
  have hcΘ := (hwfΘ.2.2 c (List.getElem_mem l.isLt)).1
  let scVar (i : Fin c.scope.length) : Fin Θ.numVars :=
    ⟨c.scope[i.val], hcΘ _ (List.getElem_mem i.isLt)⟩
  choose T φ u₀ hwfT _ _ hacycT _ hcovT hφ₀ hblk using fun y : Fin J.numVars =>
    exists_universal_blocking_tree hwfJ
      (isLocallyNonempty_of_solutionSet_nonempty hwfJ.1.le
        ⟨hsolI.choose ∘ S, heJ.pull_solution hsolI.choose_spec⟩)
      h1J y ({()} : Finset Unit) (fun _ => D_top)
  obtain ⟨K₀, SK₀, ιΘ, ιT, hwfK₀, h1K₀, heK₀J, hwK₀_imp, hSKΘ, hSKT, hinjΘ, _, hιeq, _, _,
    hsolK₀, hextK₀, hΘrep, hK₀rep, hpolyK₀_imp⟩ :=
    exists_bot_attachment hwfJ h1J hwfΘ h1Θ heΘ T φ u₀ hφ₀ hwfT hacycT hcovT
  have hdomΘK (y : Fin Θ.numVars) : K₀.domSet d (ιΘ y).val = Θ.domSet d y.val :=
    (heK₀J.1 (ιΘ y)).trans ((congrArg (J.domSet d ·.val) (hSKΘ y)).trans (heΘ.1 y).symm)
  obtain ⟨cK₀, hcK₀, hlen, hidx, hrelK₀⟩ := hΘrep c (List.getElem_mem l.isLt)
  obtain ⟨hR'sub, hRR'⟩ := cover_enlargement_strict_subalg
    (c.scopeAlg d Θ w hw_idem hpolyΘ hcΘ) i₀ (hcrΘ.2 l).2.1 hrect
  let R' : Set (∀ i : Fin c.scope.length, Θ.domSet d c.scope[i.val]) :=
    {t | ∃ a' : Θ.domSet d (scVar i₀).val, Function.update t i₀ a' ∈ c.domRelSet d Θ ∧
      (t i₀, a') ∈ (c.scopeAlg d Θ w hw_idem hpolyΘ hcΘ i₀).irredCongCover
        (conAt (c.domRelSet d Θ) i₀)}
  obtain ⟨cs', hwfK', h1K', hpolyK', heK', hwK', hK₀_sub, hK'_R', hK'_to_K₀, hmem_K'⟩ :=
    exists_enlarged_bot_attachment hw_idem hwfΘ hpolyΘ hwfK₀ h1K₀ (hpolyK₀_imp hpolyΘ hpolyJ)
      (heJ.comp heK₀J)
      (hwJ.comp (hwK₀_imp ((expanded_iff_weak_shape h1J h1bot.1 h1bot.2.1 hcrΘ).mp heΘ).1))
      hinjΘ hdomΘK l (hcrΘ.2 l).1 cK₀ hcK₀ hlen (fun i => (hidx i).choose_spec) hrelK₀ R'
      hR'sub hRR'.subset
  obtain ⟨σ₁, hσ₁bot, hσ₁dom, hσ₁other, a₁', ha₁'R, ha₁'ω⟩ := (hcrΘ.2 l).2.2 R' hR'sub hRR'
  have hb₁ := pc_branch_1c_nonzero (hwfΘ := hwfΘ) (hpolyΘ := hpolyΘ) hcrΘ.1 l i₀ hirr f hf0
    hσ₁bot hσ₁dom hσ₁other a₁' ha₁'R ha₁'ω
  have hdvd : p ∣ m - 1 := prime_dvd_sub_one_of_nonzero_wnuSum hcov.2.subtypeAlg
    hp f hf ⟨⟨(⟨σ₁ (scVar i₀), hσ₁dom (scVar i₀)⟩, a₁'), ha₁'ω⟩, hb₁⟩
  obtain ⟨hRP_sub, hhit_of_J⟩ := pc_branch_1c_RP_props (S := S) cs' hw_idem hpolyI hwfΘ hpolyΘ heΘ
    heK₀J hSKΘ hwfK' hpolyK' hK₀_sub (fun σ hσ => ((hsolK₀ σ).mp hσ).1) x₀ hσ l i₀
    (hcrΘ.2 l).2.1 hirr hcov hdvd f hf hf0
  obtain ⟨σ₀, hσ₀Θ, hσ₀T, hσ₀bot⟩ := hextK₀ D_bot h1bot σ₁ hσ₁bot
  have hσ₀_dom (z) : σ₀ z ∈ K₀.domSet d z.val :=
    (heK₀J.1 z).symm.subset (h1bot.2.1 (SK₀ z) (hσ₀bot z))
  have hσ₀_dom_l (i : Fin c.scope.length) : σ₀ (ιΘ (scVar i)) ∈ Θ.domSet d c.scope[i.val] :=
    show (σ₀ ∘ ιΘ) (scVar i) ∈ _ from hσ₀Θ.symm ▸ hσ₁dom (scVar i)
  have hσ₀_l : (fun i : Fin c.scope.length => (⟨σ₀ (ιΘ (scVar i)), hσ₀_dom_l i⟩ :
      Θ.domSet d c.scope[i.val])) = fun i => ⟨σ₁ (scVar i), hσ₁dom (scVar i)⟩ :=
    funext fun i => Subtype.ext (congrFun hσ₀Θ (scVar i))
  let K' : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, cs'⟩
  have hσ₀K' : σ₀ ∈ K'.solutionSet d := hmem_K' σ₀ hσ₀_dom
    ⟨hσ₀_dom_l, a₁', hσ₀_l.symm ▸ ha₁'R, by
      change ((⟨σ₀ (ιΘ (scVar i₀)), hσ₀_dom_l i₀⟩ : Θ.domSet d c.scope[i₀.val]), a₁') ∈ _
      rwa [congrFun hσ₀_l i₀]⟩
    fun c' hc' hcp => by
      rcases hK₀rep c' hc' with ⟨cΘ, hcΘ', hlen', hidx', hrel'⟩ | ⟨y, _, hsat⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcΘ'
        have hjl : (⟨j, hj⟩ : Fin Θ.constraints.length) ≠ l := fun heq => by
          subst heq
          exact hcp ⟨List.ext_getElem (hlen'.trans hlen.symm) fun i hi₁ hi₂ =>
            (hidx' ⟨i, hlen' ▸ hi₁⟩).choose_spec.trans (hidx ⟨i, hlen ▸ hi₂⟩).choose_spec.symm,
            fun t => (hrel' fun i => t (i.cast hlen.symm)).symm.trans
              (hrelK₀ fun i => t (i.cast hlen.symm))⟩
        refine ⟨fun i => (hwfK₀.2.2 c' hc').1 _ (List.getElem_mem i.isLt), ?_⟩
        convert (hrel' _).mp (hσ₁other ⟨j, hj⟩ hjl) using 1
        exact funext fun i => (congrArg σ₀ (Fin.ext (hidx' (i.cast hlen')).choose_spec)).trans
          (congrFun hσ₀Θ _)
      · exact hsat σ₀ (hσ₀T y)
  have hσ₀_top (z) := arcRound_iter_subset D_top _ (SK₀ z) (hσ₀bot z)
  obtain ⟨τ, hτ, hτq₀, hdom, _, hupd, _, hf0'⟩ := pc_branch_1c_mem_zero (hspecI x₀).1.1 hp hdvd
    hsolI heJ x₀ hσ hPC q₀ hRP_sub hhit_of_J (fun q => by
      obtain ⟨τ, hτ, hτq⟩ := hmax K' (S ∘ SK₀) hwfK' h1K' hpolyK' heK' hwK'
        (fun q' hq' =>
          let ⟨τ', hτ', hτq', _⟩ := hhit_of_J q' hq'
          ⟨τ', hτ', hτq'⟩)
        ⟨σ₀, hσ₀K', hσ₀_top⟩ q
      obtain ⟨hdom, a', hupd, hω⟩ := hK'_R' τ hτ
      exact ⟨f ⟨_, hω⟩, τ, hτ, hτq, hdom, a', hupd, hω, rfl⟩)
    (b₁ := f ⟨(⟨σ₁ (scVar i₀), hσ₁dom (scVar i₀)⟩, a₁'), ha₁'ω⟩)
    ⟨σ₀, hσ₀K', hσ₀_top, hσ₀_dom_l, a₁', hσ₀_l.symm ▸ ha₁'R, congrFun hσ₀_l i₀ ▸ ha₁'ω,
      congrArg f (Subtype.ext (Prod.ext (congrFun hσ₀_l i₀) rfl))⟩ hb₁
  have hτK₀ : τ ∈ K₀.solutionSet d := hK'_to_K₀ τ hτ fun _ =>
    let t : ∀ i : Fin c.scope.length, Θ.domSet d c.scope[i.val] :=
      fun i => ⟨τ (ιΘ (scVar i)), hdom i⟩
    show t ∈ c.domRelSet d Θ from
      Function.update_eq_self i₀ t ▸ ((hirr.1.1.symm ((hf0 _).mp hf0')) t).mp hupd
  obtain ⟨hτΘ, hτT⟩ := (hsolK₀ τ).mp hτK₀
  exact Set.eq_empty_iff_forall_notMem.mp hcrΘ.1 (τ ∘ ιΘ) ⟨hτΘ, fun y => by
    simpa only [Function.comp_apply, hιeq] using hblk (SΘ y) () (Finset.mem_singleton_self _)
      (τ ∘ ιT y) (hτT y) fun v => by simpa only [Function.comp_apply, hSKT] using hτq₀ (ιT y v)⟩

/-- For an expanded and weak covering `(J, S)` of a solvable cycle-consistent Taylor-term instance
`I`, the arc-consistency closure of pulling back a PC dividing step `G <_{PC(σ)} D_{x₀}` along `S`
is a global strong reduction of `J`. -/
theorem isGlobalStrongReduction_arcClosure_of_pc {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d) (hpolyI : I.HasPolymorphism d w)
    (htI : ∀ x, (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm)
    (hsolI : (I.solutionSet d).Nonempty)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d) (hpolyJ : J.HasPolymorphism d w)
    (heJ : IsExpandedCovering d J I S) (hwJ : HasWeakCovering d J I S)
    (x₀ : Fin I.numVars) {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (G : Set (Fin d)) (hGsub : G ⊆ I.domSet d x₀.val)
    (hGpc : (I.domWNUAlg d w hw_idem hpolyI x₀).IsPCCong σ)
    (hGdiv : (I.domWNUAlg d w hw_idem hpolyI x₀).IsDividingStep σ Set.univ {a | a.val ∈ G}) :
    IsGlobalStrongReduction J w hw_idem hpolyJ
      (arcConsistentClosure d J fun v =>
        Function.update (fun y => I.domSet d y.val) x₀ G (S v)) := by
  classical
  obtain ⟨τI, hτI⟩ := hsolI
  have gs_univ {K : MultiSortedCSP} (hp : K.HasPolymorphism d w)
      (hfK : K.WellFormed d) (hlocK : K.isLocallyNonempty = true) (x) :
      (K.domWNUAlg d w hw_idem hp x).IsGlobalStrongSubalg Set.univ Set.univ :=
    let ⟨a, ha⟩ := ((K.isLocallyNonempty_iff hfK).mp hlocK).1 x
    .refl ⟨⟨a, ha⟩, trivial⟩ (isSubalg_univ _)
  have hlocI := isLocallyNonempty_of_solutionSet_nonempty hwfI.1.le ⟨τI, hτI⟩
  have hlocJ := isLocallyNonempty_of_solutionSet_nonempty hwfJ.1.le ⟨τI ∘ S, heJ.pull_solution hτI⟩
  have hdom_univ (x : Fin I.numVars) :
      {a : I.domSet d x.val | a.val ∈ I.domSet d x.val} = Set.univ :=
    Set.eq_univ_of_forall fun a => a.property
  have hD_I : IsGlobalStrongReduction I w hw_idem hpolyI (fun y => I.domSet d y.val) :=
    ⟨isOneConsistentFamily_top hwfI hlocI hccI.1, fun x =>
      (hdom_univ x).symm ▸ gs_univ hpolyI hwfI hlocI x⟩
  have hsubI : IsSubalgFamily I w hw_idem hpolyI (fun y => I.domSet d y.val) := fun x =>
    ⟨⟨τI x, hτI.1 x⟩, Set.Subset.rfl, (hdom_univ x).symm ▸ isSubalg_univ _⟩
  have htyped := isTypedStrongStep_pc_of_isDividingStep hGpc hGdiv
  obtain ⟨aG, haG⟩ := htyped.2.1
  let box := Function.update (fun y => I.domSet d y.val) x₀ G
  let D_top := fun v : Fin J.numVars => box (S v)
  have hDI_bot := (exists_oneConsistent_of_binAbs_central_or_pc (B := G) hw_idem hwfI hccI hpolyI
    htI hD_I hsubI x₀ ⟨aG.val, haG⟩ hGsub
    (Or.inr (Or.inr ⟨σ, hGpc, (hdom_univ x₀).symm ▸ hGdiv⟩))).1
  have hDI_J := hwJ.pull_one hwfI hwfJ hDI_bot.1
  have hDI_sub (v) := arcRound_iter_subset (I := I) box (I.numVars * d + 1) (S v)
  have hbot_ne (v) : (arcConsistentClosure d J D_top v).Nonempty := (hDI_J.1 v).mono <|
    (Function.iterate_fixed ((arcRound_eq_self_iff_isOneConsistent hwfJ hlocJ
      hDI_J.1 hDI_J.2.1).mpr hDI_J) (J.numVars * d + 1)).symm ▸
        arcRound_iter_mono hDI_sub (J.numVars * d + 1) v
  refine cor_existence_of_tree_coverings hw_idem hwfJ hlocJ h1J hpolyJ
    (fun x => hasTaylorTerm_domWNUAlg_of_domEq hw_idem (heJ.1 x) (htI (S x))) (fun x => ?_) hbot_ne
  by_cases hx : S x = x₀
  · have heq := (heJ.1 x).trans (congrArg (I.domSet d ·.val) hx)
    have hgs := IsGlobalStrongSubalg.step hGdiv.toGlobalStrongStep
      (.refl ⟨aG, haG⟩ htyped.2.2.2.1)
    simpa only [D_top, box, hx, Function.update_self] using
      domWNUAlg_prop_of_domEq (hpolyI := hpolyI) (hpolyJ := hpolyJ) hw_idem heq
        (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ G}) hgs
  · have huniv : {a : J.domSet d x.val | a.val ∈ D_top x} = Set.univ :=
      Set.eq_univ_of_forall fun a => by
        simpa only [D_top, box, Function.update_of_ne hx, Set.mem_ofPred_eq] using
          (heJ.1 x).subset a.property
    exact huniv.symm ▸ gs_univ hpolyJ hwfJ hlocJ x

/-- If no solution of `I` lands in the `σ`-class of `a₀` at `x₀`, there exists a 1-consistent,
`w`-invariant instance `(J, S)` with expanded and weak coverings into `I` that misses some
`σ`-class `q₀` and maximizes the cardinality of hit `σ`-classes among all proper such coverings. -/
theorem exists_max_proper_pc_hits {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1I : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    (hsolI : (I.solutionSet d).Nonempty)
    (x₀ : Fin I.numVars) {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpoly x₀).IsCong σ) (a₀ : I.domSet d x₀.val)
    (hmiss : ¬ ∃ τ ∈ I.solutionSet d, ∃ hτ : τ x₀ ∈ I.domSet d x₀.val,
      (a₀, ⟨τ x₀, hτ⟩) ∈ σ) :
    let cls := fun q : Quotient hσ.setoid =>
      {a : Fin d | ∃ ha : a ∈ I.domSet d x₀.val, Quotient.mk hσ.setoid ⟨a, ha⟩ = q}
    let box := fun q : Quotient hσ.setoid => Function.update (fun y => I.domSet d y.val) x₀ (cls q)
    ∃ (J : MultiSortedCSP) (S : Fin J.numVars → Fin I.numVars),
      J.WellFormed d ∧ J.Is1Consistent d ∧ J.HasPolymorphism d w ∧
      IsExpandedCovering d J I S ∧ HasWeakCovering d J I S ∧
      ∃ q₀ : Quotient hσ.setoid,
        J.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q₀ (S v)} = ∅ ∧
        ∀ (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars),
          K.WellFormed d → K.Is1Consistent d → K.HasPolymorphism d w →
          IsExpandedCovering d K I SK → HasWeakCovering d K I SK →
          (∀ q, (J.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q (S v)}).Nonempty →
            (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q (SK v)}).Nonempty) →
          (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q₀ (SK v)}).Nonempty →
          ∀ q, (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q (SK v)}).Nonempty := by
  classical
  obtain ⟨τI, hτI⟩ := hsolI
  intro cls box
  let hits (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars) :=
    Finset.univ.filter fun q : Quotient hσ.setoid =>
      (K.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q (SK v)}).Nonempty
  let Good (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars) : Prop :=
    K.WellFormed d ∧ K.Is1Consistent d ∧ K.HasPolymorphism d w ∧
      IsExpandedCovering d K I SK ∧ HasWeakCovering d K I SK
  let q_i : Quotient hσ.setoid := Quotient.mk hσ.setoid a₀
  have hI_unsat : I.solutionSet d ∩ {τ | ∀ v, τ v ∈ box q_i v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨hτ, hτb⟩ => by
      have ⟨hτx, hq⟩ : τ x₀ ∈ cls q_i := by simpa only [box, Function.update_self] using hτb x₀
      exact hmiss ⟨τ, hτ, hτx, hσ.1.symm (Quotient.exact hq)⟩
  obtain ⟨cs₀, hf₀, hp₀, hw₀, h1₀, _, _, hcr₀⟩ :=
    MultiSortedCSP.exists_crucial_weakening I w hw_idem hwf h1I hpoly _ hI_unsat
  let I₀ : MultiSortedCSP := ⟨I.numVars, I.domains, cs₀⟩
  have he₀ : IsExpandedCovering d I₀ I (Fin.cast hw₀.1) :=
    IsExpandedCovering.of_isWeakeningOf hf₀ hw₀ fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hcr₀.2 ⟨j, hj⟩).1
  have hbox_ne (y) : (box q_i y).Nonempty := by
    by_cases h : y = x₀
    · simpa only [box, h, Function.update_self] using ⟨a₀.val, a₀.property, rfl⟩
    · simpa only [box, Function.update_of_ne h] using ⟨τI y, hτI.1 y⟩
  have hbox_sub (y) : box q_i y ⊆ I.domSet d y.val := by
    by_cases h : y = x₀
    · subst h
      intro a ha
      exact (show a ∈ cls q_i from by simpa only [box, Function.update_self] using ha).1
    · simp only [box, Function.update_of_ne h, Set.Subset.rfl]
  have hG₀ : Good I₀ (Fin.cast hw₀.1) :=
    ⟨hf₀, h1₀, hp₀, he₀, ((expanded_iff_weak_shape h1I hbox_ne hbox_sub hcr₀).mp he₀).1⟩
  have hne₀ : hits I₀ (Fin.cast hw₀.1) ≠ Finset.univ := fun hu =>
    let ⟨τ, hτ, hτb⟩ := (Finset.mem_filter.mp (hu.symm ▸ Finset.mem_univ q_i)).2
    Set.eq_empty_iff_forall_notMem.mp hcr₀.1 τ ⟨hτ, hτb⟩
  let S_all := Finset.univ.filter fun B : Finset (Quotient hσ.setoid) =>
    ∃ K SK, Good K SK ∧ B ≠ Finset.univ ∧ B = hits K SK
  obtain ⟨_, hJmem, hJmax⟩ := S_all.exists_max_image Finset.card
    ⟨hits I₀ (Fin.cast hw₀.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, I₀, _, hG₀, hne₀, rfl⟩⟩
  obtain ⟨J, S, ⟨hwfJ, h1J, hpolyJ, heJ, hwJ⟩, hJne, rfl⟩ := (Finset.mem_filter.mp hJmem).2
  obtain ⟨q₀, hq₀'⟩ := not_forall.mp (hJne ∘ Finset.eq_univ_iff_forall.mpr)
  refine ⟨J, S, hwfJ, h1J, hpolyJ, heJ, hwJ, q₀,
    Set.eq_empty_iff_forall_notMem.mpr fun τ hτ =>
      hq₀' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ⟩),
    fun K SK hfK h1K hpK heK hwK hsub hq₀K q => ?_⟩
  by_contra hq₁
  have hle := hJmax (hits K SK) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, SK,
    ⟨hfK, h1K, hpK, heK, hwK⟩,
    fun hu => hq₁ (Finset.mem_filter.mp (hu.symm ▸ Finset.mem_univ q : q ∈ hits K SK)).2, rfl⟩)
  have hsub' : hits J S ⊆ hits K SK := fun q' hq' =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub q' (Finset.mem_filter.mp hq').2⟩
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub', fun heq => hq₀' (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₀K⟩)⟩)
  omega

public section

/-- For a proper congruence `σ ≠ Set.univ` with polynomially complete quotient at a
binary-absorption-free, central-free variable `x₀` on a special-WNU instance, restricting `x₀` to
any equivalence class of `σ` preserves satisfiability. -/
theorem soundness_pc_quotient_of_ne_univ
    {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d)
    (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    (x₀ : Fin I.numVars)
    (hBAF : (I.domWNUAlg d w hw_idem hpoly x₀).IsBinAbsFree)
    (hCF : (I.domWNUAlg d w hw_idem hpoly x₀).IsCentralFree)
    {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpoly x₀).IsCong σ)
    (hne : σ ≠ Set.univ)
    (hPC : hσ.quotAlg.IsPolynomiallyComplete)
    (a₀ : I.domSet d x₀.val) :
    (I.solutionSet d).Nonempty →
      ∃ τ ∈ I.solutionSet d, ∃ hτ : τ x₀ ∈ I.domSet d x₀.val,
        (a₀, ⟨τ x₀, hτ⟩) ∈ σ := by
  classical
  rintro ⟨τI, hτI⟩
  by_contra hmiss
  obtain ⟨J, S, hwfJ, h1J, hpolyJ, heJ, hwJ, q₀, hq₀_empty, hmax⟩ :=
    exists_max_proper_pc_hits hw_idem hwf hcc.1 hpoly ⟨τI, hτI⟩ x₀ hσ a₀ hmiss
  let cls (q : Quotient hσ.setoid) : Set (Fin d) :=
    {a : Fin d | ∃ ha : a ∈ I.domSet d x₀.val, Quotient.mk hσ.setoid ⟨a, ha⟩ = q}
  have hcls_eq : {a : I.domSet d x₀.val | a.val ∈ cls q₀} = {a | (q₀.out, a) ∈ σ} :=
    Set.ext fun a =>
      ⟨fun ⟨_, h⟩ => Quotient.exact (q₀.out_eq.trans h.symm),
       fun h => ⟨a.property, (Quotient.sound h).symm.trans q₀.out_eq⟩⟩
  have hGpc := isPCCong_of_isPolynomiallyComplete hσ hne hPC
  have hGdiv : (I.domWNUAlg d w hw_idem hpoly x₀).IsDividingStep σ Set.univ
      {a | a.val ∈ cls q₀} :=
    hcls_eq.symm ▸ isDividingStep_univ_of_isPC hσ hne hPC
      (hBAF.of_surjHom (Quotient.mk hσ.setoid) (fun g x => (hσ.quotAlg_op_mk g x).symm)
        Quotient.mk_surjective)
      (hCF.of_surjHom (Quotient.mk hσ.setoid) (fun g x => (hσ.quotAlg_op_mk g x).symm)
        Quotient.mk_surjective)
      q₀.out
  let D_top := fun v : Fin J.numVars =>
    Function.update (fun y => I.domSet d y.val) x₀ (cls q₀) (S v)
  let D_bot := arcConsistentClosure d J D_top
  have hDbot : IsGlobalStrongReduction J w hw_idem hpolyJ D_bot :=
    isGlobalStrongReduction_arcClosure_of_pc hw_idem hwf hcc hpoly
      (fun x => (hspec x).hasTaylorTerm) ⟨τI, hτI⟩ hwfJ h1J hpolyJ heJ hwJ
      x₀ (cls q₀) (fun _ ⟨ha, _⟩ => ha) hGpc hGdiv
  have hJ_unsat : J.solutionSet d ∩ {τ | ∀ v, τ v ∈ D_bot v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨hτ, hτb⟩ =>
      Set.eq_empty_iff_forall_notMem.mp hq₀_empty τ
        ⟨hτ, fun v => arcRound_iter_subset D_top (J.numVars * d + 1) v (hτb v)⟩
  obtain ⟨cs, hwfJ', hpolyJ', hwJ', h1J', hccJ'_fn, _, hcrJ'⟩ :=
    MultiSortedCSP.exists_crucial_weakening J w hw_idem hwfJ h1J hpolyJ _ hJ_unsat
  let J' : MultiSortedCSP := ⟨J.numVars, J.domains, cs⟩
  have heJ'_J : IsExpandedCovering d J' J (Fin.cast hwJ'.1) :=
    IsExpandedCovering.of_isWeakeningOf hwfJ' hwJ' fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      exact (hcrJ'.2 ⟨j, hj⟩).1
  have hwJ'_J := ((expanded_iff_weak_shape h1J hDbot.1.1 hDbot.1.2.1 hcrJ').mp heJ'_J).1
  have hccJ := heJ.isCycleConsistent h1J hcc
  have hspecJ' (x : Fin J'.numVars) :=
    isSpecialWNUTerm_domWNUAlg_of_domEq (hpolyI := hpoly) (hpolyJ := hpolyJ') hw_idem
      ((heJ.comp heJ'_J).1 x) (hspec (S (Fin.cast hwJ'.1 x)))
  have hirrJ' := (hirr.of_hasWeakCovering hwf (fun y => ⟨τI y, hτI.1 y⟩) hcc hwJ).of_hasWeakCovering
    hwfJ (fun y => ⟨τI (S y), (heJ.1 y).symm.subset (hτI.1 (S y))⟩) hccJ hwJ'_J
  rcases ((zhuk_strong_induction d m (totalBoxCard (D_bot ∘ Fin.cast hwJ'.1))).1
    hw_idem hwfJ' (hccJ'_fn hccJ) hirrJ' hpolyJ' hspecJ' le_rfl
    (hwJ'_J.pull_global (pj := hpolyJ') hwfJ hwfJ' hDbot) hcrJ').2 with
    ⟨hsdJ', hconnJ'⟩ | ⟨Θ, SΘ, hwfΘ, hpolyΘ, Υ, hwfΥ, hpolyΥ, heΘ, h1Θ, hcrΘ, hnΥ, hdΥ, hcΥ,
      hccΥ, hlocΥ, hlinkΥ, hneΥ, _, hconnΥ⟩
  · exact pc_soundness_branch_1b hw_idem hpoly hwfJ h1J hpolyJ heJ hwfJ' h1J' hpolyJ'
      hwJ' (fun x => (hspecJ' x).hasTaylorTerm) x₀ (cls q₀) (fun _ ⟨ha, _⟩ => ha)
      hGpc hGdiv hDbot.1 ⟨_, (heJ.comp heJ'_J).pull_solution hτI⟩ hcrJ' hsdJ' hconnJ'
  · exact pc_soundness_branch_1c hw_idem hpoly hspec ⟨τI, hτI⟩ hwfJ h1J hpolyJ
      heJ hwJ x₀ hσ hPC q₀ hmax hDbot.1 hwfΘ h1Θ hpolyΘ (heJ'_J.comp heΘ) hcrΘ
      hwfΥ hpolyΥ hnΥ hdΥ hcΥ hccΥ hlocΥ hlinkΥ hneΥ hconnΥ

end

end Cslib.Complexity.FinCSP
