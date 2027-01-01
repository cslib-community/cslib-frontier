/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Covers
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Expanded
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.TreeGlue
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.StrongSubalg

/-!
# Tree Coverings, Connected-Linear Bridges, and One-Consistent Step Reductions

Internal support module for finite-domain CSP reduction soundness providing:
1. Tree-covering global-strength closure (`cor_existence_of_tree_coverings`), universal blocking
   tree coverings (`exists_universal_blocking_tree`), simple-path pair extension in acyclic
   coverings (`exists_simple_path_pair_extends_of_acyclic`), and 1-consistent reductions for
   single-variable binary-absorbing, central, or PC steps
   (`exists_oneConsistent_of_binAbs_central_or_pc`).
2. Congruence-bridge transport along paths in connected linear-type instances
   (`isCongBridge_of_path_connectedLinearType`), perfect linear congruences on linked connected
   instances (`perfect_of_connectedLinearType_linked`, `original_perfect_of_1c`) via
   `IdemAlg.IsCongBridge` composition and `exists_perfectLinearMap_of_bridgeDiag_univ`.
3. Active-connectivity and active-linkedness of non-subdirect box-crucial instances
   (`isActiveConnected_of_crucial_box`, `isActiveLinked_of_crucial_not_subdirect`) and the
   non-inductive refutation of solvability above a linked connected crucial witness
   (`not_solvable_of_oneC_step`).

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.cor_existence_of_tree_coverings`
* `Cslib.Complexity.FinCSP.exists_oneConsistent_of_binAbs_central_or_pc`
* `Cslib.Complexity.FinCSP.perfect_of_connectedLinearType_linked`
* `Cslib.Complexity.FinCSP.original_perfect_of_1c`
* `Cslib.Complexity.FinCSP.not_solvable_of_oneC_step`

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

/-- A proper nonempty binary-absorbing or central subset `D₂ x ⊂ D₁ x` of a domain subalgebra
yields a typed global strong step of kind `.binAbs` or `.central`. -/
theorem isTypedStrongStep_of_binAbs_or_central {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpoly : I.HasPolymorphism d w} {D₁ D₂ : Fin I.numVars → Set (Fin d)}
    (hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁) (hD₂_sub : ∀ x, D₂ x ⊆ D₁ x)
    (hD₂_kind : (∀ x, (hsub₁ x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ x}) ∨
                (∀ x, (hsub₁ x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ x}))
    {x : Fin I.numVars} (hne : D₂ x ≠ D₁ x) (hD₂_ne : (D₂ x).Nonempty) :
    ∃ k : StrongStepKind, (k = .binAbs ∨ k = .central) ∧
      (I.domWNUAlg d w hw_idem hpoly x).IsTypedStrongStep k Set.univ
        {a | a.val ∈ D₁ x} {a | a.val ∈ D₂ x} := by
  obtain ⟨a, ha⟩ := hD₂_ne
  have hne' : ({a : I.domSet d x.val | a.val ∈ D₂ x}).Nonempty :=
    ⟨⟨a, (hsub₁ x).2.1 (hD₂_sub x ha)⟩, ha⟩
  have hss : {a : I.domSet d x.val | a.val ∈ D₂ x} ⊂ {a | a.val ∈ D₁ x} :=
    Set.ssubset_iff_subset_ne.mpr ⟨fun _ hv => hD₂_sub x hv, fun heq => hne <| Set.ext fun v =>
      ⟨fun hv => hD₂_sub x hv, fun hv =>
        show (⟨v, (hsub₁ x).2.1 hv⟩ : I.domSet d x.val) ∈ {a | a.val ∈ D₂ x} from
          heq.symm ▸ hv⟩⟩
  have hsubA : (I.domWNUAlg d w hw_idem hpoly x).IsSubalg {a | a.val ∈ D₂ x} := fun n f xs hxs =>
    (hD₂_kind.elim (fun h => (h x).choose_spec.1)
      (fun h => (h x).1.choose_spec.choose_spec.1)) n f (fun i => ⟨xs i, hD₂_sub x (hxs i)⟩) hxs
  exact hD₂_kind.elim
    (fun hba => ⟨.binAbs, .inl rfl, (hsub₁ x).2.2, hne', hss, hsubA, hba x⟩)
    (fun hcent => ⟨.central, .inr rfl, (hsub₁ x).2.2, hne', hss, hsubA, hcent x⟩)

end

/-- Non-emptiness of `arcConsistentClosure` under a single-variable central or PC typed strong step
inside a global strong 1-consistent reduction `D₁` (via `disjoint_typedStrongStep_classify` on a
minimal triple `Fin 3`). -/
theorem arcConsistentClosure_nonempty_of_central_or_pc {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (x₀ : Fin I.numVars) {B : Set (Fin d)}
    {k : StrongStepKind} {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hk : k = .central ∨ k = .pc)
    (hstep : (I.domWNUAlg d w hw_idem hpoly x₀).IsTypedStrongStep k σ
      {a | a.val ∈ D₁ x₀} {a | a.val ∈ B}) (y : Fin I.numVars) :
    (arcConsistentClosure d I (Function.update D₁ x₀ B) y).Nonempty := by
  classical
  let U := Function.update D₁ x₀ B
  obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, _, hblk⟩ :=
    exists_acyclicCovering_blocking_arcConsistentClosure hwf
      (isLocallyNonempty_of_isOneConsistentFamily hwf hD₁.1) hcc.1 U y
  have hcs := MultiSortedCSP.isCovering_spec.{0} hcovT
  have hpolyT : T.HasPolymorphism d w := hcs.2.2.2.2.1 hpoly
  obtain ⟨_, hText, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T hwfT
    (hcs.2.2.1 hcc.1) hlocT hacycT
  let Sol : Set (∀ v : Fin T.numVars, I.domSet d (φ v).val) :=
    {u | (fun v => (u v).val) ∈ T.solutionSet d}
  have hSol : (IdemAlg.pi fun v : Fin T.numVars => I.domWNUAlg d w hw_idem hpoly (φ v)).IsSubalg
      Sol := by
    rintro n ⟨rfl⟩ u hu
    exact (isSubalg_solutionSet_wnu hw_idem hpolyT).op_mem (IdemAlg.wnuOp n)
      (fun j v => (u j v).val) hu
  let A := hSol.subtypeAlg
  let mk (τ) (hτ : τ ∈ T.solutionSet d) : Sol := ⟨fun v => ⟨τ v, (hcovT.1 v).subset (hτ.1 v)⟩, hτ⟩
  have htA : A.HasTaylorTerm := (hasTaylorTerm_pi_of_finite _ fun v => ht (φ v)).subtype hSol
  have hsd : IsSubdirectPi Sol := fun v a => by
    obtain ⟨τ, hτ, hτv⟩ := hText v a.val ((hcovT.1 v).symm.subset a.property)
    exact ⟨(mk τ hτ).val, hτ, Subtype.ext hτv⟩
  obtain ⟨hwfT', hdomT', _, h1T', hlocT', hacycT', hpullT', _⟩ :=
    restrictAllDoms_covering_spec hwfT hwf hcc.1 hcovT hD₁.1
  obtain ⟨hT'ne, hT'ext, _⟩ :=
    MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfT' h1T' hlocT' (hacycT' hacycT)
  let X : Set Sol := {u | ∀ v, (u.val v).val ∈ D₁ (φ v)}
  have hXne : X.Nonempty := by
    obtain ⟨τ, hτ⟩ := hT'ne
    obtain ⟨hτT, hτD⟩ := hpullT' τ hτ
    exact ⟨mk τ hτT, hτD⟩
  have hX : A.IsGlobalStrongSubalg Set.univ X := by
    simpa only [Set.mem_univ, implies_true, Set.ofPred_true, Set.mem_ofPred_eq, A, X] using
      isGlobalStrongSubalg_inter_subdirectPi (fun v => I.domWNUAlg d w hw_idem hpoly (φ v))
        (fun v => ht (φ v)) hSol hsd (B := fun _ => Set.univ) (C := fun v => {a | a.val ∈ D₁ (φ v)})
        (fun v => .refl ⟨hXne.choose.val v, trivial⟩ (isSubalg_univ _)) (fun v => hD₁.2 (φ v)) hXne
  let ι₀ := {v : Fin T.numVars // φ v = x₀}
  let ev (v : ι₀) (u : Sol) : I.domSet d x₀.val :=
    ⟨(u.val v.val).val, (Set.ext_iff.mp (congrArg (I.domSet d ∘ Fin.val) v.property) _).mp
      (u.val v.val).property⟩
  have hev (v : ι₀) : ∀ {n} (g : (IdemAlg.wnuSig m).toLanguage.Functions n) (a : Fin n → Sol),
      ev v (A.op g a) = (I.domWNUAlg d w hw_idem hpoly x₀).op g (ev v ∘ a) :=
    fun {n} g _ => match n, g with | _, ⟨rfl⟩ => Subtype.ext rfl
  have hevS (v : ι₀) : Function.Surjective (ev v) := fun a => by
    obtain ⟨τ, hτ, hτv⟩ := hText v.val a.val
      ((hcovT.1 v.val).symm.subset (v.property.symm ▸ a.property))
    exact ⟨mk τ hτ, Subtype.ext hτv⟩
  obtain ⟨⟨b₀, hb₀I⟩, hb₀B⟩ := hstep.2.1
  obtain ⟨u, huX, huC⟩ := iInter_nonempty_of_central_or_pc_family htA hk hX
    (σ := fun v : ι₀ => {p | (ev v p.1, ev v p.2) ∈ σ})
    (Y := fun v : ι₀ => ev v ⁻¹' {a | a.val ∈ D₁ x₀})
    (C := fun v : ι₀ => ev v ⁻¹' {a | a.val ∈ B})
    (fun v => isGlobalStrongSubalg_preimage_of_surjHom (ev v) (hev v) (hevS v) (hD₁.2 x₀))
    (fun v => isTypedStrongStep_preimage_of_surjHom htA (ht x₀) (ev v) (hev v) (hevS v) hstep)
    (fun v u hu => (Set.ext_iff.mp (congrArg D₁ v.property) _).mp (hu v.val))
    (fun v => by
      obtain ⟨τ, hτ, hτv⟩ := hT'ext v.val b₀
        ((hdomT' v.val).symm.subset (v.property.symm ▸ hstep.2.2.1.subset hb₀B))
      obtain ⟨hτT, hτD⟩ := hpullT' τ hτ
      exact ⟨mk τ hτT, hτD, by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, ev, mk, hτv] using hb₀B⟩)
    (fun v₁ v₂ => by
      obtain ⟨τ, hτ, hτ1, hτ2⟩ := acyclicCovering_pair_extends_of_cycleConsistent hcc hwfT
        hacycT hconnT hcovT v₁.val v₂.val (v₁.property.trans v₂.property.symm)
        (v₁.property.symm ▸ hb₀I)
      exact ⟨mk τ hτ,
        by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, ev, mk, hτ1] using hb₀B,
        by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, ev, mk, hτ2] using hb₀B⟩)
  refine ⟨(u.val u₀).val, hblk (fun v => (u.val v).val) u.property fun v => ?_⟩
  by_cases hv : φ v = x₀
  · exact (Set.ext_iff.mp (congrArg U hv) _).mpr (by
      have h : (u.val v).val ∈ B := Set.mem_iInter.mp huC ⟨v, hv⟩
      simpa only [U, Function.update_self] using h)
  · simpa only [U, Function.update_of_ne hv] using huX v

public section

/-- If `D_top` is pointwise globally strong inside `I.domSet` and its arc-consistency closure is
pointwise nonempty, then that closure is a global strong reduction of `I`. -/
theorem cor_existence_of_tree_coverings {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (h1 : I.Is1Consistent d)
    (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D_top : Fin I.numVars → Set (Fin d)}
    (hD_top : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D_top x})
    (hne : ∀ x, (arcConsistentClosure d I D_top x).Nonempty) :
    IsGlobalStrongReduction I w hw_idem hpoly (arcConsistentClosure d I D_top) := by
  classical
  let C := arcConsistentClosure d I D_top
  have hfix : arcRound d I C = C := arcRound_iter_fixpoint D_top
  have hCD : ∀ x, C x ⊆ D_top x := arcRound_iter_subset D_top (I.numVars * d + 1)
  have hCsub : ∀ x, C x ⊆ I.domSet d x.val :=
    fun x => congrFun hfix x ▸ (arcRound_subset C x).trans Set.inter_subset_right
  have h1C : IsOneConsistentFamily d I C :=
    (arcRound_eq_self_iff_isOneConsistent hwf hloc hne hCsub).mp hfix
  refine ⟨h1C, fun x => ?_⟩
  let bad : Finset (Fin d) :=
    Finset.univ.filter fun a => a ∈ I.domSet d x.val ∧ a ∉ C x
  obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, _, hcovT, hφu₀, hblk⟩ :=
    exists_acyclicCovering_blocking_finset hwf hloc h1 D_top x bad
      fun _ ha => (Finset.mem_filter.mp ha).2
  have hcov_spec := MultiSortedCSP.isCovering_spec.{0} hcovT
  have hpolyT : T.HasPolymorphism d w := hcov_spec.2.2.2.2.1 hpoly
  have h1T : T.Is1Consistent d := hcov_spec.2.2.1 h1
  obtain ⟨_, hText, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T hwfT h1T hlocT hacycT
  let A_T := fun v : Fin T.numVars => T.domWNUAlg d w hw_idem hpolyT v
  let R : Set (∀ v : Fin T.numVars, T.domSet d v.val) :=
    {t | (fun v => (t v).val) ∈ T.solutionSet d}
  have hR : (IdemAlg.pi A_T).IsSubalg R :=
    (isSubalg_solutionSet_wnu hw_idem hpolyT).preimage (A := IdemAlg.pi A_T)
      (fun t : ∀ v : Fin T.numVars, T.domSet d v.val => fun v => (t v).val)
      (fun {_} ⟨hn⟩ _ => by
        cases hn
        rfl)
  have hsd : IsSubdirectPi R := fun v a => by
    obtain ⟨σ, hσ, hσv⟩ := hText v a.val a.property
    exact ⟨fun u => ⟨σ u, hσ.1 u⟩, hσ, Subtype.ext hσv⟩
  have htT : ∀ v, (A_T v).HasTaylorTerm := fun v =>
    hasTaylorTerm_domWNUAlg_of_domEq hw_idem (hcovT.1 v) (ht (φ v))
  have hgs_domEq : ∀ {I₁ I₂ : MultiSortedCSP} {hp₁ : I₁.HasPolymorphism d w}
      {hp₂ : I₂.HasPolymorphism d w} {v₁ : Fin I₁.numVars} {v₂ : Fin I₂.numVars}
      {S : Set (Fin d)}, I₁.domSet d v₁.val = I₂.domSet d v₂.val →
      (I₂.domWNUAlg d w hw_idem hp₂ v₂).IsGlobalStrongSubalg Set.univ {a | a.val ∈ S} →
      (I₁.domWNUAlg d w hw_idem hp₁ v₁).IsGlobalStrongSubalg Set.univ {a | a.val ∈ S} :=
    fun heq h => isGlobalStrongSubalg_preimage_of_surjHom
      (A := MultiSortedCSP.domWNUAlg _ d w hw_idem _ _)
      (A' := MultiSortedCSP.domWNUAlg _ d w hw_idem _ _)
      (fun a => ⟨a.val, heq.subset a.property⟩)
      (fun {_} ⟨hn⟩ _ => by
        cases hn
        rfl)
      (fun a => ⟨⟨a.val, heq.symm.subset a.property⟩, rfl⟩) h
  have hgs_top : ∀ v, (A_T v).IsGlobalStrongSubalg Set.univ {a | a.val ∈ D_top (φ v)} :=
    fun v => hgs_domEq (hcovT.1 v) (hD_top (φ v))
  let R_top : Set R := {t | ∀ v, (t.val v).val ∈ D_top (φ v)}
  obtain ⟨hwfT', hdomT', _, h1T', hlocT', hacyc_imp, hsolT', _⟩ :=
    restrictAllDoms_covering_spec hwfT hwf h1 hcovT h1C
  obtain ⟨_, hText', _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfT' h1T' hlocT'
    (hacyc_imp hacycT)
  have hextC : ∀ a ∈ C x, ∃ t ∈ R_top, (t.val u₀).val = a := fun a ha => by
    obtain ⟨σ, hσ', hσu₀⟩ := hText' u₀ a ((hdomT' u₀).symm.subset (hφu₀ ▸ ha))
    obtain ⟨hσ, hσC⟩ := hsolT' σ hσ'
    exact ⟨⟨fun v => ⟨σ v, hσ.1 v⟩, hσ⟩, fun v => hCD (φ v) (hσC v), hσu₀⟩
  have hR_top_ne : R_top.Nonempty :=
    let ⟨a, ha⟩ := hne x
    let ⟨t, ht_top, _⟩ := hextC a ha
    ⟨t, ht_top⟩
  have hgs_R : hR.subtypeAlg.IsGlobalStrongSubalg Set.univ R_top := by
    have h := isGlobalStrongSubalg_inter_subdirectPi A_T htT hR hsd
      (fun v => .refl ((hgs_top v).nonempty_left) (isSubalg_univ _)) hgs_top hR_top_ne
    rwa [show {t : R | ∀ v, t.val v ∈ Set.univ} = Set.univ from
      Set.eq_univ_of_forall fun _ _ => trivial] at h
  have hproj_eq : (fun t : R => t.val u₀) '' R_top = {a : T.domSet d u₀.val | a.val ∈ C x} :=
    Set.ext fun a => ⟨by
        rintro ⟨t, ht_top, rfl⟩
        by_contra hnot
        have hmem_bad : (t.val u₀).val ∈ bad := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hφu₀ ▸ (hcovT.1 u₀).subset (t.val u₀).property, hnot⟩
        exact hblk _ hmem_bad (fun v => (t.val v).val) t.property ht_top rfl,
      fun ha => let ⟨t, ht_top, htu⟩ := hextC a.val ha
        ⟨t, ht_top, Subtype.ext htu⟩⟩
  have hsurj_u₀ : Function.Surjective (fun t : R => t.val u₀) := fun a =>
    let ⟨t, htR, htu⟩ := hsd u₀ a
    ⟨⟨t, htR⟩, htu⟩
  have hgs_u₀ : (A_T u₀).IsGlobalStrongSubalg Set.univ {a : T.domSet d u₀.val | a.val ∈ C x} := by
    have h := isGlobalStrongSubalg_image_of_surjHom (A' := A_T u₀)
      ((hasTaylorTerm_pi_of_finite A_T htT).subtype hR)
      (fun t : R => t.val u₀) (fun _ _ => rfl) hsurj_u₀
      (.refl (hR_top_ne.mono (Set.subset_univ _)) (isSubalg_univ _)) hgs_R
    rw [Set.image_univ, hsurj_u₀.range_eq, hproj_eq] at h
    exact h
  exact hgs_domEq (hφu₀ ▸ (hcovT.1 u₀).symm) hgs_u₀

/-- Build a single connected acyclic covering rooted at `x` simultaneously blocking
`arcConsistentClosure d I (F b) x` for every `b ∈ s`. -/
theorem exists_universal_blocking_tree {d : ℕ} {I : MultiSortedCSP} {ι : Type*}
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (h1 : I.Is1Consistent d)
    (x : Fin I.numVars) (s : Finset ι) (F : ι → Fin I.numVars → Set (Fin d)) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.Is1Consistent d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = x ∧
      ∀ b ∈ s, ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ F b (φ v)) →
        σ u₀ ∈ arcConsistentClosure d I (F b) x := by
  classical
  suffices h : ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = x ∧
      ∀ b ∈ s, ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ F b (φ v)) →
        σ u₀ ∈ arcConsistentClosure d I (F b) x by
    obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, hblk⟩ := h
    exact ⟨T, φ, u₀, hwfT, (MultiSortedCSP.isCovering_spec.{0} hcovT).2.2.1 h1,
      hlocT, hacycT, hconnT, hcovT, hφ, hblk⟩
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ⟩ :=
      singleVar_acyclicCovering hwf hloc x
    exact ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, fun _ hb => nomatch hb⟩
  | insert b s _ ih =>
    obtain ⟨T₁, φ₁, u₁, hwf₁, hloc₁, hacyc₁, hconn₁, hcov₁, hφ₁, hblk₁⟩ := ih
    obtain ⟨T₂, φ₂, u₂, hwf₂, hloc₂, hacyc₂, hconn₂, hcov₂, hφ₂, hblk₂⟩ :=
      exists_acyclicCovering_blocking_arcConsistentClosure hwf hloc h1 (F b) x
    obtain ⟨T, φ, u₀, ι₁, ι₂, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, hι₁, hι₂,
      hφ₁', hφ₂', hsol⟩ :=
      glue_acyclicCovering_at_root u₁ u₂ (hφ₁.trans hφ₂.symm) hwf₁ hwf₂ hloc₁ hloc₂
        hacyc₁ hacyc₂ hconn₁ hconn₂ hcov₁ hcov₂
    refine ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ.trans hφ₁,
      fun b' hb' σ hσ hσF => ?_⟩
    rcases Finset.mem_insert.mp hb' with rfl | hbs
    · rw [← hι₂]
      exact hblk₂ (σ ∘ ι₂) (hsol σ hσ).2 (fun v => hφ₂' v ▸ hσF (ι₂ v))
    · rw [← hι₁]
      exact hblk₁ b' hbs (σ ∘ ι₁) (hsol σ hσ).1 (fun v => hφ₁' v ▸ hσF (ι₁ v))

end

/-- Build a connected acyclic covering realizing a valid constraint path `p` from `x` to `y`. -/
theorem exists_acyclicCovering_path {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true)
    {x y : Fin I.numVars} {p : List PathStep} (hp : I.IsPath x.val y.val p) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (ux uy : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ ux = x ∧ φ uy = y := by
  induction p generalizing x with
  | nil =>
    obtain ⟨T, φ, u₀, h1, h2, h3, h4, h5, h6⟩ := singleVar_acyclicCovering hwf hloc x
    exact ⟨T, φ, u₀, u₀, h1, h2, h3, h4, h5, h6, h6.trans (Fin.ext hp)⟩
  | cons s ps ih =>
    obtain ⟨zv, ⟨hc, ⟨hi, hsx⟩, ⟨hj, hsz⟩⟩, hps⟩ := hp
    let zm : Fin I.numVars := ⟨zv, (hwf.2.2 _ hc).1 zv (hsz ▸ List.getElem_mem hj)⟩
    obtain ⟨T₁, φ₁, κ, wf₁, loc₁, ac₁, co₁, cv₁, hκ, _⟩ :=
      singleConstraint_acyclicCovering hwf hloc hc
    obtain ⟨T₂, φ₂, u₂, uy, wf₂, loc₂, ac₂, co₂, cv₂, hφ₂, hφy⟩ := ih (x := zm) hps
    have heq : φ₁ (κ ⟨s.dstPos, hj⟩) = φ₂ u₂ :=
      (hκ _).trans ((Fin.ext hsz).trans hφ₂.symm)
    obtain ⟨T, φ, _, ι₁, ι₂, wfT, locT, acT, coT, cvT, _, _, _, hι₁, hι₂, _⟩ :=
      glue_acyclicCovering_at_root (κ ⟨s.dstPos, hj⟩) u₂ heq wf₁ wf₂ loc₁ loc₂ ac₁ ac₂ co₁ co₂
        cv₁ cv₂
    exact ⟨T, φ, ι₁ (κ ⟨s.srcPos, hi⟩), ι₂ uy, wfT, locT, acT, coT, cvT,
      (hι₁ _).trans ((hκ _).trans (Fin.ext hsx)), (hι₂ _).trans hφy⟩

/-- Single-update blocking tree rooted at `z`: if `arcConsistentClosure d I` of
`Function.update D₁ z B` vanishes at some variable `x`, active connectivity yields a connected
acyclic covering rooted at `z` with no solution inside `Function.update D₁ z B`. -/
theorem exists_acyclicCovering_blocking_empty_update {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (h1 : I.Is1Consistent d)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsOneConsistentFamily d I D₁)
    (hact_conn : ∀ c₁ ∈ I.constraints, ∀ x ∈ c₁.scope,
      ∀ c₂ ∈ I.constraints, ∀ y ∈ c₂.scope, ∃ p : List PathStep, I.IsPath x y p)
    (z : Fin I.numVars) {B : Set (Fin d)} (hBsub : B ⊆ D₁ z)
    (hempty : ∃ x : Fin I.numVars, arcConsistentClosure d I (Function.update D₁ z B) x = ∅) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = z ∧
      ∀ τ ∈ T.solutionSet d, ¬ (∀ v, τ v ∈ Function.update D₁ z B (φ v)) := by
  have hloc : I.isLocallyNonempty = true := isLocallyNonempty_of_isOneConsistentFamily hwf hD₁
  obtain ⟨x, hx⟩ := hempty
  let U := Function.update D₁ z B
  obtain ⟨T₂, φ₂, u₂, wf₂, loc₂, ac₂, co₂, cv₂, hφ₂, hblk₂⟩ :=
    exists_acyclicCovering_blocking_arcConsistentClosure hwf hloc h1 U x
  have hzx : ∃ p, I.IsPath z.val x.val p := by
    by_cases hxz : x = z
    · exact ⟨[], congrArg Fin.val hxz.symm⟩
    have hact_z : ∃ c ∈ I.constraints, z.val ∈ c.scope := by
      by_contra hn
      push Not at hn
      have hfix : arcRound d I U = U := funext fun y => Set.ext fun a => by
        refine ⟨fun h => h.1.1, fun ha => ⟨⟨ha, ?_⟩, fun c hc i hi => ?_⟩⟩
        · rcases eq_or_ne y z with rfl | hyz
          · exact hD₁.2.1 y (hBsub (by simpa only [U, Function.update_self] using ha))
          · exact hD₁.2.1 y (by simpa only [U, Function.update_of_ne hyz] using ha)
        · have hyz : y ≠ z := fun h => hn c hc (h ▸ hi ▸ List.getElem_mem i.isLt)
          have haD : a ∈ D₁ y := by simpa only [U, Function.update_of_ne hyz] using ha
          obtain ⟨_, hdomR⟩ := restrictAllDoms_spec hwf D₁
          obtain ⟨t, ht, hti⟩ := hD₁.2.2.1.2 _ (List.mem_map_of_mem hc) i a
            (by
              change a ∈ (restrictAllDoms d I D₁).domSet d c.scope[i.val]
              rw [hi, hdomR y]
              exact ⟨hD₁.2.1 y haD, haD⟩)
          obtain ⟨htc, htdom, htag⟩ := ((filterConstraint_spec _ (hwf.2.2 c hc)).2 t).mp ht
          refine ⟨t, htc, hti, fun j => ?_, htag⟩
          have hj := (hwf.2.2 c hc).1 _ (List.getElem_mem j.isLt)
          have hjD := (hdomR ⟨c.scope[j.val], hj⟩).subset (htdom j)
          have hjne : (⟨c.scope[j.val], hj⟩ : Fin I.numVars) ≠ z :=
            fun h => hn c hc ((congrArg Fin.val h) ▸ List.getElem_mem j.isLt)
          exact ⟨hjD.1, hj, by simpa only [U, Function.update_of_ne hjne] using hjD.2⟩
      have he : arcConsistentClosure d I U x = U x := congrFun (Function.iterate_fixed hfix _) x
      rw [he, show U x = D₁ x from Function.update_of_ne hxz _ _] at hx
      exact (hD₁.1 x).ne_empty hx
    have hact_x : ∃ c ∈ I.constraints, x.val ∈ c.scope := by
      by_contra hn
      push Not at hn
      have hkeep : ∀ k, D₁ x ⊆ (arcRound d I)^[k] U x := fun k => by
        induction k with
        | zero =>
          simp only [Function.iterate_zero_apply, U, Function.update_of_ne hxz]
          exact Set.Subset.rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact fun a ha => ⟨⟨ih ha, hD₁.2.1 x ha⟩,
            fun c hc i hi => (hn c hc (hi ▸ List.getElem_mem i.isLt)).elim⟩
      have hsub := hkeep (I.numVars * d + 1)
      change D₁ x ⊆ arcConsistentClosure d I U x at hsub
      rw [hx] at hsub
      exact (hD₁.1 x).ne_empty (Set.subset_empty_iff.mp hsub)
    obtain ⟨c₁, hc₁, hz₁⟩ := hact_z
    obtain ⟨c₂, hc₂, hx₂⟩ := hact_x
    exact hact_conn c₁ hc₁ z.val hz₁ c₂ hc₂ x.val hx₂
  obtain ⟨p, hp⟩ := hzx
  obtain ⟨T₁, φ₁, uz, ux, wf₁, loc₁, ac₁, co₁, cv₁, hφz, hφx⟩ :=
    exists_acyclicCovering_path hwf hloc hp
  obtain ⟨T, φ, _, ι₁, ι₂, wfT, locT, acT, coT, cvT, _, _, _, hι₁, hι₂, hsol⟩ :=
    glue_acyclicCovering_at_root ux u₂ (hφx.trans hφ₂.symm) wf₁ wf₂ loc₁ loc₂ ac₁ ac₂ co₁ co₂
      cv₁ cv₂
  exact ⟨T, φ, ι₁ uz, wfT, locT, acT, coT, cvT, (hι₁ _).trans hφz, fun τ hτ hU =>
    Set.notMem_empty _ (hx ▸ hblk₂ (τ ∘ ι₂) (hsol τ hτ).2 (fun v => hι₂ v ▸ hU (ι₂ v)))⟩

public section

/-- Build a single connected acyclic covering rooted at `z` simultaneously blocking every
single-variable update `Function.update D₁ z (F b)` (`b ∈ s`) whose arc-consistency closure
vanishes at some variable. -/
theorem exists_acyclicCovering_blocking_empty_updates {d : ℕ} {I : MultiSortedCSP} {ι : Type*}
    (hwf : I.WellFormed d) (h1 : I.Is1Consistent d)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsOneConsistentFamily d I D₁)
    (hact_conn : ∀ c₁ ∈ I.constraints, ∀ x ∈ c₁.scope,
      ∀ c₂ ∈ I.constraints, ∀ y ∈ c₂.scope, ∃ p : List PathStep, I.IsPath x y p)
    (z : Fin I.numVars) (s : Finset ι) (F : ι → Set (Fin d))
    (hF_sub : ∀ b ∈ s, F b ⊆ D₁ z)
    (hempty : ∀ b ∈ s,
      ∃ x : Fin I.numVars, arcConsistentClosure d I (Function.update D₁ z (F b)) x = ∅) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.Is1Consistent d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = z ∧
      ∀ b ∈ s, ∀ τ ∈ T.solutionSet d, ¬ (∀ v, τ v ∈ Function.update D₁ z (F b) (φ v)) := by
  classical
  have hloc : I.isLocallyNonempty = true := isLocallyNonempty_of_isOneConsistentFamily hwf hD₁
  suffices h : ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = z ∧
      ∀ b ∈ s, ∀ τ ∈ T.solutionSet d, ¬ (∀ v, τ v ∈ Function.update D₁ z (F b) (φ v)) by
    obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, hblk⟩ := h
    exact ⟨T, φ, u₀, hwfT, (MultiSortedCSP.isCovering_spec.{0} hcovT).2.2.1 h1,
      hlocT, hacycT, hconnT, hcovT, hφ, hblk⟩
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ⟩ :=
      singleVar_acyclicCovering hwf hloc z
    exact ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, fun _ hb => nomatch hb⟩
  | insert b s _ ih =>
    obtain ⟨T₁, φ₁, u₁, wf₁, loc₁, ac₁, co₁, cv₁, hφ₁, hb₁⟩ :=
      ih (fun _ h => hF_sub _ (Finset.mem_insert_of_mem h))
        (fun _ h => hempty _ (Finset.mem_insert_of_mem h))
    obtain ⟨T₂, φ₂, u₂, wf₂, loc₂, ac₂, co₂, cv₂, hφ₂, hb₂⟩ :=
      exists_acyclicCovering_blocking_empty_update hwf h1 hD₁ hact_conn z
        (hF_sub b (Finset.mem_insert_self b s)) (hempty b (Finset.mem_insert_self b s))
    obtain ⟨T, φ, u₀, ι₁, ι₂, wfT, locT, acT, coT, cvT, hφ₀, _, _, hι₁, hι₂, hsol⟩ :=
      glue_acyclicCovering_at_root u₁ u₂ (hφ₁.trans hφ₂.symm) wf₁ wf₂ loc₁ loc₂ ac₁ ac₂ co₁ co₂
        cv₁ cv₂
    refine ⟨T, φ, u₀, wfT, locT, acT, coT, cvT, hφ₀.trans hφ₁, fun a ha τ hτ hU => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact hb₂ (τ ∘ ι₂) (hsol τ hτ).2 fun v => hι₂ v ▸ hU (ι₂ v)
    · exact hb₁ a haS (τ ∘ ι₁) (hsol τ hτ).1 fun v => hι₁ v ▸ hU (ι₁ v)

/-- In a connected acyclic 1-consistent CSP `T`, any two variables `v₁, v₂` are joined by a path
`p` every pair of which extends to a global solution of `T`. -/
theorem exists_simple_path_pair_extends_of_acyclic {d : ℕ} {T : MultiSortedCSP}
    (hwf : T.WellFormed d) (h1 : T.Is1Consistent d)
    (hacyc : T.incidenceGraph.IsAcyclic) (hconn : T.incidenceGraph.Connected)
    (v₁ v₂ : Fin T.numVars) :
    ∃ p : List PathStep, T.IsPath v₁.val v₂.val p ∧
      ∀ a₁ a₂ : Fin d, a₁ ∈ T.domSet d v₁.val → (a₁, a₂) ∈ pathRel d p →
        ∃ σ ∈ T.solutionSet d, σ v₁ = a₁ ∧ σ v₂ = a₂ := by
  let hT : T.incidenceGraph.IsTree := ⟨hconn, hacyc⟩
  let mkStep (k : Fin T.constraints.length) (x z : Fin T.numVars) : PathStep :=
    ⟨T.constraints[k], T.constraints[k].scope.idxOf x.val, T.constraints[k].scope.idxOf z.val⟩
  let walkM (u v : Fin T.numVars ⊕ Fin T.constraints.length) : Type :=
    match v with
    | .inr _ => PUnit
    | .inl y => match u with
      | .inl x => {p : List PathStep // T.IsPath x.val y.val p}
      | .inr k => ∀ x : Fin T.numVars, T.incidenceGraph.Adj (.inl x) (.inr k) →
          {p : List PathStep // T.IsPath x.val y.val p}
  let walk {u v} (q : T.incidenceGraph.Walk u v) : walkM u v :=
    SimpleGraph.Walk.rec (motive := fun u v _ => walkM u v)
      (fun {u} => match u with | .inl _ => ⟨[], rfl⟩ | .inr _ => ⟨⟩)
      (fun {u w v} h _ ih => match v, u, w, h, ih with
        | .inl _, .inl x, .inr _, h, ih => ih x h
        | .inl _, .inr k, .inl z, h, ih => fun x hx =>
          ⟨mkStep k x z :: ih.val, ⟨z.val, ⟨List.getElem_mem k.isLt,
            ⟨List.idxOf_lt_length_iff.mpr hx, List.getElem_idxOf _⟩,
            ⟨List.idxOf_lt_length_iff.mpr h, List.getElem_idxOf _⟩⟩, ih.property⟩⟩
        | .inl _, .inl _, .inl _, h, _ => h.elim
        | .inl _, .inr _, .inr _, h, _ => h.elim
        | .inr _, _, _, _, _ => ⟨⟩) q
  let canon (x : Fin T.numVars) : List PathStep := (walk (hT.pathTo (.inl v₂) (.inl x))).val
  have hq_cons : ∀ {u w} (h : T.incidenceGraph.Adj u w), u ≠ .inl v₂ →
      hT.parent (.inl v₂) u = w → hT.pathTo (.inl v₂) u = .cons h (hT.pathTo (.inl v₂) w) :=
    fun {u w} h hne hp => (hT.eq_pathTo (.inl v₂) ((hT.isPath_pathTo (.inl v₂) w).cons
      (fun hmem => by
        have hlen := hT.length_pathTo_parent (.inl v₂) hne
        rw [hp, ← hT.eq_pathTo (.inl v₂) ((hT.isPath_pathTo (.inl v₂) w).dropUntil hmem)] at hlen
        have hsp := congrArg SimpleGraph.Walk.length
          (SimpleGraph.Walk.take_spec (hT.pathTo (.inl v₂) w) hmem)
        rw [SimpleGraph.Walk.length_append] at hsp
        omega) (h := h))).symm
  have hmono : ∀ (ps : List PathStep) (x : Fin T.numVars) {a b : Fin d},
      T.IsPath x.val v₂.val ps → a ∈ T.domSet d x.val →
      (a, b) ∈ pathRel d (canon x) → (a, b) ∈ pathRel d ps := by
    intro ps x a b hp ha hrel
    induction ps generalizing x a with
    | nil =>
      cases Fin.ext hp
      exact (show canon v₂ = [] from
        congrArg (fun q : T.incidenceGraph.Walk (.inl v₂) (.inl v₂) => (walk q).val)
          (hT.pathTo_self (.inl v₂))) ▸ hrel
    | cons s ps ih =>
      rcases s with ⟨c, src, dst⟩
      obtain ⟨zv, ⟨hc, ⟨hi, hsx⟩, ⟨hj, hsz⟩⟩, hps⟩ := hp
      dsimp only at hc hi hsx hj hsz
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc
      let k : Fin T.constraints.length := ⟨j, hj_lt⟩
      let z : Fin T.numVars := ⟨zv, (hwf.2.2 _ hc).1 zv (hsz ▸ List.getElem_mem hj)⟩
      let idx (v : Fin T.numVars) (hv : T.incidenceGraph.Adj (.inl v) (.inr k)) :
          Fin T.constraints[k].scope.length :=
        ⟨T.constraints[k].scope.idxOf v.val, List.idxOf_lt_length_iff.mpr hv⟩
      have hxk : T.incidenceGraph.Adj (.inl x) (.inr k) :=
        show x.val ∈ T.constraints[j].scope from hsx ▸ List.getElem_mem hi
      have hzk : T.incidenceGraph.Adj (.inl z) (.inr k) :=
        show z.val ∈ T.constraints[j].scope from hsz ▸ List.getElem_mem hj
      have hkne : (Sum.inr k : Fin T.numVars ⊕ Fin T.constraints.length) ≠ .inl v₂ :=
        Sum.inr_ne_inl
      obtain ⟨w, hpw⟩ : ∃ w, hT.parent (.inl v₂) (.inr k) = .inl w := by
        cases h : hT.parent (.inl v₂) (.inr k) with
        | inl w => exact ⟨w, rfl⟩
        | inr _ => exact (h ▸ hT.adj_parent (.inl v₂) hkne).elim
      have hwk : T.incidenceGraph.Adj (.inl w) (.inr k) :=
        (hpw ▸ hT.adj_parent (.inl v₂) hkne).symm
      have hcw : ∀ y (hyk : T.incidenceGraph.Adj (.inl y) (.inr k)), y ≠ w →
          canon y = mkStep k y w :: canon w := fun y hyk hyw => by
        obtain ⟨hyne, hpy⟩ := ((hT.adj_iff_parent (.inl v₂)).mp hyk).resolve_right
          fun h => hyw (Sum.inl.inj (h.2.symm.trans hpw))
        change (walk (hT.pathTo (.inl v₂) (.inl y))).val = _
        rw [hq_cons hyk hyne hpy, hq_cons hwk.symm hkne hpw]
      obtain ⟨t, ht, hta, htw⟩ : ∃ t : Fin T.constraints[k].scope.length → Fin d,
          t ∈ T.constraints[k].relSet d ∧ t (idx x hxk) = a ∧
          (t (idx w hwk), b) ∈ pathRel d (canon w) := by
        by_cases hxw : x = w
        · subst hxw
          obtain ⟨t, ht, hta⟩ :=
            h1.2 _ hc (idx x hxk) a ((List.getElem_idxOf (idx x hxk).isLt).symm ▸ ha)
          exact ⟨t, ht, hta, hta.symm ▸ hrel⟩
        · obtain ⟨u, ⟨_, _, t, ht, hta, htu⟩, hub⟩ := hcw x hxk hxw ▸ hrel
          exact ⟨t, ht, hta, htu.symm ▸ hub⟩
      have htb : (t (idx z hzk), b) ∈ pathRel d (canon z) :=
        if hzw : z = w then hzw ▸ htw
        else (hcw z hzk hzw).symm ▸
          ⟨t (idx w hwk), ⟨(idx z hzk).isLt, (idx w hwk).isLt, t, ht, rfl, rfl⟩, htw⟩
      have hrep := (h1.1 _ hc t ht).2
      refine ⟨t (idx z hzk), ⟨hi, hj, t, ht,
        (hrep ⟨src, hi⟩ (idx x hxk) (hsx.trans (List.getElem_idxOf _).symm)).trans hta,
        hrep ⟨dst, hj⟩ (idx z hzk) (hsz.trans (List.getElem_idxOf _).symm)⟩,
        ih z hps (List.getElem_idxOf (idx z hzk).isLt ▸ (h1.1 _ hc t ht).1 (idx z hzk)) htb⟩
  refine ⟨canon v₁, (walk (hT.pathTo (.inl v₂) (.inl v₁))).property, fun a₁ a₂ ha₁ hrel => ?_⟩
  obtain ⟨σ, hσ, hσ₂, hσ₁⟩ :=
    acyclic_pair_extends_of_pathRel hwf h1 hacyc hconn v₂ v₁ ha₁ fun ps hps =>
      hmono ps v₁ hps ha₁ hrel
  exact ⟨σ, hσ, hσ₁, hσ₂⟩

/-- Given a 1-consistent global strong reduction `D₁` of a cycle-consistent instance `I` and a
single-variable binary-absorbing, central, or PC reduction `B ⊆ D₁ x₀`, `arcConsistentClosure` of
`Function.update D₁ x₀ B` is a nonempty global strong reduction preserving BA/centrality. -/
theorem exists_oneConsistent_of_binAbs_central_or_pc {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)} (hD₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁)
    (hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁)
    (x₀ : Fin I.numVars) {B : Set (Fin d)} (hBne : B.Nonempty) (hBsub : B ⊆ D₁ x₀)
    (hB : (hsub₁ x₀).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ B} ∨
          (hsub₁ x₀).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ B} ∨
          ∃ σ, (I.domWNUAlg d w hw_idem hpoly x₀).IsPCCong σ ∧
            (I.domWNUAlg d w hw_idem hpoly x₀).IsDividingStep σ
              {a | a.val ∈ D₁ x₀} {a | a.val ∈ B}) :
    let D₂ := arcConsistentClosure d I (Function.update D₁ x₀ B)
    IsGlobalStrongReduction I w hw_idem hpoly D₂ ∧
    (∀ x, D₂ x ⊆ D₁ x) ∧ D₂ x₀ ⊆ B ∧
    ((hsub₁ x₀).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ B} →
      ∀ x, (hsub₁ x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ x}) ∧
    ((hsub₁ x₀).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ B} →
      ∀ x, (hsub₁ x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ x}) := by
  intro D₂
  let U := Function.update D₁ x₀ B
  have hUD (x : Fin I.numVars) : U x ⊆ D₁ x := by
    by_cases hx : x = x₀
    · subst hx
      exact (show U x = B from Function.update_self x B D₁).symm ▸ hBsub
    · exact (show U x = D₁ x from Function.update_of_ne hx B D₁).symm ▸ Set.Subset.rfl
  have hD₂U : ∀ x, D₂ x ⊆ U x := arcRound_iter_subset U (I.numVars * d + 1)
  have hBsubA : (I.domWNUAlg d w hw_idem hpoly x₀).IsSubalg {a | a.val ∈ B} := by
    rcases hB with ⟨_, ht⟩ | ⟨⟨_, _, ht⟩, _⟩ | ⟨_, _, ⟨hirr, _⟩, a₀, _, hEq⟩
    · exact fun n g xs hxs => ht.1.op_mem g (fun k => ⟨xs k, hBsub (hxs k)⟩) hxs
    · exact fun n g xs hxs => ht.1.op_mem g (fun k => ⟨xs k, hBsub (hxs k)⟩) hxs
    · rw [hEq]
      exact (hsub₁ x₀).2.2.inter (hirr.1.isSubalg_class a₀)
  have hBneA : ({a : I.domSet d x₀.val | a.val ∈ B}).Nonempty :=
    let ⟨b, hb⟩ := hBne
    ⟨⟨b, (hsub₁ x₀).2.1 (hBsub hb)⟩, hb⟩
  have hD₂_gs : IsGlobalStrongReduction I w hw_idem hpoly D₂ := by
    by_cases hBeq : B = D₁ x₀
    · have hD₁fix : arcRound d I D₁ = D₁ :=
        (arcRound_eq_self_iff_isOneConsistent hwf
          (isLocallyNonempty_of_isOneConsistentFamily hwf hD₁.1) hD₁.1.1 hD₁.1.2.1).mpr hD₁.1
      have hD₂eq : D₂ = D₁ := by
        dsimp only [D₂, arcConsistentClosure]
        rw [show Function.update D₁ x₀ B = D₁ by simp only [hBeq, Function.update_eq_self]]
        exact Function.iterate_fixed hD₁fix _
      exact hD₂eq.symm ▸ hD₁
    · have hBss : {a : I.domSet d x₀.val | a.val ∈ B} ⊂ {a | a.val ∈ D₁ x₀} :=
        Set.ssubset_iff_subset_ne.mpr ⟨fun _ ha => hBsub ha, fun heq =>
          hBeq (Set.ext fun b => ⟨fun hb => hBsub hb, fun hb =>
            (Set.ext_iff.mp heq ⟨b, (hsub₁ x₀).2.1 hb⟩).mpr hb⟩)⟩
      have hpair : (∀ y, (arcConsistentClosure d I U y).Nonempty) ∧
          (I.domWNUAlg d w hw_idem hpoly x₀).IsGlobalStrongStep
            {a | a.val ∈ D₁ x₀} {a | a.val ∈ B} := by
        rcases hB with hBA | hCen | ⟨σ, hpc, hdiv⟩
        · exact ⟨arcConsistentClosure_nonempty_of_binAbs hw_idem hwf hpoly hD₁.1 hsub₁ x₀
              hBne hBsub hBA, (hsub₁ x₀).2.2, hBneA, hBss, hBsubA, Or.inl hBA⟩
        · have hts : (I.domWNUAlg d w hw_idem hpoly x₀).IsTypedStrongStep .central Set.univ
              {a | a.val ∈ D₁ x₀} {a | a.val ∈ B} :=
            ⟨(hsub₁ x₀).2.2, hBneA, hBss, hBsubA, hCen⟩
          exact ⟨arcConsistentClosure_nonempty_of_central_or_pc hw_idem hwf hcc hpoly ht hD₁ x₀
              (Or.inl rfl) hts,
            isGlobalStrongStep_iff_exists_isTypedStrongStep.mpr ⟨_, _, hts⟩⟩
        · exact ⟨arcConsistentClosure_nonempty_of_central_or_pc hw_idem hwf hcc hpoly ht hD₁ x₀
              (Or.inr rfl) ⟨(hsub₁ x₀).2.2, hBneA, hBss, hBsubA, hpc, hdiv⟩,
            hdiv.toGlobalStrongStep⟩
      refine cor_existence_of_tree_coverings hw_idem hwf
        (isLocallyNonempty_of_isOneConsistentFamily hwf hD₁.1) hcc.1 hpoly ht
        (fun x => ?_) hpair.1
      by_cases hx : x = x₀
      · subst hx
        simpa only [U, Function.update_self] using
          (hD₁.2 x).trans (.step hpair.2 (.refl hBneA hBsubA))
      · simpa only [U, Function.update_of_ne hx] using hD₁.2 x
  refine ⟨hD₂_gs, fun x => (hD₂U x).trans (hUD x), Function.update_self x₀ B D₁ ▸ hD₂U x₀,
    fun ⟨t, ht⟩ x => ?_, fun hCen x => ?_⟩
  · have hUD_abs (y : Fin I.numVars) :
        (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
          {a | a.val ∈ U y} {a | a.val ∈ D₁ y} := by
      by_cases hy : y = x₀
      · subst hy
        have hUy : U y = B := Function.update_self y B D₁
        refine ⟨hUy.symm ▸ hBsubA, (hsub₁ y).2.2, fun _ ha => hBsub (hUy ▸ ha),
          fun xs j hD hU => ?_⟩
        have hm := ht.2.2.2 (fun k => ⟨xs k, hD k⟩) j (fun _ => trivial) fun k hk =>
          hUy ▸ hU k hk
        have hv : ((hsub₁ y).2.2.subtypeAlg.eval t fun k => ⟨xs k, hD k⟩).val =
            (I.domWNUAlg d w hw_idem hpoly y).eval t xs :=
          (hsub₁ y).2.2.subtypeAlg_eval_val t fun k => ⟨xs k, hD k⟩
        rwa [hUy, Set.mem_ofPred_eq, ← congrArg Subtype.val hv]
      · rw [show U y = D₁ y from Function.update_of_ne hy B D₁]
        exact ⟨(hsub₁ y).2.2, (hsub₁ y).2.2, Set.Subset.rfl,
          fun xs _ hD _ => (hsub₁ y).2.2.eval_mem t hD⟩
    have hD₂_abs :=
      arcConsistentClosure_preserves_isAbsorbingInBy hw_idem hwf hpoly t hD₁.1 hUD_abs x
    refine ⟨t, hD₂_abs.1.preimage Subtype.val fun _ _ => rfl, isSubalg_univ _, Set.subset_univ _,
      fun xs j _ hxs => ?_⟩
    rw [Set.mem_ofPred_eq, (hsub₁ x).2.2.subtypeAlg_eval_val t xs]
    exact hD₂_abs.2.2.2 (Subtype.val ∘ xs) j (fun k => (xs k).property) hxs
  · refine arcConsistentClosure_preserves_isCentralSubalg hw_idem hwf hpoly hD₁.1 hsub₁ hUD
      (fun y => ?_) x
    by_cases hy : y = x₀
    · subst hy
      rw [show {a : {a : I.domSet d y.val // a.val ∈ D₁ y} | a.val.val ∈ U y} =
          {a | a.val.val ∈ B} from
        Set.ext fun _ => by simp only [Set.mem_ofPred_eq, U, Function.update_self]]
      exact hCen
    · have huniv : {a : {a : I.domSet d y.val // a.val ∈ D₁ y} | a.val.val ∈ U y} = Set.univ :=
        Set.eq_univ_of_forall fun a => by
          simpa only [U, Function.update_of_ne hy, Set.mem_ofPred_eq] using a.property
      exact huniv.symm ▸ central_univ (hsub₁ y).2.2.subtypeAlg

/-- Along any valid path `p` in a 1-consistent, critical, connected linear-type instance `I`, there
is a congruence bridge from `conAt` of the start occurrence to `conAt` of the end occurrence whose
diagonal trace contains `pathRel d p`. -/
theorem isCongBridge_of_path_connectedLinearType {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (h1 : I.Is1Consistent d) (hpoly : I.HasPolymorphism d w)
    (hcrit : ∀ j : Fin I.constraints.length,
      let c := I.constraints[j]
      IsCriticalRel (c.scopeAlg d I w hw_idem hpoly (hwf.2.2 c (List.getElem_mem j.isLt)).1)
        (c.domRelSet d I))
    (hconn : IsConnectedLinearType I w hw_idem hwf hpoly)
    (j₁ j₂ : Fin I.constraints.length)
    (i₁ : Fin I.constraints[j₁].scope.length) (i₂ : Fin I.constraints[j₂].scope.length)
    (p : List PathStep)
    (hp : I.IsPath I.constraints[j₁].scope[i₁.val] I.constraints[j₂].scope[i₂.val] p) :
    let c₁ := I.constraints[j₁]; let c₂ := I.constraints[j₂]
    let A₁ := c₁.scopeAlg d I w hw_idem hpoly (hwf.2.2 c₁ (List.getElem_mem j₁.isLt)).1 i₁
    let A₂ := c₂.scopeAlg d I w hw_idem hpoly (hwf.2.2 c₂ (List.getElem_mem j₂.isLt)).1 i₂
    ∃ δ : SetRel (I.domSet d c₁.scope[i₁.val] × I.domSet d c₁.scope[i₁.val])
                 (I.domSet d c₂.scope[i₂.val] × I.domSet d c₂.scope[i₂.val]),
      IsCongBridge A₁ A₂ (conAt (c₁.domRelSet d I) i₁) (conAt (c₂.domRelSet d I) i₂) δ ∧
      ∀ (a : I.domSet d c₁.scope[i₁.val]) (b : I.domSet d c₂.scope[i₂.val]),
        (a.val, b.val) ∈ pathRel d p → (a, b) ∈ bridgeDiag δ := by
  have htr : ∀ {x₁ x₂ : ℕ} (hx₁ : x₁ < I.numVars) (hx₂ : x₂ < I.numVars) (h : x₁ = x₂)
      {σ₁ : SetRel (I.domSet d x₁) (I.domSet d x₁)}
      {σ₂ : SetRel (I.domSet d x₂) (I.domSet d x₂)}
      {δ : SetRel (I.domSet d x₁ × I.domSet d x₁) (I.domSet d x₁ × I.domSet d x₁)},
      (∀ a, ((a, a), (a, a)) ∈ δ) →
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly ⟨x₁, hx₁⟩)
        (I.domWNUAlg d w hw_idem hpoly ⟨x₁, hx₁⟩) σ₁
        (Eq.ndrec (motive := fun x => SetRel (I.domSet d x) (I.domSet d x)) σ₂ h.symm) δ →
      ∃ δ' : SetRel (I.domSet d x₁ × I.domSet d x₁) (I.domSet d x₂ × I.domSet d x₂),
        IsCongBridge (I.domWNUAlg d w hw_idem hpoly ⟨x₁, hx₁⟩)
          (I.domWNUAlg d w hw_idem hpoly ⟨x₂, hx₂⟩) σ₁ σ₂ δ' ∧
        ∀ (a : I.domSet d x₁) (b : I.domSet d x₂), a.val = b.val → (a, b) ∈ bridgeDiag δ' := by
    rintro x _ hx₁ _ rfl σ₁ σ₂ δ hr hδ
    exact ⟨δ, hδ, fun a b hab => Subtype.ext hab ▸ hr a⟩
  induction p generalizing j₁ i₁ with
  | nil =>
    obtain ⟨δ, hr, hδ⟩ := hconn.2.2 j₁ j₂ i₁ i₂ hp
    exact htr ((hwf.2.2 _ (List.getElem_mem j₁.isLt)).1 _ (List.getElem_mem i₁.isLt))
      ((hwf.2.2 _ (List.getElem_mem j₂.isLt)).1 _ (List.getElem_mem i₂.isLt)) hp hr hδ
  | cons s ps ih =>
    rcases s with ⟨sc, sp, dp⟩
    obtain ⟨z, ⟨hsc, ⟨hsp, hsp_eq⟩, ⟨hdp, hdp_eq⟩⟩, hps⟩ := hp
    dsimp only at hsc hsp hsp_eq hdp hdp_eq
    obtain ⟨j, hj, hsc_eq⟩ := List.mem_iff_getElem.mp hsc
    subst sc
    let j' : Fin I.constraints.length := ⟨j, hj⟩
    let i_s : Fin I.constraints[j'].scope.length := ⟨sp, hsp⟩
    let i_d : Fin I.constraints[j'].scope.length := ⟨dp, hdp⟩
    have hc_mem : I.constraints[j'] ∈ I.constraints := List.getElem_mem j'.isLt
    have hvar₁ : I.constraints[j₁].scope[i₁.val] = I.constraints[j'].scope[i_s.val] := hsp_eq.symm
    obtain ⟨δ₁_raw, hr₁, hδ₁_raw⟩ := hconn.2.2 j₁ j' i₁ i_s hvar₁
    obtain ⟨δ₁, hδ₁, htr₁⟩ := htr
      ((hwf.2.2 _ (List.getElem_mem j₁.isLt)).1 _ (List.getElem_mem i₁.isLt))
      ((hwf.2.2 _ hc_mem).1 _ (List.getElem_mem i_s.isLt)) hvar₁ hr₁ hδ₁_raw
    have hirr_s := isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcrit j')
      (hconn.1 _ hc_mem i_s)
    have hirr_d := isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcrit j')
      (hconn.1 _ hc_mem i_d)
    have hstep : ∃ δ₂ : SetRel
        (I.domSet d I.constraints[j'].scope[i_s.val] × I.domSet d I.constraints[j'].scope[i_s.val])
        (I.domSet d I.constraints[j'].scope[i_d.val] × I.domSet d I.constraints[j'].scope[i_d.val]),
        IsCongBridge
          (I.constraints[j'].scopeAlg d I w hw_idem hpoly (hwf.2.2 _ hc_mem).1 i_s)
          (I.constraints[j'].scopeAlg d I w hw_idem hpoly (hwf.2.2 _ hc_mem).1 i_d)
          (conAt (I.constraints[j'].domRelSet d I) i_s)
          (conAt (I.constraints[j'].domRelSet d I) i_d) δ₂ ∧
        ∀ (a_s : I.domSet d I.constraints[j'].scope[i_s.val])
          (u : I.domSet d I.constraints[j'].scope[i_d.val]),
          (a_s.val, u.val) ∈ stepRel d ⟨I.constraints[j'], sp, dp⟩ → (a_s, u) ∈ bridgeDiag δ₂ := by
      by_cases hsdv : sp = dp
      · subst dp
        obtain ⟨δ₂, hδ₂, hr₂, _⟩ := isCongBridge_id hirr_s.1 hirr_s.2.1
        refine ⟨δ₂, hδ₂, fun a_s u ⟨_, _, t, _, hta, htu⟩ => ?_⟩
        have heq : a_s = u := Subtype.ext (hta.symm.trans htu)
        exact heq ▸ hr₂ a_s
      · have hsd : i_s ≠ i_d := fun h => hsdv (congrArg Fin.val h)
        refine ⟨criticalBridge (I.constraints[j'].domRelSet d I) i_s i_d,
          isCongBridge_criticalBridge _ (hcrit j') hsd (hconn.1 _ hc_mem i_s)
            (hconn.1 _ hc_mem i_d), fun a_s u ⟨_, _, t, ht, hta, htu⟩ => ?_⟩
        let t' : ∀ k : Fin I.constraints[j'].scope.length,
            I.domSet d I.constraints[j'].scope[k.val] :=
          fun k => ⟨t k, (h1.1 _ hc_mem t ht).1 k⟩
        have ht' : t' ∈ I.constraints[j'].domRelSet d I := ht
        have ha' : a_s = t' i_s := Subtype.ext hta.symm
        have hu' : u = t' i_d := Subtype.ext htu.symm
        refine ⟨t', ?_, ?_⟩
        · simpa only [ha', hu', Function.update_eq_self] using ht'
        · simpa only [ha', hu', Function.update_eq_self] using ht'
    obtain ⟨δ₂, hδ₂, htr₂⟩ := hstep
    obtain ⟨δ₃, hδ₃, htr₃⟩ := ih j' i_d (hdp_eq.symm ▸ hps)
    obtain ⟨hδ₁₂, hd₁₂⟩ := hδ₁.comp_of_isIrredCong hirr_s hδ₂
    obtain ⟨hδ₁₂₃, hd₁₂₃⟩ := hδ₁₂.comp_of_isIrredCong hirr_d hδ₃
    refine ⟨(δ₁.comp δ₂).comp δ₃, hδ₁₂₃, fun a b ⟨u, hau, hub⟩ => ?_⟩
    have ⟨_, _, t, ht, _, htu⟩ := hau
    dsimp only at htu
    let a_s : I.domSet d I.constraints[j'].scope[i_s.val] := ⟨a.val, hvar₁ ▸ a.property⟩
    let u' : I.domSet d I.constraints[j'].scope[i_d.val] :=
      ⟨u, htu ▸ (h1.1 _ hc_mem t ht).1 i_d⟩
    rw [hd₁₂₃]
    exact ⟨u', hd₁₂.symm ▸ ⟨a_s, htr₁ a a_s rfl, htr₂ a_s u' hau⟩, htr₃ u' b hub⟩

/-- On a cycle-consistent, active-linked, critical, connected linear-type special-WNU instance `I`,
every coordinate congruence `conAt (c.domRelSet d I) i` is `Perfect`. -/
theorem perfect_of_connectedLinearType_linked {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hlink : I.IsActiveLinked d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    (hcrit : ∀ j : Fin I.constraints.length,
      let c := I.constraints[j]
      IsCriticalRel (c.scopeAlg d I w hw_idem hpoly (hwf.2.2 c (List.getElem_mem j.isLt)).1)
        (c.domRelSet d I))
    (hconn : IsConnectedLinearType I w hw_idem hwf hpoly)
    (j : Fin I.constraints.length) (i : Fin I.constraints[j].scope.length) :
    let c := I.constraints[j]
    Perfect (c.scopeAlg d I w hw_idem hpoly (hwf.2.2 c (List.getElem_mem j.isLt)).1 i)
      (conAt (c.domRelSet d I) i) := by
  let c := I.constraints[j]
  have hc_mem : c ∈ I.constraints := List.getElem_mem j.isLt
  have hc := (hwf.2.2 c hc_mem).1
  have hx : c.scope[i.val] < I.numVars := hc _ (List.getElem_mem i.isLt)
  have hirr := isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcrit j)
    (hconn.1 c hc_mem i)
  obtain ⟨δ, hδ, huniv⟩ := isCongBridge_univ_of_refl_family hirr fun a b => by
    obtain ⟨_, _, p, hp, hab⟩ := hlink.2 c hc_mem _ (List.getElem_mem i.isLt)
      a.val a.property b.val b.property
    obtain ⟨δ, hδ, htr⟩ := isCongBridge_of_path_connectedLinearType hw_idem hwf hcc.1 hpoly
      hcrit hconn j j i i p hp
    exact ⟨δ, hδ, fun x => htr x x (hcc.2 _ hx x.val x.property p hp), htr a b hab⟩
  exact ⟨hirr, exists_perfectLinearMap_of_bridgeDiag_univ (hspec ⟨_, hx⟩) hirr hδ huniv⟩

/-- Transfer `Perfect` from a linked connected non-subdirect subinstance `U` of an expanded
covering `J` crucial in `X` back to an original constraint occurrence of `I`. -/
theorem original_perfect_of_1c {d m : ℕ} [NeZero m] {I J U : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hwfI : I.WellFormed d} {hpolyI : I.HasPolymorphism d w} {B : Set (Fin I.numVars → Fin d)}
    (hcrI : I.IsCrucialFor d w hw_idem hwfI hpolyI B)
    (hsub_covers : ∀ (x : Fin I.numVars) (a : I.domSet d x.val),
      ∃ σ ∈ I.allCoversSolutionSet d w hw_idem hwfI hpolyI, σ x = a.val)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (wnuTerm m))
    (he : IsExpandedCovering d J I S)
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w} {X : Set (Fin J.numVars → Fin d)}
    (hcrJ : J.IsCrucialFor d w hw_idem hwfJ hpolyJ X)
    (hwfU : U.WellFormed d) (hpolyU : U.HasPolymorphism d w)
    (hn : U.numVars = J.numVars) (hd : U.domains = J.domains)
    (hc : ∀ c ∈ U.constraints, c ∈ J.constraints) (hccU : U.IsCycleConsistent d)
    (hlocU : U.isLocallyNonempty = true) (hns : ¬ IsSubdirectSolutionSet d U)
    (hlinkU : U.IsActiveLinked d)
    (hconnU : IsConnectedLinearType U w hw_idem hwfU hpolyU) :
    ∃ b, ∃ hb : b ∈ I.constraints, ∃ l : Fin b.scope.length,
      Perfect (b.scopeAlg d I w hw_idem hpolyI (hwfI.2.2 b hb).1 l)
        (conAt (b.domRelSet d I) l) := by
  have hcritU : ∀ j : Fin U.constraints.length,
      let c := U.constraints[j]
      IsCriticalRel (c.scopeAlg d U w hw_idem hpolyU (hwfU.2.2 c (List.getElem_mem j.isLt)).1)
        (c.domRelSet d U) := fun j => by
    obtain ⟨l, hl, hEq⟩ := List.mem_iff_getElem.mp (hc _ (List.getElem_mem j.isLt))
    have h := (hcrJ.2 ⟨l, hl⟩).2.1
    cases U with | mk nU dU cU =>
    cases J with | mk nJ dJ cJ =>
    dsimp only at hn hd hEq hwfU hpolyU hwfJ hpolyJ h ⊢
    subst hn hd
    have go : ∀ (c₁ c₂ : MultiConstraint), c₁ = c₂ →
        (h₁ : ∀ x ∈ c₁.scope, x < nU) → (h₂ : ∀ x ∈ c₂.scope, x < nU) →
        IsCriticalRel
          (c₁.scopeAlg d ⟨nU, dU, cJ⟩ w hw_idem hpolyJ h₁) (c₁.domRelSet d ⟨nU, dU, cJ⟩) →
        IsCriticalRel
          (c₂.scopeAlg d ⟨nU, dU, cU⟩ w hw_idem hpolyU h₂) (c₂.domRelSet d ⟨nU, dU, cU⟩) := by
      rintro c _ rfl _ _; exact id
    exact go cJ[l] cU[j] hEq (hwfJ.2.2 cJ[l] (List.getElem_mem hl)).1
      (hwfU.2.2 cU[j] (List.getElem_mem j.isLt)).1 h
  refine original_coordinate_of_1c hcrI hsub_covers he hwfU hpolyU hn hd hc hccU.1 hlocU hns
    (fun _ A σ => Perfect A σ) fun c hcu i => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcu
  have hspecU : ∀ x : Fin U.numVars,
      (U.domWNUAlg d w hw_idem hpolyU x).IsSpecialWNUTerm (wnuTerm m) := fun x =>
    isSpecialWNUTerm_domWNUAlg_of_domEq hw_idem ((he.subinstance hn hd hc).1 x)
      (hspecI (S (Fin.cast hn x)))
  exact perfect_of_connectedLinearType_linked hw_idem hwfU hccU hlinkU hpolyU hspecU hcritU
    hconnU ⟨j, hj⟩ i

/-- Any instance crucial for a product box `box D` (`D x ⊆ I.domSet d x`) is active-connected. -/
theorem isActiveConnected_of_crucial_box {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hwf : I.WellFormed d} {hpoly : I.HasPolymorphism d w}
    {D : Fin I.numVars → Set (Fin d)} (hDsub : ∀ x, D x ⊆ I.domSet d x.val)
    (hc : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D x}) :
    ∀ c₁ ∈ I.constraints, ∀ x ∈ c₁.scope, ∀ c₂ ∈ I.constraints, ∀ y ∈ c₂.scope,
      ∃ p : List PathStep, I.IsPath x y p := by
  classical
  intro c h x hx c' h' y hy
  by_contra hxy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h'
  have drop (k : Fin I.constraints.length) := (hc.2 k).2.2 Set.univ (isSubalg_univ _)
    (Set.ssubset_univ_iff.mpr (hc.2 k).2.1.2.1.2.1)
  obtain ⟨s, hs, _, rs, _⟩ := drop ⟨i, hi⟩
  obtain ⟨t, ht, _, rt, _⟩ := drop ⟨j, hj⟩
  let W := fun z => ∃ p, I.IsPath x z p
  let τ := fun z : Fin I.numVars => if W z.val then t z else s z
  have hτ : ∀ z, τ z ∈ D z := fun z => by
    dsimp only [τ]
    split
    · exact ht z
    · exact hs z
  apply Set.eq_empty_iff_forall_notMem.mp hc.1 τ
  refine ⟨⟨fun z => hDsub z (hτ z), fun r hr => ?_⟩, hτ⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  let a := I.constraints[k]
  let v := fun l : Fin a.scope.length => (⟨a.scope[l.val],
    (hwf.2.2 a hr).1 _ (List.getElem_mem l.isLt)⟩ : Fin I.numVars)
  refine ⟨fun l => (v l).isLt, ?_⟩
  change (fun l => τ (v l)) ∈ a.relSet d
  by_cases hh : ∃ u ∈ a.scope, W u
  · obtain ⟨u, hu, p, hp⟩ := hh
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hu
    have hall : ∀ z ∈ a.scope, W z := fun z hz => by
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hz
      exact ⟨p ++ [⟨a, l, b⟩], MultiSortedCSP.isPath_append_iff.mpr
        ⟨_, hp, ⟨a.scope[b], ⟨hr, ⟨hl, rfl⟩, ⟨hb, rfl⟩⟩, rfl⟩⟩⟩
    rw [show (fun l => τ (v l)) = (fun l => t (v l)) from
      funext fun l => ite_eq_left (hall _ (List.getElem_mem l.isLt))]
    exact rt ⟨k, hk⟩ fun he => hxy (hall y (by unfold a; cases Fin.mk.inj he; exact hy))
  · rw [show (fun l => τ (v l)) = (fun l => s (v l)) from
      funext fun l => ite_eq_right fun hw' => hh ⟨_, List.getElem_mem l.isLt, hw'⟩]
    exact rs ⟨k, hk⟩ fun he => hh ⟨x, by unfold a; cases Fin.mk.inj he; exact hx, [], rfl⟩

/-- A 1-consistent, irreducible instance crucial for a 1-consistent box `D` with non-subdirect
solution set is `IsActiveLinked`. -/
theorem isActiveLinked_of_crucial_not_subdirect {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hwf : I.WellFormed d} {hpoly : I.HasPolymorphism d w}
    (h1 : I.Is1Consistent d) (hirr : I.IsIrreducible d)
    {D : Fin I.numVars → Set (Fin d)} (hD : IsOneConsistentFamily d I D)
    (hc : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D x})
    (hn : ¬ IsSubdirectSolutionSet d I) : I.IsActiveLinked d := by
  have hw : I.IsWeakeningOf d I :=
    ⟨rfl, rfl, fun c h => ⟨c, h, id, fun _ => rfl, fun _ ht => ht⟩⟩
  have hloc := isLocallyNonempty_of_isOneConsistentFamily hwf hD
  have conn := isActiveConnected_of_crucial_box hw_idem hD.2.1 hc
  refine ⟨conn, fun c h x hx a ha b hb => by_contra fun hbad => ?_⟩
  exact hn fun y ay =>
    hirr I hwf hw h1 hloc conn ⟨c, h, x, hx, a, ha, b, hb, hbad⟩ y ay.val ay.property

/-- Extract a rectangular constraint occurrence of `J` whose coordinate congruence is `Perfect`
from a nonempty locally nonempty, cycle-consistent, active-linked, connected linear-type
subinstance `U` of an instance `J` whose constraints are all critical. -/
theorem exists_perfect_rect_of_subinstance {d m : ℕ} [NeZero m] {J U : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w}
    (hspecJ : ∀ x : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpolyJ x).IsSpecialWNUTerm (wnuTerm m))
    (hcritJ : ∀ l : Fin J.constraints.length,
      IsCriticalRel (J.constraints[l].scopeAlg d J w hw_idem hpolyJ
        (hwfJ.2.2 _ (List.getElem_mem l.isLt)).1) (J.constraints[l].domRelSet d J))
    (hwfU : U.WellFormed d) (hpolyU : U.HasPolymorphism d w)
    (hn : U.numVars = J.numVars) (hd : U.domains = J.domains)
    (hc : ∀ c ∈ U.constraints, c ∈ J.constraints)
    (hccU : U.IsCycleConsistent d) (hlinkU : U.IsActiveLinked d)
    (hneU : U.constraints ≠ []) (hlocU : U.isLocallyNonempty = true)
    (hconnU : IsConnectedLinearType U w hw_idem hwfU hpolyU) :
    ∃ (l : Fin J.constraints.length) (i₀ : Fin J.constraints[l].scope.length),
      let c := J.constraints[l]
      IsRectangularAt (c.domRelSet d J) i₀ ∧
      Perfect (c.scopeAlg d J w hw_idem hpolyJ (hwfJ.2.2 c (List.getElem_mem l.isLt)).1 i₀)
        (conAt (c.domRelSet d J) i₀) := by
  cases U with | mk nU dU cU =>
  cases J with | mk nJ dJ cJ =>
  dsimp only at hn hd hwfU hpolyU hwfJ hpolyJ hspecJ hcritJ hc hneU hlocU hccU hlinkU hconnU ⊢
  subst hn hd
  have hcritU : ∀ j : Fin cU.length,
      IsCriticalRel (cU[j].scopeAlg d ⟨nU, dU, cU⟩ w hw_idem hpolyU
        (hwfU.2.2 cU[j] (List.getElem_mem j.isLt)).1) (cU[j].domRelSet d ⟨nU, dU, cU⟩) := by
    intro j
    obtain ⟨l, hl, hEq⟩ := List.mem_iff_getElem.mp (hc _ (List.getElem_mem j.isLt))
    have h1 := (hwfJ.2.2 cJ[l] (List.getElem_mem hl)).1
    exact (fun c' (e : cJ[l] = c') => by
      subst e
      exact id : ∀ c' (e : cJ[l] = c'),
      IsCriticalRel (cJ[l].scopeAlg d ⟨nU, dU, cJ⟩ w hw_idem hpolyJ h1)
        (cJ[l].domRelSet d ⟨nU, dU, cJ⟩) →
      IsCriticalRel (c'.scopeAlg d ⟨nU, dU, cU⟩ w hw_idem hpolyU (e ▸ h1))
        (c'.domRelSet d ⟨nU, dU, cU⟩)) cU[j] hEq (hcritJ ⟨l, hl⟩)
  let j₀ : Fin cU.length := ⟨0, List.length_pos_of_ne_nil hneU⟩
  obtain ⟨l, hl, hEq⟩ := List.mem_iff_getElem.mp (hc cU[j₀] (List.getElem_mem j₀.isLt))
  have hsc_ne : 0 < cU[j₀].scope.length := by
    by_contra h0
    have hlen0 : cU[j₀].scope.length = 0 := Nat.eq_zero_of_not_pos h0
    obtain ⟨t, ht⟩ := ((MultiSortedCSP.isLocallyNonempty_iff hwfU).mp hlocU).2
      cU[j₀] (List.getElem_mem j₀.isLt)
    exact (hcritU j₀).2.1.2.1 (Set.eq_univ_of_forall fun s =>
      show (fun i => (s i).val) ∈ cU[j₀].relSet d from
        (funext fun i => (hlen0 ▸ i).elim0 : (fun i => (s i).val) = t) ▸ ht)
  let i₀ : Fin cU[j₀].scope.length := ⟨0, hsc_ne⟩
  have hperfU := perfect_of_connectedLinearType_linked hw_idem hwfU hccU hlinkU hpolyU
    hspecJ hcritU hconnU j₀ i₀
  have hrectU := hconnU.1 cU[j₀] (List.getElem_mem j₀.isLt) i₀
  refine ⟨⟨l, hl⟩, (fun c' (e : cU[j₀] = c') => by
    subst e
    exact ⟨i₀, hrectU, hperfU⟩ : ∀ c' (e : cU[j₀] = c'),
    ∃ i' : Fin c'.scope.length, IsRectangularAt (c'.domRelSet d ⟨nU, dU, cJ⟩) i' ∧
      Perfect (c'.scopeAlg d ⟨nU, dU, cJ⟩ w hw_idem hpolyJ
        (e ▸ (hwfU.2.2 cU[j₀] (List.getElem_mem j₀.isLt)).1) i')
        (conAt (c'.domRelSet d ⟨nU, dU, cJ⟩) i')) cJ[l] hEq.symm⟩

/-- Non-inductive refutation: if `J` is crucial in a box `D₂` that is uniformly binary-absorbing
or central inside `D₁`, and `J` contains a nonempty cycle-consistent, active-linked, connected
linear-type subinstance `U`, then `J` has no solution in `D₁`. -/
theorem not_solvable_of_oneC_step {d m : ℕ} [NeZero m] {J U : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hwfJ : J.WellFormed d} {hpolyJ : J.HasPolymorphism d w}
    (hspecJ : ∀ x : Fin J.numVars,
      (J.domWNUAlg d w hw_idem hpolyJ x).IsSpecialWNUTerm (wnuTerm m))
    {D₁ D₂ : Fin J.numVars → Set (Fin d)}
    (hsub₁ : IsSubalgFamily J w hw_idem hpolyJ D₁)
    (hD₂_sub : ∀ x, D₂ x ⊆ D₁ x)
    (hD₂_kind : (∀ x, (hsub₁ x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ x}) ∨
                (∀ x, (hsub₁ x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ x}))
    (hcrJ : J.IsCrucialFor d w hw_idem hwfJ hpolyJ {σ | ∀ x, σ x ∈ D₂ x})
    (hwfU : U.WellFormed d) (hpolyU : U.HasPolymorphism d w)
    (hn : U.numVars = J.numVars) (hd : U.domains = J.domains)
    (hc : ∀ c ∈ U.constraints, c ∈ J.constraints)
    (hccU : U.IsCycleConsistent d) (hlinkU : U.IsActiveLinked d)
    (hneU : U.constraints ≠ []) (hlocU : U.isLocallyNonempty = true)
    (hconnU : IsConnectedLinearType U w hw_idem hwfU hpolyU) :
    J.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x} = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.mpr fun σ₀ ⟨hσ₀, hσ₀D₁⟩ => ?_
  obtain ⟨l, i₀, hrect, hirr, hcov, p, hp, f, hf, hf0⟩ :=
    exists_perfect_rect_of_subinstance (hwfJ := hwfJ) hw_idem hspecJ (fun l => (hcrJ.2 l).2.1)
      hwfU hpolyU hn hd hc hccU hlinkU hneU hlocU hconnU
  have : NeZero p := ⟨hp.ne_zero⟩
  let c := J.constraints[l]
  have hcJ := (hwfJ.2.2 c (List.getElem_mem l.isLt)).1
  let A := c.scopeAlg d J w hw_idem hpolyJ hcJ
  let R := c.domRelSet d J
  let scVar (i : Fin c.scope.length) : Fin J.numVars :=
    ⟨c.scope[i.val], hcJ _ (List.getElem_mem i.isLt)⟩
  let α : Option (Fin J.numVars) → Type := Option.elim'
    (↑((A i₀).irredCongCover (conAt R i₀))) fun x => ↑{a : J.domSet d x.val | a.val ∈ D₁ x}
  let A' : ∀ j, IdemAlg (wnuSig m) (α j) :=
    Option.rec hcov.2.subtypeAlg fun x => (hsub₁ x).2.2.subtypeAlg
  let S : Set (∀ j, α j) :=
    {q | (∀ j : Fin J.constraints.length, j ≠ l →
            (fun i : Fin J.constraints[j].scope.length =>
              (q (some ⟨J.constraints[j].scope[i.val],
                (hwfJ.2.2 _ (List.getElem_mem j.isLt)).1 _ (List.getElem_mem i.isLt)⟩)).val.val) ∈
              J.constraints[j].relSet d) ∧
          (q none).val.1 = (q (some (scVar i₀))).val ∧
          Function.update (fun i : Fin c.scope.length => (q (some (scVar i))).val)
            i₀ (q none).val.2 ∈ R}
  have hnot_mem_ω : ∀ q ∈ S, (∀ x, (q (some x)).val.val ∈ D₂ x) → (q none).val ∉ conAt R i₀ :=
    fun q hqS hD₂ hω => by
      let t : ∀ i : Fin c.scope.length, J.domSet d c.scope[i.val] :=
        fun i => (q (some (scVar i))).val
      refine Set.eq_empty_iff_forall_notMem.mp hcrJ.1 (fun x => (q (some x)).val.val)
        ⟨⟨fun x => (q (some x)).val.property, fun c' hc' => ?_⟩, hD₂⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
      refine ⟨fun i => (hwfJ.2.2 _ hc').1 _ (List.getElem_mem i.isLt), ?_⟩
      by_cases hjl : (⟨j, hj⟩ : Fin J.constraints.length) = l
      · cases hjl
        have hsat_l : t ∈ R := Function.update_eq_self i₀ t ▸
          ((show t i₀ = (q none).val.1 from hqS.2.1.symm) ▸ hirr.1.1.symm hω) t |>.mp hqS.2.2
        exact hsat_l
      · exact hqS.1 ⟨j, hj⟩ hjl
  obtain ⟨hR'sub, hRR'⟩ := cover_enlargement_strict_subalg A i₀ (hcrJ.2 l).2.1 hrect
  obtain ⟨σ₁, hσ₁D₂, hσ₁dom, hσ₁other, a₁', ha₁'R, ha₁'ω⟩ := (hcrJ.2 l).2.2 _ hR'sub hRR'
  let q₁ : ∀ j, α j := Option.rec ⟨(⟨σ₁ (scVar i₀), hσ₁dom (scVar i₀)⟩, a₁'), ha₁'ω⟩
    fun x => ⟨⟨σ₁ x, hσ₁dom x⟩, hD₂_sub x (hσ₁D₂ x)⟩
  have hdvd : p ∣ m - 1 := prime_dvd_sub_one_of_nonzero_wnuSum
    hcov.2.subtypeAlg hp f hf ⟨q₁ none, fun h0 => hnot_mem_ω q₁ ⟨hσ₁other, rfl, ha₁'R⟩ hσ₁D₂
      ((hf0 _).mp h0)⟩
  exact not_proj_inter_of_isAbsorbing A' (zmodSumWNUAlg m p hdvd)
    (isHereditarilyAbsFree_of_addCommGroup_sum fun _ => rfl) (X := S)
    (fun n g qs hqs => by
      rcases g with ⟨hn⟩
      subst n
      exact ⟨fun j hjl => hpolyJ.2 _ (List.getElem_mem j.isLt) _ fun k => (hqs k).1 j hjl,
        congrArg ((A i₀).op (wnuOp m)) (funext fun k => (hqs k).2.1),
        (update_pi_op A (wnuOp m) (fun k i => (qs k (some (scVar i))).val) i₀
          fun k => (qs k none).val.2).symm ▸
          (hcrJ.2 l).2.1.2.1.1.op_mem (wnuOp m) _ fun k => (hqs k).2.2⟩)
    (fun q => f (q none))
    (fun {n} g xs => by
      rcases g with ⟨hn⟩
      subst n
      exact hf fun k => xs k none)
    (C := Option.rec (motive := fun j => Set (α j)) Set.univ fun x => {a | a.val.val ∈ D₂ x})
    (Option.rec ⟨1, .var 0, isSubalg_univ _, isSubalg_univ _, Set.subset_univ _,
        fun _ _ _ _ => trivial⟩
      fun x => hD₂_kind.elim (fun hBA => let ⟨t, ht⟩ := hBA x; ⟨2, t, ht⟩)
        (fun hCen => (hCen x).1))
    (x₀ := Option.rec ⟨(⟨σ₀ (scVar i₀), hσ₀.1 (scVar i₀)⟩, ⟨σ₀ (scVar i₀), hσ₀.1 (scVar i₀)⟩),
      (irredCongCover_spec hirr).2.2.1.subset (hirr.1.1.refl _)⟩
      fun x => ⟨⟨σ₀ x, hσ₀.1 x⟩, hσ₀D₁ x⟩)
    ⟨fun j _ => (hσ₀.2 _ (List.getElem_mem j.isLt)).2, rfl,
      let t₀ : ∀ i : Fin c.scope.length, J.domSet d c.scope[i.val] :=
        fun i => ⟨σ₀ (scVar i), hσ₀.1 (scVar i)⟩
      (Function.update_eq_self i₀ t₀).symm ▸ (hσ₀.2 c (List.getElem_mem l.isLt)).2⟩
    (x₁ := q₁) ⟨hσ₁other, rfl, ha₁'R⟩ (Option.rec trivial hσ₁D₂)
    fun q hqS hqC heq => hnot_mem_ω q hqS (fun x => hqC (some x))
      ((hf0 _).mp (heq.trans ((hf0 _).mpr (hirr.1.1.refl _))))

end

end Cslib.Complexity.FinCSP
