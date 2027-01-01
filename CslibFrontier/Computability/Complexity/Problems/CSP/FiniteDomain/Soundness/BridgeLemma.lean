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
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Covers
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Expanded
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.Critical
public import CslibFrontier.Logics.Polymorphism.Parallelogram
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.Basic

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover
import CslibFrontier.Logics.Polymorphism.StrongSubalg
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.CrucialMultiDividing

/-!
# Subdirect Bridge-Extraction Lemmas for Multi-Sorted Finite-Domain CSPs

Internal support module for finite-domain CSP reduction soundness formalizing the subdirect
bridge-extraction engine and its immediate BA/central corollary (building on the pure-`IdemAlg`
parallelogram and crucial multi-dividing theory in
`CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.CrucialMultiDividing`):
1. `exists_bridge_of_subdirect_step`: in a subdirect-solution instance `I` with global strong box
   `D₁ ≪ D`, if a single-variable typed strong step `B <_{k(ξ)} D₁ z` eliminates all solutions in
   `D₁` while weakening a single constraint `c` (at coordinate `i₀` with irreducible
   `ω = conAt c i₀`) yields a cover-split solution, then `k` cannot be BA/central/S when `ω` is
   linear, `k = .pc` forces `ω` to be PC, and `k = .linear` forces `ω` to be linear together with a
   congruence bridge from `ξ` to `ω` whose diagonal trace contains `{(σ z, σ x₀) | σ ∈ sol(I)}`.
2. `not_crucial_linear_of_subdirect_ba_or_central`: a uniform BA or central box reduction
   `D₂ ≤_T D₁ ≪ D` of a subdirect-solution instance `I` satisfiable in `D₁` cannot leave `I`
   unsatisfiable in `D₂` with a cover-split-crucial linear-type constraint.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.exists_bridge_of_subdirect_step`
* `Cslib.Complexity.FinCSP.not_crucial_linear_of_subdirect_ba_or_central`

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

/-! ### Internal decomposition for `exists_bridge_of_subdirect_step` -/

/-- Auxiliary solution set of the split instance `Θ` (replacing occurrence `i₀` of constraint `k₀`
by a fresh variable `a''` linked to `x₀` by `irredCongCover ω`). -/
def SplitSol {d m : ℕ} [NeZero m] (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length) :
    Set ((∀ x : Fin I.numVars, I.domSet d x.val) ×
      I.domSet d I.constraints[k₀].scope[i₀.val]) :=
  let c := I.constraints[k₀]
  let hc := (hwf.2.2 c (List.getElem_mem k₀.isLt)).1
  let ω := conAt (c.domRelSet d I) i₀
  let ωstar := (c.scopeAlg d I w hw_idem hpoly hc i₀).irredCongCover ω
  {p | (∀ j : Fin I.constraints.length, j ≠ k₀ →
          (fun i : Fin I.constraints[j].scope.length =>
            (p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem j.isLt)).1 _
              (List.getElem_mem i.isLt)⟩).val) ∈ I.constraints[j].relSet d) ∧
       Function.update
         (fun i : Fin c.scope.length => p.1 ⟨_, hc _ (List.getElem_mem i.isLt)⟩)
         i₀ p.2 ∈ c.domRelSet d I ∧
       (p.1 ⟨_, hc _ (List.getElem_mem i₀.isLt)⟩, p.2) ∈ ωstar}

/-- Viewing `SplitSol` as a dependent relation indexed by `Option (Fin I.numVars)` yields a
subalgebra containing every solution of `I` (duplicated at `none`) and hence subdirect when
`I.solutionSet d` is subdirect. -/
theorem splitSolPi_spec {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (hsd : IsSubdirectSolutionSet d I)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀)) :
    let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
    let v : Option (Fin I.numVars) → Fin I.numVars := Option.elim' x₀ id
    let R' : Set (∀ j, I.domSet d (v j).val) :=
      {s | (fun x => s (some x), s none) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀}
    (IdemAlg.pi fun j => I.domWNUAlg d w hw_idem hpoly (v j)).IsSubalg R' ∧
    (∀ σ (hσ : σ ∈ I.solutionSet d), (fun j => ⟨σ (v j), hσ.1 (v j)⟩) ∈ R') ∧
    IsSubdirectPi R' := by
  let c := I.constraints[k₀]
  let x₀ : Fin I.numVars := ⟨c.scope[i₀.val],
    (hwf.2.2 c (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
  let v : Option (Fin I.numVars) → Fin I.numVars := Option.elim' x₀ id
  have hωstar := irredCongCover_spec hirr
  have hmem : ∀ σ (hσ : σ ∈ I.solutionSet d),
      (fun x => ⟨σ x, hσ.1 x⟩, ⟨σ x₀, hσ.1 x₀⟩) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀ :=
    fun σ hσ => ⟨fun j _ => (hσ.2 _ (List.getElem_mem j.isLt)).2, by
      change (fun i => _) ∈ c.relSet d
      rw [Function.update_eq_self_iff.mpr (rfl : (⟨σ x₀, hσ.1 x₀⟩ : I.domSet d x₀.val) = _)]
      exact (hσ.2 c (List.getElem_mem k₀.isLt)).2,
      hωstar.2.2.1.subset (hirr.1.1.refl _)⟩
  refine ⟨?_, hmem, fun j a => ?_⟩
  on_goal 2 =>
    obtain ⟨σ, hσ, ha⟩ := hsd (v j) a
    exact ⟨fun j' => ⟨σ (v j'), hσ.1 (v j')⟩, hmem σ hσ, Subtype.ext ha⟩
  rintro n ⟨rfl⟩ s hs
  refine ⟨fun j hj => hpoly.2 _ (List.getElem_mem j.isLt) _ fun r => (hs r).1 j hj, ?_,
    hωstar.1.op_mem (wnuOp n) (fun r => (s r (some x₀), s r none)) fun r => (hs r).2.2⟩
  change (fun i => _) ∈ c.relSet d
  convert hpoly.2 c (List.getElem_mem k₀.isLt) _ fun r => (hs r).2.1 using 1
  funext i
  rcases eq_or_ne i i₀ with rfl | hi
  · simp only [Function.update, ↓reduceDIte]
    rfl
  · simp only [Function.update, hi, ↓reduceDIte]
    rfl

/-- Equivalent splitting of pointwise box membership after `Function.update D y G` when `G` is
contained in `D y` on the domain `S y`. -/
theorem forall_mem_update_iff_of_dom {ι : Type*} [DecidableEq ι] {α : Type*}
    {S D : ι → Set α} {y : ι} {G : Set α} (hG : ∀ a ∈ S y, a ∈ G → a ∈ D y)
    {f : ι → α} (hf : ∀ x, f x ∈ S x) :
    (∀ x, f x ∈ Function.update D y G x) ↔ (∀ x, f x ∈ D x) ∧ f y ∈ G := by
  refine ⟨fun h => ⟨fun x => ?_, by simpa only [Function.update_self] using h y⟩,
    fun ⟨hD, hGy⟩ x => ?_⟩
  · rcases eq_or_ne x y with rfl | hx
    · exact hG _ (hf x) (by simpa only [Function.update_self] using h x)
    · simpa only [Function.update_of_ne hx] using h x
  · rcases eq_or_ne x y with rfl | hx
    · simpa only [Function.update_self] using hGy
    · simpa only [Function.update_of_ne hx] using hD x

/-- Pick a cardinality-minimal global strong box `D_top ⊇ D₁` satisfying `P`, then step down on a
single coordinate `y` toward `D₁ y` to obtain a typed strong step breaking `P`. -/
theorem exists_minimal_good_top_box {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hD₁ : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D₁ x})
    (P : (Fin I.numVars → Set (Fin d)) → Prop)
    (hP_ext : ∀ U V, (∀ x, ∀ a ∈ I.domSet d x.val, a ∈ U x ↔ a ∈ V x) → P U → P V)
    (hP_univ : P fun _ => Set.univ) (hP_D₁ : ¬ P D₁) :
    ∃ (D_top : Fin I.numVars → Set (Fin d)) (y : Fin I.numVars) (G : Set (Fin d))
      (ky : StrongStepKind) (ν : SetRel (I.domSet d y.val) (I.domSet d y.val)),
      (∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
        {a | a.val ∈ D_top x}) ∧
      (∀ x, D₁ x ⊆ D_top x) ∧ D₁ y ⊆ G ∧
      (I.domWNUAlg d w hw_idem hpoly y).IsTypedStrongStep ky ν
        {a | a.val ∈ D_top y} {a | a.val ∈ G} ∧
      P D_top ∧ ¬ P (Function.update D_top y G) := by
  classical
  let meas (U : Fin I.numVars → Set (Fin d)) : ℕ :=
    ∑ x : Fin I.numVars, ({a : I.domSet d x.val | a.val ∈ U x}).ncard
  let Ok (U : Fin I.numVars → Set (Fin d)) : Prop :=
    (∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ U x}) ∧
    (∀ x, D₁ x ⊆ U x) ∧ P U
  have hOk_univ : Ok fun _ => Set.univ :=
    ⟨fun x => by
      simpa only [Set.mem_univ, Set.ofPred_true] using
        IsGlobalStrongSubalg.refl (A := I.domWNUAlg d w hw_idem hpoly x)
          (hD₁ x).nonempty_left (isSubalg_univ _),
     fun _ _ _ => trivial, hP_univ⟩
  obtain ⟨D_top, ⟨hDt_gs, hD₁_sub, hP_Dt⟩, hmin⟩ :=
    (InvImage.wf meas Nat.lt_wfRel.wf).has_min {U | Ok U} ⟨_, hOk_univ⟩
  have hne_all : ∃ y, {a : I.domSet d y.val | a.val ∈ D₁ y} ≠ {a | a.val ∈ D_top y} := by
    by_contra hall
    push Not at hall
    exact hP_D₁ (hP_ext D_top D₁ (fun x a ha => (Set.ext_iff.mp (hall x) ⟨a, ha⟩).symm) hP_Dt)
  obtain ⟨y, hy_ne⟩ := hne_all
  have hsub_y : {a : I.domSet d y.val | a.val ∈ D₁ y} ⊆ {a | a.val ∈ D_top y} :=
    fun _ ha => hD₁_sub y ha
  have hch := isGlobalStrongSubalg_inter_right (ht y) (hD₁ y) (hDt_gs y)
    ((Set.inter_eq_left.mpr hsub_y).symm ▸ (hD₁ y).nonempty_right)
  rw [Set.inter_eq_left.mpr hsub_y] at hch
  have hstep_of_ne : ∀ {X Y : Set (I.domSet d y.val)},
      (I.domWNUAlg d w hw_idem hpoly y).IsGlobalStrongSubalg X Y → Y ≠ X →
      ∃ G₀, (I.domWNUAlg d w hw_idem hpoly y).IsGlobalStrongStep X G₀ ∧
        (I.domWNUAlg d w hw_idem hpoly y).IsGlobalStrongSubalg G₀ Y := fun
    | .refl _ _, hne => (hne rfl).elim
    | .step hst hrest, _ => ⟨_, hst, hrest⟩
  obtain ⟨G₀, hst, hrest⟩ := hstep_of_ne hch hy_ne
  obtain ⟨ky, ν, hts⟩ := isGlobalStrongStep_iff_exists_isTypedStrongStep.mp hst
  let G : Set (Fin d) := (D₁ y \ I.domSet d y.val) ∪ Subtype.val '' G₀
  have hG_eq : {a : I.domSet d y.val | a.val ∈ G} = G₀ := Set.ext fun a =>
    ⟨fun ha => ha.elim (fun h => (h.2 a.property).elim) fun ⟨b, hb, e⟩ => Subtype.ext e ▸ hb,
     fun ha => Or.inr ⟨a, ha, rfl⟩⟩
  have hD₁_G : D₁ y ⊆ G := fun a ha =>
    if hd : a ∈ I.domSet d y.val then Or.inr ⟨⟨a, hd⟩, hrest.subset ha, rfl⟩
    else Or.inl ⟨ha, hd⟩
  refine ⟨D_top, y, G, ky, ν, hDt_gs, hD₁_sub, hD₁_G, hG_eq.symm ▸ hts, hP_Dt, fun hPb => ?_⟩
  refine hmin (Function.update D_top y G) ⟨fun x => ?_, fun x => ?_, hPb⟩
    (Finset.sum_lt_sum (fun x _ => ?_) ⟨y, Finset.mem_univ y, ?_⟩)
  · rcases eq_or_ne x y with rfl | hx
    · simpa only [Function.update_self, hG_eq] using
        (hDt_gs x).trans (.step hst (.refl hst.2.1 hst.2.2.2.1))
    · simpa only [Function.update_of_ne hx] using hDt_gs x
  · rcases eq_or_ne x y with rfl | hx
    · simpa only [Function.update_self] using hD₁_G
    · simpa only [Function.update_of_ne hx] using hD₁_sub x
  · rcases eq_or_ne x y with rfl | hx
    · simp only [Function.update_self, hG_eq]
      exact Set.ncard_le_ncard hst.2.2.1.subset (Set.toFinite _)
    · simp only [Function.update_of_ne hx, le_rfl]
  · simp only [Function.update_self, hG_eq]
    exact Set.ncard_lt_ncard hst.2.2.1 (Set.toFinite _)

/-- Match the step kinds `k` (at `z` on the `SplitSol` side) and `ky` (at `y` on the `I` side)
inside the `ω`-coupled subdirect product of `SplitSol` and `I.solutionSet d`, and extract a bridge
from `ξ` to `ν` covering `{(σ z, σ y) | σ ∈ I.solutionSet d}` when `k = .linear`. -/
theorem lemma39_match_step_via_splitPair {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    {D₁ D_top : Fin I.numVars → Set (Fin d)}
    (hD₁ : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D₁ x})
    (hDt : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D_top x})
    (hD₁_sub : ∀ x, D₁ x ⊆ D_top x)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    (z y : Fin I.numVars) {B G : Set (Fin d)} (hBsub : B ⊆ D₁ z) (hD₁G : D₁ y ⊆ G)
    {k ky : StrongStepKind}
    {ξ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    {ν : SetRel (I.domSet d y.val) (I.domSet d y.val)}
    (hk_step : (I.domWNUAlg d w hw_idem hpoly z).IsTypedStrongStep k ξ
      {a | a.val ∈ D₁ z} {a | a.val ∈ B})
    (hG_step : (I.domWNUAlg d w hw_idem hpoly y).IsTypedStrongStep ky ν
      {a | a.val ∈ D_top y} {a | a.val ∈ G})
    (hD₁_sat : (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x}).Nonempty)
    (hB_unsat : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ Function.update D₁ z B x} = ∅)
    (hgood_top : ∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀)
        (σ : _) (hσ : σ ∈ I.solutionSet d),
      (∀ x, (p.1 x).val ∈ Function.update D₁ z B x) ∧ (∀ x, σ x ∈ D_top x) ∧
      (⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩,
        hσ.1 _⟩, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbad_bot : ¬ ∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀)
        (σ : _) (hσ : σ ∈ I.solutionSet d),
      (∀ x, (p.1 x).val ∈ Function.update D₁ z B x) ∧
      (∀ x, σ x ∈ Function.update D_top y G x) ∧
      (⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩,
        hσ.1 _⟩, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀) :
    ky = k ∧
    (k = .linear → ∃ δ' : SetRel (I.domSet d z.val × I.domSet d z.val)
        (I.domSet d y.val × I.domSet d y.val),
      IsCongBridge (I.domWNUAlg d w hw_idem hpoly z) (I.domWNUAlg d w hw_idem hpoly y) ξ ν δ' ∧
      ∀ σ (hσ : σ ∈ I.solutionSet d), (⟨σ z, hσ.1 z⟩, ⟨σ y, hσ.1 y⟩) ∈ bridgeDiag δ') := by
  let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
    (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
  let A := I.domWNUAlg d w hw_idem hpoly
  let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
  let vM : Option (Fin I.numVars) ⊕ Fin I.numVars → Fin I.numVars :=
    Sum.elim (Option.elim' x₀ id) id
  let AM := fun j => A (vM j)
  obtain ⟨hSp_sub, hSp_mem, _⟩ := splitSolPi_spec hw_idem hwf hpoly hsd k₀ i₀ hirr
  let M : Set (∀ j, I.domSet d (vM j).val) :=
    {s | (fun x => s (.inl (some x)), s (.inl none)) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀ ∧
      (fun x => (s (.inr x)).val) ∈ I.solutionSet d ∧ (s (.inr x₀), s (.inl none)) ∈ ω}
  have hM_sub : (IdemAlg.pi AM).IsSubalg M := by
    rintro n ⟨rfl⟩ s hs
    exact ⟨hSp_sub n ⟨rfl⟩ (fun r j => s r (.inl j)) (fun r => (hs r).1),
      ⟨fun x => hpoly.1 _ x.isLt _ fun r => (hs r).2.1.1 x, fun c hc =>
        ⟨fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt),
          hpoly.2 c hc _ fun r => ((hs r).2.1.2 c hc).2⟩⟩,
      hirr.1.2 n ⟨rfl⟩ (fun r => (s r (.inr x₀), s r (.inl none))) fun r => (hs r).2.2⟩
  let mkM (σ : Fin I.numVars → Fin d) (hσ : σ ∈ I.solutionSet d) : M :=
    ⟨fun j => ⟨σ (vM j), hσ.1 (vM j)⟩, hSp_mem σ hσ, hσ, hirr.1.1.refl _⟩
  have hM_sd : IsSubdirectPi M := fun j a =>
    let ⟨σ, hσ, ha⟩ := hsd (vM j) a
    ⟨(mkM σ hσ).val, (mkM σ hσ).property, Subtype.ext ha⟩
  have htM := (hasTaylorTerm_pi_of_finite AM fun j => ht (vM j)).subtype hM_sub
  have hsurj (j) : Function.Surjective (fun s : M => s.val j) := fun a =>
    let ⟨s, hs, ha⟩ := hM_sd j a
    ⟨⟨s, hs⟩, ha⟩
  let DM : ∀ j, Set (I.domSet d (vM j).val)
    | .inl none => Set.univ
    | .inl (some x) => {a | a.val ∈ D₁ x}
    | .inr x => {a | a.val ∈ D_top x}
  obtain ⟨σ₁, hσ₁, hσ₁D₁⟩ := hD₁_sat
  let F₁ : Set M := {s : M | ∀ j, s.val j ∈ DM j}
  have hm₁F : mkM σ₁ hσ₁ ∈ F₁ := fun
    | .inl none => trivial
    | .inl (some x) => hσ₁D₁ x
    | .inr x => hD₁_sub x (hσ₁D₁ x)
  have hF₁ := (isGlobalStrongSubalg_box_proj AM (fun j => ht (vM j)) hM_sub hM_sd (D := DM)
    (fun
      | .inl none => .refl ⟨⟨σ₁ x₀, hσ₁.1 x₀⟩, trivial⟩ (isSubalg_univ _)
      | .inl (some x) => hD₁ x
      | .inr x => hDt x) ⟨mkM σ₁ hσ₁, hm₁F⟩).1
  obtain ⟨p, hp, σ, hσ, hpD₂, hσDt, hpω⟩ := hgood_top
  obtain ⟨hpD₁, hpB⟩ := (forall_mem_update_iff_of_dom (S := fun x => I.domSet d x.val)
    (fun _ _ h => hBsub h) fun x => (p.1 x).property).mp hpD₂
  let mpv : ∀ j, I.domSet d (vM j).val
    | .inl none => p.2
    | .inl (some x) => p.1 x
    | .inr x => ⟨σ x, hσ.1 x⟩
  let mp : M := ⟨mpv, hp, hσ, hpω⟩
  have hmpF : mp ∈ F₁ := fun | .inl none => trivial | .inl (some x) => hpD₁ x | .inr x => hσDt x
  let C₁ : Set M := (fun s : M => s.val (.inl (some z))) ⁻¹' {a | a.val ∈ B} ∩ F₁
  let C₂ : Set M := (fun s : M => s.val (.inr y)) ⁻¹' {a | a.val ∈ G} ∩ F₁
  have hC₁ := isTypedStrongStep_coord_inter AM (fun j => ht (vM j)) hM_sub hM_sd (.inl (some z))
    (hD₁ z) hk_step hF₁ (fun s hs => hs (.inl (some z))) ⟨mp, hmpF, hpB⟩
    ⟨mkM σ₁ hσ₁, hm₁F, fun h => Set.eq_empty_iff_forall_notMem.mp hB_unsat σ₁ ⟨hσ₁,
      (forall_mem_update_iff_of_dom (S := fun x => I.domSet d x.val) (fun _ _ hb => hBsub hb)
        hσ₁.1).mpr ⟨hσ₁D₁, h⟩⟩⟩
  have hG_sub : ∀ a ∈ I.domSet d y.val, a ∈ G → a ∈ D_top y := fun a ha h =>
    hG_step.2.2.1.subset (show (⟨a, ha⟩ : I.domSet d y.val) ∈ {a | a.val ∈ G} from h)
  have hdisj : (⋂ b : Bool, cond b C₁ C₂) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s hs => by
    obtain ⟨h1B, hF⟩ := Set.mem_iInter.mp hs true
    obtain ⟨h2G, _⟩ := Set.mem_iInter.mp hs false
    exact hbad_bot ⟨_, s.property.1, _, s.property.2.1,
      (forall_mem_update_iff_of_dom (S := fun x => I.domSet d x.val)
        (fun _ _ h => hBsub h) fun x => (s.val (.inl (some x))).property).mpr
        ⟨fun x => hF (.inl (some x)), h1B⟩,
      (forall_mem_update_iff_of_dom (S := fun x => I.domSet d x.val) hG_sub
        fun x => (s.val (.inr x)).property).mpr
        ⟨fun x => hF (.inr x), h2G⟩, s.property.2.2⟩
  have hC₂ := isTypedStrongStep_coord_inter AM (fun j => ht (vM j)) hM_sub hM_sd (.inr y)
    (hDt y) hG_step hF₁ (fun s hs => hs (.inr y)) ⟨mkM σ₁ hσ₁, hm₁F, hD₁G (hσ₁D₁ y)⟩
    ⟨mp, hmpF, fun h => Set.eq_empty_iff_forall_notMem.mp hdisj mp <|
      Set.mem_iInter.mpr fun | true => ⟨hpB, hmpF⟩ | false => ⟨h, hmpF⟩⟩
  have hmin : ∀ b : Bool, (F₁ ∩ ⋂ (b' : Bool) (_ : b' ≠ b), cond b' C₁ C₂).Nonempty
    | true => ⟨mkM σ₁ hσ₁, hm₁F, Set.mem_iInter₂.mpr fun
        | true, h => (h rfl).elim | false, _ => ⟨hD₁G (hσ₁D₁ y), hm₁F⟩⟩
    | false => ⟨mp, hmpF, Set.mem_iInter₂.mpr fun
        | true, _ => ⟨hpB, hmpF⟩ | false, h => (h rfl).elim⟩
  let σz : SetRel M M := {q | (q.1.val (.inl (some z)), q.2.val (.inl (some z))) ∈ ξ}
  let σy : SetRel M M := {q | (q.1.val (.inr y), q.2.val (.inr y)) ∈ ν}
  rcases disjoint_typedStrongStep_classify (ι := Bool) htM (B := fun _ => F₁)
      (C := fun b => cond b C₁ C₂) (k := fun b => cond b k ky) (σ := fun b => cond b σz σy)
      (fun _ => hF₁) (fun | true => hC₁ | false => hC₂) hdisj hmin with
    h | ⟨h, hbr⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
  · exact ⟨(h false).trans (h true).symm, fun e => by cases (h true).symm.trans e⟩
  · refine ⟨(h false).trans (h true).symm, fun _ => ?_⟩
    have hk1 : k = .linear := h true
    have hk2 : ky = .linear := h false
    subst hk1 hk2
    obtain ⟨δM, hδM, hdiagM⟩ := hbr true false
    obtain ⟨δ', hδ', hcov⟩ := push_congBridge_of_surjHom hk_step.2.2.2.2.1.1 hG_step.2.2.2.2.1.1
      (fun s : M => s.val (.inl (some z))) (fun _ _ => rfl)
      (hsurj _) (fun s : M => s.val (.inr y)) (fun _ _ => rfl) (hsurj _) hδM
      (fun c => hdiagM.symm ▸ ⟨c, hk_step.2.2.2.2.1.1.1.1.refl _, hG_step.2.2.2.2.1.1.1.1.refl _⟩)
    exact ⟨δ', hδ', fun τ hτ => hcov (mkM τ hτ)⟩
  · exact ⟨(h false).trans (h true).symm, fun e => by cases (h true).symm.trans e⟩
  · exact ⟨(h false).trans (h true).symm, fun e => by cases (h true).symm.trans e⟩

/-- Minimize `D_top` over `D₁ ≪ D_top ≪ D` keeping `(Θ^{(2)}, I^{(⊤)}) ∧ ω(x₀'', x₀)` satisfiable,
yielding a single step `G <_{k₀(ν)} D_top y` of the same kind as `B <_{k(ξ)} D₁ z`, and for
`k = .linear` a bridge `δ'` from `ξ` to `ν` covering `I(z, y)`. -/
theorem lemma39_minimal_top_box {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hD₁ : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D₁ x})
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    (z : Fin I.numVars) {B : Set (Fin d)} (hBsub : B ⊆ D₁ z)
    {k : StrongStepKind} {ξ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hk_step : (I.domWNUAlg d w hw_idem hpoly z).IsTypedStrongStep k ξ
      {a | a.val ∈ D₁ z} {a | a.val ∈ B})
    (hD₁_sat : (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x}).Nonempty)
    (hB_unsat : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ Function.update D₁ z B x} = ∅)
    (hsplit_sat : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      ∀ x, (p.1 x).val ∈ Function.update D₁ z B x) :
    let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
    let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
    let D₂ := Function.update D₁ z B
    ∃ (D_top D_bot : Fin I.numVars → Set (Fin d)) (y : Fin I.numVars)
      (ν : SetRel (I.domSet d y.val) (I.domSet d y.val)),
      (∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
        {a | a.val ∈ D_top x}) ∧
      (∀ x, D₁ x ⊆ D_top x) ∧ (∀ x, D₂ x ⊆ D_bot x) ∧
      D_bot = Function.update D_top y (D_bot y) ∧
      (I.domWNUAlg d w hw_idem hpoly y).IsTypedStrongStep k ν
        {a | a.val ∈ D_top y} {a | a.val ∈ D_bot y} ∧
      (∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀) (σ : _) (hσ : σ ∈ I.solutionSet d),
        (∀ x, (p.1 x).val ∈ D₂ x) ∧ (∀ x, σ x ∈ D_top x) ∧
        (⟨σ x₀, hσ.1 x₀⟩, p.2) ∈ ω) ∧
      (¬ ∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀)
          (σ : _) (hσ : σ ∈ I.solutionSet d),
        (∀ x, (p.1 x).val ∈ D₂ x) ∧ (∀ x, σ x ∈ D_bot x) ∧
        (⟨σ x₀, hσ.1 x₀⟩, p.2) ∈ ω) ∧
      (k = .linear → ∃ δ' : SetRel (I.domSet d z.val × I.domSet d z.val)
          (I.domSet d y.val × I.domSet d y.val),
        IsCongBridge (I.domWNUAlg d w hw_idem hpoly z) (I.domWNUAlg d w hw_idem hpoly y) ξ ν δ' ∧
        ∀ σ (hσ : σ ∈ I.solutionSet d), (⟨σ z, hσ.1 z⟩, ⟨σ y, hσ.1 y⟩) ∈ bridgeDiag δ') := by
  intro x₀ ω D₂
  let Good (U : Fin I.numVars → Set (Fin d)) : Prop :=
    ∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀) (σ : _) (hσ : σ ∈ I.solutionSet d),
      (∀ x, (p.1 x).val ∈ D₂ x) ∧ (∀ x, σ x ∈ U x) ∧ (⟨σ x₀, hσ.1 x₀⟩, p.2) ∈ ω
  by_cases hgood : Good D₁
  · refine ⟨D₁, D₂, z, ξ, hD₁, fun _ => .rfl, fun _ => .rfl,
      by simp only [D₂, Function.update_self],
      by simpa only [D₂, Function.update_self] using hk_step,
      hgood, fun ⟨_, _, σ, hσ, _, hσD₂, _⟩ =>
        Set.eq_empty_iff_forall_notMem.mp hB_unsat σ ⟨hσ, hσD₂⟩, fun hk => ?_⟩
    subst hk
    obtain ⟨δ', hδ', hrefl, _⟩ := isCongBridge_id hk_step.2.2.2.2.1.1.1 hk_step.2.2.2.2.1.1.2.1
    exact ⟨δ', hδ', fun σ _ => hrefl _⟩
  have hGood_univ : Good fun _ => Set.univ := by
    obtain ⟨p, hp, hpD₂⟩ := hsplit_sat
    obtain ⟨σ, hσ, hσx⟩ := hsd x₀ p.2
    exact ⟨p, hp, σ, hσ, hpD₂, fun _ => trivial,
      (show (⟨σ x₀, hσ.1 x₀⟩ : I.domSet d x₀.val) = p.2 from Subtype.ext hσx) ▸
        hirr.1.1.refl p.2⟩
  obtain ⟨D_top, y, G, ky, ν, hDt, hD₁_sub, hD₁G, hG_step, hgood_top, hbad_bot⟩ :=
    exists_minimal_good_top_box hw_idem hpoly ht hD₁ Good
      (fun _ _ hUV ⟨p, hp, σ, hσ, hpD₂, hσU, hpω⟩ =>
        ⟨p, hp, σ, hσ, hpD₂, fun x => (hUV x _ (hσ.1 x)).mp (hσU x), hpω⟩)
      hGood_univ hgood
  obtain ⟨rfl, hbr⟩ := lemma39_match_step_via_splitPair hw_idem hwf hpoly ht hsd hD₁ hDt hD₁_sub
    k₀ i₀ hirr z y hBsub hD₁G hk_step hG_step hD₁_sat hB_unsat hgood_top hbad_bot
  refine ⟨D_top, Function.update D_top y G, y, ν, hDt, hD₁_sub, fun x a ha => ?_,
    by simp only [Function.update_self], by simpa only [Function.update_self] using hG_step,
    hgood_top, hbad_bot, hbr⟩
  have ha₁ : a ∈ D₁ x := by
    rcases eq_or_ne x z with rfl | hx
    · exact hBsub (by simpa only [D₂, Function.update_self] using ha)
    · simpa only [D₂, Function.update_of_ne hx] using ha
  rcases eq_or_ne x y with rfl | hx
  · simpa only [Function.update_self] using hD₁G ha₁
  · simpa only [Function.update_of_ne hx] using hD₁_sub x ha₁

/-- Shared `SplitSol` box projection setup for `lemma39_case_ba_central` and
`lemma39_case_dividing`. -/
private theorem splitSol_box_setup {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    {D_top : Fin I.numVars → Set (Fin d)} (y : Fin I.numVars) {G : Set (Fin d)}
    (hD_top : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D_top x})
    (hG_sub : ∀ a ∈ I.domSet d y.val, a ∈ G → a ∈ D_top y)
    {e₀ : I.domSet d I.constraints[k₀].scope[i₀.val]}
    (hE_gs : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsGlobalStrongSubalg Set.univ
      {a | (e₀, a) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀})
    (htop_hit : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ D_top x) ∧ (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀ ∧
      (e₀, p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbot_hit : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ Function.update D_top y G x) ∧
      (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbot_miss : ∀ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ Function.update D_top y G x) →
      (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀ →
      (e₀, p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩) ∉ conAt (I.constraints[k₀].domRelSet d I) i₀) :
    let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
    let A := I.domWNUAlg d w hw_idem hpoly
    let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
    let v : Option (Fin I.numVars) → Fin I.numVars := Option.elim' x₀ id
    let R' : Set (∀ j, I.domSet d (v j).val) :=
      {s | (fun x => s (some x), s none) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀}
    let D' : ∀ j, Set (I.domSet d (v j).val) :=
      Option.rec {a | (e₀, a) ∈ ω} fun x => {a | a.val ∈ D_top x}
    let P : Set R' := {t : R' | ∀ j, t.val j ∈ D' j}
    ∃ (hR'_sub : (IdemAlg.pi fun j => A (v j)).IsSubalg R'),
      (∀ σ (hσ : σ ∈ I.solutionSet d),
        Option.rec (motive := fun j => I.domSet d (v j).val) ⟨σ x₀, hσ.1 x₀⟩
          (fun x => ⟨σ x, hσ.1 x⟩) ∈ R') ∧
      IsSubdirectPi R' ∧
      hR'_sub.subtypeAlg.IsGlobalStrongSubalg Set.univ P ∧
      (∀ j, (A (v j)).IsGlobalStrongSubalg Set.univ ((fun t : R' => t.val j) '' P)) ∧
      (∃ t₁ ∈ P, (e₀, t₁.val (some x₀)) ∈ ω) ∧
      (∃ t₂ ∈ P, (t₂.val (some y)).val ∈ G) ∧
      (∀ t ∈ P, (t.val (some y)).val ∈ G → (e₀, t.val (some x₀)) ∉ ω) := by
  intro x₀ A ω v R' D' P
  obtain ⟨hR'_sub, hR'_mem, hR'_sd⟩ := splitSolPi_spec hw_idem hwf hpoly hsd k₀ i₀ hirr
  let toS (p : (∀ x : Fin I.numVars, I.domSet d x.val) × I.domSet d x₀.val) :
      ∀ j, I.domSet d (v j).val := Option.rec p.2 p.1
  obtain ⟨p₁, hp₁, hp₁D, hp₁e, hp₁x₀⟩ := htop_hit
  obtain ⟨p₂, hp₂, hp₂U, hp₂e⟩ := hbot_hit
  have hp₂S := (forall_mem_update_iff_of_dom hG_sub fun x => (p₂.1 x).property).mp hp₂U
  have hp₁P : (⟨toS p₁, hp₁⟩ : R') ∈ P := fun | none => hp₁e | some x => hp₁D x
  have hp₂P : (⟨toS p₂, hp₂⟩ : R') ∈ P := fun | none => hp₂e | some x => hp₂S.1 x
  have hbox := isGlobalStrongSubalg_box_proj (fun j => A (v j)) (fun j => ht (v j))
    hR'_sub hR'_sd (D := D') (fun | none => hE_gs | some x => hD_top x) ⟨⟨toS p₁, hp₁⟩, hp₁P⟩
  exact ⟨hR'_sub, hR'_mem, hR'_sd, hbox.1, hbox.2,
    ⟨⟨toS p₁, hp₁⟩, hp₁P, hp₁x₀⟩, ⟨⟨toS p₂, hp₂⟩, hp₂P, hp₂S.2⟩,
    fun t htP htG => hbot_miss (fun x => t.val (some x), t.val none) t.property
      ((forall_mem_update_iff_of_dom hG_sub fun x => (t.val (some x)).property).mpr
        ⟨fun x => htP (some x), htG⟩) (htP none)⟩

/-- Absorbing/central case of subdirect bridge extraction: a linear congruence `ω` cannot be
paired with a BA or central step `k` on `SplitSol` (contradicting `isHereditarilyAbsFree_block`
inside a single `ω*`-block). -/
theorem lemma39_case_ba_central {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hlin : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsLinearCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    {D_top : Fin I.numVars → Set (Fin d)} (y : Fin I.numVars) {G : Set (Fin d)}
    {k : StrongStepKind} {ν : SetRel (I.domSet d y.val) (I.domSet d y.val)}
    (hk : k = .binAbs ∨ k = .central ∨ k = .both)
    (hD_top : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D_top x})
    (hG : (I.domWNUAlg d w hw_idem hpoly y).IsTypedStrongStep k ν
      {a | a.val ∈ D_top y} {a | a.val ∈ G})
    {e₀ : I.domSet d I.constraints[k₀].scope[i₀.val]}
    (hE_gs : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsGlobalStrongSubalg Set.univ
      {a | (e₀, a) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀})
    (htop_hit : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ D_top x) ∧ (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀ ∧
      (e₀, p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbot_hit : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ Function.update D_top y G x) ∧
      (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbot_miss : ∀ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ Function.update D_top y G x) →
      (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀ →
      (e₀, p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩) ∉ conAt (I.constraints[k₀].domRelSet d I) i₀) :
    False := by
  let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
    (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
  let A := I.domWNUAlg d w hw_idem hpoly
  let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
  let v : Option (Fin I.numVars) → Fin I.numVars := Option.elim' x₀ id
  let R' : Set (∀ j, I.domSet d (v j).val) :=
    {s | (fun x => s (some x), s none) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀}
  let D' : ∀ j, Set (I.domSet d (v j).val) :=
    Option.rec {a | (e₀, a) ∈ ω} fun x => {a | a.val ∈ D_top x}
  let P : Set R' := {t : R' | ∀ j, t.val j ∈ D' j}
  have hG_sub : ∀ a ∈ I.domSet d y.val, a ∈ G → a ∈ D_top y := fun a ha h =>
    hG.2.2.1.subset (show (⟨a, ha⟩ : I.domSet d y.val) ∈ {a | a.val ∈ G} from h)
  obtain ⟨hR'_sub, _, _, hP_gs, hP_proj, ⟨t₁, ht₁, ht₁x₀⟩, ⟨t₂, ht₂, ht₂G⟩, hmiss⟩ :=
    splitSol_box_setup hw_idem hwf hpoly ht hsd k₀ i₀ hlin.1 y hD_top hG_sub hE_gs
      htop_hit hbot_hit hbot_miss
  let Sy : Set (I.domSet d y.val) := (fun t : R' => t.val (some y)) '' P
  obtain ⟨hSy_sub, ⟨g₀, hg₀G, hg₀Sy⟩, _, _, hstep_k⟩ := isTypedStrongStep_inter_strong (ht y)
    (hD_top y) hG (hP_proj (some y)) (fun _ ⟨t, htP, h⟩ => h ▸ htP (some y))
    ⟨t₂.val (some y), ht₂G, t₂, ht₂, rfl⟩
    ⟨t₁.val (some y), ⟨t₁, ht₁, rfl⟩, fun hg => hmiss t₁ ht₁ hg ht₁x₀⟩
  obtain ⟨K, ⟨aK, haK⟩, hK_sub, hK_abs⟩ : ∃ K : Set Sy, K.Nonempty ∧
      K ⊆ Subtype.val ⁻¹' ({a | a.val ∈ G} ∩ Sy) ∧ hSy_sub.subtypeAlg.IsAbsorbing K :=
    match k, hk, hstep_k with
    | .binAbs, _, ⟨t, ht'⟩ =>
      ⟨Subtype.val ⁻¹' ({a | a.val ∈ G} ∩ Sy), ⟨⟨g₀, hg₀Sy⟩, hg₀G, hg₀Sy⟩, .rfl, 2, t, ht'⟩
    | .central, _, hc =>
      ⟨Subtype.val ⁻¹' ({a | a.val ∈ G} ∩ Sy), ⟨⟨g₀, hg₀Sy⟩, hg₀G, hg₀Sy⟩, .rfl, hc.1⟩
    | .both, _, ⟨D, hDne, hDsub, _, hDc⟩ => ⟨D, hDne, hDsub, hDc.1⟩
  let H : Set (I.domSet d x₀.val) := (fun t : R' => t.val (some x₀)) '' P
  have hH_sub : (A x₀).IsSubalg H := hP_gs.isSubalg_right.image (fun t : R' => t.val (some x₀))
    fun _ _ => rfl
  have hωstar_spec := irredCongCover_spec hlin.1
  have hωstar_cong := ((isLinearCong_iff_isAbelianOver (ht x₀) hlin.1).mp hlin).1
  have hH_cov : H ×ˢ H ⊆ (A x₀).irredCongCover ω := by
    have hmem {t : R'} (htP : t ∈ P) : (e₀, t.val (some x₀)) ∈ (A x₀).irredCongCover ω :=
      hωstar_cong.1.symm (hωstar_spec.2.1 _ _ _ _ t.property.2.2
        (hlin.1.1.1.refl _) (hlin.1.1.1.symm (htP none)))
    rintro ⟨_, _⟩ ⟨⟨t₁, ht₁P, rfl⟩, ⟨t₂, ht₂P, rfl⟩⟩
    exact hωstar_cong.1.trans (hωstar_cong.1.symm (hmem ht₁P)) (hmem ht₂P)
  have hωH := hlin.1.1.restrict hH_sub
  let Q : SetRel Sy (Quotient hωH.setoid) :=
    {q | ∃ (t : R') (ht : t ∈ P), t.val (some y) = q.1.val ∧
      Quotient.mk hωH.setoid ⟨t.val (some x₀), t, ht, rfl⟩ = q.2}
  have hQ_sub : (hSy_sub.subtypeAlg.prod hωH.quotAlg).IsSubalg Q := fun _ f q hq => by
    choose t htP hty htq using hq
    exact ⟨hR'_sub.subtypeAlg.op f t, hP_gs.isSubalg_right.op_mem f t htP,
      congrArg ((A y).op f) (funext hty),
      (hωH.quotAlg_op_mk f (fun r => ⟨(t r).val (some x₀), t r, htP r, rfl⟩)).symm.trans
        (congrArg (hωH.quotAlg.op f) (funext htq))⟩
  have hQ_surj : ∀ u : Quotient hωH.setoid, ∃ a : Sy, (a, u) ∈ Q := fun u =>
    Quotient.inductionOn u fun x => by
      obtain ⟨_, t, htP, rfl⟩ := x
      exact ⟨⟨t.val (some y), t, htP, rfl⟩, t, htP, rfl, rfl⟩
  let KQ : Set (Quotient hωH.setoid) := {u | ∃ a ∈ K, (a, u) ∈ Q}
  obtain ⟨rk, tr, htr⟩ := isAbsorbing_image_right hQ_sub hQ_surj hK_abs
  obtain ⟨tK, htKP, htKy⟩ := aK.property
  refine isHereditarilyAbsFree_block (ht x₀) hlin hH_sub hH_cov Set.univ
    (isSubalg_univ hωH.quotAlg) (Subtype.val ⁻¹' KQ)
    ⟨⟨Quotient.mk hωH.setoid ⟨tK.val (some x₀), tK, htKP, rfl⟩, trivial⟩,
      aK, haK, tK, htKP, htKy, rfl⟩
    (fun hU => ?_) ⟨rk, tr, htr.preimage_subtype (isSubalg_univ hωH.quotAlg)⟩
  obtain ⟨a, haK', t, htP, hty, htq⟩ :=
    show Quotient.mk hωH.setoid ⟨t₁.val (some x₀), t₁, ht₁, rfl⟩ ∈ KQ from
      Set.eq_univ_iff_forall.mp hU ⟨_, trivial⟩
  exact hmiss t htP (hty ▸ (hK_sub haK').1)
    (hlin.1.1.1.trans ht₁x₀ (hlin.1.1.1.symm (Quotient.exact (s := hωH.setoid) htq)))

/-- Dividing-step case of subdirect bridge extraction: for `k ∈ {.linear, .pc}` with
`G <_{k(ν)} D_top y` separated on `SplitSol` from a globally strong `ω`-class `E`, extracts
`E' <_{k(ω)} E''` and yields a type match (`k = .linear → IsLinearCong ω`,
`k = .pc → IsPCCong ω`) plus (when linear) a bridge `δ''` from `ν` to `ω` covering `I(y, x₀)`. -/
theorem lemma39_case_dividing {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    {D_top : Fin I.numVars → Set (Fin d)} (y : Fin I.numVars) {G : Set (Fin d)}
    {k : StrongStepKind} {ν : SetRel (I.domSet d y.val) (I.domSet d y.val)}
    (hk : k = .linear ∨ k = .pc)
    (hD_top : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D_top x})
    (hG : (I.domWNUAlg d w hw_idem hpoly y).IsTypedStrongStep k ν
      {a | a.val ∈ D_top y} {a | a.val ∈ G})
    {e₀ : I.domSet d I.constraints[k₀].scope[i₀.val]}
    (hE_gs : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsGlobalStrongSubalg Set.univ
      {a | (e₀, a) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀})
    (htop_hit : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ D_top x) ∧ (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀ ∧
      (e₀, p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbot_hit : ∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ Function.update D_top y G x) ∧
      (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbot_miss : ∀ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
      (∀ x, (p.1 x).val ∈ Function.update D_top y G x) →
      (e₀, p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀ →
      (e₀, p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _
        (List.getElem_mem i₀.isLt)⟩) ∉ conAt (I.constraints[k₀].domRelSet d I) i₀) :
    let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
    let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
    (k = .pc → (I.domWNUAlg d w hw_idem hpoly x₀).IsPCCong ω) ∧
    (k = .linear → (I.domWNUAlg d w hw_idem hpoly x₀).IsLinearCong ω ∧
      ∃ δ'' : SetRel (I.domSet d y.val × I.domSet d y.val)
          (I.domSet d x₀.val × I.domSet d x₀.val),
        IsCongBridge (I.domWNUAlg d w hw_idem hpoly y) (I.domWNUAlg d w hw_idem hpoly x₀) ν ω δ'' ∧
        ∀ σ (hσ : σ ∈ I.solutionSet d), (⟨σ y, hσ.1 y⟩, ⟨σ x₀, hσ.1 x₀⟩) ∈ bridgeDiag δ'') := by
  intro x₀ ω
  let A := I.domWNUAlg d w hw_idem hpoly
  let v : Option (Fin I.numVars) → Fin I.numVars := Option.elim' x₀ id
  let E : Set (I.domSet d x₀.val) := {a | (e₀, a) ∈ ω}
  let R' : Set (∀ j, I.domSet d (v j).val) :=
    {s | (fun x => s (some x), s none) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀}
  let D' : ∀ j, Set (I.domSet d (v j).val) := Option.rec E fun x => {a | a.val ∈ D_top x}
  let Db : Set R' := {t : R' | ∀ j, t.val j ∈ D' j}
  have hG_sub : ∀ a ∈ I.domSet d y.val, a ∈ G → a ∈ D_top y := fun a ha h =>
    hG.2.2.1.subset (show (⟨a, ha⟩ : I.domSet d y.val) ∈ {a | a.val ∈ G} from h)
  obtain ⟨hR'_sub, hR'_mem, hR'_sd, hDb_gs, hDb_proj, ⟨t₁, ht₁Db, ht₁x₀⟩, ⟨t₂, ht₂Db, ht₂G⟩,
    hmiss₀⟩ := splitSol_box_setup hw_idem hwf hpoly ht hsd k₀ i₀ hirr y hD_top hG_sub hE_gs
      htop_hit hbot_hit hbot_miss
  let Gbox : Set R' := (fun t : R' => t.val (some y)) ⁻¹' {a | a.val ∈ G} ∩ Db
  have hmiss : ∀ t ∈ Gbox, t.val (some x₀) ∉ E := fun t ht' => hmiss₀ t ht'.2 ht'.1
  let νy : SetRel R' R' := {q | (q.1.val (some y), q.2.val (some y)) ∈ ν}
  have hGbox := isTypedStrongStep_coord_inter (fun j => A (v j)) (fun j => ht (v j))
    hR'_sub hR'_sd (some y) (hD_top y) hG hDb_gs (fun t htD => htD (some y))
    ⟨t₂, ht₂Db, ht₂G⟩ ⟨t₁, ht₁Db, fun h => hmiss t₁ ⟨h, ht₁Db⟩ ht₁x₀⟩
  have hdiv_box : hR'_sub.subtypeAlg.IsDividingStep νy Db Gbox := by
    have h := hGbox.2.2.2.2
    rcases hk with rfl | rfl <;> exact h.2
  have hν_irr : (A y).IsIrredCong ν := by
    have h := hG.2.2.2.2
    rcases hk with rfl | rfl <;> exact h.1.1
  let R₀ := (fun t : R' => t.val (some x₀)) '' Db
  let R₁ := (fun t : R' => t.val (some x₀)) '' Gbox
  have hR₁_disj : ∀ a ∈ R₁, a ∉ E := fun _ ⟨t, ht', ha⟩ => ha ▸ hmiss t ht'
  have hp₁R₀E : t₁.val (some x₀) ∈ R₀ ∩ E := ⟨⟨t₁, ht₁Db, rfl⟩, ht₁x₀⟩
  let isLin : Bool := StrongStepKind.casesOn k false false false true false
  let P := cond isLin (A x₀).IsLinearCong (A x₀).IsPCCong
  obtain ⟨τ, hPτ, hτstep⟩ := dividingStep_coord_image_typed (fun j => A (v j)) (fun j => ht (v j))
    hR'_sub hR'_sd (some y) (some x₀) hk
    (by
      rcases hk with rfl | rfl
      · exact ⟨fun _ => hG.2.2.2.2.1, nofun⟩
      · exact ⟨nofun, fun _ => hG.2.2.2.2.1⟩)
    hDb_gs hdiv_box hE_gs hR₁_disj ⟨_, hp₁R₀E⟩
  have hP_or : P = (A x₀).IsLinearCong ∨ P = (A x₀).IsPCCong ∨ P = fun _ => True := by
    dsimp only [P, isLin]
    rcases hk with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  have hR₁_md : (A x₀).IsMultiDividing P R₀ R₁ := by
    obtain ⟨a₀, ha₀, hR₁eq⟩ := hτstep.2
    exact ⟨(hDb_proj (some x₀)).isSubalg_right, a₀, ha₀, {τ},
      fun ξ hξ => Finset.mem_singleton.mp hξ ▸ ⟨hPτ, hτstep.1⟩,
      hR₁eq.trans (Set.ext fun _ =>
        ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ h => Finset.mem_singleton.mp h ▸ h2⟩,
         fun ⟨h1, h2⟩ => ⟨h1, h2 τ (Finset.mem_singleton_self τ)⟩⟩)⟩
  obtain ⟨s, _, hsprop, hω_eq⟩ := maximal_separating_cong_eq_sInter (ht x₀) hP_or
    (hDb_proj (some x₀)) hE_gs hR₁_md
    ⟨_, hp₁R₀E⟩ hirr.1
    (fun r hr e he hre => hR₁_disj r hr (hirr.1.1.trans he (hirr.1.1.symm hre)))
    (fun θ hθ hωθ hsep => by
      by_contra hne
      have hcov : (A x₀).irredCongCover ω ⊆ θ := Set.sInter_subset_of_mem
        ⟨hθ.2, fun _ _ _ _ hab ha hb => hθ.1.trans (hθ.1.symm (hωθ ha)) (hθ.1.trans hab (hωθ hb)),
          lt_of_le_of_ne hωθ (Ne.symm hne)⟩
      exact hsep (t₂.val (some x₀)) ⟨t₂, ⟨ht₂G, ht₂Db⟩, rfl⟩ e₀ (hirr.1.1.refl e₀)
        (hθ.1.trans (hcov t₂.property.2.2) (hωθ (hirr.1.1.symm (ht₂Db none)))))
  obtain ⟨_, hPω, hR₀cov⟩ :=
    hsprop ω (mem_of_isIrredCong_eq_biInter hirr s (fun ξ hξ =>
      let hξc := (hsprop ξ hξ).1.1
      let hsub : ω ⊆ ξ := hω_eq.le.trans (Set.biInter_subset_of_mem hξ)
      ⟨hξc.2, fun _ _ _ _ hab ha hb =>
        hξc.1.trans (hξc.1.symm (hsub ha)) (hξc.1.trans hab (hsub hb))⟩) hω_eq)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    exact hPω
  subst h
  obtain ⟨δ, hδ, hcov⟩ := linear_bridge_of_box_sep (fun j => A (v j)) (fun j => ht (v j))
    hR'_sub hR'_sd (some y) (some x₀) hPω hDb_gs hGbox hR₀cov
    ht₁Db fun t ht' h => hmiss t ht' (hirr.1.1.trans ht₁x₀ h)
  exact ⟨hPω, δ, hδ, fun σ hσ => hcov _ (hR'_mem σ hσ)⟩

/-- From a top/bottom box pair `(D_top, D_bot)` separating `SplitSol` from `I.solutionSet` modulo
`ω = conAt c i₀` on `D₂ ⊆ D_bot`, extract a globally strong `ω`-class `{a | (e₀, a) ∈ ω}` meeting
`D_top` on `I.solutionSet` and `D_bot` on `SplitSol` while missing `D_bot` on the diagonal. -/
theorem lemma39_exists_strong_class {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    {D₂ D_top D_bot : Fin I.numVars → Set (Fin d)}
    (hD₂_gs : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D₂ x})
    (hDt : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D_top x})
    (hD₂_sub : ∀ x, D₂ x ⊆ D_bot x)
    (hgood_top : ∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀)
        (σ : _) (hσ : σ ∈ I.solutionSet d),
      (∀ x, (p.1 x).val ∈ D₂ x) ∧ (∀ x, σ x ∈ D_top x) ∧
      (⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩, hσ.1 _⟩,
        p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀)
    (hbad_bot : ¬ ∃ (p : _) (_ : p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀)
        (σ : _) (hσ : σ ∈ I.solutionSet d),
      (∀ x, (p.1 x).val ∈ D₂ x) ∧ (∀ x, σ x ∈ D_bot x) ∧
      (⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩, hσ.1 _⟩,
        p.2) ∈ conAt (I.constraints[k₀].domRelSet d I) i₀) :
    let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
    let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
    ∃ e₀ : I.domSet d x₀.val,
      (I.domWNUAlg d w hw_idem hpoly x₀).IsGlobalStrongSubalg Set.univ {a | (e₀, a) ∈ ω} ∧
      (∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
        (∀ x, (p.1 x).val ∈ D_top x) ∧ (e₀, p.2) ∈ ω ∧ (e₀, p.1 x₀) ∈ ω) ∧
      (∃ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
        (∀ x, (p.1 x).val ∈ D_bot x) ∧ (e₀, p.2) ∈ ω) ∧
      (∀ p ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀,
        (∀ x, (p.1 x).val ∈ D_bot x) → (e₀, p.2) ∈ ω → (e₀, p.1 x₀) ∉ ω) := by
  intro x₀ ω
  let A := I.domWNUAlg d w hw_idem hpoly
  obtain ⟨hR'_sub, hR'_mem, hR'_sd⟩ := splitSolPi_spec hw_idem hwf hpoly hsd k₀ i₀ hirr
  let v : Option (Fin I.numVars) → Fin I.numVars := Option.elim' x₀ id
  let R' : Set (∀ j, I.domSet d (v j).val) :=
    {s | (fun x => s (some x), s none) ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀}
  obtain ⟨pg, hpg, σg, hσg, hpgD₂, hσgDt, hpgω⟩ := hgood_top
  let DP : ∀ j, Set (I.domSet d (v j).val) :=
    fun | none => Set.univ | some x => {a | a.val ∈ D₂ x}
  let P₂ := (fun t : R' => t.val none) '' {t : R' | ∀ j, t.val j ∈ DP j}
  have hP₂_gs := (isGlobalStrongSubalg_box_proj (fun j => A (v j)) (fun j => ht _) hR'_sub hR'_sd
    (D := DP) (fun | none => .refl ⟨pg.2, trivial⟩ (isSubalg_univ _) | some x => hD₂_gs x)
    ⟨(⟨fun | none => pg.2 | some x => pg.1 x, hpg⟩ : R'),
      fun | none => trivial | some x => hpgD₂ x⟩).2 none
  let Sol : Set (∀ x : Fin I.numVars, I.domSet d x.val) :=
    {s | (fun x => (s x).val) ∈ I.solutionSet d}
  have hSol_sub : (IdemAlg.pi A).IsSubalg Sol := by
    rintro _ ⟨rfl⟩ s hs
    exact ⟨fun x => hpoly.1 _ x.isLt _ fun r => (hs r).1 x, fun c hc =>
      ⟨fun i => (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt),
        hpoly.2 c hc _ fun r => ((hs r).2 c hc).2⟩⟩
  let Q_top := (fun s : Sol => s.val x₀) '' {s : Sol | ∀ x, (s.val x).val ∈ D_top x}
  have hSol_sd : IsSubdirectPi Sol := fun x a => by
    obtain ⟨σ, hσ, ha⟩ := hsd x a
    exact ⟨fun x' => ⟨σ x', hσ.1 x'⟩, hσ, Subtype.ext ha⟩
  have hQ_gs := (isGlobalStrongSubalg_box_proj A ht hSol_sub hSol_sd hDt
    ⟨⟨fun x => ⟨σg x, hσg.1 x⟩, hσg⟩, hσgDt⟩).2 x₀
  let E₀ : Set (I.domSet d x₀.val) := {a | ∃ b ∈ P₂, (b, a) ∈ ω}
  let Q_sat : Set (I.domSet d x₀.val) := {a | ∃ b ∈ Q_top, (b, a) ∈ ω}
  have hE₀_gs := isGlobalStrongSubalg_comp_cong (ht x₀) hP₂_gs hirr.1
  have hQ_sat_gs := isGlobalStrongSubalg_comp_cong (ht x₀) hQ_gs hirr.1
  have hS₁_gs := hE₀_gs.trans (isGlobalStrongSubalg_inter_right (ht x₀) hQ_sat_gs hE₀_gs
    ⟨⟨σg x₀, hσg.1 x₀⟩, ⟨⟨σg x₀, hσg.1 x₀⟩, ⟨⟨fun x => ⟨σg x, hσg.1 x⟩, hσg⟩, hσgDt, rfl⟩,
      hirr.1.1.refl _⟩, ⟨pg.2, ⟨(⟨fun | none => pg.2 | some x => pg.1 x, hpg⟩ : R'),
        fun | none => trivial | some x => hpgD₂ x, rfl⟩, hirr.1.1.symm hpgω⟩⟩)
  obtain ⟨e₀, ⟨⟨bQ, ⟨sQ, hsQD, rfl⟩, hbQω⟩, ⟨bP, ⟨tP, htPD, rfl⟩, hbPω⟩⟩, hE_gs⟩ :=
    exists_globalStrong_congClass_subset (ht x₀) hirr.1 hS₁_gs
      fun _ ⟨⟨b, hb, hba⟩, ⟨c, hc, hca⟩⟩ _ hae =>
        ⟨⟨b, hb, hirr.1.1.trans hba hae⟩, ⟨c, hc, hirr.1.1.trans hca hae⟩⟩
  refine ⟨e₀, hE_gs,
    ⟨(sQ.val, sQ.val x₀), hR'_mem (fun x => (sQ.val x).val) sQ.property, hsQD,
      hirr.1.1.symm hbQω, hirr.1.1.symm hbQω⟩,
    ⟨(fun x => tP.val (some x), tP.val none), tP.property,
      fun x => hD₂_sub x (htPD (some x)), hirr.1.1.symm hbPω⟩,
    fun p hp hpD hpe hpx => ?_⟩
  have hsol : (fun x => (p.1 x).val) ∈ I.solutionSet d :=
    ⟨fun x => (p.1 x).property, fun c hc => by
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨fun i => (hwf.2.2 _ (List.getElem_mem hjlt)).1 _ (List.getElem_mem i.isLt), ?_⟩
      rcases eq_or_ne (⟨j, hjlt⟩ : Fin I.constraints.length) k₀ with hj | hj
      · cases hj
        have hrel := ((hirr.1.1.trans (hirr.1.1.symm hpx) hpe)
          (fun i => p.1 ⟨_, (hwf.2.2 _ (List.getElem_mem hjlt)).1 _
            (List.getElem_mem i.isLt)⟩)).mpr hp.2.1
        rw [Function.update_eq_self_iff.mpr (rfl : p.1 x₀ = _)] at hrel
        exact hrel
      · exact hp.1 ⟨j, hjlt⟩ hj⟩
  exact hbad_bot ⟨(fun x => tP.val (some x), tP.val none), tP.property,
    fun x => (p.1 x).val, hsol, fun x => htPD (some x), hpD,
    hirr.1.1.trans (hirr.1.1.symm hpx) (hirr.1.1.symm hbPω)⟩

public section

/-- Extract the type match and (for linear steps) a congruence bridge from a single-variable
typed strong step blocking a subdirect-solution instance while preserving a cover-split solution
at constraint `(k₀, i₀)`. -/
theorem exists_bridge_of_subdirect_step {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    {D₁ : Fin I.numVars → Set (Fin d)}
    (hD₁ : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D₁ x})
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hirr : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsIrredCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀))
    (z : Fin I.numVars) {B : Set (Fin d)}
    {k : StrongStepKind} {ξ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hk_step : (I.domWNUAlg d w hw_idem hpoly z).IsTypedStrongStep k ξ
      {a | a.val ∈ D₁ z} {a | a.val ∈ B})
    (hD₁_sat : (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x}).Nonempty)
    (hB_unsat : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ Function.update D₁ z B x} = ∅)
    (hsplit_sat : ∃ (σ : Fin I.numVars → Fin d) (hdom : ∀ x, σ x ∈ I.domSet d x.val)
        (a' : I.domSet d I.constraints[k₀].scope[i₀.val]),
      (∀ x, σ x ∈ Function.update D₁ z B x) ∧
      (∀ j : Fin I.constraints.length, j ≠ k₀ →
        (fun i : Fin I.constraints[j].scope.length =>
          σ ⟨_, (hwf.2.2 _ (List.getElem_mem j.isLt)).1 _
            (List.getElem_mem i.isLt)⟩) ∈ I.constraints[j].relSet d) ∧
      Function.update (fun i : Fin I.constraints[k₀].scope.length =>
        σ ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i.isLt)⟩)
        i₀ a'.val ∈ I.constraints[k₀].relSet d ∧
      (⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩,
        hdom _⟩, a') ∈ (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
          (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).irredCongCover
          (conAt (I.constraints[k₀].domRelSet d I) i₀)) :
    let x₀ : Fin I.numVars := ⟨I.constraints[k₀].scope[i₀.val],
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i₀.isLt)⟩
    let ω := conAt (I.constraints[k₀].domRelSet d I) i₀
    ((k = .binAbs ∨ k = .central ∨ k = .both) →
      ¬ (I.domWNUAlg d w hw_idem hpoly x₀).IsLinearCong ω) ∧
    (k = .pc → (I.domWNUAlg d w hw_idem hpoly x₀).IsPCCong ω) ∧
    (k = .linear → (I.domWNUAlg d w hw_idem hpoly x₀).IsLinearCong ω ∧
      ∃ δ : SetRel (I.domSet d z.val × I.domSet d z.val)
          (I.domSet d x₀.val × I.domSet d x₀.val),
        IsCongBridge (I.domWNUAlg d w hw_idem hpoly z) (I.domWNUAlg d w hw_idem hpoly x₀) ξ ω δ ∧
        ∀ σ (hσ : σ ∈ I.solutionSet d), (⟨σ z, hσ.1 z⟩, ⟨σ x₀, hσ.1 x₀⟩) ∈ bridgeDiag δ) := by
  intro x₀ ω
  let A := I.domWNUAlg d w hw_idem hpoly
  let B' := B ∩ I.domSet d z.val
  let D₂ := Function.update D₁ z B'
  have hB'_eq : {a : I.domSet d z.val | a.val ∈ B'} = {a | a.val ∈ B} :=
    Set.ext fun a => ⟨And.left, fun h => ⟨h, a.property⟩⟩
  have hk_step' : (A z).IsTypedStrongStep k ξ {a | a.val ∈ D₁ z} {a | a.val ∈ B'} :=
    hB'_eq.symm ▸ hk_step
  have hB'sub : B' ⊆ D₁ z := fun _ hb =>
    hk_step'.2.2.1.subset (show (⟨_, hb.2⟩ : I.domSet d z.val) ∈ {a | a.val ∈ B'} from hb)
  have hD₂_iff {f : Fin I.numVars → Fin d} (hf : ∀ x, f x ∈ I.domSet d x.val) :
      (∀ x, f x ∈ D₂ x) ↔ ∀ x, f x ∈ Function.update D₁ z B x :=
    forall_congr' fun x => by
      rcases eq_or_ne x z with rfl | hx
      · simp only [D₂, Function.update_self, B', Set.mem_inter_iff, hf x, and_true]
      · simp only [D₂, Function.update_of_ne hx]
  have hB'_unsat : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₂ x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨hσ, h⟩ =>
      Set.eq_empty_iff_forall_notMem.mp hB_unsat σ ⟨hσ, (hD₂_iff hσ.1).mp h⟩
  obtain ⟨σs, hdoms, a', hσsD₂, hother, hupd, hcov⟩ := hsplit_sat
  let p₀ : (∀ x : Fin I.numVars, I.domSet d x.val) × _ := (fun x => ⟨σs x, hdoms x⟩, a')
  have hp₀ : p₀ ∈ SplitSol I w hw_idem hwf hpoly k₀ i₀ := ⟨hother, by
    change (fun i => _) ∈ I.constraints[k₀].relSet d
    convert hupd using 1
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Function.update, ↓reduceDIte]
      rfl
    · simp only [Function.update, hi, ↓reduceDIte]
      rfl, hcov⟩
  obtain ⟨D_top, D_bot, y, ν, hDt, _, hD₂_sub, hDb_eq, hG_step, hgood_top, hbad_bot, hbr₁⟩ :=
    lemma39_minimal_top_box hw_idem hwf hpoly ht hsd hD₁ k₀ i₀ hirr z hB'sub hk_step'
      hD₁_sat hB'_unsat ⟨p₀, hp₀, (hD₂_iff hdoms).mpr hσsD₂⟩
  rw [hDb_eq] at hbad_bot hD₂_sub
  have hD₂_gs : ∀ x, (A x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ D₂ x} := fun x =>
    (eq_or_ne x z).elim (fun h => by
      subst h
      have hs := isGlobalStrongStep_iff_exists_isTypedStrongStep.mpr ⟨k, ξ, hk_step'⟩
      simpa only [D₂, Function.update_self] using
        (hD₁ x).trans (.step hs (.refl hs.2.1 hs.2.2.2.1)))
      fun hx => by simpa only [D₂, Function.update_of_ne hx] using hD₁ x
  obtain ⟨e₀, hE_gs, htop_hit, hbot_hit, hbot_miss⟩ :=
    lemma39_exists_strong_class hw_idem hwf hpoly ht hsd k₀ i₀ hirr hD₂_gs hDt hD₂_sub
      hgood_top hbad_bot
  refine ⟨fun hk hlin => lemma39_case_ba_central hw_idem hwf hpoly ht hsd k₀ i₀ hlin y hk hDt
      hG_step hE_gs htop_hit hbot_hit hbot_miss,
    fun hk => (lemma39_case_dividing hw_idem hwf hpoly ht hsd k₀ i₀ hirr y (.inr hk) hDt
      hG_step hE_gs htop_hit hbot_hit hbot_miss).1 hk,
    fun hk => ?_⟩
  obtain ⟨hωlin, δ'', hδ'', hc₂⟩ := (lemma39_case_dividing hw_idem hwf hpoly ht hsd k₀ i₀ hirr y
    (.inl hk) hDt hG_step hE_gs htop_hit hbot_hit hbot_miss).2 hk
  obtain ⟨δ', hδ', hc₁⟩ := hbr₁ hk
  subst hk
  obtain ⟨hδ, hdiag⟩ := IsCongBridge.comp_of_isIrredCong hG_step.2.2.2.2.1.1 hδ' hδ''
  exact ⟨hωlin, δ'.comp δ'', hδ, fun σ hσ => hdiag.symm ▸ ⟨⟨σ y, hσ.1 y⟩, hc₁ σ hσ, hc₂ σ hσ⟩⟩

/-- A uniform binary-absorbing or central step `D₂ ≤_T D₁ ≪ D` of a subdirect-solution instance
`I` satisfiable in `D₁` cannot leave `I` crucial for `D₂` with a linear-type constraint. -/
theorem not_crucial_linear_of_subdirect_ba_or_central {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (ht : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).HasTaylorTerm)
    (hsd : IsSubdirectSolutionSet d I)
    {D₁ D₂ : Fin I.numVars → Set (Fin d)}
    (hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁)
    (hD₁ : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ
      {a | a.val ∈ D₁ x})
    (hD₂_ne : ∀ x, (D₂ x).Nonempty) (hD₂_sub : ∀ x, D₂ x ⊆ D₁ x)
    (hD₂_kind : (∀ x, (hsub₁ x).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ D₂ x}) ∨
                (∀ x, (hsub₁ x).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ D₂ x}))
    (hD₁_sat : (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ D₁ x}).Nonempty)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x, σ x ∈ D₂ x})
    (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length)
    (hrect : IsRectangularAt (I.constraints[k₀].domRelSet d I) i₀)
    (hlin : (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
      (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀).IsLinearCong
      (conAt (I.constraints[k₀].domRelSet d I) i₀)) :
    False := by
  classical
  let A := I.domWNUAlg d w hw_idem hpoly
  have hstep_of_ne (x : Fin I.numVars) (hne : D₂ x ≠ D₁ x) :
      ∃ k : StrongStepKind, (k = .binAbs ∨ k = .central ∨ k = .both) ∧
        (A x).IsTypedStrongStep k Set.univ {a | a.val ∈ D₁ x} {a | a.val ∈ D₂ x} :=
    let ⟨k, hk, hst⟩ :=
      isTypedStrongStep_of_binAbs_or_central hsub₁ hD₂_sub hD₂_kind hne (hD₂_ne x)
    ⟨k, hk.imp id Or.inl, hst⟩
  let box (j : ℕ) (x : Fin I.numVars) : Set (Fin d) := if x.val < j then D₂ x else D₁ x
  have hbox_end : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ box I.numVars x} = ∅ := by
    simpa only [box, Fin.isLt, ↓reduceIte] using hcr.1
  have hex : ∃ j, I.solutionSet d ∩ {σ | ∀ x, σ x ∈ box j x} = ∅ := ⟨I.numVars, hbox_end⟩
  let j := Nat.find hex
  have hj_unsat : I.solutionSet d ∩ {σ | ∀ x, σ x ∈ box j x} = ∅ := Nat.find_spec hex
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 =>
    hD₁_sat.ne_empty (by simpa only [box, h0, Nat.not_lt_zero, ↓reduceIte] using hj_unsat)
  let z : Fin I.numVars :=
    ⟨j - 1, lt_of_lt_of_le (Nat.sub_lt hj_pos Nat.one_pos) (Nat.find_min' hex hbox_end)⟩
  have hcurr_sat : (I.solutionSet d ∩ {σ | ∀ x, σ x ∈ box (j - 1) x}).Nonempty :=
    Set.ne_empty_iff_nonempty.mp (Nat.find_min hex (Nat.sub_lt hj_pos Nat.one_pos))
  have hupd_eq : Function.update (box (j - 1)) z (D₂ z) = box j := funext fun x => by
    rcases eq_or_ne x z with rfl | hx
    · simp only [Function.update, box, z, ↓reduceDIte, ite_eq_left (by omega : j - 1 < j)]
    · have hne : x.val ≠ j - 1 := fun h => hx (Fin.ext h)
      simp only [Function.update, box, hx, ↓reduceDIte]
      split_ifs <;> first | rfl | omega
  have hcurr_z : box (j - 1) z = D₁ z := ite_eq_right (lt_irrefl _)
  have hne_z : D₂ z ≠ D₁ z := fun heq => hcurr_sat.ne_empty <| by
    rwa [show box j = box (j - 1) from hupd_eq.symm.trans
      (heq.symm ▸ Function.update_eq_self_iff.mpr hcurr_z.symm)] at hj_unsat
  have hD_curr_gs (x : Fin I.numVars) :
      (A x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ box (j - 1) x} := by
    simp only [box]
    split_ifs
    · by_cases heq : D₂ x = D₁ x
      · simpa only [heq] using hD₁ x
      · obtain ⟨k, _, hks⟩ := hstep_of_ne x heq
        have hs := isGlobalStrongStep_iff_exists_isTypedStrongStep.mpr ⟨k, Set.univ, hks⟩
        exact (hD₁ x).trans (.step hs (.refl hs.2.1 hs.2.2.2.1))
    · exact hD₁ x
  obtain ⟨hR'_sub, hR'_ss⟩ := cover_enlargement_strict_subalg
    (I.constraints[k₀].scopeAlg d I w hw_idem hpoly (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1)
    i₀ (hcr.2 k₀).2.1 hrect
  obtain ⟨σs, hσsD₂, hdoms, hother, a', hupd, hcov⟩ := (hcr.2 k₀).2.2 _ hR'_sub hR'_ss
  have hupd_val : Function.update (fun i : Fin I.constraints[k₀].scope.length =>
      σs ⟨I.constraints[k₀].scope[i.val],
        (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 _ (List.getElem_mem i.isLt)⟩)
      i₀ a'.val ∈ I.constraints[k₀].relSet d := by
    refine Eq.mp (congrArg
      (fun t : Fin I.constraints[k₀].scope.length → Fin d =>
        t ∈ I.constraints[k₀].relSet d) ?_) hupd
    funext i
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hi]
  obtain ⟨k, hk_kind, hk_step⟩ := hstep_of_ne z hne_z
  exact (exists_bridge_of_subdirect_step hw_idem hwf hpoly ht hsd hD_curr_gs k₀ i₀
    (isIrredCong_conAt_of_isCriticalRel_isRectangularAt _ (hcr.2 k₀).2.1 hrect)
    z (hcurr_z.symm ▸ hk_step) hcurr_sat (hupd_eq.symm ▸ hj_unsat)
    ⟨σs, hdoms, a', fun x => hupd_eq.symm ▸ by
        simp only [box]
        split_ifs
        · exact hσsD₂ x
        · exact hD₂_sub x (hσsD₂ x),
      hother, hupd_val, hcov⟩).1 hk_kind hlin

end

end Cslib.Complexity.FinCSP
