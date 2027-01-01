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
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.Parallelogram
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs

/-!
# Expanded Coverings and Connected Linear-Type Instances

Internal support module for finite-domain CSP reduction soundness defining expanded coverings
(`IsExpandedCovering`), scope-shape normal form (`ScopeShape`), subdirect solution sets
(`IsSubdirectSolutionSet`), global strong reductions (`IsGlobalStrongReduction`), total box
cardinality (`totalBoxCard`), and connected linear-type instances (`IsConnectedLinearType`).

It also provides:
1. Crucial extraction and global-strong-reduction pullback for expanded coverings
   (`expanded_iff_weak_shape`, `extract_crucial_expanded`, `HasWeakCovering.pull_global`), plus
   exact permutation-copy recovery (`exists_original_of_allCovers_violated`,
   `original_coordinate_of_1c`).
2. Constraint materialization and instance-gluing combinators (`exists_bot_attachment`,
   `exists_disjointUnion_expanded`, `exists_delta_expanded`).

## Main definitions

* `Cslib.Complexity.FinCSP.totalBoxCard`
* `Cslib.Complexity.FinCSP.IsGlobalStrongReduction`
* `Cslib.Complexity.FinCSP.IsExpandedCovering`
* `Cslib.Complexity.FinCSP.ScopeShape`
* `Cslib.Complexity.FinCSP.IsSubdirectSolutionSet`
* `Cslib.Complexity.FinCSP.IsConnectedLinearType`

## Main results

* `Cslib.Complexity.FinCSP.expanded_iff_weak_shape`
* `Cslib.Complexity.FinCSP.extract_crucial_expanded`
* `Cslib.Complexity.FinCSP.HasWeakCovering.pull_global`
* `Cslib.Complexity.FinCSP.exists_original_of_allCovers_violated`
* `Cslib.Complexity.FinCSP.original_coordinate_of_1c`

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

/-- Sum of variable subdomain cardinalities for a box `D` on `I`. -/
@[expose] noncomputable def totalBoxCard {d : ℕ} {I : MultiSortedCSP}
    (D : Fin I.numVars → Set (Fin d)) : ℕ :=
  ∑ x : Fin I.numVars, (D x).ncard

/-- A 1-consistent subdomain family `D` whose every coordinate is globally strong in `I.domSet`. -/
@[expose] def IsGlobalStrongReduction {d m : ℕ} [NeZero m] (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (D : Fin I.numVars → Set (Fin d)) : Prop :=
  IsOneConsistentFamily d I D ∧
  ∀ x : Fin I.numVars,
    (I.domWNUAlg d w hw_idem hpoly x).IsGlobalStrongSubalg Set.univ {a | a.val ∈ D x}

/-- Expanded covering `S : Fin J.numVars → Fin I.numVars`: preserves domains, and each constraint
of `J` either projects injectively to a weakening of some constraint of `I` or collapses to a
single source variable and contains all constant tuples on its domain. -/
@[expose] def IsExpandedCovering (d : ℕ) (J I : MultiSortedCSP)
    (S : Fin J.numVars → Fin I.numVars) : Prop :=
  (∀ x : Fin J.numVars, J.domSet d x.val = I.domSet d (S x).val) ∧
  ∀ c ∈ J.constraints,
    (∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
      Function.Injective (fun i : Fin c.scope.length => S ⟨c.scope[i.val], hsc i⟩) ∧
      ∃ c₀ ∈ I.constraints, ∃ idx : Fin c.scope.length → Fin c₀.scope.length,
        (∀ i : Fin c.scope.length, c₀.scope[(idx i).val] = (S ⟨c.scope[i.val], hsc i⟩).val) ∧
        ∀ t : Fin c₀.scope.length → Fin d, t ∈ c₀.relSet d → (t ∘ idx) ∈ c.relSet d) ∨
    (∃ (hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars) (x₀ : Fin I.numVars),
      (∀ i : Fin c.scope.length, S ⟨c.scope[i.val], hsc i⟩ = x₀) ∧
      ∀ a ∈ I.domSet d x₀.val, (fun _ : Fin c.scope.length => a) ∈ c.relSet d)

/-- Every projected constraint scope under `S` is either injective or constant. -/
@[expose] def ScopeShape (J I : MultiSortedCSP) (S : Fin J.numVars → Fin I.numVars) : Prop :=
  ∀ c ∈ J.constraints, ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
    let f := fun i : Fin c.scope.length => S ⟨c.scope[i.val], h i⟩
    Function.Injective f ∨ ∃ z, ∀ i, f i = z

/-- Every domain value of every variable extends to a global solution of `I`. -/
@[expose] def IsSubdirectSolutionSet (d : ℕ) (I : MultiSortedCSP) : Prop :=
  ∀ (x : Fin I.numVars) (a : I.domSet d x.val), ∃ σ ∈ I.solutionSet d, σ x = a.val

/-- Connected linear-type CSP instance: (a) every constraint is rectangular at every coordinate,
(b) every coordinate congruence `conAt (c.domRelSet d I) i` is linear, and (c) any two constraint
occurrences sharing a variable admit a reflexive `IsCongBridge` between their `conAt` relations. -/
@[expose] def IsConnectedLinearType {d m : ℕ} [NeZero m] (I : MultiSortedCSP)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w) : Prop :=
  (∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, IsRectangularAt (c.domRelSet d I) i) ∧
  (∀ j : Fin I.constraints.length,
    let c := I.constraints[j]
    let hc := (hwf.2.2 c (List.getElem_mem j.isLt)).1
    ∀ i : Fin c.scope.length,
      (c.scopeAlg d I w hw_idem hpoly hc i).IsLinearCong (conAt (c.domRelSet d I) i)) ∧
  (∀ (j₁ j₂ : Fin I.constraints.length)
      (i₁ : Fin I.constraints[j₁].scope.length) (i₂ : Fin I.constraints[j₂].scope.length)
      (hvar : I.constraints[j₁].scope[i₁.val] = I.constraints[j₂].scope[i₂.val]),
    let c₁ := I.constraints[j₁]
    let c₂ := I.constraints[j₂]
    let hc₁ := (hwf.2.2 c₁ (List.getElem_mem j₁.isLt)).1
    let A := c₁.scopeAlg d I w hw_idem hpoly hc₁ i₁
    ∃ δ : SetRel (I.domSet d c₁.scope[i₁.val] × I.domSet d c₁.scope[i₁.val])
                 (I.domSet d c₁.scope[i₁.val] × I.domSet d c₁.scope[i₁.val]),
      (∀ a, ((a, a), (a, a)) ∈ δ) ∧
      IsCongBridge A A (conAt (c₁.domRelSet d I) i₁)
        (hvar ▸ conAt (c₂.domRelSet d I) i₂) δ)

end

/-! ### Local domain-algebra and congruence-bridge utilities -/

public section

/-- Transport any domain-algebra property across equal variable subdomains. -/
theorem domWNUAlg_prop_of_domEq {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hpolyI : I.HasPolymorphism d w} {hpolyJ : J.HasPolymorphism d w}
    {x : Fin I.numVars} {y : Fin J.numVars} (hdomEq : J.domSet d y.val = I.domSet d x.val)
    (P : ∀ E : Set (Fin d), IdemAlg (wnuSig m) E → Prop)
    (hP : P _ (I.domWNUAlg d w hw_idem hpolyI x)) :
    P _ (J.domWNUAlg d w hw_idem hpolyJ y) := by
  let alg (D : Set (Fin d)) (h : ∀ u : Fin m → Fin d, (∀ k, u k ∈ D) → w u ∈ D) :=
    wnuAlg m (fun a : Fin m → D => ⟨w (fun k => (a k).val), h _ fun k => (a k).property⟩)
      (fun a => Subtype.ext (hw_idem a.val))
  have go {D E : Set (Fin d)} (e : D = E) (h : ∀ u, (∀ k, u k ∈ D) → w u ∈ D)
      (g : ∀ u, (∀ k, u k ∈ E) → w u ∈ E) : P E (alg E g) → P D (alg D h) := by
    subst E; exact id
  exact go hdomEq (hpolyJ.1 y.val y.isLt) (hpolyI.1 x.val x.isLt) hP

/-- Transport the special-WNU property across equal variable subdomains. -/
theorem isSpecialWNUTerm_domWNUAlg_of_domEq {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hpolyI : I.HasPolymorphism d w} {hpolyJ : J.HasPolymorphism d w}
    {x : Fin I.numVars} {y : Fin J.numVars} (hdomEq : J.domSet d y.val = I.domSet d x.val)
    (hspec : (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (wnuTerm m)) :
    (J.domWNUAlg d w hw_idem hpolyJ y).IsSpecialWNUTerm (wnuTerm m) :=
  domWNUAlg_prop_of_domEq hw_idem hdomEq (fun _ A => A.IsSpecialWNUTerm (wnuTerm m)) hspec

/-- Transport `HasTaylorTerm` across equal variable subdomains. -/
theorem hasTaylorTerm_domWNUAlg_of_domEq {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hpolyI : I.HasPolymorphism d w} {hpolyJ : J.HasPolymorphism d w}
    {x : Fin I.numVars} {y : Fin J.numVars} (hdomEq : J.domSet d y.val = I.domSet d x.val)
    (ht : (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm) :
    (J.domWNUAlg d w hw_idem hpolyJ y).HasTaylorTerm :=
  domWNUAlg_prop_of_domEq hw_idem hdomEq (fun _ A => A.HasTaylorTerm) ht

end

/-! ### Expanded coverings at the crucial-box boundary -/

section ExpandedBoundary

variable {d m : ℕ} [NeZero m] {I J : MultiSortedCSP} {S : Fin J.numVars → Fin I.numVars}
  {w : (Fin m → Fin d) → Fin d} {hi : ∀ a : Fin d, w (fun _ => a) = a}
  {hf : J.WellFormed d} {hp : J.HasPolymorphism d w} {D : Fin I.numVars → Set (Fin d)}

private theorem active_of_reflexive (he : IsExpandedCovering d J I S)
    (hne : ∀ x, (D x).Nonempty) (hsub : ∀ x, D x ⊆ I.domSet d x.val)
    (hJ : J.IsCrucialFor d w hi hf hp {σ | ∀ x, σ x ∈ D (S x)})
    (k : Fin J.constraints.length) (z : Fin I.numVars)
    (hk : ∀ i : Fin J.constraints[k].scope.length,
      S ⟨J.constraints[k].scope[i.val], (hf.2.2 _ (List.getElem_mem k.isLt)).1 _
        (List.getElem_mem i.isLt)⟩ = z)
    (hrk : ∀ a ∈ I.domSet d z.val, (fun _ => a) ∈ J.constraints[k].relSet d) :
    ∃ b ∈ I.constraints, ∃ i : Fin b.scope.length, b.scope[i.val] = z.val := by
  by_contra hz
  obtain ⟨a, ha⟩ := hne z
  obtain ⟨_, hcrit, hdrop⟩ := hJ.2 k
  obtain ⟨σ, hσ, _, ho, _⟩ := hdrop Set.univ (isSubalg_univ _)
    (Set.ssubset_univ_iff.mpr hcrit.2.1.2.1)
  let τ (x : Fin J.numVars) := if S x = z then a else σ x
  have ht (x) : τ x ∈ D (S x) := by
    dsimp only [τ]
    split
    · rename_i eq; rwa [eq]
    · exact hσ x
  have sol : τ ∈ J.solutionSet d := by
    refine ⟨fun x => (he.1 x).symm ▸ hsub (S x) (ht x), fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    let l : Fin J.constraints.length := ⟨j, hj⟩
    let f (i : Fin J.constraints[l].scope.length) : Fin J.numVars :=
      ⟨J.constraints[l].scope[i.val], (hf.2.2 _ (List.getElem_mem hj)).1 _
        (List.getElem_mem i.isLt)⟩
    refine ⟨fun i => (f i).isLt, ?_⟩
    change (fun i => τ (f i)) ∈ J.constraints[l].relSet d
    by_cases hl : l = k
    · subst k
      rw [show (fun i => τ (f i)) = fun _ => a from funext fun i => ite_eq_left (hk i)]
      exact hrk a (hsub z ha)
    by_cases h : ∀ i, S (f i) ≠ z
    · rw [show (fun i => τ (f i)) = fun i => σ (f i) from funext fun i => ite_eq_right (h i)]
      exact ho l hl
    · push Not at h
      obtain ⟨i, hi'⟩ := h
      rcases he.2 _ (List.getElem_mem l.isLt) with ⟨_, _, b, hb, g, hg, _⟩ | ⟨_, y, hy, hr⟩
      · exact False.elim (hz ⟨b, hb, g i, (hg i).trans (congrArg Fin.val hi')⟩)
      · have hyz : y = z := (hy i).symm.trans hi'
        subst y
        rw [show (fun i => τ (f i)) = fun _ => a from funext fun i => ite_eq_left (hy i)]
        exact hr a (hsub z ha)
  exact Set.notMem_empty τ (hJ.1 ▸ (show τ ∈ J.solutionSet d ∩ {σ | ∀ x, σ x ∈ D (S x)}
    from ⟨sol, ht⟩))

public section

/-- On a 1-consistent `I`, an expanded covering crucial in a nonempty pulled-back box is
equivalent to `HasWeakCovering` together with `ScopeShape`. -/
theorem expanded_iff_weak_shape (hI : I.Is1Consistent d)
    (hne : ∀ x, (D x).Nonempty) (hsub : ∀ x, D x ⊆ I.domSet d x.val)
    (hJ : J.IsCrucialFor d w hi hf hp {σ | ∀ x, σ x ∈ D (S x)}) :
    IsExpandedCovering d J I S ↔ HasWeakCovering d J I S ∧ ScopeShape J I S := by
  constructor
  · intro he
    refine ⟨⟨he.1, fun c hc => ?_⟩, fun c hc => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      rcases he.2 _ (List.getElem_mem hj) with ⟨h, _, b, hb, g, hidx, hr⟩ | ⟨h, z, hz, hr⟩
      · exact ⟨b, hb, g, fun i => ⟨h i, (hidx i).symm⟩, hr⟩
      obtain ⟨b, hb, i, hi'⟩ := active_of_reflexive he hne hsub hJ ⟨j, hj⟩ z hz hr
      refine ⟨b, hb, fun _ => i, fun l => ⟨h l, (congrArg Fin.val (hz l)).trans hi'.symm⟩, ?_⟩
      intro t ht
      exact hr (t i) (hi' ▸ (hI.1 b hb t ht).1 i)
    · rcases he.2 c hc with ⟨h, hinj, _⟩ | ⟨h, z, hz, _⟩
      · exact ⟨h, .inl hinj⟩
      · exact ⟨h, .inr ⟨z, hz⟩⟩
  · rintro ⟨hw, hs⟩
    refine ⟨hw.1, fun c hc => ?_⟩
    obtain ⟨b, hb, g, hidx, hr⟩ := hw.2 c hc
    obtain ⟨h, hshape⟩ := hs c hc
    let f := fun i : Fin c.scope.length => S ⟨c.scope[i.val], h i⟩
    by_cases hinj : Function.Injective f
    · exact Or.inl ⟨h, hinj, b, hb, g, fun i => (hidx i).choose_spec.symm, hr⟩
    obtain ⟨z, hz⟩ := hshape.resolve_left hinj
    have heq (i) : b.scope[(g i).val] = z.val :=
      (hidx i).choose_spec.symm.trans (congrArg Fin.val (hz i))
    obtain ⟨i⟩ : Nonempty (Fin c.scope.length) := by
      by_contra hem
      exact hinj fun {i} => False.elim (hem ⟨i⟩)
    refine Or.inr ⟨h, z, hz, fun a ha => ?_⟩
    obtain ⟨t, ht, hi'⟩ := hI.2 b hb (g i) a (by rwa [heq])
    rw [show (fun _ : Fin c.scope.length => a) = t ∘ g from funext fun l =>
      (((hI.1 b hb t ht).2 (g l) (g i) ((heq l).trans (heq i).symm)).trans hi').symm]
    exact hr t ht

/-- Composition of expanded coverings requires no consistency premise. -/
theorem IsExpandedCovering.comp {K : MultiSortedCSP} {T : Fin K.numVars → Fin J.numVars}
    (he : IsExpandedCovering d J I S) (ht : IsExpandedCovering d K J T) :
    IsExpandedCovering d K I (S ∘ T) := by
  refine ⟨fun x => (ht.1 x).trans (he.1 (T x)), fun c hc => ?_⟩
  rcases ht.2 c hc with ⟨h, hinj, b, hb, g, hidx, hr⟩ | ⟨h, z, hz, hr⟩
  · have lift (u : ∀ i : Fin b.scope.length, b.scope[i.val] < J.numVars)
        (i : Fin c.scope.length) :
        S (T ⟨c.scope[i.val], h i⟩) = S ⟨b.scope[(g i).val], u (g i)⟩ :=
      congrArg S (Fin.ext (hidx i).symm)
    rcases he.2 b hb with ⟨u, hu, b', hb', f, hf', hr'⟩ | ⟨u, z, hz, hr'⟩
    · refine Or.inl ⟨h, ?_, b', hb', f ∘ g, fun i =>
        (hf' (g i)).trans (congrArg Fin.val (lift u i).symm), fun t ht' => hr _ (hr' t ht')⟩
      intro i j hij
      have eq : g i = g j := hu ((lift u i).symm.trans (hij.trans (lift u j)))
      apply hinj
      exact Fin.ext ((hidx i).symm.trans ((congrArg (fun l : Fin b.scope.length =>
        b.scope[l.val]) eq).trans (hidx j)))
    · exact Or.inr ⟨h, z, fun i => (lift u i).trans (hz (g i)), fun a ha => hr _ (hr' a ha)⟩
  · exact Or.inr ⟨h, S z, fun i => congrArg S (hz i), fun a ha => hr a ((he.1 z).symm ▸ ha)⟩

/-- Any subinstance (same variables and domains, subset of constraints) of an expanded covering is
an expanded covering. -/
theorem IsExpandedCovering.subinstance {K : MultiSortedCSP}
    (he : IsExpandedCovering d J I S) (hn : K.numVars = J.numVars) (hd : K.domains = J.domains)
    (hc : ∀ c ∈ K.constraints, c ∈ J.constraints) :
    IsExpandedCovering d K I (S ∘ Fin.cast hn) := by
  obtain ⟨n, ds, cs⟩ := K
  dsimp only at hn hd
  subst n ds
  exact ⟨he.1, fun c h => he.2 c (hc c h)⟩

/-- Solutions of `I` pull back along any expanded covering `S`. -/
theorem IsExpandedCovering.pull_solution (he : IsExpandedCovering d J I S)
    {σ : Fin I.numVars → Fin d} (hσ : σ ∈ I.solutionSet d) : (σ ∘ S) ∈ J.solutionSet d := by
  refine ⟨fun x => (he.1 x).symm.subset (hσ.1 (S x)), fun c hc => ?_⟩
  rcases he.2 c hc with ⟨hsc, _, b, hb, idx, hidx, hr⟩ | ⟨hsc, z, hz, hr⟩
  · obtain ⟨hsb, htb⟩ := hσ.2 b hb
    refine ⟨hsc, ?_⟩
    have heq : (fun i => σ (S ⟨c.scope[i.val], hsc i⟩)) =
        (fun j => σ ⟨b.scope[j.val], hsb j⟩) ∘ idx :=
      funext fun i => congrArg σ (Fin.ext (hidx i).symm)
    exact heq ▸ hr _ htb
  · refine ⟨hsc, ?_⟩
    have heq : (fun i => σ (S ⟨c.scope[i.val], hsc i⟩)) = fun _ => σ z :=
      funext fun i => congrArg σ (hz i)
    exact heq ▸ hr (σ z) (hσ.1 z)

/-- A 1-consistent expanded covering of a cycle-consistent instance is cycle-consistent. -/
theorem IsExpandedCovering.isCycleConsistent (he : IsExpandedCovering d J I S)
    (h1 : J.Is1Consistent d) (hcc : I.IsCycleConsistent d) : J.IsCycleConsistent d := by
  have push : ∀ {p : List PathStep} {u v : Fin J.numVars}, J.IsPath u.val v.val p →
      ∃ q : List PathStep, I.IsPath (S u).val (S v).val q ∧
        ∀ a ∈ J.domSet d u.val, ∀ b, (a, b) ∈ pathRel d q → (a, b) ∈ pathRel d p := by
    intro p; induction p with
    | nil =>
      intro u v huv
      exact ⟨[], congrArg (fun x => (S x).val) (Fin.ext huv), fun _ _ _ h => h⟩
    | cons s ps ih =>
      intro u v ⟨z, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, hps⟩
      rcases he.2 s.constraint hc with ⟨hsc, _, b, hb, idx, hidx, hr⟩ | ⟨hsc, x₀, hx₀, hr⟩
      · let z' : Fin J.numVars := ⟨z, hdst ▸ hsc ⟨s.dstPos, hj⟩⟩
        obtain ⟨q, hq, hqsub⟩ := ih (u := z') hps
        let s' : PathStep := ⟨b, (idx ⟨s.srcPos, hi⟩).val, (idx ⟨s.dstPos, hj⟩).val⟩
        have hsu : b.scope[(idx ⟨s.srcPos, hi⟩).val] = (S u).val :=
          (hidx ⟨s.srcPos, hi⟩).trans (congrArg (fun x => (S x).val) (Fin.ext hsrc))
        have hsz : b.scope[(idx ⟨s.dstPos, hj⟩).val] = (S z').val :=
          (hidx ⟨s.dstPos, hj⟩).trans (congrArg (fun x => (S x).val) (Fin.ext hdst))
        refine ⟨s' :: q, ⟨(S z').val, ⟨hb, ⟨(idx _).isLt, hsu⟩, ⟨(idx _).isLt, hsz⟩⟩, hq⟩,
          fun a ha w ⟨c', hc', hcw⟩ => ?_⟩
        obtain ⟨_, _, t, ht, hta, htc'⟩ := hc'
        have hsrel : (a, c') ∈ stepRel d s := ⟨hi, hj, t ∘ idx, hr t ht, hta, htc'⟩
        have hc'dom : c' ∈ J.domSet d z'.val :=
          mem_domSet_of_mem_pathRel h1 (p := [s]) ⟨z'.val, ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩, rfl⟩
            ha ⟨c', hsrel, rfl⟩
        exact ⟨c', hsrel, hqsub c' hc'dom w hcw⟩
      · let z' : Fin J.numVars := ⟨z, hdst ▸ hsc ⟨s.dstPos, hj⟩⟩
        have hsu : S u = x₀ := (congrArg S (Fin.ext hsrc.symm)).trans (hx₀ ⟨s.srcPos, hi⟩)
        have hsz : S z' = x₀ := (congrArg S (Fin.ext hdst.symm)).trans (hx₀ ⟨s.dstPos, hj⟩)
        obtain ⟨q, hq, hqsub⟩ := ih (u := z') hps
        refine ⟨q, by rwa [hsu, ← hsz], fun a ha w haw => ?_⟩
        have ha' : a ∈ I.domSet d x₀.val := hsu ▸ (he.1 u).subset ha
        have hsrel : (a, a) ∈ stepRel d s := ⟨hi, hj, fun _ => a, hr a ha', rfl, rfl⟩
        exact ⟨a, hsrel, hqsub a ((he.1 z').symm.subset (hsz ▸ ha')) w haw⟩
  refine ⟨h1, fun x hx a ha p hp => ?_⟩
  obtain ⟨q, hq, hqsub⟩ := push (u := ⟨x, hx⟩) (v := ⟨x, hx⟩) hp
  exact hqsub a ha a (hcc.2 (S ⟨x, hx⟩).val (S ⟨x, hx⟩).isLt a ((he.1 ⟨x, hx⟩).subset ha) q hq)

end

private theorem expanded_of_crucial_weakening {U : Set (Fin J.numVars → Fin d)}
    (hw : J.IsWeakeningOf d I) (hJ : J.IsCrucialFor d w hi hf hp U) :
    IsExpandedCovering d J I (Fin.cast hw.1) := by
  refine ⟨fun x => (MultiSortedCSP.isWeakeningOf_spec hw).1 x.val, fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨b, hb, g, hidx, hr⟩ := hw.2.2 _ (List.getElem_mem hj)
  refine Or.inl ⟨fun i => (hf.2.2 _ (List.getElem_mem hj)).1 _ (List.getElem_mem i.isLt),
    ?_, b, hb, g, hidx, hr⟩
  intro i l heq
  exact List.nodup_iff_injective_getElem.mp (hJ.2 ⟨j, hj⟩).1 (congrArg Fin.val heq)

public section

/-- Extract a crucial critical weakening from an expanded covering missing a pulled-back box,
simultaneously obtaining `IsExpandedCovering`, `HasWeakCovering`, and `ScopeShape`. -/
theorem extract_crucial_expanded (hI : I.Is1Consistent d)
    (hne : ∀ x, (D x).Nonempty) (hsub : ∀ x, D x ⊆ I.domSet d x.val)
    (he : IsExpandedCovering d J I S) (hwf : J.WellFormed d)
    (h1 : J.Is1Consistent d) (hpoly : J.HasPolymorphism d w)
    (hid : ∀ a : Fin d, w (fun _ => a) = a)
    (hm : J.solutionSet d ∩ {σ | ∀ x, σ x ∈ D (S x)} = ∅) :
    ∃ cs : List MultiConstraint,
      let K : MultiSortedCSP := ⟨J.numVars, J.domains, cs⟩
      ∃ (hk : K.WellFormed d) (pk : K.HasPolymorphism d w),
        K.IsWeakeningOf d J ∧ K.Is1Consistent d ∧
        (J.IsCycleConsistent d → K.IsCycleConsistent d) ∧
        (J.isLocallyNonempty = true → K.isLocallyNonempty = true ∧
          ∀ c ∈ K.constraints, 2 ≤ c.scope.length) ∧
        K.IsCrucialFor d w hid hk pk {σ | ∀ x, σ x ∈ D (S x)} ∧
        IsExpandedCovering d K I S ∧ HasWeakCovering d K I S ∧ ScopeShape K I S := by
  obtain ⟨cs, hk, pk, hw, h1k, hcc, hloc, hcr⟩ :=
    MultiSortedCSP.exists_crucial_weakening J w hid hwf h1 hpoly _ hm
  let K : MultiSortedCSP := ⟨J.numVars, J.domains, cs⟩
  have hexp : IsExpandedCovering d K I S := he.comp (expanded_of_crucial_weakening hw hcr)
  exact ⟨cs, hk, pk, hw, h1k, hcc, hloc, hcr, hexp,
    (expanded_iff_weak_shape hI hne hsub hcr).mp hexp⟩

end

/-- Restricting both sides of a weak covering preserves `HasWeakCovering`. -/
theorem HasWeakCovering.restrict (hw : HasWeakCovering d J I S)
    (hI : I.WellFormed d) (hJ : J.WellFormed d) (B : Fin I.numVars → Set (Fin d)) :
    HasWeakCovering d (restrictAllDoms d J (B ∘ S)) (restrictAllDoms d I B) S := by
  let U := restrictAllDoms d I B
  let V := restrictAllDoms d J (B ∘ S)
  have eq (x : Fin J.numVars) : V.domSet d x.val = U.domSet d (S x).val := by
    rw [(restrictAllDoms_spec hJ (B ∘ S)).2 x, (restrictAllDoms_spec hI B).2 (S x), hw.1 x]; rfl
  refine ⟨eq, fun c hc => ?_⟩
  obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hc
  obtain ⟨b, hb, g, hidx, hr⟩ := hw.2 c hmem
  refine ⟨filterConstraint d U.domains b, List.mem_map_of_mem hb, g, hidx, fun t ht => ?_⟩
  obtain ⟨ht', hd, ha⟩ := ((filterConstraint_spec U.domains (hI.2.2 b hb)).2 t).mp ht
  have he (i) : (S ⟨c.scope[i.val], (hidx i).choose⟩).val = b.scope[(g i).val] :=
    (hidx i).choose_spec
  refine ((filterConstraint_spec V.domains (hJ.2.2 c hmem)).2 _).mpr
    ⟨hr t ht', fun i => ?_, fun i j hij => ha (g i) (g j) ?_⟩
  · change t (g i) ∈ V.domSet d c.scope[i.val]
    rw [eq ⟨_, (hidx i).choose⟩, he i]
    exact hd (g i)
  · exact (he i).symm.trans ((congrArg (fun x => (S x).val) (Fin.ext hij)).trans (he j))

public section

/-- A 1-consistent family pulls back along any weak covering. -/
theorem HasWeakCovering.pull_one (hw : HasWeakCovering d J I S)
    (hI : I.WellFormed d) (hJ : J.WellFormed d) (hD : IsOneConsistentFamily d I D) :
    IsOneConsistentFamily d J (D ∘ S) := by
  let U := restrictAllDoms d I D
  let V := restrictAllDoms d J (D ∘ S)
  have hv := hw.restrict hI hJ D
  have hu := (U.isLocallyNonempty_iff (restrictAllDoms_spec hI D).1).mp hD.2.2.2
  refine ⟨fun x => hD.1 (S x), fun x => (hD.2.1 (S x)).trans (hw.1 x).symm.subset,
    ⟨fun c hc t ht => ?_, fun c hc i a ha => ?_⟩,
    (V.isLocallyNonempty_iff (restrictAllDoms_spec hJ (D ∘ S)).1).mpr ⟨fun x => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hc
    exact (((filterConstraint_spec V.domains (hJ.2.2 c hmem)).2 t).mp ht).2
  · obtain ⟨b, hb, g, hidx, hr⟩ := hv.2 c hc
    obtain ⟨hx, he⟩ := hidx i
    have heq : V.domSet d c.scope[i.val] = U.domSet d b.scope[(g i).val] :=
      (hv.1 ⟨_, hx⟩).trans (congrArg (U.domSet d) he)
    obtain ⟨t, ht, he'⟩ := hD.2.2.1.2 b hb (g i) a (heq.subset ha)
    exact ⟨_, hr t ht, he'⟩
  · exact (hu.1 (S x)).mono (hv.1 x).symm.subset
  · obtain ⟨b, hb, g, _, hr⟩ := hv.2 c hc
    obtain ⟨t, ht⟩ := hu.2 b hb
    exact ⟨t ∘ g, hr t ht⟩

/-- A global strong reduction pulls back along any weak covering. -/
theorem HasWeakCovering.pull_global {pi : I.HasPolymorphism d w} {pj : J.HasPolymorphism d w}
    (hw : HasWeakCovering d J I S) (hI : I.WellFormed d) (hJ : J.WellFormed d)
    (hD : IsGlobalStrongReduction I w hi pi D) : IsGlobalStrongReduction J w hi pj (D ∘ S) :=
  ⟨hw.pull_one hI hJ hD.1, fun x =>
    domWNUAlg_prop_of_domEq hi (hw.1 x)
      (fun _ A => A.IsGlobalStrongSubalg Set.univ {a | a.val ∈ D (S x)}) (hD.2 (S x))⟩

/-- Equality of a relation pulled back along a coordinate map implies surjectivity when the
original constraint is essential at every coordinate. -/
theorem onto_of_essential {b c : MultiConstraint}
    (g : Fin c.scope.length → Fin b.scope.length)
    (hess : ∀ i, conAt (b.domRelSet d I) i ≠ Set.univ)
    (heq : ∀ t : ∀ j : Fin b.scope.length, I.domSet d b.scope[j.val],
      (fun j => (t j).val) ∈ b.relSet d ↔ (fun i => (t (g i)).val) ∈ c.relSet d) :
    Function.Surjective g := by
  intro j
  by_contra hmiss
  apply hess j
  apply Set.eq_univ_of_forall
  intro p t
  change ((fun l => (Function.update t j p.1 l).val) ∈ b.relSet d ↔
    (fun l => (Function.update t j p.2 l).val) ∈ b.relSet d)
  rw [heq, heq]
  have hne (i) : g i ≠ j := fun h => hmiss ⟨i, h⟩
  simp only [Function.update_of_ne (hne _)]

end

private theorem conAt_perm {b c : MultiConstraint} (e : Fin c.scope.length ≃ Fin b.scope.length)
    (hd : ∀ i, J.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val])
    (hr : ∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d) (i : Fin c.scope.length)
    (k : Fin b.scope.length) (hik : e i = k)
    {x y : J.domSet d c.scope[i.val]} {a v : I.domSet d b.scope[k.val]}
    (hx : x.val = a.val) (hy : y.val = v.val)
    (h : (x, y) ∈ conAt (c.domRelSet d J) i) : (a, v) ∈ conAt (b.domRelSet d I) k := by
  subst k
  intro t
  let u : ∀ j : Fin c.scope.length, J.domSet d c.scope[j.val] :=
    fun j => ⟨(t (e j)).val, (hd j).symm.subset (t (e j)).property⟩
  have eq (z : J.domSet d c.scope[i.val]) (r : I.domSet d b.scope[(e i).val])
      (hz : z.val = r.val) : Function.update t (e i) r ∈ b.domRelSet d I ↔
      Function.update u i z ∈ c.domRelSet d J := by
    refine (hr (fun j => (Function.update t (e i) r j).val)).trans ?_
    have ht : (fun j => (Function.update t (e i) r j).val) ∘ e =
        fun j => (Function.update u i z j).val := by
      funext j
      by_cases hj : j = i
      · subst j; simp only [Function.comp_apply, Function.update_self, hz]
      · simp only [Function.comp_apply, Function.update_of_ne hj,
          Function.update_of_ne (e.injective.ne hj), u]
    rw [ht]
    exact Iff.rfl
  exact (eq x a hx).trans ((h u).trans (eq y v hy).symm)

public section

/-- If a 1-consistent expanded covering `J` of a crucial instance `I` is violated by an assignment
`σ ∘ S` coming from `σ ∈ I.allCoversSolutionSet`, then some constraint of `J` equals an original
constraint of `I` up to a coordinate permutation `Equiv`. -/
theorem exists_original_of_allCovers_violated {pi : I.HasPolymorphism d w} {fi : I.WellFormed d}
    {B : Set (Fin I.numVars → Fin d)} (hcr : I.IsCrucialFor d w hi fi pi B)
    (he : IsExpandedCovering d J I S) (hpol : J.HasPolymorphism d w) (h1 : J.Is1Consistent d)
    {σ : Fin I.numVars → Fin d} (hcov_mem : σ ∈ I.allCoversSolutionSet d w hi fi pi)
    (hmiss : σ ∘ S ∉ J.solutionSet d) :
    ∃ c ∈ J.constraints, ∃ b ∈ I.constraints,
      ∃ (h : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars)
        (e : Fin c.scope.length ≃ Fin b.scope.length),
      (∀ i, b.scope[(e i).val] = (S ⟨c.scope[i.val], h i⟩).val) ∧
      (∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d) ∧
      (fun i => σ (S ⟨c.scope[i.val], h i⟩)) ∉ c.relSet d := by
  obtain ⟨hd, hcov⟩ := hcov_mem
  have fail : ∃ c ∈ J.constraints, ¬ ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
      (fun i => σ (S ⟨c.scope[i.val], h i⟩)) ∈ c.relSet d := by
    by_contra! hall
    exact hmiss ⟨fun y => (he.1 y).symm.subset (hd (S y)), hall⟩
  obtain ⟨c, hc, hfail⟩ := fail
  rcases he.2 c hc with ⟨h, hinj, b, hb, g, hidx, hr⟩ | ⟨h, z, hz, hr⟩
  case inr =>
    exact False.elim (hfail ⟨h, by simp only [hz]; exact hr _ (hd z)⟩)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  let b := I.constraints[j]
  have hsc := (fi.2.2 _ (List.getElem_mem hj)).1
  let R := {t : ∀ l : Fin b.scope.length, I.domSet d b.scope[l.val] |
    (fun i => (t (g i)).val) ∈ c.relSet d}
  have hle : b.domRelSet d I ⊆ R := fun t ht => hr (fun i => (t i).val) ht
  have heq : b.domRelSet d I = R := by
    by_contra hne
    have hs : (IdemAlg.pi (b.scopeAlg d I w hi pi hsc)).IsSubalg R := by
      rintro n ⟨rfl⟩ v hv
      exact hpol.2 c hc (fun k i => (v k (g i)).val) hv
    have hm := hcov ⟨j, hj⟩ R ⟨hs, hle.ssubset_of_ne hne⟩
    apply hfail
    refine ⟨h, ?_⟩
    have ht : (fun i => σ (S ⟨c.scope[i.val], h i⟩)) = fun i =>
        σ ⟨b.scope[(g i).val], hsc _ (List.getElem_mem (g i).isLt)⟩ :=
      funext fun i => congrArg σ (Fin.ext (hidx i).symm)
    rwa [ht]
  have inj : Function.Injective g := fun i j' eq => hinj <|
    Fin.ext ((hidx i).symm.trans ((congrArg (fun l : Fin b.scope.length =>
      b.scope[l.val]) eq).trans (hidx j')))
  have surj : Function.Surjective g := onto_of_essential (b := b) (c := c) g
    (hcr.2 ⟨j, hj⟩).2.1.2.2 (fun t => Set.ext_iff.mp heq t)
  refine ⟨c, hc, b, List.getElem_mem hj, h, Equiv.ofBijective g ⟨inj, surj⟩, hidx, fun t =>
    ⟨hr t, fun ht => ?_⟩, fun ht => hfail ⟨h, ht⟩⟩
  have htD (l : Fin b.scope.length) : t l ∈ I.domSet d b.scope[l.val] := by
    obtain ⟨i, rfl⟩ := surj l
    rw [hidx i, ← he.1]
    exact (h1.1 c hc _ ht).1 i
  exact (Set.ext_iff.mp heq fun l => ⟨t l, htD l⟩).mpr ht

/-- If `I` is crucial for `B` and a 1-consistent expanded covering `(J, S)` of `I` has no
solution among `{σ ∘ S | σ ∈ B}`, then every constraint of `I` appears in `J` up to a coordinate
permutation `Equiv`. -/
theorem exists_original_copy_of_crucial {pi : I.HasPolymorphism d w} {fi : I.WellFormed d}
    {B : Set (Fin I.numVars → Fin d)} (hcr : I.IsCrucialFor d w hi fi pi B)
    (he : IsExpandedCovering d J I S) (hpol : J.HasPolymorphism d w) (h1 : J.Is1Consistent d)
    (hmiss : ∀ σ ∈ B, σ ∘ S ∉ J.solutionSet d) (k₀ : Fin I.constraints.length) :
    ∃ (k' : Fin J.constraints.length)
      (h : ∀ i : Fin J.constraints[k'].scope.length, J.constraints[k'].scope[i.val] < J.numVars)
      (e : Fin J.constraints[k'].scope.length ≃ Fin I.constraints[k₀].scope.length),
      (∀ i, I.constraints[k₀].scope[(e i).val] = (S ⟨J.constraints[k'].scope[i.val], h i⟩).val) ∧
      ∀ t : Fin I.constraints[k₀].scope.length → Fin d,
        t ∈ I.constraints[k₀].relSet d ↔ t ∘ e ∈ J.constraints[k'].relSet d := by
  obtain ⟨_, hcrit, hdrop⟩ := hcr.2 k₀
  obtain ⟨hRs_sub, hRs_ssub, _⟩ := hcrit.2.1.uniqueCover_spec
  obtain ⟨s, hs, hds, hrest, hsRs⟩ := hdrop _ hRs_sub hRs_ssub
  have hs_cov : s ∈ I.allCoversSolutionSet d w hi fi pi :=
    ⟨hds, fun j => by
      by_cases hjk : j = k₀
      · subst j
        exact hsRs
      · exact fun _ hR' => hR'.2.subset (hrest j hjk)⟩
  obtain ⟨c', hc', b, hb, h, e, hidx, hr, hnot⟩ :=
    exists_original_of_allCovers_violated hcr he hpol h1 hs_cov (hmiss s hs)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hjk : (⟨j, hj⟩ : Fin I.constraints.length) = k₀ := by
    by_contra hne
    let u := fun l : Fin I.constraints[j].scope.length =>
      s ⟨I.constraints[j].scope[l.val],
        (fi.2.2 _ (List.getElem_mem hj)).1 _ (List.getElem_mem l.isLt)⟩
    have heq : (fun i => s (S ⟨c'.scope[i.val], h i⟩)) = u ∘ e :=
      funext fun i => congrArg s (Fin.ext (hidx i).symm)
    exact hnot (heq.symm ▸ (hr u).mp (hrest ⟨j, hj⟩ hne))
  cases hjk
  obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hc'
  exact ⟨⟨k', hk'⟩, h, e, hidx, hr⟩

private theorem conAt_perm_iff {b c : MultiConstraint}
    (e : Fin c.scope.length ≃ Fin b.scope.length)
    (hd : ∀ i, J.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val])
    (hr : ∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d) (i : Fin c.scope.length)
    {x y : J.domSet d c.scope[i.val]} {a v : I.domSet d b.scope[(e i).val]}
    (hx : x.val = a.val) (hy : y.val = v.val) :
    (x, y) ∈ conAt (c.domRelSet d J) i ↔ (a, v) ∈ conAt (b.domRelSet d I) (e i) := by
  refine ⟨conAt_perm e hd hr i (e i) rfl hx hy, ?_⟩
  have hd' (j) : I.domSet d b.scope[j.val] = J.domSet d c.scope[(e.symm j).val] :=
    (congrArg (fun l : Fin b.scope.length => I.domSet d b.scope[l.val])
      (e.apply_symm_apply j).symm).trans (hd (e.symm j)).symm
  have hr' (t) : t ∈ c.relSet d ↔ t ∘ e.symm ∈ b.relSet d := by
    rw [hr, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  exact conAt_perm e.symm hd' hr' (e i) i (e.symm_apply_apply i) hx.symm hy.symm

/-- Transfer a single-coordinate `(scopeAlg, conAt)` property across a permuted constraint copy. -/
theorem copy_coordinate {b c : MultiConstraint} (e : Fin c.scope.length ≃ Fin b.scope.length)
    (hd : ∀ i, J.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val])
    (hr : ∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d)
    (fi : ∀ x ∈ b.scope, x < I.numVars) (fj : ∀ x ∈ c.scope, x < J.numVars)
    (pi : I.HasPolymorphism d w) (pj : J.HasPolymorphism d w)
    (hid : ∀ a : Fin d, w (fun _ => a) = a)
    (P : ∀ E : Set (Fin d), IdemAlg (wnuSig m) E → SetRel E E → Prop) (i : Fin c.scope.length) :
    P _ (c.scopeAlg d J w hid pj fj i) (conAt (c.domRelSet d J) i) ↔
    P _ (b.scopeAlg d I w hid pi fi (e i)) (conAt (b.domRelSet d I) (e i)) := by
  let alg (B : Set (Fin d)) (h : ∀ u : Fin m → Fin d, (∀ k, u k ∈ B) → w u ∈ B) :=
    wnuAlg m (fun a : Fin m → B => ⟨w (fun k => (a k).val), h _ fun k => (a k).property⟩)
      (fun a => Subtype.ext (hid a.val))
  have same {B E : Set (Fin d)} (hbe : B = E) (h : ∀ u, (∀ k, u k ∈ B) → w u ∈ B)
      (g : ∀ u, (∀ k, u k ∈ E) → w u ∈ E) (R : SetRel B B) (T : SetRel E E)
      (heq : ∀ (x y : B) (a v : E), x.val = a.val → y.val = v.val → ((x, y) ∈ R ↔ (a, v) ∈ T)) :
      P B (alg B h) R ↔ P E (alg E g) T := by
    subst E
    have eq : R = T := Set.ext fun ⟨x, y⟩ => heq x y x y rfl rfl
    subst T; rfl
  exact same (hd i) (pj.1 _ (fj _ (List.getElem_mem i.isLt)))
    (pi.1 _ (fi _ (List.getElem_mem (e i).isLt))) _ _ fun _ _ _ _ hx hy =>
      conAt_perm_iff e hd hr i hx hy

/-- Transport a congruence bridge and its diagonal relation inclusion across equal domains and a
permuted constraint copy. -/
theorem copy_coordinate_bridge {b c : MultiConstraint}
    (e : Fin c.scope.length ≃ Fin b.scope.length)
    (hd : ∀ i, J.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val])
    (hr : ∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d)
    (fi : ∀ x ∈ b.scope, x < I.numVars) (fj : ∀ x ∈ c.scope, x < J.numVars)
    (pi : I.HasPolymorphism d w) (pj : J.HasPolymorphism d w)
    (hid : ∀ a : Fin d, w (fun _ => a) = a) (i : Fin c.scope.length)
    {x : Fin I.numVars} {y : Fin J.numVars} (hxy : J.domSet d y.val = I.domSet d x.val)
    {σ : SetRel (I.domSet d x.val) (I.domSet d x.val)}
    {σ' : SetRel (J.domSet d y.val) (J.domSet d y.val)}
    (hσ : ∀ (u v : J.domSet d y.val) (a v' : I.domSet d x.val),
      u.val = a.val → v.val = v'.val → ((u, v) ∈ σ' ↔ (a, v') ∈ σ))
    {R : SetRel (Fin d) (Fin d)}
    {δ' : SetRel (J.domSet d y.val × J.domSet d y.val)
                 (J.domSet d c.scope[i.val] × J.domSet d c.scope[i.val])}
    (hδ' : IsCongBridge (J.domWNUAlg d w hid pj y) (c.scopeAlg d J w hid pj fj i)
      σ' (conAt (c.domRelSet d J) i) δ')
    (hdiag' : ∀ (a : J.domSet d y.val) (b' : J.domSet d c.scope[i.val]),
      (a.val, b'.val) ∈ R → (a, b') ∈ bridgeDiag δ') :
    ∃ δ : SetRel (I.domSet d x.val × I.domSet d x.val)
                 (I.domSet d b.scope[(e i).val] × I.domSet d b.scope[(e i).val]),
      IsCongBridge (I.domWNUAlg d w hid pi x) (b.scopeAlg d I w hid pi fi (e i))
        σ (conAt (b.domRelSet d I) (e i)) δ ∧
      ∀ (a : I.domSet d x.val) (b' : I.domSet d b.scope[(e i).val]),
        (a.val, b'.val) ∈ R → (a, b') ∈ bridgeDiag δ := by
  let alg (B : Set (Fin d)) (h : ∀ u : Fin m → Fin d, (∀ k, u k ∈ B) → w u ∈ B) :=
    wnuAlg m (fun a : Fin m → B => ⟨w (fun k => (a k).val), h _ fun k => (a k).property⟩)
      (fun a => Subtype.ext (hid a.val))
  have same {B E C D : Set (Fin d)} (hbe : B = E) (hcd : C = D)
      (hB : ∀ u, (∀ k, u k ∈ B) → w u ∈ B) (hE : ∀ u, (∀ k, u k ∈ E) → w u ∈ E)
      (hC : ∀ u, (∀ k, u k ∈ C) → w u ∈ C) (hD : ∀ u, (∀ k, u k ∈ D) → w u ∈ D)
      (τ₁ : SetRel C C) (τ₂ : SetRel D D) (ω₁ : SetRel B B) (ω₂ : SetRel E E)
      (hτ : ∀ (u v : C) (a v' : D), u.val = a.val → v.val = v'.val → ((u, v) ∈ τ₁ ↔ (a, v') ∈ τ₂))
      (hω : ∀ (u v : B) (a v' : E), u.val = a.val → v.val = v'.val → ((u, v) ∈ ω₁ ↔ (a, v') ∈ ω₂))
      (δ₁ : SetRel (C × C) (B × B))
      (hδ₁ : IsCongBridge (alg C hC) (alg B hB) τ₁ ω₁ δ₁)
      (hd₁ : ∀ (a : C) (b' : B), (a.val, b'.val) ∈ R → (a, b') ∈ bridgeDiag δ₁) :
      ∃ δ₂ : SetRel (D × D) (E × E),
        IsCongBridge (alg D hD) (alg E hE) τ₂ ω₂ δ₂ ∧
        ∀ (a : D) (b' : E), (a.val, b'.val) ∈ R → (a, b') ∈ bridgeDiag δ₂ := by
    subst hbe hcd
    have eτ : τ₁ = τ₂ := Set.ext fun ⟨u, v⟩ => hτ u v u v rfl rfl
    have eω : ω₁ = ω₂ := Set.ext fun ⟨u, v⟩ => hω u v u v rfl rfl
    subst eτ eω
    exact ⟨δ₁, hδ₁, hd₁⟩
  exact same (hd i) hxy (pj.1 _ (fj _ (List.getElem_mem i.isLt)))
    (pi.1 _ (fi _ (List.getElem_mem (e i).isLt))) (pj.1 y.val y.isLt) (pi.1 x.val x.isLt)
    σ' σ _ _ hσ (fun _ _ _ _ hu hv => conAt_perm_iff e hd hr i hu hv) δ' hδ' hdiag'

/-- Transfer a coordinate property from every occurrence of a non-subdirect subinstance `U` of an
expanded covering back to an original constraint occurrence of `I`. -/
theorem original_coordinate_of_1c {pi : I.HasPolymorphism d w} {fi : I.WellFormed d}
    {B : Set (Fin I.numVars → Fin d)} (hcr : I.IsCrucialFor d w hi fi pi B)
    (hsub_covers : ∀ (x : Fin I.numVars) (a : I.domSet d x.val),
      ∃ σ ∈ I.allCoversSolutionSet d w hi fi pi, σ x = a.val)
    (he : IsExpandedCovering d J I S) {U : MultiSortedCSP} (fu : U.WellFormed d)
    (pu : U.HasPolymorphism d w) (hn : U.numVars = J.numVars) (hd : U.domains = J.domains)
    (hc : ∀ c ∈ U.constraints, c ∈ J.constraints) (h1 : U.Is1Consistent d)
    (hloc : U.isLocallyNonempty = true) (hns : ¬ IsSubdirectSolutionSet d U)
    (P : ∀ E : Set (Fin d), IdemAlg (wnuSig m) E → SetRel E E → Prop)
    (hP : ∀ c (hc : c ∈ U.constraints) (i : Fin c.scope.length),
      P _ (c.scopeAlg d U w hi pu (fu.2.2 c hc).1 i) (conAt (c.domRelSet d U) i)) :
    ∃ b, ∃ hb : b ∈ I.constraints, ∃ l : Fin b.scope.length,
      P _ (b.scopeAlg d I w hi pi (fi.2.2 b hb).1 l) (conAt (b.domRelSet d I) l) := by
  have expU := he.subinstance hn hd hc
  unfold IsSubdirectSolutionSet at hns
  push Not at hns
  obtain ⟨x, a, ha⟩ := hns
  obtain ⟨σ, hσcov, hx⟩ := hsub_covers _ ⟨a.val, (expU.1 x).subset a.property⟩
  obtain ⟨c, hcu, b, hb, h, e, hidx, hr, _⟩ :=
    exists_original_of_allCovers_violated hcr expU pu h1 hσcov fun hs => ha _ hs hx
  have dom (i) : U.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val] :=
    (expU.1 ⟨_, h i⟩).trans (congrArg (I.domSet d) (hidx i).symm)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨u, hu⟩ := ((U.isLocallyNonempty_iff fu).mp hloc).2 c hcu
  have hm : u ∘ e.symm ∈ I.constraints[j].relSet d :=
    (hr _).mpr (by rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]; exact hu)
  have hne : (I.constraints[j].domRelSet d I).Nonempty := by
    have ht (l : Fin I.constraints[j].scope.length) : (u ∘ e.symm) l ∈
        I.domSet d I.constraints[j].scope[l.val] := by
      obtain ⟨i, rfl⟩ := e.surjective l
      rw [Function.comp_apply, e.symm_apply_apply]
      exact (dom i).subset ((h1.1 c hcu u hu).1 i)
    exact ⟨fun i => ⟨_, ht i⟩, hm⟩
  have hcrit := (hcr.2 ⟨j, hj⟩).2.1
  have hlen := hcrit.1.two_le_card hcrit.2.1.2.1 (fun _ => hne)
  rw [Fintype.card_fin] at hlen
  let i := e.symm ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hlen⟩
  exact ⟨_, List.getElem_mem hj, e i, (copy_coordinate e dom hr
    (fi.2.2 _ (List.getElem_mem hj)).1 (fu.2.2 _ hcu).1 pi pu hi P i).mp (hP c hcu i)⟩

/-- `IsRectangularAt` transfers across a permuted constraint copy with matching domains. -/
theorem isRectangularAt_of_perm {b c : MultiConstraint}
    (e : Fin c.scope.length ≃ Fin b.scope.length)
    (hd : ∀ i, J.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val])
    (hr : ∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d)
    (i : Fin c.scope.length) (hrect : IsRectangularAt (b.domRelSet d I) (e i)) :
    IsRectangularAt (c.domRelSet d J) i := by
  intro t u x y htx hty hux
  let lift (f : ∀ k : Fin c.scope.length, J.domSet d c.scope[k.val]) :
      ∀ l : Fin b.scope.length, I.domSet d b.scope[l.val] := fun l =>
    ⟨(f (e.symm l)).val, (congrArg (I.domSet d) (congrArg (fun r : Fin b.scope.length =>
      b.scope[r.val]) (e.apply_symm_apply l))).symm ▸
      (hd (e.symm l)).subset (f (e.symm l)).property⟩
  have mem (f : ∀ k : Fin c.scope.length, (fun r : Fin c.scope.length =>
        J.domSet d c.scope[r.val]) k)
      (z : J.domSet d c.scope[i.val]) :
      (fun k => (Function.update f i z k).val) ∈ c.relSet d ↔
      (fun l => (Function.update (β := fun r : Fin b.scope.length =>
        I.domSet d b.scope[r.val]) (lift f) (e i) ⟨z.val, (hd i).subset z.property⟩ l).val) ∈
        b.relSet d := by
    have eq : (fun l => (Function.update (β := fun r : Fin b.scope.length =>
        I.domSet d b.scope[r.val]) (lift f) (e i) ⟨z.val, (hd i).subset z.property⟩ l).val) ∘
        e = fun k => (Function.update f i z k).val := by
      funext k
      by_cases hk : k = i
      · subst hk; simp only [Function.comp_apply, Function.update_self]
      · simp only [Function.comp_apply, Function.update_of_ne hk,
          Function.update_of_ne (e.injective.ne hk), lift]
        exact congrArg (fun r => (f r).val) (e.symm_apply_apply k)
    rw [← eq]
    exact (hr _).symm
  exact (mem u y).mpr (hrect (lift t) (lift u) _ _ ((mem t x).mp htx) ((mem t y).mp hty)
    ((mem u x).mp hux))

/-- `HasParallelogram` transfers across a permuted constraint copy with matching domains. -/
theorem hasParallelogram_of_perm {b c : MultiConstraint}
    (e : Fin c.scope.length ≃ Fin b.scope.length)
    (hd : ∀ i, J.domSet d c.scope[i.val] = I.domSet d b.scope[(e i).val])
    (hr : ∀ t, t ∈ b.relSet d ↔ t ∘ e ∈ c.relSet d)
    (hpar : HasParallelogram (c.domRelSet d J)) :
    HasParallelogram (b.domRelSet d I) := by
  intro S a₀ b₀ c₀ d₀ ha₀ hb₀ hc₀ hS hnS
  let mk (i : Fin c.scope.length) (x : I.domSet d b.scope[(e i).val]) :
      J.domSet d c.scope[i.val] :=
    ⟨x.val, (hd i).symm.subset x.property⟩
  exact (hr _).mpr (hpar (e ⁻¹' S) (fun i => mk i (a₀ (e i))) (fun i => mk i (b₀ (e i)))
    (fun i => mk i (c₀ (e i))) (fun i => mk i (d₀ (e i)))
    ((hr _).mp ha₀) ((hr _).mp hb₀) ((hr _).mp hc₀)
    (fun i hi => ⟨congrArg (mk i) (hS (e i) hi).1, congrArg (mk i) (hS (e i) hi).2⟩)
    (fun i hi => ⟨congrArg (mk i) (hnS (e i) hi).1, congrArg (mk i) (hnS (e i) hi).2⟩))

end

end ExpandedBoundary

/-! ### Expanded-covering combinators -/

/-- Build a constraint-free domain frame gluing the variable sets of `J` and `T` at `y` and `u₀`
(with `S y = φ u₀`), preserving domain bounds, `I`-domain agreement, and projections. -/
theorem exists_rootGlue_frame {d : ℕ} {I J T : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {φ : Fin T.numVars → Fin I.numVars}
    (y : Fin J.numVars) (u₀ : Fin T.numVars) (heq : S y = φ u₀)
    (hwfJ : J.WellFormed d) (hwfT : T.WellFormed d)
    (hdomJ : ∀ v, J.domSet d v.val = I.domSet d (S v).val)
    (hdomT : ∀ w, T.domSet d w.val = I.domSet d (φ w).val) :
    ∃ (K₀ : MultiSortedCSP) (SK : Fin K₀.numVars → Fin I.numVars)
      (ιJ : Fin J.numVars → Fin K₀.numVars) (ιT : Fin T.numVars → Fin K₀.numVars),
      K₀.WellFormed d ∧ (∀ z : Fin K₀.numVars, K₀.domSet d z.val = I.domSet d (SK z).val) ∧
      (∀ v, SK (ιJ v) = S v) ∧ (∀ w, SK (ιT w) = φ w) ∧
      Function.Injective ιJ ∧ Function.Injective ιT ∧ ιJ y = ιT u₀ ∧
      (∀ v w, ιJ v = ιT w → v = y ∧ w = u₀) ∧
      ∀ z : Fin K₀.numVars, (∃ v, ιJ v = z) ∨ (∃ w, ιT w = z) := by
  let n₂ := T.numVars - 1
  have hn₂ : n₂ + 1 = T.numVars := Nat.sub_add_cancel (Fin.pos u₀)
  let u₀' : Fin (n₂ + 1) := u₀.cast hn₂.symm
  let drop : Fin n₂ → Fin T.numVars := fun k => (u₀'.succAbove k).cast hn₂
  let ιJ : Fin J.numVars → Fin (J.numVars + n₂) := Fin.castAdd n₂
  let ιT : Fin T.numVars → Fin (J.numVars + n₂) := fun w =>
    Fin.insertNth (α := fun _ => Fin (J.numVars + n₂)) u₀' (ιJ y) (Fin.natAdd J.numVars)
      (w.cast hn₂.symm)
  let SK : Fin (J.numVars + n₂) → Fin I.numVars := Fin.addCases S (φ ∘ drop)
  let K₀ : MultiSortedCSP :=
    ⟨J.numVars + n₂, List.ofFn (Fin.addCases (fun v : Fin J.numVars => J.domains.getD v.val [])
      (fun k => T.domains.getD (drop k).val [])), []⟩
  have hglue : ιJ y = ιT u₀ := by simp only [ιT, u₀', Fin.insertNth_apply_same]
  have hdrop (k : Fin n₂) : ιT (drop k) = Fin.natAdd J.numVars k := by
    simp only [ιT, drop, Fin.cast_cast, Fin.cast_eq_self, Fin.insertNth_apply_succAbove]
  have hne_drop {w : Fin T.numVars} (hw : w ≠ u₀) : ∃ k : Fin n₂, drop k = w := by
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (y := u₀') (x := w.cast hn₂.symm) fun h =>
      hw (Fin.ext (congrArg (Fin.val : Fin (n₂ + 1) → ℕ) h))
    exact ⟨k, Fin.ext (congrArg (Fin.val : Fin (n₂ + 1) → ℕ) hk)⟩
  have hdisj (v : Fin J.numVars) (w : Fin T.numVars) (h : ιJ v = ιT w) : v = y ∧ w = u₀ := by
    by_cases hw : w = u₀
    · exact ⟨Fin.castAdd_injective _ _ (h.trans (by rw [hw, ← hglue])), hw⟩
    · obtain ⟨k, rfl⟩ := hne_drop hw
      exact (Nat.not_lt.mpr (Nat.le_add_right J.numVars k.val)
        (show (Fin.natAdd J.numVars k).val < J.numVars from
          congrArg Fin.val (h.trans (hdrop k)) ▸ v.isLt)).elim
  have hSKT (w : Fin T.numVars) : SK (ιT w) = φ w := by
    by_cases hw : w = u₀
    · exact (congrArg SK (hw ▸ hglue.symm)).trans
        ((Fin.addCases_left y).trans (heq.trans (congrArg φ hw.symm)))
    · obtain ⟨k, rfl⟩ := hne_drop hw
      exact (congrArg SK (hdrop k)).trans (Fin.addCases_right k)
  have hgetD_lt {M : MultiSortedCSP} (hwf : M.WellFormed d) (x : Fin M.numVars) {a : ℕ}
      (ha : a ∈ M.domains.getD x.val []) : a < d := by
    have hx : x.val < M.domains.length := hwf.1.symm ▸ x.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some] at ha
    exact hwf.2.1 _ (List.getElem_mem hx) a ha
  refine ⟨K₀, SK, ιJ, ιT, ⟨List.length_ofFn, fun _ hd _ ha => ?_, fun _ h => by cases h⟩,
    fun z => ?_, Fin.addCases_left, hSKT, Fin.castAdd_injective _ _, fun w₁ w₂ h => ?_,
    hglue, hdisj, Fin.addCases (fun v => .inl ⟨v, rfl⟩) (fun k => .inr ⟨drop k, hdrop k⟩)⟩
  · obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hd
    revert ha
    exact Fin.addCases (fun v h => hgetD_lt hwfJ v (by simpa only [Fin.addCases_left] using h))
      (fun k h => hgetD_lt hwfT (drop k) (by simpa only [Fin.addCases_right] using h)) z
  · ext a
    simp only [K₀, MultiSortedCSP.domSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, z.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    refine Fin.addCases (fun v => ?_) (fun k => ?_) z
    · simpa only [Fin.addCases_left, SK, MultiSortedCSP.domSet, Set.mem_ofPred_eq,
        List.getD_eq_getElem?_getD] using Set.ext_iff.mp (hdomJ v) a
    · simpa only [Fin.addCases_right, SK, Function.comp_apply, MultiSortedCSP.domSet,
        Set.mem_ofPred_eq, List.getD_eq_getElem?_getD] using Set.ext_iff.mp (hdomT (drop k)) a
  · by_cases h1 : w₁ = u₀ <;> by_cases h2 : w₂ = u₀
    · exact h1.trans h2.symm
    · exact absurd (hdisj y w₂ (hglue.trans (h1 ▸ h))).2 h2
    · exact absurd (hdisj y w₁ (hglue.trans (h2 ▸ h.symm))).2 h1
    · obtain ⟨k₁, rfl⟩ := hne_drop h1
      obtain ⟨k₂, rfl⟩ := hne_drop h2
      rw [hdrop, hdrop] at h
      rw [Fin.natAdd_injective _ _ h]

/-- Reindexing `J`'s constraints via `reindexConstraint ιJ` along an injective domain- and
projection-preserving map transfers well-formedness, 1-consistency, expanded and weak covering,
constraint satisfaction, and polymorphisms into `K₀`. -/
theorem reindexConstraint_props {d : ℕ} {I J K₀ : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {SK : Fin K₀.numVars → Fin I.numVars}
    {ιJ : Fin J.numVars → Fin K₀.numVars}
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d) (heJ : IsExpandedCovering d J I S)
    (hdom₀ : ∀ z : Fin K₀.numVars, K₀.domSet d z.val = I.domSet d (SK z).val)
    (hSKJ : ∀ v, SK (ιJ v) = S v) (hinjJ : Function.Injective ιJ) :
    let KJ : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, J.constraints.map (reindexConstraint ιJ)⟩
    (∀ c ∈ KJ.constraints, c.WellFormed d K₀.numVars) ∧
    KJ.Is1Consistent d ∧ IsExpandedCovering d KJ I SK ∧
    (HasWeakCovering d J I S → HasWeakCovering d KJ I SK) ∧
    (∀ σ : Fin K₀.numVars → Fin d,
      (∀ c ∈ KJ.constraints, ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < K₀.numVars,
        (fun i => σ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d) ↔
      ∀ cJ ∈ J.constraints, ∃ h : ∀ i : Fin cJ.scope.length, cJ.scope[i.val] < J.numVars,
        (fun i => σ (ιJ ⟨cJ.scope[i.val], h i⟩)) ∈ cJ.relSet d) ∧
    ∀ {m : ℕ} {w : (Fin m → Fin d) → Fin d},
      J.HasPolymorphism d w → ∀ c ∈ KJ.constraints, IsPolymorphism w (c.relSet d) := by
  have hlen (cJ : MultiConstraint) : (reindexConstraint ιJ cJ).scope.length = cJ.scope.length :=
    List.length_map _
  have hget {cJ : MultiConstraint} (hcJ : cJ ∈ J.constraints)
      (i : Fin (reindexConstraint ιJ cJ).scope.length) :
      (reindexConstraint ιJ cJ).scope[i.val] = (ιJ ⟨cJ.scope[i.val]'(hlen cJ ▸ i.isLt),
        (hwfJ.2.2 cJ hcJ).1 _ (List.getElem_mem _)⟩).val :=
    (List.getElem_map _).trans (dite_eq_left _)
  have hsc {cJ : MultiConstraint} (hcJ : cJ ∈ J.constraints)
      (i : Fin (reindexConstraint ιJ cJ).scope.length) :
      (reindexConstraint ιJ cJ).scope[i.val] < K₀.numVars :=
    hget hcJ i ▸ Fin.isLt _
  have hrel (cJ : MultiConstraint) (t : Fin (reindexConstraint ιJ cJ).scope.length → Fin d) :
      t ∈ (reindexConstraint ιJ cJ).relSet d ↔ t ∘ Fin.cast (hlen cJ).symm ∈ cJ.relSet d :=
    mem_relSet_mk_iff (hlen cJ) t
  have hdomKJ (v : Fin J.numVars) : K₀.domSet d (ιJ v).val = J.domSet d v.val := by
    rw [hdom₀, hSKJ, heJ.1]
  have hSKc {cJ : MultiConstraint} (hcJ : cJ ∈ J.constraints)
      (i : Fin (reindexConstraint ιJ cJ).scope.length) :
      SK ⟨(reindexConstraint ιJ cJ).scope[i.val], hsc hcJ i⟩ =
        S ⟨cJ.scope[i.val]'(hlen cJ ▸ i.isLt), (hwfJ.2.2 cJ hcJ).1 _ (List.getElem_mem _)⟩ :=
    (congrArg SK (Fin.ext (hget hcJ i))).trans (hSKJ _)
  have hsat (σ : Fin K₀.numVars → Fin d) {cJ : MultiConstraint} (hcJ : cJ ∈ J.constraints)
      (h : ∀ i : Fin (reindexConstraint ιJ cJ).scope.length,
        (reindexConstraint ιJ cJ).scope[i.val] < K₀.numVars) :
      (fun i : Fin (reindexConstraint ιJ cJ).scope.length =>
        σ ⟨(reindexConstraint ιJ cJ).scope[i.val], h i⟩) ∘
        Fin.cast (hlen cJ).symm =
      fun i => σ (ιJ ⟨cJ.scope[i.val], (hwfJ.2.2 cJ hcJ).1 _ (List.getElem_mem i.isLt)⟩) :=
    funext fun i => congrArg σ (Fin.ext (hget hcJ (i.cast (hlen cJ).symm)))
  refine ⟨fun _ hc => ?_, ⟨fun _ hc t ht => ?_, fun _ hc i a ha => ?_⟩,
    ⟨hdom₀, fun _ hc => ?_⟩, fun hwJ => ⟨hdom₀, fun _ hc => ?_⟩,
    fun σ => ⟨fun hσ cJ hcJ =>
        (hσ _ (List.mem_map_of_mem hcJ)).elim fun h ht =>
          ⟨fun i => (hwfJ.2.2 cJ hcJ).1 _ (List.getElem_mem i.isLt),
            hsat σ hcJ h ▸ (hrel cJ _).mp ht⟩,
      fun hσ _ hc => (List.mem_map.mp hc).elim fun cJ ⟨hcJ, e⟩ =>
        e ▸ ⟨hsc hcJ, (hrel cJ _).mpr ((hsat σ hcJ (hsc hcJ)).symm ▸ (hσ cJ hcJ).2)⟩⟩,
    fun {m w} hpJ _ hc a ha => ?_⟩
  all_goals obtain ⟨cJ, hcJ, rfl⟩ := List.mem_map.mp hc
  · exact reindexConstraint_wellFormed (hwfJ.2.2 cJ hcJ)
  · obtain ⟨hd, heq'⟩ := h1J.1 cJ hcJ _ ((hrel cJ t).mp ht)
    refine ⟨fun i => (hget hcJ i).symm ▸ (hdomKJ _).symm ▸ hd (i.cast (hlen cJ)), fun i j hij => ?_⟩
    exact heq' (i.cast (hlen cJ)) (j.cast (hlen cJ))
      (congrArg Fin.val (hinjJ (Fin.ext (by simpa only [hget hcJ] using hij))))
  · obtain ⟨t, ht, hti⟩ := h1J.2 cJ hcJ (i.cast (hlen cJ)) a
      ((congrArg (a ∈ ·) ((congrArg (K₀.domSet d) (hget hcJ i)).trans (hdomKJ _))).mp ha)
    exact ⟨t ∘ Fin.cast (hlen cJ), (hrel cJ _).mpr ht, hti⟩
  · rcases heJ.2 cJ hcJ with ⟨_, hinj, c₀, hc₀, idx, hidx, hr⟩ | ⟨_, x₀, hx₀, hr⟩
    · refine .inl ⟨hsc hcJ, fun i j hij => Fin.ext (congrArg (Fin.val : Fin cJ.scope.length → ℕ)
          (hinj (a₁ := i.cast (hlen cJ)) (a₂ := j.cast (hlen cJ))
            ((hSKc hcJ i).symm.trans (hij.trans (hSKc hcJ j))))),
        c₀, hc₀, idx ∘ Fin.cast (hlen cJ),
        fun i => (hidx _).trans (congrArg Fin.val (hSKc hcJ i).symm),
        fun t ht => (hrel cJ _).mpr (hr t ht)⟩
    · exact .inr ⟨hsc hcJ, x₀, fun i => (hSKc hcJ i).trans (hx₀ (i.cast (hlen cJ))),
        fun a ha => (hrel cJ _).mpr (hr a ha)⟩
  · obtain ⟨c₀, hc₀, idx, hidx, hr⟩ := hwJ.2 cJ hcJ
    exact ⟨c₀, hc₀, idx ∘ Fin.cast (hlen cJ),
      fun i => ⟨hsc hcJ i,
        (congrArg Fin.val (hSKc hcJ i)).trans (hidx (i.cast (hlen cJ))).choose_spec⟩,
      fun t ht => (hrel cJ _).mpr (hr t ht)⟩
  · exact (hrel cJ _).mpr (hpJ.2 cJ hcJ (fun l i => a l (i.cast (hlen cJ).symm))
      (fun l => (hrel cJ _).mp (ha l)))

/-- Materialize the `idx`-projection of a constraint `c₀ ∈ I.constraints` onto variables `vars`
in `K₀` whose `SK`-images match `c₀.scope ∘ idx`; when that projected scope is injective or
constant, the singleton instance `⟨K₀.numVars, K₀.domains, [c]⟩` is 1-consistent, expanded, weakly
covering, and closed under every polymorphism of `I`. -/
theorem exists_projected_expandedConstraint {d r : ℕ} {I K₀ : MultiSortedCSP}
    {SK : Fin K₀.numVars → Fin I.numVars}
    (hdom₀ : ∀ z : Fin K₀.numVars, K₀.domSet d z.val = I.domSet d (SK z).val)
    (h1I : I.Is1Consistent d) {c₀ : MultiConstraint} (hc₀ : c₀ ∈ I.constraints)
    (idx : Fin r → Fin c₀.scope.length) (vars : Fin r → Fin K₀.numVars)
    (hSKv : ∀ k, (SK (vars k)).val = c₀.scope[(idx k).val])
    (hshape : Function.Injective (fun k => c₀.scope[(idx k).val]) ∨
      ∃ k₀ : Fin r, ∀ k, c₀.scope[(idx k).val] = c₀.scope[(idx k₀).val]) :
    ∃ (c : MultiConstraint) (hlen : c.scope.length = r),
      let Kc : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, [c]⟩
      (∀ k : Fin r, c.scope[k.val]'(hlen.symm ▸ k.isLt) = (vars k).val) ∧
      c.WellFormed d K₀.numVars ∧ Kc.Is1Consistent d ∧
      IsExpandedCovering d Kc I SK ∧ HasWeakCovering d Kc I SK ∧
      (∀ t : Fin c.scope.length → Fin d,
        t ∈ c.relSet d ↔ ∃ t₀ ∈ c₀.relSet d, t = t₀ ∘ idx ∘ Fin.cast hlen) ∧
      ∀ {m : ℕ} {w : (Fin m → Fin d) → Fin d},
        I.HasPolymorphism d w → IsPolymorphism w (c.relSet d) := by
  let sc := List.ofFn fun k : Fin r => (vars k).val
  have hlen : sc.length = r := List.length_ofFn
  let idx' : Fin sc.length → Fin c₀.scope.length := idx ∘ Fin.cast hlen
  let c : MultiConstraint := materializeConstraint d K₀ sc
    {u | ∃ t₀ ∈ c₀.relSet d, ∀ k, (u k).val = t₀ (idx' k)}
  have hmat := materializeConstraint_spec (I := K₀)
    {u | ∃ t₀ ∈ c₀.relSet d, ∀ k, (u k).val = t₀ (idx' k)}
  have hwf : c.WellFormed d K₀.numVars := hmat.2.2 fun _ hx =>
    let ⟨k, hk⟩ := List.mem_ofFn.mp hx
    hk ▸ Fin.isLt _
  have hrel := hmat.1
  have hget (k : Fin r) : sc[k.val]'(hlen.symm ▸ k.isLt) = (vars k).val := List.getElem_ofFn ..
  have hsc (k : Fin sc.length) : sc[k.val] < K₀.numVars := hwf.1 _ (List.getElem_mem k.isLt)
  have hSKc (k : Fin sc.length) : (SK ⟨sc[k.val], hsc k⟩).val = c₀.scope[(idx' k).val] :=
    (congrArg (fun z => (SK z).val) (Fin.ext (hget (k.cast hlen)))).trans (hSKv _)
  have hdom (k : Fin sc.length) : K₀.domSet d sc[k.val] = I.domSet d c₀.scope[(idx' k).val] :=
    (congrArg (K₀.domSet d) (hget (k.cast hlen))).trans
      ((hdom₀ _).trans (congrArg (I.domSet d) (hSKv _)))
  have hmem (t : Fin sc.length → Fin d) :
      t ∈ c.relSet d ↔ ∃ t₀ ∈ c₀.relSet d, t = t₀ ∘ idx' :=
    (hrel t).trans ⟨fun ⟨_, t₀, ht₀, h⟩ => ⟨t₀, ht₀, funext h⟩, fun ⟨t₀, ht₀, ht⟩ =>
      ⟨fun k => hdom k ▸ ht ▸ (h1I.1 c₀ hc₀ t₀ ht₀).1 (idx' k), t₀, ht₀, congrFun ht⟩⟩
  refine ⟨c, hlen, hget, hwf, ⟨?_, ?_⟩, ⟨hdom₀, ?_⟩, ⟨hdom₀, ?_⟩, hmem, fun {m w} hpI a ha => ?_⟩
  · intro _ h t ht
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨t₀, ht₀, rfl⟩ := (hmem t).mp ht
    exact ⟨fun k => hdom k ▸ (h1I.1 c₀ hc₀ t₀ ht₀).1 (idx' k), fun k₁ k₂ hk =>
      (h1I.1 c₀ hc₀ t₀ ht₀).2 _ _ ((hSKc k₁).symm.trans ((congrArg (fun z => (SK z).val)
        (Fin.ext hk)).trans (hSKc k₂)))⟩
  · intro _ h k a ha
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨t₀, ht₀, htk⟩ := h1I.2 c₀ hc₀ (idx' k) a (hdom k ▸ ha)
    exact ⟨t₀ ∘ idx', (hmem _).mpr ⟨t₀, ht₀, rfl⟩, htk⟩
  · intro _ h
    obtain rfl := List.mem_singleton.mp h
    rcases hshape with hinj | ⟨k₀, hk₀⟩
    · refine .inl ⟨hsc, fun k₁ k₂ hk => ?_,
        c₀, hc₀, idx', fun k => (hSKc k).symm, fun t₀ ht₀ => (hmem _).mpr ⟨t₀, ht₀, rfl⟩⟩
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ)
        (hinj (a₁ := k₁.cast hlen) (a₂ := k₂.cast hlen)
          ((hSKc k₁).symm.trans ((congrArg Fin.val hk).trans (hSKc k₂)))))
    · refine .inr ⟨hsc, SK (vars k₀),
        fun k => Fin.ext ((hSKc k).trans ((hk₀ _).trans (hSKv k₀).symm)), fun a ha => ?_⟩
      obtain ⟨t₀, ht₀, htk⟩ := h1I.2 c₀ hc₀ (idx k₀) a (hSKv k₀ ▸ ha)
      refine (hmem _).mpr ⟨t₀, ht₀, funext fun k => ?_⟩
      exact (htk.symm.trans ((h1I.1 c₀ hc₀ t₀ ht₀).2 _ _ (hk₀ _).symm))
  · intro _ h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨c₀, hc₀, idx', fun k => ⟨hsc k, hSKc k⟩, fun t₀ ht₀ => (hmem _).mpr ⟨t₀, ht₀, rfl⟩⟩
  · choose b hb hab using fun l => (hmem (a l)).mp (ha l)
    exact (hmem _).mpr ⟨fun p => w (fun l => b l p), hpI.2 c₀ hc₀ b hb,
      funext fun k => congrArg w (funext fun l => congrFun (hab l) k)⟩

/-- Decompose a single covering constraint `cT ∈ T.constraints` into a deduplicated projection
constraint plus binary equality constraints linking each position to its first-occurrence
representative, preserving expanded/weak covering, 1-consistency, polymorphisms, and exact
satisfaction by assignments agreeing on `ιT`. -/
theorem exists_expanded_decomp_of_covering_constraint {d : ℕ} {I T K₀ : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars} {SK : Fin K₀.numVars → Fin I.numVars}
    {ιT : Fin T.numVars → Fin K₀.numVars}
    (hdom₀ : ∀ z : Fin K₀.numVars, K₀.domSet d z.val = I.domSet d (SK z).val)
    (hSKT : ∀ w, SK (ιT w) = φ w) (h1I : I.Is1Consistent d) (hcovT : T.IsCovering d I φ)
    {cT : MultiConstraint} (hcT : cT ∈ T.constraints) :
    ∃ cs : List MultiConstraint,
      let Kcs : MultiSortedCSP := ⟨K₀.numVars, K₀.domains, cs⟩
      (∀ c ∈ cs, c.WellFormed d K₀.numVars) ∧ Kcs.Is1Consistent d ∧
      IsExpandedCovering d Kcs I SK ∧ HasWeakCovering d Kcs I SK ∧
      (∀ c ∈ cs,
        (∀ i : Fin c.scope.length, ∃ h : c.scope[i.val] < K₀.numVars,
          ∃ v : Fin T.numVars, ιT v = ⟨c.scope[i.val], h⟩) ∧
        ∀ σ : Fin K₀.numVars → Fin d, (σ ∘ ιT) ∈ T.solutionSet d →
          ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < K₀.numVars,
            (fun i => σ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d) ∧
      (∀ σ : Fin K₀.numVars → Fin d,
        (∀ c ∈ cs, ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < K₀.numVars,
          (fun i => σ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d) →
        ∃ h : ∀ i : Fin cT.scope.length, cT.scope[i.val] < T.numVars,
          (fun i => σ (ιT ⟨cT.scope[i.val], h i⟩)) ∈ cT.relSet d) ∧
      ∀ {m : ℕ} {w : (Fin m → Fin d) → Fin d},
        I.HasPolymorphism d w → ∀ c ∈ cs, IsPolymorphism w (c.relSet d) := by
  classical
  obtain ⟨c₀, hc₀, hlenT, hidxT, hrelT⟩ := hcovT.2 cT hcT
  let tv (j : Fin c₀.scope.length) : Fin T.numVars :=
    ⟨cT.scope[j.val]'(hlenT ▸ j.isLt), (hidxT (j.cast hlenT)).choose⟩
  have hSKtv (j : Fin c₀.scope.length) : (SK (ιT (tv j))).val = c₀.scope[j.val] :=
    (congrArg Fin.val (hSKT (tv j))).trans (hidxT (j.cast hlenT)).choose_spec
  let dsc := c₀.scope.dedup
  let rep (k : Fin dsc.length) : Fin c₀.scope.length :=
    ⟨c₀.scope.idxOf dsc[k.val],
      List.idxOf_lt_length_of_mem (List.mem_dedup.mp (List.getElem_mem k.isLt))⟩
  let repI (j : Fin c₀.scope.length) : Fin c₀.scope.length :=
    ⟨c₀.scope.idxOf c₀.scope[j.val], List.idxOf_lt_length_of_mem (List.getElem_mem j.isLt)⟩
  let eqIdx (j : Fin c₀.scope.length) (b : Fin 2) : Fin c₀.scope.length :=
    if b = 0 then j else repI j
  let spec : Fin (c₀.scope.length + 1) → Σ r, Fin r → Fin c₀.scope.length
    | ⟨0, _⟩ => ⟨dsc.length, rep⟩
    | ⟨j + 1, hj⟩ => ⟨2, eqIdx ⟨j, Nat.lt_of_succ_lt_succ hj⟩⟩
  choose cF hlenF hgetF hwfF h1F heF hwF hmemF hpolyF using fun o : Fin (c₀.scope.length + 1) =>
    exists_projected_expandedConstraint hdom₀ h1I hc₀ (spec o).2 (fun k => ιT (tv ((spec o).2 k)))
      (fun k => hSKtv _) (match o with
        | ⟨0, _⟩ => .inl fun k₁ k₂ hk => List.nodup_iff_injective_getElem.mp
            (List.nodup_dedup c₀.scope) (by simpa only [spec, rep, List.getElem_idxOf] using hk)
        | ⟨j + 1, hj⟩ => .inr ⟨0, fun b => by
            fin_cases b
            · rfl
            · exact List.getElem_idxOf (repI ⟨j, Nat.lt_of_succ_lt_succ hj⟩).isLt⟩)
  refine ⟨List.ofFn cF, fun _ hc => ?_, ⟨fun _ hc => ?_, fun _ hc => ?_⟩,
    ⟨hdom₀, fun _ hc => ?_⟩, ⟨hdom₀, fun _ hc => ?_⟩, fun _ hc => ?_, fun σ hσ => ?_,
    fun {m w} hpI _ hc => ?_⟩
  on_goal 7 =>
    have hwit (o : Fin (c₀.scope.length + 1)) :
        ∃ t ∈ c₀.relSet d, ∀ k, σ (ιT (tv ((spec o).2 k))) = t ((spec o).2 k) := by
      obtain ⟨t, ht, hEq⟩ := (hmemF o _).mp (hσ (cF o) (List.mem_ofFn.mpr ⟨o, rfl⟩)).2
      exact ⟨t, ht, fun k =>
        (congrArg σ (Fin.ext (hgetF o k).symm)).trans (congrFun hEq (k.cast (hlenF o).symm))⟩
    obtain ⟨t₀, ht₀, hEq₀⟩ := hwit 0
    refine ⟨fun i => (hidxT i).choose, (hrelT _).mpr ?_⟩
    convert ht₀ using 1
    funext j
    obtain ⟨k, hk, hkd⟩ := List.mem_iff_getElem.mp (List.mem_dedup.mpr (List.getElem_mem j.isLt))
    have hrep_eq : rep ⟨k, hk⟩ = repI j := Fin.ext (congrArg (c₀.scope.idxOf ·) hkd)
    obtain ⟨t₁, ht₁, hEq₁⟩ := hwit j.succ
    have hcj : c₀.scope[(repI j).val] = c₀.scope[j.val] := List.getElem_idxOf (repI j).isLt
    calc σ (ιT (tv j)) = t₁ j := hEq₁ (0 : Fin 2)
      _ = t₁ (repI j) := (h1I.1 c₀ hc₀ t₁ ht₁).2 _ _ hcj.symm
      _ = σ (ιT (tv (repI j))) := (hEq₁ (1 : Fin 2)).symm
      _ = t₀ (repI j) := hrep_eq ▸ hEq₀ ⟨k, hk⟩
      _ = t₀ j := (h1I.1 c₀ hc₀ t₀ ht₀).2 _ _ hcj
  all_goals obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hc
  · exact hwfF o
  · exact (h1F o).1 _ (List.mem_singleton_self _)
  · exact (h1F o).2 _ (List.mem_singleton_self _)
  · exact (heF o).2 _ (List.mem_singleton_self _)
  · exact (hwF o).2 _ (List.mem_singleton_self _)
  · exact ⟨fun i => ⟨(hwfF o).1 _ (List.getElem_mem i.isLt), tv ((spec o).2 (i.cast (hlenF o))),
        Fin.ext (hgetF o _).symm⟩,
      fun σ hσ => ⟨fun i => (hwfF o).1 _ (List.getElem_mem i.isLt), (hmemF o _).mpr
        ⟨_, (hrelT _).mp (hσ.2 cT hcT).2,
          funext fun i => congrArg σ (Fin.ext (hgetF o (i.cast (hlenF o))))⟩⟩⟩
  · exact hpolyF o hpI

/-- Attach a single covering `(T, φ, u₀)` of a 1-consistent instance `I` onto variable `y` of `J`
(with `S y = φ u₀`), preserving expanded covering, weak covering, well-formedness, 1-consistency,
polymorphism, `J`'s mapped constraints, and exact gluing of solutions. -/
theorem exists_attach_single_tree {d : ℕ} {I J T : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {φ : Fin T.numVars → Fin I.numVars}
    (y : Fin J.numVars) (u₀ : Fin T.numVars) (heq : S y = φ u₀)
    (h1I : I.Is1Consistent d)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d) (heJ : IsExpandedCovering d J I S)
    (hwfT : T.WellFormed d) (hcovT : T.IsCovering d I φ) :
    ∃ (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars)
      (ιJ : Fin J.numVars → Fin K.numVars) (ιT : Fin T.numVars → Fin K.numVars),
      K.WellFormed d ∧ K.Is1Consistent d ∧ IsExpandedCovering d K I SK ∧
      (HasWeakCovering d J I S → HasWeakCovering d K I SK) ∧
      (∀ v, SK (ιJ v) = S v) ∧ (∀ v, SK (ιT v) = φ v) ∧
      Function.Injective ιJ ∧ Function.Injective ιT ∧ ιJ y = ιT u₀ ∧
      (∀ v w, ιJ v = ιT w → v = y ∧ w = u₀) ∧
      (∀ z : Fin K.numVars, (∃ v, ιJ v = z) ∨ (∃ v, ιT v = z)) ∧
      (∀ σ : Fin K.numVars → Fin d,
        σ ∈ K.solutionSet d ↔ (σ ∘ ιJ) ∈ J.solutionSet d ∧ (σ ∘ ιT) ∈ T.solutionSet d) ∧
      (∀ cJ ∈ J.constraints, reindexConstraint ιJ cJ ∈ K.constraints) ∧
      (∀ c ∈ K.constraints,
        (∃ cJ ∈ J.constraints, c = reindexConstraint ιJ cJ) ∨
        ((∀ i : Fin c.scope.length, ∃ h : c.scope[i.val] < K.numVars,
            ∃ v : Fin T.numVars, ιT v = ⟨c.scope[i.val], h⟩) ∧
          ∀ σ : Fin K.numVars → Fin d, (σ ∘ ιT) ∈ T.solutionSet d →
            ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < K.numVars,
              (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d)) ∧
      (∀ {m : ℕ} {w : (Fin m → Fin d) → Fin d},
        J.HasPolymorphism d w → I.HasPolymorphism d w → K.HasPolymorphism d w) := by
  obtain ⟨K₀, SK, ιJ, ιT, hwf₀, hdom₀, hSKJ, hSKT, hinjJ, hinjT, hglue, hdisj, hsurj⟩ :=
    exists_rootGlue_frame y u₀ heq hwfJ hwfT heJ.1 hcovT.1
  obtain ⟨hwfJ', h1J', heJ', hwJ', hsolJ', hpolyJ'⟩ :=
    reindexConstraint_props hwfJ h1J heJ hdom₀ hSKJ hinjJ
  choose csT hwfT' h1T' heT' hwT' hmemT' hrevT' hpolyT' using
    fun c : {c // c ∈ T.constraints} =>
      exists_expanded_decomp_of_covering_constraint hdom₀ hSKT h1I hcovT c.property
  let K : MultiSortedCSP :=
    ⟨K₀.numVars, K₀.domains,
      J.constraints.map (reindexConstraint ιJ) ++ T.constraints.attach.flatMap csT⟩
  have hdomKJ (v : Fin J.numVars) : K₀.domSet d (ιJ v).val = J.domSet d v.val := by
    rw [hdom₀, hSKJ, heJ.1]
  have hdomKT (w : Fin T.numVars) : K₀.domSet d (ιT w).val = T.domSet d w.val := by
    rw [hdom₀, hSKT, hcovT.1]
  have hsplit {P : MultiConstraint → Prop}
      (hJ : ∀ c ∈ J.constraints.map (reindexConstraint ιJ), P c)
      (hT : ∀ cT, ∀ c ∈ csT cT, P c) {c : MultiConstraint} (hc : c ∈ K.constraints) : P c :=
    (List.mem_append.mp hc).elim (hJ c) fun h =>
      let ⟨cT, _, hc'⟩ := List.mem_flatMap.mp h
      hT cT c hc'
  refine ⟨K, SK, ιJ, ιT,
    ⟨hwf₀.1, hwf₀.2.1, fun _ => hsplit hwfJ' hwfT'⟩,
    ⟨fun _ => hsplit h1J'.1 fun cT => (h1T' cT).1, fun _ => hsplit h1J'.2 fun cT => (h1T' cT).2⟩,
    ⟨hdom₀, fun _ => hsplit heJ'.2 fun cT => (heT' cT).2⟩,
    fun hwJ => ⟨hdom₀, fun _ => hsplit (hwJ' hwJ).2 fun cT => (hwT' cT).2⟩,
    hSKJ, hSKT, hinjJ, hinjT, hglue, hdisj, hsurj, fun σ => ?_,
    fun _ hcJ => List.mem_append_left _ (List.mem_map_of_mem hcJ),
    fun _ hc => (List.mem_append.mp hc).elim
      (fun h =>
        let ⟨cJ, hcJ, e⟩ := List.mem_map.mp h
        Or.inl ⟨cJ, hcJ, e.symm⟩)
      fun h =>
        let ⟨cT, _, hc'⟩ := List.mem_flatMap.mp h
        Or.inr (hmemT' cT _ hc'),
    fun {m w} hpJ hpI => ⟨fun z hz a ha => ?_,
      fun _ => hsplit (hpolyJ' hpJ) fun cT => hpolyT' cT hpI⟩⟩
  · constructor
    · rintro ⟨hdom, hcs⟩
      exact ⟨⟨fun v => hdomKJ v ▸ hdom (ιJ v),
          (hsolJ' σ).mp fun c hc => hcs c (List.mem_append_left _ hc)⟩,
        ⟨fun w => hdomKT w ▸ hdom (ιT w), fun cT hcT => hrevT' ⟨cT, hcT⟩ σ fun c hc =>
          hcs c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_attach _ _, hc⟩))⟩⟩
    · rintro ⟨hJ, hT⟩
      exact ⟨fun z => (hsurj z).elim (fun ⟨v, hv⟩ => hv ▸ (hdomKJ v).symm ▸ hJ.1 v)
          (fun ⟨w, hw⟩ => hw ▸ (hdomKT w).symm ▸ hT.1 w),
        fun _ => hsplit ((hsolJ' σ).mpr hJ.2) fun cT c hc => (hmemT' cT c hc).2 σ hT⟩
  · rw [show K.domSet d z = I.domSet d (SK ⟨z, hz⟩).val from hdom₀ ⟨z, hz⟩] at ha ⊢
    exact hpI.1 _ (SK ⟨z, hz⟩).isLt a ha

public section

/-- Attach a family of acyclic coverings `(T_x, φ_x, u_x)` of a 1-consistent instance `I`
simultaneously onto every variable of an expanded covering `(J, S)` of `I` (forming `bot(J)`). -/
theorem exists_bot_attachment {d : ℕ} {I J : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars}
    (hwfI : I.WellFormed d) (h1I : I.Is1Consistent d)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d)
    (heJ : IsExpandedCovering d J I S)
    (T : Fin I.numVars → MultiSortedCSP)
    (φ : ∀ x, Fin (T x).numVars → Fin I.numVars)
    (u₀ : ∀ x, Fin (T x).numVars)
    (hφ₀ : ∀ x, φ x (u₀ x) = x)
    (hwfT : ∀ x, (T x).WellFormed d)
    (hacycT : ∀ x, (T x).incidenceGraph.IsAcyclic)
    (hcovT : ∀ x, (T x).IsCovering d I (φ x)) :
    ∃ (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars)
      (ιJ : Fin J.numVars → Fin K.numVars)
      (ιT : ∀ y : Fin J.numVars, Fin (T (S y)).numVars → Fin K.numVars),
      K.WellFormed d ∧ K.Is1Consistent d ∧ IsExpandedCovering d K I SK ∧
      (HasWeakCovering d J I S → HasWeakCovering d K I SK) ∧
      (∀ y, SK (ιJ y) = S y) ∧ (∀ y v, SK (ιT y v) = φ (S y) v) ∧
      Function.Injective ιJ ∧ (∀ y, Function.Injective (ιT y)) ∧
      (∀ y, ιJ y = ιT y (u₀ (S y))) ∧
      (∀ z : Fin K.numVars, ∃ y : Fin J.numVars, ∃ v : Fin (T (S y)).numVars, ιT y v = z) ∧
      (∀ y₁ y₂ v₁ v₂, ιT y₁ v₁ = ιT y₂ v₂ → ∃ hy : y₁ = y₂, hy ▸ v₁ = v₂) ∧
      (∀ σ : Fin K.numVars → Fin d,
        σ ∈ K.solutionSet d ↔
          (σ ∘ ιJ) ∈ J.solutionSet d ∧ ∀ y, (σ ∘ ιT y) ∈ (T (S y)).solutionSet d) ∧
      (∀ D : Fin I.numVars → Set (Fin d), IsOneConsistentFamily d I D →
        ∀ τ : Fin J.numVars → Fin d, (∀ y, τ y ∈ D (S y)) →
          ∃ σ : Fin K.numVars → Fin d, σ ∘ ιJ = τ ∧
            (∀ y, (σ ∘ ιT y) ∈ (T (S y)).solutionSet d) ∧ ∀ z, σ z ∈ D (SK z)) ∧
      (∀ cJ ∈ J.constraints, ∃ c ∈ K.constraints, ∃ hlen : c.scope.length = cJ.scope.length,
        (∀ i : Fin cJ.scope.length, ∃ h : cJ.scope[i.val] < J.numVars,
          c.scope[i.val]'(by omega) = (ιJ ⟨cJ.scope[i.val], h⟩).val) ∧
        ∀ t : Fin cJ.scope.length → Fin d,
          t ∈ cJ.relSet d ↔ (fun i : Fin c.scope.length => t (i.cast hlen)) ∈ c.relSet d) ∧
      (∀ c ∈ K.constraints,
        (∃ cJ ∈ J.constraints, ∃ hlen : c.scope.length = cJ.scope.length,
          (∀ i : Fin cJ.scope.length, ∃ h : cJ.scope[i.val] < J.numVars,
            c.scope[i.val]'(by omega) = (ιJ ⟨cJ.scope[i.val], h⟩).val) ∧
          ∀ t : Fin cJ.scope.length → Fin d,
            t ∈ cJ.relSet d ↔ (fun i : Fin c.scope.length => t (i.cast hlen)) ∈ c.relSet d) ∨
        ∃ y : Fin J.numVars,
          (∀ i : Fin c.scope.length, ∃ h : c.scope[i.val] < K.numVars,
            ∃ v : Fin (T (S y)).numVars, ιT y v = ⟨c.scope[i.val], h⟩) ∧
          ∀ σ : Fin K.numVars → Fin d, (σ ∘ ιT y) ∈ (T (S y)).solutionSet d →
            ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < K.numVars,
              (fun i : Fin c.scope.length => σ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d) ∧
      (∀ {m : ℕ} {w : (Fin m → Fin d) → Fin d},
        J.HasPolymorphism d w → I.HasPolymorphism d w → K.HasPolymorphism d w) := by
  let n := Fintype.card (Σ y : Fin J.numVars, Fin (T (S y)).numVars)
  let e : (Σ y : Fin J.numVars, Fin (T (S y)).numVars) ≃ Fin n := Fintype.equivFin _
  let ιT (y : Fin J.numVars) (v : Fin (T (S y)).numVars) : Fin n := e ⟨y, v⟩
  let ιJ (y : Fin J.numVars) : Fin n := ιT y (u₀ (S y))
  let SK (z : Fin n) : Fin I.numVars := φ (S (e.symm z).1) (e.symm z).2
  let K₀ : MultiSortedCSP :=
    ⟨n, List.ofFn fun z => (T (S (e.symm z).1)).domains.getD (e.symm z).2.val [], []⟩
  have hSKT (y) (v) : SK (ιT y v) = φ (S y) v :=
    congrArg (fun p : Σ y, Fin (T (S y)).numVars => φ (S p.1) p.2) (e.symm_apply_apply ⟨y, v⟩)
  have hSKJ (y) : SK (ιJ y) = S y := (hSKT y (u₀ (S y))).trans (hφ₀ (S y))
  have hinjJ : Function.Injective ιJ := fun _ _ h => congrArg Sigma.fst (e.injective h)
  have hinjT (y) : Function.Injective (ιT y) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
  have hdom₀ (z : Fin K₀.numVars) : K₀.domSet d z.val = I.domSet d (SK z).val := by
    refine (Set.ext fun a => ?_).trans ((hcovT (S (e.symm z).1)).1 (e.symm z).2)
    rw [MultiSortedCSP.mem_domSet_iff_of_lt (List.length_ofFn ▸ z.isLt)]
    simp only [K₀, List.getElem_ofFn, Fin.eta, MultiSortedCSP.domSet, Set.mem_ofPred_eq]
  obtain ⟨hwfJ', h1J', heJ', hwJ', hsolJ', hpolyJ'⟩ :=
    reindexConstraint_props (K₀ := K₀) hwfJ h1J heJ hdom₀ hSKJ hinjJ
  choose csT hwfT' h1T' heT' hwT' hmemT' hrevT' hpolyT' using
    fun (y : Fin J.numVars) (c : {c // c ∈ (T (S y)).constraints}) =>
      exists_expanded_decomp_of_covering_constraint (K₀ := K₀) hdom₀ (hSKT y) h1I
        (hcovT (S y)) c.property
  let K : MultiSortedCSP := ⟨n, K₀.domains, J.constraints.map (reindexConstraint ιJ) ++
    (List.finRange J.numVars).flatMap fun y => (T (S y)).constraints.attach.flatMap (csT y)⟩
  have hsplit {P : MultiConstraint → Prop}
      (hJ : ∀ c ∈ J.constraints.map (reindexConstraint ιJ), P c)
      (hT : ∀ y cT, ∀ c ∈ csT y cT, P c) {c : MultiConstraint} (hc : c ∈ K.constraints) : P c :=
    (List.mem_append.mp hc).elim (hJ c) fun h =>
      let ⟨y, _, hy⟩ := List.mem_flatMap.mp h
      let ⟨cT, _, hc'⟩ := List.mem_flatMap.mp hy
      hT y cT c hc'
  have hJrep {cJ} (hcJ : cJ ∈ J.constraints) :
      ∃ hlen : (reindexConstraint ιJ cJ).scope.length = cJ.scope.length,
        (∀ i : Fin cJ.scope.length, ∃ h : cJ.scope[i.val] < J.numVars,
          (reindexConstraint ιJ cJ).scope[i.val]'(by omega) = (ιJ ⟨cJ.scope[i.val], h⟩).val) ∧
        ∀ t : Fin cJ.scope.length → Fin d, t ∈ cJ.relSet d ↔
          (fun i => t (i.cast hlen)) ∈ (reindexConstraint ιJ cJ).relSet d :=
    ⟨List.length_map _, fun i =>
      let h := (hwfJ.2.2 cJ hcJ).1 _ (List.getElem_mem i.isLt)
      ⟨h, (List.getElem_map _).trans (dite_eq_left h)⟩, mem_relSet_mk_iff (List.length_map _).symm⟩
  refine ⟨K, SK, ιJ, ιT,
    ⟨List.length_ofFn, fun _ hd a ha => ?_, fun _ => hsplit hwfJ' hwfT'⟩,
    ⟨fun _ => hsplit h1J'.1 fun y cT => (h1T' y cT).1,
     fun _ => hsplit h1J'.2 fun y cT => (h1T' y cT).2⟩,
    ⟨hdom₀, fun _ => hsplit heJ'.2 fun y cT => (heT' y cT).2⟩,
    fun hwJ => ⟨hdom₀, fun _ => hsplit (hwJ' hwJ).2 fun y cT => (hwT' y cT).2⟩,
    hSKJ, hSKT, hinjJ, hinjT, fun _ => rfl,
    fun z => ⟨(e.symm z).1, (e.symm z).2, e.apply_symm_apply z⟩,
    fun _ _ _ _ h => by
      rcases Sigma.mk.inj_iff.mp (e.injective h) with ⟨rfl, hv⟩
      exact ⟨rfl, eq_of_heq hv⟩,
    fun σ => ?_, fun D hD τ hτ => ?_,
    fun cJ hcJ => ⟨reindexConstraint ιJ cJ, List.mem_append_left _ (List.mem_map_of_mem hcJ),
      hJrep hcJ⟩,
    fun c hc => (List.mem_append.mp hc).elim
      (fun h =>
        let ⟨cJ, hcJ, eq⟩ := List.mem_map.mp h
        .inl ⟨cJ, hcJ, eq ▸ hJrep hcJ⟩)
      (fun h =>
        let ⟨y, _, hy⟩ := List.mem_flatMap.mp h
        let ⟨cT, _, hc'⟩ := List.mem_flatMap.mp hy
        .inr ⟨y, hmemT' y cT c hc'⟩),
    fun {m w} hpJ hpI => ⟨fun z hz a ha =>
        (hdom₀ ⟨z, hz⟩).symm ▸ hpI.1 _ (SK ⟨z, hz⟩).isLt a (hdom₀ ⟨z, hz⟩ ▸ ha),
      fun _ => hsplit (hpolyJ' hpJ) fun y cT => hpolyT' y cT hpI⟩⟩
  · obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hd
    have hz : (e.symm z).2.val < (T (S (e.symm z).1)).domains.length :=
      (hwfT (S (e.symm z).1)).1.symm ▸ (e.symm z).2.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some] at ha
    exact (hwfT (S (e.symm z).1)).2.1 _ (List.getElem_mem hz) a ha
  · constructor
    · rintro ⟨hdom, hcs⟩
      exact ⟨⟨fun y => (heJ.1 y).symm ▸ hSKJ y ▸ hdom₀ (ιJ y) ▸ hdom (ιJ y),
          (hsolJ' σ).mp fun c hc => hcs c (List.mem_append_left _ hc)⟩,
        fun y => ⟨fun v => ((hcovT (S y)).1 v).symm ▸ hSKT y v ▸ hdom₀ (ιT y v) ▸ hdom (ιT y v),
          fun cT hcT => hrevT' y ⟨cT, hcT⟩ σ fun c hc => hcs c (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨y, List.mem_finRange y,
              List.mem_flatMap.mpr ⟨_, List.mem_attach _ _, hc⟩⟩))⟩⟩
    · rintro ⟨hJ, hT⟩
      exact ⟨fun z => (hdom₀ z).symm ▸ ((hcovT (S (e.symm z).1)).1 (e.symm z).2).symm ▸
          (congrArg σ (e.apply_symm_apply z)).symm ▸ (hT (e.symm z).1).1 (e.symm z).2,
        fun _ => hsplit ((hsolJ' σ).mpr hJ.2) fun y cT c hc => (hmemT' y cT c hc).2 σ (hT y)⟩
  · choose ρ hρsol hρ0 hρD using (fun y =>
      let ⟨hwfR, hdomR, _, h1R, hlocR, hacycR, hpullR, _⟩ :=
        restrictAllDoms_covering_spec (hwfT (S y)) hwfI h1I (hcovT (S y)) hD
      let ⟨_, hglob, _⟩ :=
        MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfR h1R hlocR (hacycR (hacycT (S y)))
      let ⟨r, hr, hru⟩ := hglob (u₀ (S y)) (τ y) ((hdomR _).symm ▸ (hφ₀ (S y)).symm ▸ hτ y)
      ⟨r, (hpullR r hr).1, hru, (hpullR r hr).2⟩ :
      ∀ y, ∃ r ∈ (T (S y)).solutionSet d, r (u₀ (S y)) = τ y ∧ ∀ v, r v ∈ D (φ (S y) v))
    let σ (z : Fin n) : Fin d := ρ (e.symm z).1 (e.symm z).2
    have hσT (y) (v) : σ (ιT y v) = ρ y v :=
      congrArg (fun p : Σ y, Fin (T (S y)).numVars => ρ p.1 p.2) (e.symm_apply_apply ⟨y, v⟩)
    exact ⟨σ, funext fun y => (hσT y _).trans (hρ0 y),
      fun y => (show σ ∘ ιT y = ρ y from funext (hσT y)) ▸ hρsol y,
      fun z => hρD (e.symm z).1 (e.symm z).2⟩

/-- Finite disjoint union of `r` expanded coverings `(J_i, S_i)` of `I`. -/
theorem exists_disjointUnion_expanded {d r : ℕ} {I : MultiSortedCSP}
    (J : Fin r → MultiSortedCSP) (S : ∀ i, Fin (J i).numVars → Fin I.numVars)
    (hwfJ : ∀ i, (J i).WellFormed d) (h1J : ∀ i, (J i).Is1Consistent d)
    (heJ : ∀ i, IsExpandedCovering d (J i) I (S i)) :
    ∃ (K : MultiSortedCSP) (SK : Fin K.numVars → Fin I.numVars)
      (ι : ∀ i : Fin r, Fin (J i).numVars → Fin K.numVars),
      K.WellFormed d ∧ K.Is1Consistent d ∧ IsExpandedCovering d K I SK ∧
      (∀ i v, SK (ι i v) = S i v) ∧
      (∀ i, Function.Injective (ι i)) ∧
      (∀ i₁ i₂ v₁ v₂, ι i₁ v₁ = ι i₂ v₂ → i₁ = i₂) ∧
      (∀ z : Fin K.numVars, ∃ i v, ι i v = z) ∧
      (∀ σ : Fin K.numVars → Fin d,
        σ ∈ K.solutionSet d ↔ ∀ i, (σ ∘ ι i) ∈ (J i).solutionSet d) ∧
      (∀ f : ∀ i, Fin (J i).numVars → Fin d,
        (∀ i, f i ∈ (J i).solutionSet d) →
          ∃ σ ∈ K.solutionSet d, ∀ i, σ ∘ ι i = f i) ∧
      (∀ i cJ, cJ ∈ (J i).constraints →
        ∃ c ∈ K.constraints, ∃ hlen : c.scope.length = cJ.scope.length,
          (∀ j : Fin cJ.scope.length, ∃ h : cJ.scope[j.val] < (J i).numVars,
            c.scope[j.val]'(by omega) = (ι i ⟨cJ.scope[j.val], h⟩).val) ∧
          ∀ t : Fin cJ.scope.length → Fin d,
            t ∈ cJ.relSet d ↔ (fun j : Fin c.scope.length => t (j.cast hlen)) ∈ c.relSet d) ∧
      (∀ c ∈ K.constraints, ∃ (i : Fin r) (cJ : MultiConstraint), cJ ∈ (J i).constraints ∧
        ∃ hlen : c.scope.length = cJ.scope.length,
          (∀ j : Fin cJ.scope.length, ∃ h : cJ.scope[j.val] < (J i).numVars,
            c.scope[j.val]'(by omega) = (ι i ⟨cJ.scope[j.val], h⟩).val) ∧
          ∀ t : Fin cJ.scope.length → Fin d,
            t ∈ cJ.relSet d ↔ (fun j : Fin c.scope.length => t (j.cast hlen)) ∈ c.relSet d) ∧
      (∀ {m : ℕ} {w : (Fin m → Fin d) → Fin d},
        (∀ i, (J i).HasPolymorphism d w) → K.HasPolymorphism d w) := by
  let n := Fintype.card (Σ i : Fin r, Fin (J i).numVars)
  let e : (Σ i : Fin r, Fin (J i).numVars) ≃ Fin n := Fintype.equivFin _
  let ι (i : Fin r) (v : Fin (J i).numVars) : Fin n := e ⟨i, v⟩
  let K₀ : MultiSortedCSP :=
    ⟨n, List.ofFn fun z => (J (e.symm z).1).domains.getD (e.symm z).2.val [], []⟩
  let K : MultiSortedCSP :=
    ⟨n, K₀.domains,
      (List.finRange r).flatMap fun i => (J i).constraints.map (reindexConstraint (ι i))⟩
  let SK (z : Fin n) : Fin I.numVars := S (e.symm z).1 (e.symm z).2
  have hSK (i) (v) : SK (ι i v) = S i v := congrArg (fun p => S p.1 p.2) (e.symm_apply_apply ⟨i, v⟩)
  have hinj (i) : Function.Injective (ι i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
  have hdom_z (z : Fin n) : K₀.domSet d z.val = (J (e.symm z).1).domSet d (e.symm z).2.val := by
    ext a
    rw [MultiSortedCSP.mem_domSet_iff_of_lt (List.length_ofFn ▸ z.isLt)]
    simp only [K₀, List.getElem_ofFn, Fin.eta, MultiSortedCSP.domSet, Set.mem_ofPred_eq]
  have hdom₀ (z : Fin K₀.numVars) : K₀.domSet d z.val = I.domSet d (SK z).val :=
    (hdom_z z).trans ((heJ (e.symm z).1).1 (e.symm z).2)
  have hdom (i) (v : Fin (J i).numVars) : K.domSet d (ι i v).val = (J i).domSet d v.val :=
    (hdom₀ (ι i v)).trans ((congrArg (I.domSet d ·.val) (hSK i v)).trans ((heJ i).1 v).symm)
  have hprops (i : Fin r) :=
    reindexConstraint_props (K₀ := K₀) (hwfJ i) (h1J i) (heJ i) hdom₀ (hSK i) (hinj i)
  have hmem_cs {c : MultiConstraint} :
      c ∈ K.constraints ↔ ∃ i, c ∈ (J i).constraints.map (reindexConstraint (ι i)) := by
    simp only [K, List.mem_flatMap, List.mem_finRange, true_and]
  have hrep {i cJ} (hcJ : cJ ∈ (J i).constraints) :
      ∃ hlen : (reindexConstraint (ι i) cJ).scope.length = cJ.scope.length,
        (∀ j : Fin cJ.scope.length, ∃ h : cJ.scope[j.val] < (J i).numVars,
          (reindexConstraint (ι i) cJ).scope[j.val]'(by omega) = (ι i ⟨cJ.scope[j.val], h⟩).val) ∧
        ∀ t : Fin cJ.scope.length → Fin d, t ∈ cJ.relSet d ↔
          (fun j => t (j.cast hlen)) ∈ (reindexConstraint (ι i) cJ).relSet d :=
    ⟨List.length_map _, fun j =>
      let h := ((hwfJ i).2.2 cJ hcJ).1 _ (List.getElem_mem j.isLt)
      ⟨h, (List.getElem_map _).trans (dite_eq_left h)⟩, mem_relSet_mk_iff (List.length_map _).symm⟩
  have hsol_iff (σ : Fin n → Fin d) :
      σ ∈ K.solutionSet d ↔ ∀ i, (σ ∘ ι i) ∈ (J i).solutionSet d :=
    ⟨fun ⟨hsd, hsc⟩ i => ⟨fun v => hdom i v ▸ hsd (ι i v),
        ((hprops i).2.2.2.2.1 σ).mp fun c hc => hsc c (hmem_cs.mpr ⟨i, hc⟩)⟩,
      fun hall => ⟨fun z => hdom_z z ▸ (congrArg σ (e.apply_symm_apply z)).symm ▸ (hall _).1 _,
        fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc
          ((hprops i).2.2.2.2.1 σ).mpr (hall i).2 c hci⟩⟩
  refine ⟨K, SK, ι,
    ⟨List.length_ofFn, fun _ hmem v hv => by
        obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hmem
        have hz : (e.symm z).2.val < (J (e.symm z).1).domains.length :=
          (hwfJ (e.symm z).1).1.symm ▸ (e.symm z).2.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some] at hv
        exact (hwfJ (e.symm z).1).2.1 _ (List.getElem_mem hz) v hv,
      fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc; (hprops i).1 c hci⟩,
    ⟨fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc; (hprops i).2.1.1 c hci,
     fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc; (hprops i).2.1.2 c hci⟩,
    ⟨hdom₀, fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc; (hprops i).2.2.1.2 c hci⟩,
    hSK, hinj, fun _ _ _ _ h => congrArg Sigma.fst (e.injective h),
    fun z => ⟨(e.symm z).1, (e.symm z).2, e.apply_symm_apply z⟩, hsol_iff,
    fun f hf => let σ (z : Fin n) := f (e.symm z).1 (e.symm z).2
      have hcomp (i) : σ ∘ ι i = f i := funext fun v =>
        congrArg (fun p : Σ i : Fin r, Fin (J i).numVars => f p.1 p.2) (e.symm_apply_apply ⟨i, v⟩)
      ⟨σ, (hsol_iff σ).mpr fun i => (hcomp i).symm ▸ hf i, hcomp⟩,
    fun i cJ hcJ => ⟨reindexConstraint (ι i) cJ, hmem_cs.mpr ⟨i, List.mem_map_of_mem hcJ⟩,
      hrep hcJ⟩,
    fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc
      let ⟨cJ, hcJ, eq⟩ := List.mem_map.mp hci; ⟨i, cJ, hcJ, eq ▸ hrep hcJ⟩,
    fun hpoly => ⟨fun x hx a ha =>
        (hdom_z ⟨x, hx⟩).symm ▸ (hpoly _).1 _ (e.symm ⟨x, hx⟩).2.isLt a (hdom_z ⟨x, hx⟩ ▸ ha),
      fun c hc => let ⟨i, hci⟩ := hmem_cs.mp hc; (hprops i).2.2.2.2.2 (hpoly i) c hci⟩⟩

/-- Add binary reflexivity-preserving congruence constraints `σ(z₁, z₂)` between all pairs of
variables in an expanded covering `(J, S)` projecting to `z : Fin I.numVars` (forming `Δ(J)`). -/
theorem exists_delta_expanded {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfJ : J.WellFormed d) (h1J : J.Is1Consistent d)
    (heJ : IsExpandedCovering d J I S)
    (hpolyI : I.HasPolymorphism d w) (hpolyJ : J.HasPolymorphism d w)
    (z : Fin I.numVars) {σ : SetRel (I.domSet d z.val) (I.domSet d z.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpolyI z).IsCong σ) :
    ∃ cs : List MultiConstraint,
      let K : MultiSortedCSP := ⟨J.numVars, J.domains, J.constraints ++ cs⟩
      K.WellFormed d ∧ K.Is1Consistent d ∧ K.HasPolymorphism d w ∧
      IsExpandedCovering d K I S ∧
      (∀ c ∈ cs, ∀ τ : Fin J.numVars → Fin d,
        (∀ x : Fin J.numVars, τ x ∈ J.domSet d x.val) →
        (∀ z₁ z₂ : Fin J.numVars, S z₁ = z → S z₂ = z →
          ∀ (h₁ : τ z₁ ∈ I.domSet d z.val) (h₂ : τ z₂ ∈ I.domSet d z.val),
            (⟨τ z₁, h₁⟩, ⟨τ z₂, h₂⟩) ∈ σ) →
        ∃ hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
          (fun i : Fin c.scope.length => τ ⟨c.scope[i.val], hsc i⟩) ∈ c.relSet d) ∧
      ∀ τ : Fin J.numVars → Fin d,
        τ ∈ K.solutionSet d ↔
          τ ∈ J.solutionSet d ∧ ∀ z₁ z₂ : Fin J.numVars, S z₁ = z → S z₂ = z →
            ∀ (h₁ : τ z₁ ∈ I.domSet d z.val) (h₂ : τ z₂ ∈ I.domSet d z.val),
              (⟨τ z₁, h₁⟩, ⟨τ z₂, h₂⟩) ∈ σ := by
  classical
  let P := {p : Fin J.numVars × Fin J.numVars // S p.1 = z ∧ S p.2 = z ∧ p.1 ≠ p.2}
  let sc (p : P) : List ℕ := [p.val.1.val, p.val.2.val]
  have hsc (p : P) : ∀ i : Fin (sc p).length, (sc p)[i.val] < J.numVars :=
    fun | ⟨0, _⟩ => p.val.1.isLt | ⟨1, _⟩ => p.val.2.isLt
  have hdom (p : P) : ∀ i : Fin (sc p).length, J.domSet d (sc p)[i.val] = I.domSet d z.val := fun
    | ⟨0, _⟩ => (heJ.1 p.val.1).trans (by rw [p.property.1])
    | ⟨1, _⟩ => (heJ.1 p.val.2).trans (by rw [p.property.2.1])
  let R (p : P) : Set (∀ i : Fin (sc p).length, J.domSet d (sc p)[i.val]) := {t |
    (⟨(t 0).val, (hdom p 0).subset (t 0).property⟩,
      ⟨(t 1).val, (hdom p 1).subset (t 1).property⟩) ∈ σ}
  let mkC (p : P) : MultiConstraint := materializeConstraint d J (sc p) (R p)
  have hwfC (p : P) : (mkC p).WellFormed d J.numVars :=
    (materializeConstraint_spec (R p)).2.2
      (List.forall_mem_cons.mpr ⟨p.val.1.isLt, List.forall_mem_singleton.mpr p.val.2.isLt⟩)
  have hrelC (p : P) (t : Fin (sc p).length → Fin d) :
      t ∈ (mkC p).relSet d ↔
        ∃ ht : ∀ i, t i ∈ J.domSet d (sc p)[i.val], (fun i => ⟨t i, ht i⟩) ∈ R p :=
    (materializeConstraint_spec (R p)).1 t
  let cs : List MultiConstraint := (Finset.univ : Finset P).toList.map mkC
  have hall {Q : MultiConstraint → Prop} (hJ : ∀ c ∈ J.constraints, Q c)
      (hC : ∀ p : P, Q (mkC p)) : ∀ c ∈ J.constraints ++ cs, Q c := fun c hc =>
    (List.mem_append.mp hc).elim (hJ c) fun h =>
      let ⟨p, _, hp⟩ := List.mem_map.mp h
      hp ▸ hC p
  have hrefl (p : P) {a : Fin d} (ha : a ∈ I.domSet d z.val) :
      (fun _ : Fin (sc p).length => a) ∈ (mkC p).relSet d :=
    (hrelC p _).mpr ⟨fun i => (hdom p i).symm.subset ha, hσ.1.refl ⟨a, ha⟩⟩
  have hsat c (hc : c ∈ cs) (τ : Fin J.numVars → Fin d) (hτd : ∀ x, τ x ∈ J.domSet d x.val)
      (hτσ : ∀ z₁ z₂, S z₁ = z → S z₂ = z → ∀ (h₁ : τ z₁ ∈ I.domSet d z.val)
        (h₂ : τ z₂ ∈ I.domSet d z.val), (⟨τ z₁, h₁⟩, ⟨τ z₂, h₂⟩) ∈ σ) :
      ∃ h : ∀ i : Fin c.scope.length, c.scope[i.val] < J.numVars,
        (fun i => τ ⟨c.scope[i.val], h i⟩) ∈ c.relSet d :=
    let ⟨p, _, hp⟩ := List.mem_map.mp hc
    hp ▸ ⟨hsc p, (hrelC p _).mpr
      ⟨fun i => hτd _, hτσ p.val.1 p.val.2 p.property.1 p.property.2.1 _ _⟩⟩
  refine ⟨cs, ⟨hwfJ.1, hwfJ.2.1, hall hwfJ.2.2 hwfC⟩,
    ⟨hall h1J.1 fun p t ht => ⟨((hrelC p t).mp ht).1, fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | rfl | exact absurd (Fin.ext hij) p.property.2.2
        | exact absurd (Fin.ext hij.symm) p.property.2.2⟩,
     hall h1J.2 fun p i a ha => ⟨fun _ => a, hrefl p ((hdom p i).subset ha), rfl⟩⟩,
    ⟨hpolyJ.1, hall hpolyJ.2 fun p t ht => by
      choose htd hσk using fun k => (hrelC p (t k)).mp (ht k)
      exact (hrelC p _).mpr ⟨fun i => hpolyJ.1 _ (hsc p i) _ fun k => htd k i,
        hσ.2.op_mem (wnuOp m) (fun k => (⟨_, _⟩, ⟨_, _⟩)) hσk⟩⟩,
    ⟨heJ.1, hall heJ.2 fun p => Or.inr ⟨hsc p, z,
      fun | ⟨0, _⟩ => p.property.1 | ⟨1, _⟩ => p.property.2.1, fun _ ha => hrefl p ha⟩⟩,
    hsat, fun τ => ⟨fun hτ => ⟨⟨hτ.1, fun c hc => hτ.2 c (List.mem_append_left _ hc)⟩,
      fun z₁ z₂ h1 h2 hz1 hz2 => by
        by_cases heq : z₁ = z₂
        · subst z₂
          exact hσ.1.refl ⟨τ z₁, hz1⟩
        · let p : P := ⟨(z₁, z₂), h1, h2, heq⟩
          obtain ⟨_, ht⟩ := hτ.2 (mkC p) (List.mem_append_right _
            (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ p))))
          exact ((hrelC p _).mp ht).2⟩,
      fun ⟨hτJ, hτσ⟩ => ⟨hτJ.1, fun c hc =>
        (List.mem_append.mp hc).elim (hτJ.2 c) fun h => hsat c h τ hτJ.1 hτσ⟩⟩⟩

/-- Every well-formed constraint weakening with duplicate-free scopes is an expanded covering. -/
theorem IsExpandedCovering.of_isWeakeningOf {d : ℕ} {J I : MultiSortedCSP}
    (hwfJ : J.WellFormed d) (hweak : J.IsWeakeningOf d I)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup) :
    IsExpandedCovering d J I (Fin.cast hweak.1) := by
  refine ⟨fun v => by simp only [MultiSortedCSP.domSet, hweak.2.1, Fin.val_cast], fun c hc => ?_⟩
  obtain ⟨c₀, hc₀, idx, hidx, hrel⟩ := hweak.2.2 c hc
  exact Or.inl ⟨fun i => (hwfJ.2.2 c hc).1 _ (List.getElem_mem i.isLt),
    fun i j hij => List.nodup_iff_injective_getElem.mp (hnd c hc) (congrArg Fin.val hij),
    c₀, hc₀, idx, hidx, hrel⟩

/-- Finite-set box telescoping: if `S` intersects the box `E₀`, is disjoint from `E_r`, and `E₀`
agrees with `E_r` outside a finite set `Z`, then there exist `A ⊆ Z` and `z ∈ Z \ A` such that
with `E v := if v ∈ A then E_r v else E₀ v`, `S` intersects the box `E` and is disjoint from the
single-coordinate tightened box `Function.update E z (E_r z)`. -/
theorem exists_single_var_box_step {ι α : Type*} [DecidableEq ι]
    {S : Set (ι → α)} {E₀ E_r : ι → Set α} (Z : Finset ι)
    (hagree : ∀ v, v ∉ Z → E₀ v = E_r v)
    (hsat : (S ∩ {τ | ∀ v, τ v ∈ E₀ v}).Nonempty)
    (hunsat : S ∩ {τ | ∀ v, τ v ∈ E_r v} = ∅) :
    ∃ A ⊆ Z,
      let E : ι → Set α := fun v => if v ∈ A then E_r v else E₀ v
      (S ∩ {τ | ∀ v, τ v ∈ E v}).Nonempty ∧
      ∃ z ∈ Z \ A, S ∩ {τ | ∀ v, τ v ∈ Function.update E z (E_r z) v} = ∅ := by
  let Dbox (A : Finset ι) (v : ι) : Set α := if v ∈ A then E_r v else E₀ v
  have hZ : S ∩ {τ | ∀ v, τ v ∈ Dbox Z v} = ∅ := by
    convert hunsat using 2
    ext τ
    exact forall_congr' fun v => by
      by_cases hv : v ∈ Z
      · simp only [Dbox, hv, ↓reduceIte]
      · simp only [Dbox, hv, ↓reduceIte, hagree v hv]
  have go : ∀ B ⊆ Z, S ∩ {τ | ∀ v, τ v ∈ Dbox B v} = ∅ →
      ∃ A ⊆ Z, (S ∩ {τ | ∀ v, τ v ∈ Dbox A v}).Nonempty ∧
        ∃ z ∈ Z \ A, S ∩ {τ | ∀ v, τ v ∈ Dbox (insert z A) v} = ∅ := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _ he
      have h0 : S ∩ {τ | ∀ v, τ v ∈ Dbox ∅ v} = S ∩ {τ | ∀ v, τ v ∈ E₀ v} := by
        simp only [Dbox, Finset.notMem_empty, ↓reduceIte]
      exact (hsat.ne_empty (h0.symm.trans he)).elim
    | insert z B hzB ih =>
      intro hBZ huns
      by_cases hs : (S ∩ {τ | ∀ v, τ v ∈ Dbox B v}).Nonempty
      · exact ⟨B, (Finset.subset_insert z B).trans hBZ, hs, z,
          Finset.mem_sdiff.mpr ⟨hBZ (Finset.mem_insert_self z B), hzB⟩, huns⟩
      · exact ih ((Finset.subset_insert z B).trans hBZ) (Set.not_nonempty_iff_eq_empty.mp hs)
  obtain ⟨A, hAZ, hAsat, z, hz, hAuns⟩ := go Z Finset.Subset.rfl hZ
  refine ⟨A, hAZ, hAsat, z, hz, ?_⟩
  convert hAuns using 2
  ext τ
  exact forall_congr' fun v => by
    by_cases hv : v = z
    · subst hv
      rw [Function.update_self]
      simp only [Dbox, Finset.mem_insert_self, ↓reduceIte]
    · rw [Function.update_of_ne hv]
      simp only [Dbox, Finset.mem_insert, hv, false_or]

/-- Extending any single tree solution `τy` in an acyclic 1-consistent tree attachment
(`exists_bot_attachment`) to a global solution of `K`, assuming `J` has a subdirect solution
set. -/
theorem bot_attachment_extend_tree_sol {d : ℕ} {I J K : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars}
    {T : Fin I.numVars → MultiSortedCSP}
    {φ : ∀ x, Fin (T x).numVars → Fin I.numVars}
    {u₀ : ∀ x, Fin (T x).numVars}
    {ιJ : Fin J.numVars → Fin K.numVars}
    {ιT : ∀ y : Fin J.numVars, Fin (T (S y)).numVars → Fin K.numVars}
    (heJ_dom : ∀ y : Fin J.numVars, J.domSet d y.val = I.domSet d (S y).val)
    (hφ₀ : ∀ x, φ x (u₀ x) = x)
    (hwfT : ∀ x, (T x).WellFormed d) (h1T : ∀ x, (T x).Is1Consistent d)
    (hTloc : ∀ x, (T x).isLocallyNonempty = true)
    (hacycT : ∀ x, (T x).incidenceGraph.IsAcyclic)
    (hcovT : ∀ x, (T x).IsCovering d I (φ x))
    (hιJ : ∀ y, ιJ y = ιT y (u₀ (S y)))
    (hcover : ∀ z : Fin K.numVars, ∃ y : Fin J.numVars, ∃ v : Fin (T (S y)).numVars, ιT y v = z)
    (hdisj : ∀ y₁ y₂ v₁ v₂, ιT y₁ v₁ = ιT y₂ v₂ → ∃ hy : y₁ = y₂, hy ▸ v₁ = v₂)
    (hsolK : ∀ σ : Fin K.numVars → Fin d,
      (σ ∘ ιJ) ∈ J.solutionSet d → (∀ y, (σ ∘ ιT y) ∈ (T (S y)).solutionSet d) →
      σ ∈ K.solutionSet d)
    (hsdJ : IsSubdirectSolutionSet d J)
    (y : Fin J.numVars) {τy : Fin (T (S y)).numVars → Fin d}
    (hτy : τy ∈ (T (S y)).solutionSet d) :
    ∃ τ ∈ K.solutionSet d, τ ∘ ιT y = τy := by
  classical
  have hroot_mem : τy (u₀ (S y)) ∈ J.domSet d y.val :=
    (heJ_dom y).symm.subset ((congrArg (I.domSet d ·.val) (hφ₀ (S y))).subset
      (((hcovT (S y)).1 (u₀ (S y))).subset (hτy.1 (u₀ (S y)))))
  obtain ⟨ρ, hρ, hρy⟩ := hsdJ y ⟨τy (u₀ (S y)), hroot_mem⟩
  have hτ' : ∀ y' : Fin J.numVars,
      ∃ r ∈ (T (S y')).solutionSet d, r (u₀ (S y')) = ρ y' ∧
        ∀ hy : y' = y, ∀ v : Fin (T (S y')).numVars, r v = τy (hy ▸ v) :=
    fun y' => (eq_or_ne y' y).elim (fun hy => by
        subst hy
        exact ⟨τy, hτy, hρy.symm, fun _ _ => rfl⟩) fun hne => by
      have hmem_ρ : ρ y' ∈ (T (S y')).domSet d (u₀ (S y')).val :=
        ((hcovT (S y')).1 (u₀ (S y'))).symm.subset
          ((congrArg (I.domSet d ·.val) (hφ₀ (S y'))).symm.subset ((heJ_dom y').subset (hρ.1 y')))
      obtain ⟨r, hr, hru⟩ := (MultiSortedCSP.acyclic_is1Consistent_spec d _ (hwfT _) (h1T _)
        (hTloc _) (hacycT _)).2.1 (u₀ (S y')) (ρ y') hmem_ρ
      exact ⟨r, hr, hru, fun h => (hne h).elim⟩
  choose r hrsol hru hrv using hτ'
  have hreq {y₁ y₂ : Fin J.numVars} {v₁ : Fin (T (S y₁)).numVars} {v₂ : Fin (T (S y₂)).numVars}
      (hy : y₁ = y₂) (hv : hy ▸ v₁ = v₂) : r y₁ v₁ = r y₂ v₂ := by
    subst hy; subst hv; rfl
  let τ (z : Fin K.numVars) : Fin d := r (hcover z).choose (hcover z).choose_spec.choose
  have hτT (y') (v') : τ (ιT y' v') = r y' v' := by
    obtain ⟨hy, hv⟩ := hdisj _ _ _ _ (hcover (ιT y' v')).choose_spec.choose_spec
    exact hreq hy hv
  refine ⟨τ, hsolK τ
    ((show τ ∘ ιJ = ρ from funext fun y' => by
        rw [Function.comp_apply, hιJ]
        exact (hτT y' _).trans (hru y')) ▸ hρ)
    (fun y' => (show τ ∘ ιT y' = r y' from funext (hτT y')) ▸ hrsol y'),
    funext fun v => (hτT y v).trans (hrv y rfl v)⟩

/-- Any acyclic 1-consistent tree attachment (`exists_bot_attachment`) over a subdirect instance
`J` has a subdirect solution set. -/
theorem bot_attachment_isSubdirect {d : ℕ} {I J K : MultiSortedCSP}
    {S : Fin J.numVars → Fin I.numVars} {SK : Fin K.numVars → Fin I.numVars}
    {T : Fin I.numVars → MultiSortedCSP}
    {φ : ∀ x, Fin (T x).numVars → Fin I.numVars}
    {u₀ : ∀ x, Fin (T x).numVars}
    {ιJ : Fin J.numVars → Fin K.numVars}
    {ιT : ∀ y : Fin J.numVars, Fin (T (S y)).numVars → Fin K.numVars}
    (heJ_dom : ∀ y : Fin J.numVars, J.domSet d y.val = I.domSet d (S y).val)
    (hdomK : ∀ z : Fin K.numVars, K.domSet d z.val = I.domSet d (SK z).val)
    (hSKT : ∀ y v, SK (ιT y v) = φ (S y) v)
    (hφ₀ : ∀ x, φ x (u₀ x) = x)
    (hwfT : ∀ x, (T x).WellFormed d) (h1T : ∀ x, (T x).Is1Consistent d)
    (hTloc : ∀ x, (T x).isLocallyNonempty = true)
    (hacycT : ∀ x, (T x).incidenceGraph.IsAcyclic)
    (hcovT : ∀ x, (T x).IsCovering d I (φ x))
    (hιJ : ∀ y, ιJ y = ιT y (u₀ (S y)))
    (hcover : ∀ z : Fin K.numVars, ∃ y : Fin J.numVars, ∃ v : Fin (T (S y)).numVars, ιT y v = z)
    (hdisj : ∀ y₁ y₂ v₁ v₂, ιT y₁ v₁ = ιT y₂ v₂ → ∃ hy : y₁ = y₂, hy ▸ v₁ = v₂)
    (hsolK : ∀ σ : Fin K.numVars → Fin d,
      (σ ∘ ιJ) ∈ J.solutionSet d → (∀ y, (σ ∘ ιT y) ∈ (T (S y)).solutionSet d) →
      σ ∈ K.solutionSet d)
    (hsdJ : IsSubdirectSolutionSet d J) :
    IsSubdirectSolutionSet d K := fun z a => by
  obtain ⟨y, v, rfl⟩ := hcover z
  obtain ⟨τy, hτy, hτyv⟩ := (MultiSortedCSP.acyclic_is1Consistent_spec d _ (hwfT _) (h1T _)
    (hTloc _) (hacycT _)).2.1 v a.val
    (((hcovT _).1 v).symm.subset (hSKT y v ▸ (hdomK (ιT y v)).subset a.property))
  obtain ⟨τ, hτ, hτeq⟩ := bot_attachment_extend_tree_sol heJ_dom hφ₀ hwfT h1T hTloc hacycT hcovT
    hιJ hcover hdisj hsolK hsdJ y hτy
  exact ⟨τ, hτ, (congrFun hτeq v).trans hτyv⟩

end

end Cslib.Complexity.FinCSP
