/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.Covers
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import CslibFrontier.Logics.Polymorphism.Rectangularity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.LinearHyperplane
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.MainInduction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.PCSoundness
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Logics.Polymorphism.CriticalDichotomy
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Soundness of Nonlinear and Linear Domain Reductions for Multi-Sorted Finite-Domain CSPs

This module establishes soundness of the four reduction types (binary absorbing subalgebras,
central subuniverses, polynomially complete quotients, and minimal prime-linear hyperplanes),
additive-group projection preservation, weakening monotonicity of all-covers solutions, and affine
frame recovery for cycle-consistent, semantically irreducible multi-sorted finite-domain CSP
instances (`MultiSortedCSP`) invariant under a special weak near-unanimity (WNU) polymorphism:

1. **Nonlinear reduction soundness** (`MultiSortedCSP.soundness_binAbs_or_center`,
   `MultiSortedCSP.soundness_pc_quotient`): on a well-formed, cycle-consistent, irreducible
   special-WNU instance `I`, restricting a variable `x₀` to any nonempty binary absorbing
   subalgebra or central subuniverse preserves satisfiability; when the domain algebra at `x₀` is
   also binary-absorption-free and central-free, restricting `x₀` to any equivalence class of a
   polynomially complete congruence quotient preserves satisfiability.
2. **Linear hyperplane soundness** (`MultiSortedCSP.soundness_linear_hyperplane`): on a
   well-formed, cycle-consistent, irreducible, active-linked, binary-absorption-free special-WNU
   instance `I` whose all-covers solution set is subdirect and which is crucial for every missed
   linear fibre `U a`, the set of feasible linear fibres `{a | (I.solutionSet d ∩ U a).Nonempty}`
   is empty, universal, or a single-prime codimension-1 affine hyperplane (`IsEmptyFullOrCodimOne`).
3. **Additive-group projection preservation** (`MultiSortedCSP.proj_preserved_of_binAbs_or_center`,
   `MultiSortedCSP.proj_preserved_of_pc_quotient`): any `wnuOp m`-to-sum homomorphism `ψ` from
   domain-valid assignments into an arbitrary `AddCommGroup β` preserves its value on solutions
   under both binary-absorbing/central and PC-quotient reductions.
4. **All-covers weakening monotonicity and affine frame recovery**
   (`MultiSortedCSP.allCoversSolutionSet_subset_of_isWeakeningOf`, `affineFrame_eq_univ_iff`,
   `IsEmptyFullOrCodimOne.nonempty_iff_exists_single`):
   duplicate-free constraint weakenings pull back `allCoversSolutionSet`, universality of a
   `zmodSumWNUAlg` product subalgebra is equivalent to containing `0` and every standard basis
   vector `Pi.single r 1`, and any shifted `IsEmptyFullOrCodimOne` set avoiding `0` is nonempty
   iff it hits some nonzero coordinate-axis vector `Pi.single r c`.

## Scope and limitations

Independent formalization building on upstream CSP and polymorphism modules via global strong
subalgebras, expanded coverings, and congruence bridges; background algebraic CSP and
universal-algebra notions follow [Barto and Kozik][BartoKozik2012],
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981]. Does not include the executable top-level
polynomial-time dichotomy solver loop.

## Main definitions

Re-exported via `public import` of `Soundness.Covers`:
* `MultiConstraint.scopeAlg`, `MultiConstraint.uniqueCover`,
  `MultiSortedCSP.allCoversSolutionSet`, `MultiSortedCSP.IsActiveLinked`, `IsEmptyFullOrCodimOne`.

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.soundness_binAbs_or_center`: soundness of binary-absorbing
  and central subdomain reductions.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.soundness_pc_quotient`: soundness of polynomially complete
  congruence-quotient reductions at a binary-absorption-free, central-free variable.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.soundness_linear_hyperplane`: empty, universal, or
  single-prime codimension-1 affine hyperplane characterization of feasible minimal-linear fibres.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.proj_preserved_of_binAbs_or_center`: additive-group
  projection preservation under binary-absorbing or central reductions.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.proj_preserved_of_pc_quotient`: additive-group projection
  preservation under polynomially complete congruence-quotient reductions.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.allCoversSolutionSet_subset_of_isWeakeningOf`:
  duplicate-free constraint weakenings pull back `allCoversSolutionSet`.
* `Cslib.Complexity.FinCSP.affineFrame_eq_univ_iff`: universality of a `zmodSumWNUAlg` product
  subalgebra via the origin and standard basis vectors `Pi.single r 1`.
* `Cslib.Complexity.FinCSP.IsEmptyFullOrCodimOne.nonempty_iff_exists_single`: coordinate-axis
  nonemptiness characterization for shifted `IsEmptyFullOrCodimOne` sets avoiding `0`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.ForMathlib.AddSubgroup

/-- Local cover monotonicity: if `idx : Fin c.scope.length → Fin c₀.scope.length` is injective
(from `c.scope.Nodup`), maps scopes compatibly, and pulls back `c₀.domRelSet d I` into
`c.domRelSet d J` while domains agree and are witnessed nonempty by `hdom_ne`, then the restriction
homomorphism sends `c₀`'s unique cover into `c`'s unique cover. -/
private theorem uniqueCover_preimage_subset {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpolyI : I.HasPolymorphism d w) (hpolyJ : J.HasPolymorphism d w)
    (hdomEq : J.domains = I.domains)
    {c : MultiConstraint} {c₀ : MultiConstraint}
    (hc : ∀ x ∈ c.scope, x < J.numVars) (hc₀ : ∀ x ∈ c₀.scope, x < I.numVars)
    (hnd : c.scope.Nodup)
    (idx : Fin c.scope.length → Fin c₀.scope.length)
    (hidx_sc : ∀ i : Fin c.scope.length, c₀.scope[(idx i).val] = c.scope[i.val])
    (hidx_rel : ∀ t : Fin c₀.scope.length → Fin d, t ∈ c₀.relSet d → (t ∘ idx) ∈ c.relSet d)
    (hdom_ne : ∀ j : Fin c₀.scope.length, (I.domSet d c₀.scope[j.val]).Nonempty) :
    let F : (∀ j : Fin c₀.scope.length, I.domSet d c₀.scope[j.val]) →
        (∀ i : Fin c.scope.length, J.domSet d c.scope[i.val]) :=
      fun u i => ⟨(u (idx i)).val, by
        have h : (u (idx i)).val ∈ I.domSet d c₀.scope[(idx i).val] := (u (idx i)).property
        have h1 : (u (idx i)).val ∈ I.domSet d c.scope[i.val] := hidx_sc i ▸ h
        simpa only [MultiSortedCSP.domSet, hdomEq] using h1⟩
    ∀ u ∈ c₀.uniqueCover d I w hw_idem hpolyI hc₀,
      F u ∈ c.uniqueCover d J w hw_idem hpolyJ hc := by
  classical
  intro F u hu R ⟨hRsub, hRstrict⟩
  have hidx_inj : Function.Injective idx := fun i₁ i₂ heq => Fin.ext <|
    hnd.getElem_inj_iff.mp <| (hidx_sc i₁).symm.trans
      ((congrArg (fun j : Fin c₀.scope.length => c₀.scope[j.val]) heq).trans (hidx_sc i₂))
  have hF_surj : Function.Surjective F := fun v => by
    let u₀ : ∀ j : Fin c₀.scope.length, I.domSet d c₀.scope[j.val] := fun j =>
      if h : ∃ i : Fin c.scope.length, idx i = j then
        ⟨(v h.choose).val, by
          have hv : (v h.choose).val ∈ J.domSet d c.scope[h.choose.val] := (v h.choose).property
          have hvI : (v h.choose).val ∈ I.domSet d c.scope[h.choose.val] := by
            simpa only [MultiSortedCSP.domSet, hdomEq] using hv
          have hv0 : (v h.choose).val ∈ I.domSet d c₀.scope[(idx h.choose).val] :=
            (hidx_sc h.choose).symm ▸ hvI
          exact congrArg (fun k : Fin c₀.scope.length => I.domSet d c₀.scope[k.val])
            h.choose_spec ▸ hv0⟩
      else ⟨(hdom_ne j).choose, (hdom_ne j).choose_spec⟩
    refine ⟨u₀, funext fun i => Subtype.ext ?_⟩
    have hex : ∃ i' : Fin c.scope.length, idx i' = idx i := ⟨i, rfl⟩
    simp only [F, u₀, dite_eq_left hex]
    rw [hidx_inj hex.choose_spec]
  have hF_hom : ∀ {n : ℕ} (f : (IdemAlg.wnuSig m).toLanguage.Functions n)
      (x : Fin n → ∀ j : Fin c₀.scope.length, I.domSet d c₀.scope[j.val]),
      F ((IdemAlg.pi (c₀.scopeAlg d I w hw_idem hpolyI hc₀)).op f x) =
        (IdemAlg.pi (c.scopeAlg d J w hw_idem hpolyJ hc)).op f (F ∘ x) := by
    rintro _ ⟨rfl⟩ _; funext _; exact Subtype.ext rfl
  obtain ⟨v, hvR, hvnot⟩ := Set.exists_of_ssubset hRstrict
  obtain ⟨u', hu'⟩ := hF_surj v
  have hpre_strict : c₀.domRelSet d I ⊂ F ⁻¹' R :=
    (Set.ssubset_iff_of_subset fun (t : ∀ j : Fin c₀.scope.length, I.domSet d c₀.scope[j.val]) ht =>
      hRstrict.1 (hidx_rel (fun j => (t j).val) ht)).mpr
      ⟨u', by simpa only [Set.mem_preimage, hu'] using hvR,
        fun hu'0 => hvnot (hu' ▸ hidx_rel (fun j => (u' j).val) hu'0)⟩
  exact hu (F ⁻¹' R) ⟨hRsub.preimage F hF_hom, hpre_strict⟩

/-- Shared shifted-subgroup and projection-relation construction for
`proj_preserved_of_binAbs_or_center` and `proj_preserved_of_pc_quotient`. -/
private theorem domSol_projRel_exists {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (x₀ : Fin I.numVars) {γ : Type*} (Q : IdemAlg (IdemAlg.wnuSig m) γ)
    (g : I.domSet d x₀.val → γ)
    (hg : ∀ x : Fin m → I.domSet d x₀.val,
      g ((I.domWNUAlg d w hw_idem hpoly x₀).op (IdemAlg.wnuOp m) x) =
        Q.op (IdemAlg.wnuOp m) (g ∘ x))
    {β : Type*} [AddCommGroup β]
    (ψ : (∀ x : Fin I.numVars, I.domSet d x.val) → β)
    (hψ : ∀ t : Fin m → (∀ x : Fin I.numVars, I.domSet d x.val),
      ψ ((IdemAlg.pi fun x => I.domWNUAlg d w hw_idem hpoly x).op (IdemAlg.wnuOp m) t) =
        ∑ i : Fin m, ψ (t i))
    {σ : Fin I.numVars → Fin d} (hσ : σ ∈ I.solutionSet d) :
    ∃ (H : AddSubgroup β) (hmself : ∀ z : H, m • z = z) (R : SetRel γ H),
      (Q.prod (IdemAlg.addCommGroupWNUAlg m H hmself)).IsSubalg R ∧
      (∀ z : H, ∃ q : γ, (q, z) ∈ R) ∧
      (∀ τ (hτ : τ ∈ I.solutionSet d), ∃ z : H, (g ⟨τ x₀, hτ.1 x₀⟩, z) ∈ R) ∧
      (∀ q : γ, (q, 0) ∈ R → ∃ (τ : Fin I.numVars → Fin d) (hτ : τ ∈ I.solutionSet d),
        g ⟨τ x₀, hτ.1 x₀⟩ = q ∧ ψ (fun x => ⟨τ x, hτ.1 x⟩) = ψ (fun x => ⟨σ x, hσ.1 x⟩)) := by
  let A_pi := IdemAlg.pi fun x : Fin I.numVars => I.domWNUAlg d w hw_idem hpoly x
  let Sol : Set (∀ x : Fin I.numVars, I.domSet d x.val) :=
    {s | (fun x => (s x).val) ∈ I.solutionSet d}
  have hSol : A_pi.IsSubalg Sol := isSubalg_domSolutionSet hw_idem hpoly
  let s₀ : ∀ x : Fin I.numVars, I.domSet d x.val := fun x => ⟨σ x, hσ.1 x⟩
  obtain ⟨H, hHmem, hmself, hHsum⟩ :=
    IdemAlg.exists_shiftedProjSubgroup (hspec x₀).1.1 A_pi hSol ψ hψ (show s₀ ∈ Sol from hσ)
  refine ⟨H, hmself, {p | ∃ s ∈ Sol, g (s x₀) = p.1 ∧ ψ s = ψ s₀ + p.2.val},
    fun n f p hp => by
      rcases f with ⟨hn⟩
      subst n
      choose s hs hsg hψs using hp
      exact ⟨A_pi.op (IdemAlg.wnuOp m) s, hSol.op_mem (IdemAlg.wnuOp m) s hs,
        (hg fun i => s i x₀).trans (congrArg (Q.op (IdemAlg.wnuOp m)) (funext hsg)), hHsum hψs⟩,
    fun z => let ⟨s, hs, hψs⟩ := (hHmem z.val).mp z.property; ⟨g (s x₀), s, hs, rfl, hψs⟩,
    fun τ hτ =>
      let s₁ : ∀ x : Fin I.numVars, I.domSet d x.val := fun x => ⟨τ x, hτ.1 x⟩
      ⟨⟨ψ s₁ - ψ s₀, (hHmem _).mpr ⟨s₁, hτ, (add_sub_cancel _ _).symm⟩⟩,
        s₁, hτ, rfl, (add_sub_cancel (ψ s₀) _).symm⟩,
    fun q ⟨s, hs, hsg, hψs⟩ =>
      ⟨fun x => (s x).val, hs, hsg, by simpa only [ZeroMemClass.coe_zero, add_zero] using hψs⟩⟩

public section

/-- Soundness of binary-absorbing and central subdomain reductions on cycle-consistent,
semantically irreducible special-WNU multi-sorted CSPs. -/
theorem MultiSortedCSP.soundness_binAbs_or_center
    {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d)
    (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (x₀ : Fin I.numVars) {B : Set (I.domSet d x₀.val)}
    (hBne : B.Nonempty)
    (hB : (I.domWNUAlg d w hw_idem hpoly x₀).IsBinAbsorbing B ∨
          (I.domWNUAlg d w hw_idem hpoly x₀).IsCentralSubalg B) :
    (I.solutionSet d).Nonempty →
      ∃ σ ∈ I.solutionSet d, σ x₀ ∈ Subtype.val '' B := by
  intro ⟨σ₀, hσ₀⟩
  have hloc := isLocallyNonempty_of_solutionSet_nonempty hwf.1.le ⟨σ₀, hσ₀⟩
  let D₁ : Fin I.numVars → Set (Fin d) := fun x => I.domSet d x.val
  have h1c₁ := isOneConsistentFamily_top hwf hloc hcc.1
  have huniv (x : Fin I.numVars) : {a : I.domSet d x.val | a.val ∈ D₁ x} = Set.univ :=
    Set.eq_univ_of_forall fun a => a.property
  have hgs₁ : IsGlobalStrongReduction I w hw_idem hpoly D₁ :=
    ⟨h1c₁, fun x => by
      rw [huniv x]
      exact .refl ⟨⟨σ₀ x, hσ₀.1 x⟩, trivial⟩ (IdemAlg.isSubalg_univ _)⟩
  have hsub₁ : IsSubalgFamily I w hw_idem hpoly D₁ := fun x =>
    ⟨⟨σ₀ x, hσ₀.1 x⟩, Set.Subset.rfl, fun _ f a _ => by
      rcases f with ⟨rfl⟩
      exact hpoly.1 x.val x.isLt _ fun i => (a i).property⟩
  let f : ({a : I.domSet d x₀.val | a.val ∈ D₁ x₀} : Set _) → I.domSet d x₀.val := Subtype.val
  have hpreB : {a | a.val.val ∈ Subtype.val '' B} = f ⁻¹' B := Set.ext fun a =>
    ⟨fun ⟨b, hb, h⟩ => by rw [Set.mem_preimage, show f a = b from Subtype.ext h.symm]; exact hb,
      fun ha => ⟨a.val, ha, rfl⟩⟩
  have hB' : (hsub₁ x₀).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ Subtype.val '' B} ∨
      (hsub₁ x₀).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ Subtype.val '' B} :=
    hB.imp (fun h => hpreB ▸ h.preimage f fun _ _ => rfl)
      (fun h => hpreB ▸ h.preimage f fun _ _ => rfl)
  obtain ⟨hgs₂, hD₂_sub, hD₂_x₀, hBA₂, hC₂⟩ := exists_oneConsistent_of_binAbs_central_or_pc
    hw_idem hwf hcc hpoly (fun x => (hspec x).hasTaylorTerm) hgs₁ hsub₁ x₀
    (hBne.image Subtype.val) (fun _ ⟨b, _, hb⟩ => hb ▸ b.property) (hB'.imp id Or.inl)
  let D₂ := arcConsistentClosure d I (Function.update D₁ x₀ (Subtype.val '' B))
  obtain ⟨τ, hτ, hτD₂⟩ := (zhuk_strong_induction d m (totalBoxCard D₂)).2 hw_idem hwf hcc hirr
    hpoly hspec hsub₁ le_rfl hgs₁ hgs₂.1 hD₂_sub (hB'.imp hBA₂ hC₂) ⟨σ₀, hσ₀, hσ₀.1⟩
  exact ⟨τ, hτ, hD₂_x₀ (hτD₂ x₀)⟩

/-- Soundness of polynomially complete congruence-quotient reduction at a binary-absorption-free,
central-free variable `x₀` on cycle-consistent, semantically irreducible special-WNU multi-sorted
CSPs. -/
theorem MultiSortedCSP.soundness_pc_quotient
    {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d)
    (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (x₀ : Fin I.numVars)
    (hBAF : (I.domWNUAlg d w hw_idem hpoly x₀).IsBinAbsFree)
    (hCF : (I.domWNUAlg d w hw_idem hpoly x₀).IsCentralFree)
    {σ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hσ : (I.domWNUAlg d w hw_idem hpoly x₀).IsCong σ)
    (hPC : hσ.quotAlg.IsPolynomiallyComplete)
    (a₀ : I.domSet d x₀.val) :
    (I.solutionSet d).Nonempty →
      ∃ τ ∈ I.solutionSet d, ∃ hτ : τ x₀ ∈ I.domSet d x₀.val,
        (a₀, ⟨τ x₀, hτ⟩) ∈ σ := by
  intro hsol
  by_cases hU : σ = Set.univ
  · obtain ⟨τ, hτ⟩ := hsol
    exact ⟨τ, hτ, hτ.1 x₀, hU ▸ trivial⟩
  · exact soundness_pc_quotient_of_ne_univ hw_idem hwf hcc hirr hpoly hspec x₀ hBAF hCF
      hσ hU hPC a₀ hsol

/-- Linear hyperplane soundness: on an irreducible, cycle-consistent, active-linked,
binary-absorption-free special-WNU instance whose all-covers solutions are subdirect and which is
crucial on every missed minimal-linear fibre `U a`, the set of feasible fibres is empty, universal,
or a single-prime codimension-1 affine hyperplane. -/
theorem MultiSortedCSP.soundness_linear_hyperplane
    {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d)
    (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hlink : I.IsActiveLinked d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (hBAF : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree)
    (hsub_covers : ∀ (x : Fin I.numVars) (a : I.domSet d x.val),
      ∃ σ ∈ I.allCoversSolutionSet d w hw_idem hwf hpoly, σ x = a.val)
    {k : ℕ} {q : Fin k → ℕ} (hq : ∀ r, (q r).Prime)
    (φ : (∀ r : Fin k, ZMod (q r)) → ∀ x : Fin I.numVars,
      Quotient (IdemAlg.isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid)
    (hφ : ∀ t : Fin m → (∀ r : Fin k, ZMod (q r)),
      φ (fun r => ∑ i : Fin m, t i r) =
        (IdemAlg.pi fun x =>
          (IdemAlg.isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).quotAlg).op
            (IdemAlg.wnuOp m) (φ ∘ t)) :
    let U := fun a => {σ : Fin I.numVars → Fin d | ∀ x : Fin I.numVars,
      ∃ hx : σ x ∈ I.domSet d x.val,
        Quotient.mk (IdemAlg.isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid
          ⟨σ x, hx⟩ = φ a x}
    (∀ a, I.solutionSet d ∩ U a = ∅ → I.IsCrucialFor d w hw_idem hwf hpoly (U a)) →
      IsEmptyFullOrCodimOne {a | (I.solutionSet d ∩ U a).Nonempty} := by
  intro U hcruc_all
  let S := {a | (I.solutionSet d ∩ U a).Nonempty}
  by_cases hpos : 0 < I.numVars
  · exact soundness_linear_hyperplane_internal (hspec ⟨0, hpos⟩).1.1 hw_idem hwf hcc hirr hlink
      hpoly hspec hBAF hsub_covers hq φ hφ hcruc_all
  · have hU_univ (a) : U a = Set.univ := Set.eq_univ_of_forall fun _ x =>
      (Nat.not_lt_zero x.val (Nat.eq_zero_of_not_pos hpos ▸ x.isLt)).elim
    rcases (I.solutionSet d).eq_empty_or_nonempty with hE | hne
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨σ, hσ, _⟩ =>
        Set.notMem_empty σ (hE ▸ hσ))
    · exact Or.inr (Or.inl (Set.eq_univ_of_forall fun a => by
        simpa only [S, hU_univ a, Set.inter_univ, Set.mem_ofPred_eq] using hne))

/-- Additive-group projection preservation under binary-absorbing or central subdomain reduction. -/
theorem MultiSortedCSP.proj_preserved_of_binAbs_or_center
    {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d)
    (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (x₀ : Fin I.numVars) {B : Set (I.domSet d x₀.val)}
    (hBne : B.Nonempty)
    (hB : (I.domWNUAlg d w hw_idem hpoly x₀).IsBinAbsorbing B ∨
          (I.domWNUAlg d w hw_idem hpoly x₀).IsCentralSubalg B)
    {β : Type*} [AddCommGroup β]
    (ψ : (∀ x : Fin I.numVars, I.domSet d x.val) → β)
    (hψ : ∀ t : Fin m → (∀ x : Fin I.numVars, I.domSet d x.val),
      ψ ((IdemAlg.pi fun x => I.domWNUAlg d w hw_idem hpoly x).op (IdemAlg.wnuOp m) t) =
        ∑ i : Fin m, ψ (t i))
    {σ : Fin I.numVars → Fin d} (hσ : σ ∈ I.solutionSet d) :
    ∃ (τ : Fin I.numVars → Fin d) (hτ : τ ∈ I.solutionSet d),
      τ x₀ ∈ Subtype.val '' B ∧
      ψ (fun x => ⟨τ x, hτ.1 x⟩) = ψ (fun x => ⟨σ x, hσ.1 x⟩) := by
  obtain ⟨H, hmself, R, hR, hR2, hR_of_sol, hsol_of_R0⟩ :=
    domSol_projRel_exists hw_idem hpoly hspec x₀ (I.domWNUAlg d w hw_idem hpoly x₀) id
      (fun _ => rfl) ψ hψ hσ
  let B_H : IdemAlg (IdemAlg.wnuSig m) H := IdemAlg.addCommGroupWNUAlg m H hmself
  obtain ⟨k, t, ht⟩ := hB.elim (fun ⟨t, ht⟩ => ⟨2, t, ht⟩) (fun h => h.1)
  let J_H : Set H := {z | ∃ a ∈ B, (a, z) ∈ R}
  have hJ_abs : B_H.IsAbsorbing J_H := IdemAlg.isAbsorbing_image_right hR hR2 ⟨k, t, ht⟩
  obtain ⟨τ₁, hτ₁, b₁, hb₁B, hb₁eq⟩ :=
    I.soundness_binAbs_or_center hw_idem hwf hcc hirr hpoly hspec x₀ hBne hB ⟨σ, hσ⟩
  obtain ⟨z₁, hz₁⟩ := hR_of_sol τ₁ hτ₁
  have hJ_ne : J_H.Nonempty := ⟨z₁, ⟨τ₁ x₀, hτ₁.1 x₀⟩,
    (show (⟨τ₁ x₀, hτ₁.1 x₀⟩ : I.domSet d x₀.val) = b₁ from Subtype.ext hb₁eq.symm) ▸ hb₁B, hz₁⟩
  have hJ_univ : J_H = Set.univ := by_contra fun hneU =>
    IdemAlg.isAbsFree_of_addCommGroup_sum (A := B_H) (fun _ => rfl) J_H hJ_ne hneU hJ_abs
  obtain ⟨a, haB, ha0⟩ := Set.eq_univ_iff_forall.mp hJ_univ 0
  obtain ⟨τ, hτ, hτa, hψeq⟩ := hsol_of_R0 a ha0
  exact ⟨τ, hτ, ⟨a, haB, congrArg Subtype.val hτa.symm⟩, hψeq⟩

/-- Additive-group projection preservation under polynomially complete congruence-quotient
reduction. -/
theorem MultiSortedCSP.proj_preserved_of_pc_quotient
    {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d)
    (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    (x₀ : Fin I.numVars)
    (hBAF : (I.domWNUAlg d w hw_idem hpoly x₀).IsBinAbsFree)
    (hCF : (I.domWNUAlg d w hw_idem hpoly x₀).IsCentralFree)
    {θ : SetRel (I.domSet d x₀.val) (I.domSet d x₀.val)}
    (hθ : (I.domWNUAlg d w hw_idem hpoly x₀).IsCong θ)
    (hPC : hθ.quotAlg.IsPolynomiallyComplete)
    (a₀ : I.domSet d x₀.val)
    {β : Type*} [AddCommGroup β]
    (ψ : (∀ x : Fin I.numVars, I.domSet d x.val) → β)
    (hψ : ∀ t : Fin m → (∀ x : Fin I.numVars, I.domSet d x.val),
      ψ ((IdemAlg.pi fun x => I.domWNUAlg d w hw_idem hpoly x).op (IdemAlg.wnuOp m) t) =
        ∑ i : Fin m, ψ (t i))
    {σ : Fin I.numVars → Fin d} (hσ : σ ∈ I.solutionSet d) :
    ∃ (τ : Fin I.numVars → Fin d) (hτ : τ ∈ I.solutionSet d),
      (a₀, ⟨τ x₀, hτ.1 x₀⟩) ∈ θ ∧
      ψ (fun x => ⟨τ x, hτ.1 x⟩) = ψ (fun x => ⟨σ x, hσ.1 x⟩) := by
  obtain ⟨H, hmself, R, hR, hR2, hR_of_sol, hsol_of_R0⟩ :=
    domSol_projRel_exists hw_idem hpoly hspec x₀ hθ.quotAlg (Quotient.mk hθ.setoid)
      (fun x => (hθ.quotAlg_op_mk (IdemAlg.wnuOp m) x).symm) ψ hψ hσ
  have hsub : IsSubdirect R := ⟨fun q => Quotient.inductionOn q fun a =>
    let ⟨τ, hτ, _, haτ⟩ :=
      I.soundness_pc_quotient hw_idem hwf hcc hirr hpoly hspec x₀ hBAF hCF hθ hPC a ⟨σ, hσ⟩
    let ⟨z, hz⟩ := hR_of_sol τ hτ
    ⟨z, (Quotient.sound (s := hθ.setoid) (hθ.1.symm haτ)) ▸ hz⟩, hR2⟩
  have hRuniv : R = Set.univ :=
    IdemAlg.subdirect_pc_addCommGroup_eq_univ hPC (fun _ => rfl) hR hsub
  obtain ⟨τ, hτ, hτq, hψeq⟩ :=
    hsol_of_R0 (Quotient.mk hθ.setoid a₀) (Set.eq_univ_iff_forall.mp hRuniv _)
  exact ⟨τ, hτ, hθ.1.symm (Quotient.exact hτq), hψeq⟩

/-- Duplicate-free constraint weakenings pull back `allCoversSolutionSet`. -/
theorem MultiSortedCSP.allCoversSolutionSet_subset_of_isWeakeningOf
    {d m : ℕ} [NeZero m] {I J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hpolyI : I.HasPolymorphism d w)
    (hwfJ : J.WellFormed d) (hpolyJ : J.HasPolymorphism d w)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup)
    (hweak : J.IsWeakeningOf d I) :
    (fun σ => σ ∘ Fin.cast hweak.1) '' I.allCoversSolutionSet d w hw_idem hwfI hpolyI ⊆
      J.allCoversSolutionSet d w hw_idem hwfJ hpolyJ := by
  rintro _ ⟨σ, ⟨hdomI, hcovI⟩, rfl⟩
  have hdomJ : ∀ x : Fin J.numVars, (σ ∘ Fin.cast hweak.1) x ∈ J.domSet d x.val := fun x => by
    change σ (x.cast hweak.1) ∈ J.domSet d x.val
    have h : σ (x.cast hweak.1) ∈ I.domSet d x.val := hdomI (x.cast hweak.1)
    simpa only [MultiSortedCSP.domSet, hweak.2.1] using h
  refine ⟨hdomJ, fun k => ?_⟩
  let c := J.constraints[k]
  have hc_mem : c ∈ J.constraints := List.getElem_mem k.isLt
  have hc : ∀ x ∈ c.scope, x < J.numVars := (hwfJ.2.2 c hc_mem).1
  obtain ⟨c₀, hc₀_mem, idx, hidx_sc, hidx_rel⟩ := hweak.2.2 c hc_mem
  obtain ⟨k₀, hk₀, hc₀_eq⟩ := List.mem_iff_getElem.mp hc₀_mem
  subst hc₀_eq
  have hc₀ : ∀ x ∈ I.constraints[k₀].scope, x < I.numVars := (hwfI.2.2 _ hc₀_mem).1
  let u₀ : ∀ j : Fin I.constraints[k₀].scope.length, I.domSet d I.constraints[k₀].scope[j.val] :=
    fun j => ⟨σ ⟨I.constraints[k₀].scope[j.val], hc₀ _ (List.getElem_mem j.isLt)⟩, hdomI _⟩
  have hres := uniqueCover_preimage_subset hw_idem hpolyI hpolyJ hweak.2.1 hc hc₀
    (hnd c hc_mem) idx hidx_sc hidx_rel (fun j => ⟨(u₀ j).val, (u₀ j).property⟩) u₀
    (hcovI ⟨k₀, hk₀⟩)
  have heq : (fun i : Fin J.constraints[k].scope.length =>
      (⟨(σ ∘ Fin.cast hweak.1) ⟨J.constraints[k].scope[i.val],
          hc _ (List.getElem_mem i.isLt)⟩, hdomJ _⟩ :
        J.domSet d J.constraints[k].scope[i.val])) =
      fun i : Fin J.constraints[k].scope.length =>
        ⟨(u₀ (idx i)).val, by
          have h : (u₀ (idx i)).val ∈ I.domSet d I.constraints[k₀].scope[(idx i).val] :=
            (u₀ (idx i)).property
          have h1 : (u₀ (idx i)).val ∈ I.domSet d J.constraints[k].scope[i.val] := hidx_sc i ▸ h
          simpa only [MultiSortedCSP.domSet, hweak.2.1] using h1⟩ :=
    funext fun i => Subtype.ext (congrArg σ (Fin.ext (hidx_sc i).symm))
  dsimp only
  rw [heq]
  exact hres

/-- A `zmodSumWNUAlg` product subalgebra `S` is universal iff it contains `0` and every standard
basis vector `Pi.single r 1`. -/
theorem affineFrame_eq_univ_iff
    {m k : ℕ} [NeZero m] (hm : 2 ≤ m) {q : Fin k → ℕ}
    (hq_dvd : ∀ r, q r ∣ m - 1)
    {S : Set (∀ r : Fin k, ZMod (q r))}
    (hS : (IdemAlg.pi fun r : Fin k => IdemAlg.zmodSumWNUAlg m (q r) (hq_dvd r)).IsSubalg S) :
    S = Set.univ ↔ (0 ∈ S ∧ ∀ r : Fin k, Pi.single r (1 : ZMod (q r)) ∈ S) := by
  have hq_ne : ∀ r, NeZero (q r) := fun r =>
    ⟨fun h0 => by have hm0 : m - 1 = 0 := zero_dvd_iff.mp (h0 ▸ hq_dvd r); omega⟩
  refine ⟨fun hU => ⟨hU ▸ Set.mem_univ _, fun _ => hU ▸ Set.mem_univ _⟩,
    fun ⟨h0, hbasis⟩ => ?_⟩
  have hM : ∀ t u v : ∀ r : Fin k, ZMod (q r), t ∈ S → u ∈ S → v ∈ S → t - u + v ∈ S := by
    intro t u v ht hu hv
    have hmap : ∀ x : Fin m → (∀ r : Fin k, ZMod (q r)),
        id ((IdemAlg.pi fun r : Fin k => IdemAlg.zmodSumWNUAlg m (q r) (hq_dvd r)).op
          (IdemAlg.wnuOp m) x) = ∑ i : Fin m, id (x i) := fun x =>
      funext fun r => (Finset.sum_apply r Finset.univ x).symm
    obtain ⟨w, hw, heq⟩ := IdemAlg.maltsev_mem_of_map_sum hm hmap hS ht hu hv
    exact heq ▸ hw
  let H : AddSubgroup (∀ r : Fin k, ZMod (q r)) := shiftAddSubgroup hM h0
  refine Set.eq_univ_of_forall fun a => ?_
  have ha_eq : a = ∑ r : Fin k, (a r).val • Pi.single r (1 : ZMod (q r)) := by
    funext r
    rw [Finset.sum_apply]
    have hterm : ∀ j : Fin k,
        ((a j).val • (Pi.single j (1 : ZMod (q j)) : ∀ i, ZMod (q i))) r =
          if j = r then a r else 0 := fun j => by
      have := hq_ne j
      rw [Pi.smul_apply]
      by_cases hjr : j = r
      · subst hjr
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ite_eq_left rfl]
      · rw [Pi.single_eq_of_ne (Ne.symm hjr), smul_zero, ite_eq_right hjr]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmemH : a ∈ H := ha_eq ▸ H.sum_mem fun r _ => H.nsmul_mem
    (mem_shiftAddSubgroup.mpr (by simpa only [zero_add] using hbasis r)) (a r).val
  simpa only [H, mem_shiftAddSubgroup, zero_add] using hmemH

/-- A shifted `IsEmptyFullOrCodimOne` set avoiding `0` is nonempty iff it hits some nonzero
coordinate-axis vector `Pi.single r c`. -/
theorem IsEmptyFullOrCodimOne.nonempty_iff_exists_single
    {k : ℕ} {q : Fin k → ℕ} {S : Set (∀ r : Fin k, ZMod (q r))}
    (hS : IsEmptyFullOrCodimOne S) (h0 : (0 : ∀ r : Fin k, ZMod (q r)) ∉ S) :
    S.Nonempty ↔ ∃ (r : Fin k) (c : ZMod (q r)), c ≠ 0 ∧ Pi.single r c ∈ S := by
  refine ⟨fun hne => ?_, fun ⟨r, c, _, hc⟩ => ⟨Pi.single r c, hc⟩⟩
  rcases hS with rfl | rfl | ⟨p, hp, c, b, ⟨r₀, hr₀, hc₀⟩, hiff⟩
  · exact absurd hne Set.not_nonempty_empty
  · exact absurd (Set.mem_univ _) h0
  · have : Fact p.Prime := ⟨hp⟩
    have hb0 : b ≠ 0 := fun hb => h0 <| (hiff 0).mpr <| by
      have hzero : ∀ r : Fin k,
          (if hr : q r = p then c r hr * (hr ▸ (0 : ∀ r, ZMod (q r)) r) else 0) = 0 := by
        intro r
        split_ifs with hr
        · cases hr; exact mul_zero _
        · rfl
      simp only [hzero, Finset.sum_const_zero, hb]
    let v : ZMod p := (c r₀ hr₀)⁻¹ * b
    have hv0 : v ≠ 0 := mul_ne_zero (inv_ne_zero hc₀) hb0
    let v' : ZMod (q r₀) := hr₀.symm ▸ v
    refine ⟨r₀, v', fun hv' => hv0 (by cases hr₀; exact hv'), (hiff _).mpr ?_⟩
    have hterm : ∀ r : Fin k,
        (if hr : q r = p then
          c r hr * (hr ▸ (Pi.single r₀ v' : ∀ j, ZMod (q j)) r) else 0) =
          if r = r₀ then b else 0 := fun r => by
      by_cases hrr : r = r₀
      · subst hrr
        rw [dite_eq_left hr₀, ite_eq_left rfl, Pi.single_eq_same]
        have htr : (hr₀ ▸ v' : ZMod p) = v := by cases hr₀; rfl
        rw [htr]
        exact mul_inv_cancel_left₀ hc₀ b
      · rw [ite_eq_right hrr, Pi.single_eq_of_ne hrr]
        split_ifs with hr
        · cases hr; exact mul_zero _
        · rfl
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end

/-! ### Inline non-vacuity and boundary witnesses -/

/-- Non-vacuity witness for `IsEmptyFullOrCodimOne`, `affineFrame_eq_univ_iff`, and
`IsEmptyFullOrCodimOne.nonempty_iff_exists_single`: the shifted
codimension-1 hyperplane `S = {a : Fin 2 → ZMod 2 | a 0 + a 1 = 1}` satisfies
`IsEmptyFullOrCodimOne S`, avoids `0`, contains the nonzero axis point `Pi.single 0 1`, and is
proper (`S ≠ Set.univ`). -/
private example :
    let S : Set (Fin 2 → ZMod 2) := {a | a 0 + a 1 = 1}
    IsEmptyFullOrCodimOne S ∧
    (0 : Fin 2 → ZMod 2) ∉ S ∧
    (Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2) ∈ S ∧
    S ≠ Set.univ := by
  intro S
  refine ⟨Or.inr (Or.inr ⟨2, Nat.prime_two, fun _ _ => 1, 1, ⟨0, rfl, by decide⟩, fun a => ?_⟩),
    by simp only [S, Set.mem_ofPred_eq, Pi.zero_apply, add_zero]; decide,
    by simp only [S, Set.mem_ofPred_eq, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero],
    fun hU => by
      have h0 : (0 : Fin 2 → ZMod 2) ∈ S := hU.symm ▸ Set.mem_univ _
      simp only [S, Set.mem_ofPred_eq, Pi.zero_apply, add_zero] at h0
      exact absurd h0 (by decide)⟩
  simp only [S, Set.mem_ofPred_eq, Fin.sum_univ_two, ↓reduceDIte, one_mul]

/-- Negative failing witness for `IsEmptyFullOrCodimOne`: the codimension-2 singleton
`{(0 : Fin 2 → ZMod 2)}` is neither empty, universal, nor a codimension-1 hyperplane. -/
private example : ¬ IsEmptyFullOrCodimOne ({(0 : Fin 2 → ZMod 2)} : Set (Fin 2 → ZMod 2)) := by
  rintro (hE | hU | ⟨p, hp, c, b, ⟨r₀, hr₀, hc₀⟩, hiff⟩)
  · exact Set.notMem_empty (0 : Fin 2 → ZMod 2) (hE ▸ Set.mem_singleton_self 0)
  · have h1 : (fun _ : Fin 2 => (1 : ZMod 2)) ∈ ({(0 : Fin 2 → ZMod 2)} : Set _) :=
      hU.symm ▸ Set.mem_univ _
    exact absurd (congrFun (Set.mem_singleton_iff.mp h1) 0) (by decide)
  · subst hr₀
    have hb : b = 0 := by
      have h0 := (hiff 0).mp (Set.mem_singleton_self 0)
      simpa only [Fin.sum_univ_two, ↓reduceDIte, Pi.zero_apply, mul_zero, add_zero] using h0.symm
    let a : Fin 2 → ZMod 2 := fun i => if i = 0 then c 1 rfl else c 0 rfl
    have ha_mem : a ∈ ({(0 : Fin 2 → ZMod 2)} : Set (Fin 2 → ZMod 2)) := (hiff a).mpr (by
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      simp only [Fin.sum_univ_two, ↓reduceDIte, a, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, mul_comm (c 0 rfl) (c 1 rfl), hb, h2])
    have ha0 := Set.mem_singleton_iff.mp ha_mem
    fin_cases r₀
    · exact hc₀ (congrFun ha0 1)
    · exact hc₀ (congrFun ha0 0)

private theorem zmod2_sum3_witness_setup :
    let w : (Fin 3 → Fin 2) → Fin 2 := fun x =>
      ⟨((x 0).val + (x 1).val + (x 2).val) % 2, Nat.mod_lt _ (by decide)⟩
    let c : MultiConstraint := ⟨[0, 1, 2], [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]]⟩
    let I3 : MultiSortedCSP := ⟨3, [[0, 1], [0, 1], [0, 1]], [c]⟩
    (∀ a : Fin 2, w (fun _ => a) = a) ∧ I3.WellFormed 2 ∧ I3.HasPolymorphism 2 w ∧
      (∀ x < 3, ∀ a : Fin 2, a ∈ I3.domSet 2 x) ∧ I3.IsActiveLinked 2 := by
  intro w c I3
  have hw : ∀ a : Fin 2, w (fun _ => a) = a := fun a => by fin_cases a <;> decide
  have hdom (x : ℕ) (hx : x < 3) (a : Fin 2) : a ∈ I3.domSet 2 x := by
    match x, hx with | 0, _ | 1, _ | 2, _ => fin_cases a <;> exact show _ ∈ [0, 1] from by decide
  have hwf : I3.WellFormed 2 :=
    ⟨rfl, by decide, fun c' hc' => List.mem_singleton.mp hc' ▸ ⟨by decide, by decide⟩⟩
  have hpoly : I3.HasPolymorphism 2 w := ⟨fun x hx _ _ => hdom x hx _, fun c' hc' a ha => by
    rcases List.mem_singleton.mp hc' with rfl
    have hsum : ∀ x y z : Fin 2,
        [x.val, y.val, z.val] ∈ c.tuples ↔ (x.val + y.val + z.val) % 2 = 0 := by decide
    have hrel (t : Fin 3 → Fin 2) :
        t ∈ c.relSet 2 ↔ ((t 0).val + (t 1).val + (t 2).val) % 2 = 0 := by
      change List.ofFn (fun i : Fin 3 => (t i).val) ∈ c.tuples ↔ _
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      exact hsum (t 0) (t 1) (t 2)
    rw [hrel]
    have h0 := (hrel (a 0)).mp (ha 0)
    have h1 := (hrel (a 1)).mp (ha 1)
    have h2 := (hrel (a 2)).mp (ha 2)
    dsimp only [w]; omega⟩
  have hstep (i j : Fin 3) (a b : Fin 2) (hij : i ≠ j) : (a, b) ∈ stepRel 2 ⟨c, i.val, j.val⟩ :=
    ⟨i.isLt, j.isLt, fun k => if k = i then a else if k = j then b else
        ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩,
      by
        change List.ofFn _ ∈ c.tuples
        simp only [List.ofFn_succ, List.ofFn_zero]
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | (fin_cases a <;> fin_cases b <;> decide),
      ite_eq_left rfl,
      by dsimp only; rw [Fin.eta, ite_eq_right hij.symm, ite_eq_left rfl]⟩
  have hlink : I3.IsActiveLinked 2 := ⟨fun c₁ hc₁ x hx c₂ hc₂ y hy => by
      rcases List.mem_singleton.mp hc₁ with rfl
      rcases List.mem_singleton.mp hc₂ with rfl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨[⟨c, i, j⟩], c.scope[j], ⟨List.mem_singleton_self c, ⟨hi, rfl⟩, ⟨hj, rfl⟩⟩, rfl⟩,
    fun c' hc' x hx a₁ ha₁ a₂ ha₂ => by
      rcases List.mem_singleton.mp hc' with rfl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      let i' : Fin 3 := ⟨i, hi⟩
      let j : Fin 3 := ⟨(i + 1) % 3, Nat.mod_lt _ (by decide)⟩
      have hij : i' ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [i', j] at this; omega
      exact ⟨ha₁, ha₂, [⟨c, i, j.val⟩, ⟨c, j.val, i⟩],
        ⟨c.scope[j.val], ⟨List.mem_singleton_self c, ⟨hi, rfl⟩, ⟨j.isLt, rfl⟩⟩,
          c.scope[i], ⟨List.mem_singleton_self c, ⟨j.isLt, rfl⟩, ⟨hi, rfl⟩⟩, rfl⟩,
        ⟨0, hstep i' j a₁ 0 hij, a₂, hstep j i' 0 a₂ hij.symm, rfl⟩⟩⟩
  exact ⟨hw, hwf, hpoly, hdom, hlink⟩

/-- Positive `numVars = 3` non-vacuity witness for `soundness_linear_hyperplane`,
`allCoversSolutionSet`, and `IsActiveLinked`. -/
private example :
    let w : (Fin 3 → Fin 2) → Fin 2 := fun x =>
      ⟨((x 0).val + (x 1).val + (x 2).val) % 2, Nat.mod_lt _ (by decide)⟩
    let c : MultiConstraint := ⟨[0, 1, 2], [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]]⟩
    let I3 : MultiSortedCSP := ⟨3, [[0, 1], [0, 1], [0, 1]], [c]⟩
    ∃ (hw : ∀ a : Fin 2, w (fun _ => a) = a) (hwf : I3.WellFormed 2)
      (hpoly : I3.HasPolymorphism 2 w),
      I3.IsActiveLinked 2 ∧
      (∀ (x : Fin I3.numVars) (a : I3.domSet 2 x.val),
        ∃ σ ∈ I3.allCoversSolutionSet 2 w hw hwf hpoly, σ x = a.val) ∧
      ∃ φ : (∀ _ : Fin 3, ZMod 2) → ∀ x : Fin I3.numVars,
          Quotient (IdemAlg.isCong_minLinearCong (I3.domWNUAlg 2 w hw hpoly x)).setoid,
        (∀ t : Fin 3 → (∀ _ : Fin 3, ZMod 2),
          φ (fun r => ∑ i : Fin 3, t i r) =
            (IdemAlg.pi fun x =>
              (IdemAlg.isCong_minLinearCong (I3.domWNUAlg 2 w hw hpoly x)).quotAlg).op
                (IdemAlg.wnuOp 3) (φ ∘ t)) := by
  intro w c I3
  obtain ⟨hw, hwf, hpoly, hdom, hlink⟩ := zmod2_sum3_witness_setup
  have hcov (x : Fin 3) (a : Fin 2) :
      [(if (0 : Fin 3) = x ∨ 0 = (x.val + 1) % 3 then a else 0).val,
       (if (1 : Fin 3) = x ∨ 1 = (x.val + 1) % 3 then a else 0).val,
       (if (2 : Fin 3) = x ∨ 2 = (x.val + 1) % 3 then a else 0).val] ∈ c.tuples := by
    fin_cases x <;> fin_cases a <;> decide
  refine ⟨hw, hwf, hpoly, hlink, fun x a =>
      ⟨fun y => if y = x ∨ y.val = (x.val + 1) % 3 then a.val else 0,
        ⟨fun y => hdom y.val y.isLt _, fun k R' ⟨_, hss⟩ => hss.1 <| by
          have hk0 : k = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
          subst hk0; exact hcov x a.val⟩,
        ite_eq_left (Or.inl rfl)⟩,
    fun a x => Quotient.mk _ ⟨⟨(a x).val, (a x).val_lt⟩, hdom x.val x.isLt _⟩, fun t => ?_⟩
  funext x
  refine Eq.trans ?_
    ((IdemAlg.isCong_minLinearCong (I3.domWNUAlg 2 w hw hpoly x)).quotAlg_op_mk
      (IdemAlg.wnuOp 3) (fun i => ⟨⟨(t i x).val, (t i x).val_lt⟩, hdom x.val x.isLt _⟩)).symm
  refine congrArg (Quotient.mk _) (Subtype.ext (Fin.ext ?_))
  change (∑ i : Fin 3, t i x).val = ((t 0 x).val + (t 1 x).val + (t 2 x).val) % 2
  rw [Fin.sum_univ_three]
  generalize t 0 x = a0; generalize t 1 x = a1; generalize t 2 x = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> rfl

private theorem binAbs_fin4_setup :
    let w : (Fin 3 → Fin 4) → Fin 4 := fun x =>
      ⟨((x 0).val % 2 + (x 1).val % 2 + (x 2).val % 2) % 2 +
        2 * min ((x 0).val / 2) (min ((x 1).val / 2) ((x 2).val / 2)), by omega⟩
    let I1 : MultiSortedCSP := ⟨1, [[0, 1, 2, 3]], []⟩
    ∃ (hw : ∀ a : Fin 4, w (fun _ => a) = a) (hpoly : I1.HasPolymorphism 4 w),
      (∀ a : Fin 4, a ∈ I1.domSet 4 0) ∧
      I1.WellFormed 4 ∧ I1.IsCycleConsistent 4 ∧ I1.IsIrreducible 4 ∧
      (I1.domWNUAlg 4 w hw hpoly 0).IsSpecialWNUTerm (IdemAlg.wnuTerm 3) := by
  intro w I1
  have hw : ∀ a : Fin 4, w (fun _ => a) = a := fun a => by fin_cases a <;> decide
  have hdom : ∀ a : Fin 4, a ∈ I1.domSet 4 0 := fun a => by
    fin_cases a <;> exact show _ ∈ [0, 1, 2, 3] from by decide
  have hpoly : I1.HasPolymorphism 4 w := ⟨fun x hx _ _ =>
    Nat.lt_one_iff.mp hx ▸ hdom _, fun _ h => nomatch h⟩
  have hsp : (∀ a b : Fin 4, ∀ i j : Fin 3,
      w (Function.update (fun _ => a) i b) = w (Function.update (fun _ => a) j b)) ∧
    (∀ a b : Fin 4, ∀ i : Fin 3,
      w (Function.update (fun _ => a) i (w (Function.update (fun _ => a) i b))) =
        w (Function.update (fun _ => a) i b)) := by decide
  refine ⟨hw, hpoly, hdom,
    ⟨rfl, fun dom hd v hv => (by
      rcases List.mem_singleton.mp hd with rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide), fun _ h => nomatch h⟩,
    ⟨⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ _ _ _ p hp => by
      cases p with | nil => exact rfl | cons _ _ => exact nomatch hp.choose_spec.1.1⟩,
    fun _ _ hwk _ _ _ ⟨_, hc, _⟩ => (nomatch (hwk.2.2 _ hc).choose_spec.1),
    ⟨⟨by decide, fun a b i j => Subtype.ext (by
        simp only [IdemAlg.eval_wnuTerm, MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg_op]
        change w (Subtype.val ∘ Function.update (fun _ => a) i b) =
          w (Subtype.val ∘ Function.update (fun _ => a) j b)
        rw [Function.comp_update, Function.comp_update]
        exact hsp.1 a.val b.val i j)⟩,
      fun a b i => Subtype.ext (by
        simp only [IdemAlg.eval_wnuTerm, MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg_op]
        change w (Subtype.val ∘ Function.update (fun _ => a) i
          ⟨w (Subtype.val ∘ Function.update (fun _ => a) i b), _⟩) =
          w (Subtype.val ∘ Function.update (fun _ => a) i b)
        simp only [Function.comp_update]
        exact hsp.2 a.val b.val i)⟩⟩

/-- Positive non-vacuity witness for `soundness_binAbs_or_center` and
`proj_preserved_of_binAbs_or_center`. -/
private example :
    let w : (Fin 3 → Fin 4) → Fin 4 := fun x =>
      ⟨((x 0).val % 2 + (x 1).val % 2 + (x 2).val % 2) % 2 +
        2 * min ((x 0).val / 2) (min ((x 1).val / 2) ((x 2).val / 2)), by omega⟩
    let I1 : MultiSortedCSP := ⟨1, [[0, 1, 2, 3]], []⟩
    ∃ (hw : ∀ a : Fin 4, w (fun _ => a) = a) (hpoly : I1.HasPolymorphism 4 w),
      I1.WellFormed 4 ∧ I1.IsCycleConsistent 4 ∧ I1.IsIrreducible 4 ∧
      (I1.domWNUAlg 4 w hw hpoly 0).IsSpecialWNUTerm (IdemAlg.wnuTerm 3) ∧
      (I1.domWNUAlg 4 w hw hpoly 0).IsBinAbsorbing {a : I1.domSet 4 0 | a.val.val < 2} ∧
      ∃ ψ : (∀ x : Fin I1.numVars, I1.domSet 4 x.val) → ZMod 2,
        (∀ t : Fin 3 → (∀ x : Fin I1.numVars, I1.domSet 4 x.val),
          ψ ((IdemAlg.pi fun x => I1.domWNUAlg 4 w hw hpoly x).op (IdemAlg.wnuOp 3) t) =
            ∑ i : Fin 3, ψ (t i)) ∧
        Function.Surjective ψ := by
  intro w I1
  obtain ⟨hw, hpoly, hdom, hwf, hcc, hirr, hspec⟩ := binAbs_fin4_setup
  have hbin : (∀ a b c : Fin 4, a.val < 2 → b.val < 2 → c.val < 2 → (w ![a, b, c]).val < 2) ∧
    (∀ a b : Fin 4, (a.val < 2 ∨ b.val < 2) → (w ![a, a, b]).val < 2) ∧
    (∀ a b c : Fin 4, (((w ![a, b, c]).val : ℕ) : ZMod 2) =
      (a.val : ZMod 2) + (b.val : ZMod 2) + (c.val : ZMod 2)) := by decide
  let ψ : (∀ x : Fin I1.numVars, I1.domSet 4 x.val) → ZMod 2 := fun s => ((s 0).val.val : ZMod 2)
  refine ⟨hw, hpoly, hwf, hcc, hirr, hspec,
    ⟨.func (IdemAlg.wnuOp 3) ![.var 0, .var 0, .var 1], by
        rintro _ ⟨rfl⟩ a ha; change (w fun i => (a i).val).val < 2
        rw [show (fun i : Fin 3 => (a i).val) = ![(a 0).val, (a 1).val, (a 2).val] from
          funext fun | 0 | 1 | 2 => rfl]
        exact hbin.1 _ _ _ (ha 0) (ha 1) (ha 2),
      IdemAlg.isSubalg_univ _, Set.subset_univ _, fun a j _ ha => by
        change (w ![(a 0).val, (a 0).val, (a 1).val]).val < 2
        exact hbin.2.1 _ _ (by fin_cases j; · exact Or.inr (ha 1 (by decide))
                               · exact Or.inl (ha 0 (by decide)))⟩,
    ψ, fun t => by
      simp only [ψ, IdemAlg.pi_op, MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg_op, Fin.sum_univ_three]
      change (((w fun i => (t i 0).val).val : ℕ) : ZMod 2) = _
      rw [show (fun i : Fin 3 => (t i 0).val) = ![(t 0 0).val, (t 1 0).val, (t 2 0).val] from
        funext fun | 0 | 1 | 2 => rfl]; exact hbin.2.2 _ _ _,
    fun z => ⟨fun x => ⟨⟨z.val, lt_trans z.val_lt (by decide)⟩,
        by rw [Nat.lt_one_iff.mp x.isLt]; exact hdom _⟩,
      by fin_cases z <;> rfl⟩⟩

private theorem minFirst_twoVar_setup :
    let minFirst : (Fin 3 → Fin 3) → Fin 3 := fun x =>
      if x 0 = x 1 then x 2 else if x 0 = x 2 then x 1 else x 0
    let I2 : MultiSortedCSP := ⟨2, [[0, 1, 2], [0, 1]], []⟩
    ∃ (hw : ∀ a : Fin 3, minFirst (fun _ => a) = a) (hpoly : I2.HasPolymorphism 3 minFirst),
      (∀ a : Fin 3, a ∈ I2.domSet 3 0) ∧
      (∀ x : Fin I2.numVars,
        (I2.domWNUAlg 3 minFirst hw hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm 3) ∧
        (I2.domWNUAlg 3 minFirst hw hpoly x).IsBinAbsFree ∧
        (I2.domWNUAlg 3 minFirst hw hpoly x).IsCentralFree) ∧
      ∃ e1 : I2.domSet 3 1 ≃ ZMod 2,
        ∀ t : Fin 3 → I2.domSet 3 1,
          e1 ((I2.domWNUAlg 3 minFirst hw hpoly 1).op (IdemAlg.wnuOp 3) t) =
            ∑ i : Fin 3, e1 (t i) := by
  intro minFirst I2
  have hw : ∀ a : Fin 3, minFirst (fun _ => a) = a := fun _ => ite_eq_left rfl
  have hdom0 (a : Fin 3) : a ∈ I2.domSet 3 0 := by
    fin_cases a <;> exact show _ ∈ [0, 1, 2] from by decide
  have hdom1 (a : Fin 3) : a ∈ I2.domSet 3 1 ↔ a.val < 2 := by
    fin_cases a <;> exact show (_ ∈ [0, 1]) ↔ _ from by decide
  have h1p : (∀ a b c : Fin 3, a.val < 2 → b.val < 2 → c.val < 2 →
      (minFirst ![a, b, c]).val < 2 ∧
      ((minFirst ![a, b, c]).val : ZMod 2) =
        (a.val : ZMod 2) + (b.val : ZMod 2) + (c.val : ZMod 2)) ∧
      (∀ a b i : Fin 3, minFirst (Function.update (fun _ => a) i b) = b) := by decide
  have hvec (f : Fin 3 → Fin 3) : f = ![f 0, f 1, f 2] := funext fun | 0 | 1 | 2 => rfl
  have hpoly : I2.HasPolymorphism 3 minFirst := ⟨fun x hx a ha => by
    match x, hx with
    | 0, _ => exact hdom0 _
    | 1, _ =>
      rw [hdom1, hvec a]
      exact (h1p.1 _ _ _ ((hdom1 _).mp (ha 0)) ((hdom1 _).mp (ha 1)) ((hdom1 _).mp (ha 2))).1,
    fun _ h => nomatch h⟩
  obtain ⟨_, _, _, hBAF0, hCF0, _⟩ := IdemAlg.minFirstFin3_isGoodPC
  let e0 : I2.domSet 3 0 ≃ Fin 3 := ⟨Subtype.val, fun a => ⟨a, hdom0 a⟩, fun _ => rfl, fun _ => rfl⟩
  let e1 : I2.domSet 3 1 ≃ ZMod 2 :=
    ⟨fun a => (a.val.val : ZMod 2),
      fun z => ⟨⟨z.val, lt_trans z.val_lt (by decide)⟩, (hdom1 _).mpr z.val_lt⟩,
      fun ⟨a, ha⟩ => Subtype.ext (by
        fin_cases a <;> first | rfl | exact absurd ((hdom1 _).mp ha) (by decide)),
      fun z => by fin_cases z <;> rfl⟩
  have he1 (t : Fin 3 → I2.domSet 3 1) :
      e1 ((I2.domWNUAlg 3 minFirst hw hpoly 1).op (IdemAlg.wnuOp 3) t) = ∑ i : Fin 3, e1 (t i) := by
    change ((minFirst fun i => (t i).val).val : ZMod 2) = ∑ i : Fin 3, e1 (t i)
    simpa only [Fin.sum_univ_three, e1, Equiv.coe_fn_mk, hvec fun i => (t i).val] using
      (h1p.1 _ _ _ ((hdom1 _).mp (t 0).property) ((hdom1 _).mp (t 1).property)
        ((hdom1 _).mp (t 2).property)).2
  have hAbs1 : (I2.domWNUAlg 3 minFirst hw hpoly 1).IsAbsFree :=
    IdemAlg.isAbsFree_of_surjHom (A := IdemAlg.zmodSumWNUAlg 3 2 (by decide)) e1.symm
      (fun {n} g x => match n, g, x with
        | _, ⟨rfl⟩, x => e1.injective <| (e1.apply_symm_apply _).trans <|
            (Finset.sum_congr rfl fun i _ => (e1.apply_symm_apply _).symm).trans
              (he1 (e1.symm ∘ x)).symm)
      e1.symm.surjective (IdemAlg.isAbsFree_of_addCommGroup_sum
        (A := IdemAlg.zmodSumWNUAlg 3 2 (by decide)) fun _ => rfl)
  have hev (x : Fin I2.numVars) (a b : I2.domSet 3 x.val) (i : Fin 3) :
      (I2.domWNUAlg 3 minFirst hw hpoly x).eval (IdemAlg.wnuTerm 3)
        (Function.update (fun _ => a) i b) = b := Subtype.ext <| by
    simp only [IdemAlg.eval_wnuTerm, MultiSortedCSP.domWNUAlg, IdemAlg.wnuAlg_op]
    change minFirst (Subtype.val ∘ Function.update (fun _ => a) i b) = b.val
    rw [Function.comp_update]
    exact h1p.2 a.val b.val i
  have he0 : ∀ {n : ℕ} (f : (IdemAlg.wnuSig 3).toLanguage.Functions n) (x : Fin n → Fin 3),
      e0.symm ((IdemAlg.wnuAlg 3 minFirst fun _ => ite_eq_left rfl).op f x) =
        (I2.domWNUAlg 3 minFirst hw hpoly 0).op f (e0.symm ∘ x)
    | _, ⟨rfl⟩, _ => rfl
  refine ⟨hw, hpoly, hdom0, fun x => ⟨⟨⟨by decide, fun a b i j =>
      (hev x a b i).trans (hev x a b j).symm⟩, fun a b i => hev x a _ i⟩, ?_⟩, e1, he1⟩
  fin_cases x
  · exact ⟨fun B h1 h2 ⟨t, ht⟩ => hBAF0 (e0.symm ⁻¹' B) ⟨e0 h1.choose, h1.choose_spec⟩
        (fun hU => h2 (e0.symm.surjective.preimage_injective (hU.trans Set.preimage_univ.symm)))
        ⟨t, ht.preimage e0.symm he0⟩,
      fun C h1 h2 hC => hCF0 (e0.symm ⁻¹' C) ⟨e0 h1.choose, h1.choose_spec⟩
        (fun hU => h2 (e0.symm.surjective.preimage_injective (hU.trans Set.preimage_univ.symm)))
        (hC.preimage e0.symm he0)⟩
  · exact ⟨fun B h1 h2 ⟨t, ht⟩ => hAbs1 B h1 h2 ⟨2, t, ht⟩, fun C h1 h2 hC => hAbs1 C h1 h2 hC.1⟩

/-- Positive non-vacuity witness for `soundness_pc_quotient` and
`proj_preserved_of_pc_quotient`. -/
private example :
    let minFirst : (Fin 3 → Fin 3) → Fin 3 := fun x =>
      if x 0 = x 1 then x 2 else if x 0 = x 2 then x 1 else x 0
    let I2 : MultiSortedCSP := ⟨2, [[0, 1, 2], [0, 1]], []⟩
    ∃ (hw : ∀ a : Fin 3, minFirst (fun _ => a) = a) (hpoly : I2.HasPolymorphism 3 minFirst),
      I2.WellFormed 3 ∧ I2.IsCycleConsistent 3 ∧ I2.IsIrreducible 3 ∧
      (∀ x : Fin I2.numVars,
        (I2.domWNUAlg 3 minFirst hw hpoly x).IsSpecialWNUTerm (IdemAlg.wnuTerm 3) ∧
        (I2.domWNUAlg 3 minFirst hw hpoly x).IsBinAbsFree ∧
        (I2.domWNUAlg 3 minFirst hw hpoly x).IsCentralFree) ∧
      ∃ (hθ : (I2.domWNUAlg 3 minFirst hw hpoly 0).IsCong SetRel.id),
        (SetRel.id : SetRel (I2.domSet 3 0) (I2.domSet 3 0)) ≠ Set.univ ∧
        hθ.quotAlg.IsPolynomiallyComplete ∧
      ∃ ψ : (∀ x : Fin I2.numVars, I2.domSet 3 x.val) → ZMod 2,
        (∀ t : Fin 3 → (∀ x : Fin I2.numVars, I2.domSet 3 x.val),
          ψ ((IdemAlg.pi fun x => I2.domWNUAlg 3 minFirst hw hpoly x).op (IdemAlg.wnuOp 3) t) =
            ∑ i : Fin 3, ψ (t i)) ∧
        Function.Surjective ψ := by
  intro minFirst I2
  obtain ⟨hw, hpoly, hdom0, hvars, e1, he1⟩ := minFirst_twoVar_setup
  obtain ⟨_, _, hPC0, _, _, _⟩ := IdemAlg.minFirstFin3_isGoodPC
  let e0 : I2.domSet 3 0 ≃ Fin 3 := ⟨Subtype.val, fun a => ⟨a, hdom0 a⟩, fun _ => rfl, fun _ => rfl⟩
  let hθ : (I2.domWNUAlg 3 minFirst hw hpoly 0).IsCong SetRel.id := IdemAlg.isCong_id _
  let ψ : (∀ x : Fin I2.numVars, I2.domSet 3 x.val) → ZMod 2 := fun s => e1 (s 1)
  have hwf : I2.WellFormed 3 :=
    ⟨rfl, by decide, fun _ h => nomatch h⟩
  have hcc : I2.IsCycleConsistent 3 :=
    ⟨⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ _ _ _ p hp => by
      cases p with | nil => exact rfl | cons _ _ => exact nomatch hp.choose_spec.1.1⟩
  have hirr : I2.IsIrreducible 3 :=
    fun _ _ hwk _ _ _ ⟨_, hc, _⟩ => (nomatch (hwk.2.2 _ hc).choose_spec.1)
  refine ⟨hw, hpoly, hwf, hcc, hirr, hvars, hθ, fun hU => ?_,
    hPC0.of_equiv (e0.symm.trans (hθ.equivOfEqId rfl)) fun {n} f x => by
      rcases f with ⟨hnm⟩; subst hnm
      have hf : (⟨rfl⟩ : (IdemAlg.wnuSig 3).toLanguage.Functions 3) = IdemAlg.wnuOp 3 := rfl
      rw [hf]
      exact hθ.equivOfEqId_op rfl (IdemAlg.wnuOp 3) (e0.symm ∘ x),
    ψ, fun t => he1 fun i => t i 1,
    fun z => ⟨fun | 0 => ⟨0, hdom0 0⟩ | 1 => e1.symm z, e1.apply_symm_apply z⟩⟩
  have hmem : ((⟨0, hdom0 0⟩ : I2.domSet 3 0), (⟨1, hdom0 1⟩ : I2.domSet 3 0)) ∈ SetRel.id :=
    hU.symm ▸ Set.mem_univ _
  exact Fin.zero_ne_one (congrArg Subtype.val (SetRel.mem_id.mp hmem))

end Cslib.Complexity.FinCSP
