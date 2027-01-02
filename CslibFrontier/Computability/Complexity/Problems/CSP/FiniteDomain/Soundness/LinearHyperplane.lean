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

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.MainInduction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TreeCover
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Soundness.TypedProj
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.CrucialMultiDividing
import Mathlib.Algebra.Field.ZMod

/-!
# Affine-Hyperplane Soundness and Shared Additive-Projection Helpers

Internal support module for finite-domain CSP reduction soundness providing:
1. Domain-solution subalgebra helper (`isSubalg_domSolutionSet`) reused by `Soundness`.
2. Linear-hyperplane soundness (`soundness_linear_hyperplane_internal`) via
   `minLinear_fibre_reduction`, `zhuk_strong_induction`, `original_perfect_of_1c`, and the
   prime-splitting affine graph `L`.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.isSubalg_domSolutionSet`
* `Cslib.Complexity.FinCSP.soundness_linear_hyperplane_internal`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

public section

/-- Helper constructing the `IdemAlg.pi` solution subalgebra on variable domains. -/
theorem isSubalg_domSolutionSet {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) :
    (IdemAlg.pi fun x : Fin I.numVars => I.domWNUAlg d w hw_idem hpoly x).IsSubalg
      {s : ∀ x : Fin I.numVars, I.domSet d x.val | (fun x => (s x).val) ∈ I.solutionSet d} :=
  (isSubalg_solutionSet_wnu hw_idem hpoly).preimage
    (A := IdemAlg.pi fun x : Fin I.numVars => I.domWNUAlg d w hw_idem hpoly x)
    (fun s x => (s x).val) fun {n} f _ => match n, f with | _, ⟨rfl⟩ => rfl

end

/-! ### Internal decomposition for `soundness_linear_hyperplane_internal` -/

/-- Given a missed minimal-linear fibre `q` in which `I` is crucial, some constraint occurrence of
`I` carries a `Perfect` coordinate congruence `conAt (c.domRelSet d I) i` (via
`isParallelogram_and_conAt_of_crucial_multiDividing` when `q` misses the unique constraint, and
via `zhuk_strong_induction` and `original_perfect_of_1c` otherwise). -/
theorem exists_perfect_coord_of_crucial_minLinearFibre {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hlink : I.IsActiveLinked d) (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    (hBAF : ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree)
    (hsub_covers : ∀ (x : Fin I.numVars) (a : I.domSet d x.val),
      ∃ σ ∈ I.allCoversSolutionSet d w hw_idem hwf hpoly, σ x = a.val)
    (hsol : (I.solutionSet d).Nonempty)
    (q : ∀ x, Quotient (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid)
    (hcr : I.IsCrucialFor d w hw_idem hwf hpoly {σ | ∀ x : Fin I.numVars,
      ∃ hx : σ x ∈ I.domSet d x.val,
        Quotient.mk (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid
          ⟨σ x, hx⟩ = q x}) :
    ∃ (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length),
      IdemAlg.IsRectangularAt (I.constraints[k₀].domRelSet d I) i₀ ∧
      Perfect (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
        (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀)
        (conAt (I.constraints[k₀].domRelSet d I) i₀) := by
  let C : Fin I.numVars → Set (Fin d) := fun x =>
    {a | ∃ ha : a ∈ I.domSet d x.val,
      Quotient.mk (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid
        ⟨a, ha⟩ = q x}
  have hscope_pos (k : Fin I.constraints.length) : 0 < I.constraints[k].scope.length := by
    by_contra h0
    have hlen0 : I.constraints[k].scope.length = 0 := by omega
    obtain ⟨σ, hσd, hcs⟩ := hsol
    obtain ⟨_, hrel⟩ := hcs _ (List.getElem_mem k.isLt)
    have huniv : I.constraints[k].domRelSet d I = Set.univ :=
      Set.eq_univ_of_forall fun t => by
        have hteq : t = fun i => ⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem k.isLt)).1 _
            (List.getElem_mem i.isLt)⟩, hσd _⟩ :=
          funext fun i => (Nat.not_lt_zero i.val (hlen0 ▸ i.isLt)).elim
        rw [hteq]
        exact hrel
    exact (hcr.2 k).2.1.2.1.2.1 huniv
  rcases minLinear_fibre_reduction hw_idem hwf hcc.1 hpoly hspec hBAF q with hmiss | hgs
  · have hlen := constraints_length_eq_one_of_not_meets hmiss hcr
    let k₀ : Fin I.constraints.length := ⟨0, by omega⟩
    let i₀ : Fin I.constraints[k₀].scope.length := ⟨0, hscope_pos k₀⟩
    let c₀ := I.constraints[k₀]
    let hc₀ := (hwf.2.2 c₀ (List.getElem_mem k₀.isLt)).1
    let A := c₀.scopeAlg d I w hw_idem hpoly hc₀
    let R₀ := c₀.domRelSet d I
    let D₂ : ∀ i : Fin c₀.scope.length, Set (I.domSet d c₀.scope[i.val]) := fun i =>
      {a | a.val ∈ C ⟨c₀.scope[i.val], hc₀ _ (List.getElem_mem i.isLt)⟩}
    have hD₂ (i : Fin c₀.scope.length) :
        (A i).IsMultiDividing (A i).IsLinearCong Set.univ (D₂ i) := by
      let x : Fin I.numVars := ⟨c₀.scope[i.val], hc₀ _ (List.getElem_mem i.isLt)⟩
      have heq : {a | ((q x).out, a) ∈ minLinearCong (A i)} = D₂ i := Set.ext fun a => by
        change ((q x).out, a) ∈ minLinearCong (I.domWNUAlg d w hw_idem hpoly x) ↔
          ∃ ha : a.val ∈ I.domSet d x.val,
            Quotient.mk (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid
              ⟨a.val, ha⟩ = q x
        have hout := Quotient.out_eq (q x)
        exact ⟨fun h => ⟨a.property, (Quotient.sound h).symm.trans hout⟩,
          fun ⟨_, ha⟩ => Quotient.exact (hout.trans ha.symm)⟩
      rw [← heq]
      exact minLinear_isMultiDividing (hspec x) (q x).out
    obtain ⟨σ₀, hσ₀⟩ := hsol
    obtain ⟨hpar, hcon⟩ := isParallelogram_and_conAt_of_crucial_multiDividing A
      (fun i => (hspec ⟨_, hc₀ _ (List.getElem_mem i.isLt)⟩).hasTaylorTerm)
      (hcr.2 k₀).2.1 true
      (fun i => .refl ⟨(q ⟨_, hc₀ _ (List.getElem_mem i.isLt)⟩).out, trivial⟩ (isSubalg_univ _))
      hD₂
      ⟨fun i => ⟨σ₀ ⟨_, hc₀ _ (List.getElem_mem i.isLt)⟩, hσ₀.1 _⟩,
        (hσ₀.2 c₀ (List.getElem_mem k₀.isLt)).2, fun _ => trivial⟩
      (Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htR, htD⟩ => hmiss fun c hc => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨t, htR, htD⟩)
      (fun R' hR'_sub hR'_ss =>
        let ⟨σ, hσC, hd, _, hmem⟩ := (hcr.2 k₀).2.2 R' hR'_sub hR'_ss
        ⟨fun i => ⟨σ ⟨_, hc₀ _ (List.getElem_mem i.isLt)⟩, hd _⟩, hmem, fun i => hσC _⟩)
    obtain ⟨_, hlin, hcov_sub⟩ := hcon i₀
    have hcov : (A i₀).irredCongCover (conAt R₀ i₀) = Set.univ :=
      Set.eq_univ_of_subset hcov_sub Set.univ_prod_univ
    exact ⟨k₀, i₀, isRectangularAt_of_hasParallelogram hpar i₀,
      perfect_of_isLinearCong_cover_univ (hspec ⟨_, hc₀ _ (List.getElem_mem i₀.isLt)⟩) hlin hcov⟩
  · obtain ⟨hpar_all, h1b | h1c⟩ := (zhuk_strong_induction d m (totalBoxCard C)).1
      hw_idem hwf hcc hirr hpoly hspec le_rfl hgs hcr
    · have hcs_pos : 0 < I.constraints.length := by
        by_contra h0
        have hnil : I.constraints = [] := List.length_eq_zero_iff.mp (by omega)
        let σ : Fin I.numVars → Fin d := fun x => (q x).out.val
        exact Set.eq_empty_iff_forall_notMem.mp hcr.1 σ
          ⟨⟨fun x => (q x).out.property, fun c hc => nomatch (hnil ▸ hc)⟩,
           fun x => ⟨(q x).out.property, Quotient.out_eq (q x)⟩⟩
      let k₀ : Fin I.constraints.length := ⟨0, hcs_pos⟩
      let i₀ : Fin I.constraints[k₀].scope.length := ⟨0, hscope_pos k₀⟩
      exact ⟨k₀, i₀, isRectangularAt_of_hasParallelogram (hpar_all k₀) i₀,
        perfect_of_connectedLinearType_linked hw_idem hwf hcc hlink hpoly hspec
          (fun j => (hcr.2 j).2.1) h1b.2 k₀ i₀⟩
    · obtain ⟨J, S, hwfJ, hpolyJ, Υ, hwfΥ, hpolyΥ, heJ, _, hcrJ, hnΥ, hdΥ, hcΥ, hccΥ, hlocΥ,
        hlinkΥ, _, hnsΥ, hconnΥ⟩ := h1c
      obtain ⟨b, hb, i₀, hperf⟩ := original_perfect_of_1c hw_idem hcr hsub_covers hspec heJ hcrJ
        hwfΥ hpolyΥ hnΥ hdΥ hcΥ hccΥ hlocΥ hnsΥ hlinkΥ hconnΥ
      obtain ⟨k₀, hk₀, rfl⟩ := List.mem_iff_getElem.mp hb
      exact ⟨⟨k₀, hk₀⟩, i₀, isRectangularAt_of_hasParallelogram (hpar_all ⟨k₀, hk₀⟩) i₀, hperf⟩

/-- Given a `Perfect` rectangular coordinate congruence on some constraint of `I`, a satisfiable
fibre `a₀`, and a missed fibre `b`, the graph relation `L ⊆ (∏ ZMod (q r)) × ZMod p` is functional
and cuts out `{a | (I.solutionSet d ∩ U a).Nonempty}` as a single-prime codimension-1 affine
hyperplane via `wnuSumMap_shift_spec`. -/
theorem isEmptyFullOrCodimOne_of_perfect_coord {d m k : ℕ} [NeZero m] (hm : 2 ≤ m)
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    {q : Fin k → ℕ} (hq : ∀ r, (q r).Prime)
    (φ : (∀ r : Fin k, ZMod (q r)) → ∀ x : Fin I.numVars,
      Quotient (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid)
    (hφ : ∀ t : Fin m → (∀ r : Fin k, ZMod (q r)),
      φ (fun r => ∑ i : Fin m, t i r) =
        (IdemAlg.pi fun x =>
          (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).quotAlg).op
            (wnuOp m) (φ ∘ t)) :
    let U := fun a => {σ : Fin I.numVars → Fin d | ∀ x : Fin I.numVars,
      ∃ hx : σ x ∈ I.domSet d x.val,
        Quotient.mk (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid
          ⟨σ x, hx⟩ = φ a x}
    (∀ a, I.solutionSet d ∩ U a = ∅ → I.IsCrucialFor d w hw_idem hwf hpoly (U a)) →
    ∀ (a₀ : ∀ r : Fin k, ZMod (q r)), (I.solutionSet d ∩ U a₀).Nonempty →
    ∀ (b : ∀ r : Fin k, ZMod (q r)), I.solutionSet d ∩ U b = ∅ →
    ∀ (k₀ : Fin I.constraints.length) (i₀ : Fin I.constraints[k₀].scope.length),
      IsRectangularAt (I.constraints[k₀].domRelSet d I) i₀ →
      Perfect (I.constraints[k₀].scopeAlg d I w hw_idem hpoly
        (hwf.2.2 _ (List.getElem_mem k₀.isLt)).1 i₀)
        (conAt (I.constraints[k₀].domRelSet d I) i₀) →
      IsEmptyFullOrCodimOne {a | (I.solutionSet d ∩ U a).Nonempty} := by
  classical
  intro U hcruc_all a₀ ha₀ b hbE k₀ i₀ hrect hperf
  have : ∀ r, NeZero (q r) := fun r => ⟨(hq r).ne_zero⟩
  obtain ⟨hirr, hc, p, hp, f, hf_sum, hf_zero⟩ := hperf
  have : Fact p.Prime := ⟨hp⟩
  let c₀ := I.constraints[k₀]
  let hc₀ := (hwf.2.2 c₀ (List.getElem_mem k₀.isLt)).1
  let A := c₀.scopeAlg d I w hw_idem hpoly hc₀
  let R₀ := c₀.domRelSet d I
  let ωstar := (A i₀).irredCongCover (conAt R₀ i₀)
  let x₀ : Fin I.numVars := ⟨c₀.scope[i₀.val], hc₀ _ (List.getElem_mem i₀.isLt)⟩
  obtain ⟨hR'_sub, hR'_ss⟩ :=
    cover_enlargement_strict_subalg A i₀ ((hcruc_all b hbE).2 k₀).2.1 hrect
  let mkTup (σ : Fin I.numVars → Fin d) (hd : ∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val)
      (j : Fin I.constraints.length) (i : Fin _) : I.domSet d I.constraints[j].scope[i.val] :=
    ⟨σ ⟨_, (hwf.2.2 _ (List.getElem_mem j.isLt)).1 _ (List.getElem_mem i.isLt)⟩, hd _⟩
  let L : Set ((∀ r : Fin k, ZMod (q r)) × ZMod p) :=
    {az | ∃ (σ : _) (hd : ∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val)
        (a' : I.domSet d c₀.scope[i₀.val]) (hω : (⟨σ x₀, hd x₀⟩, a') ∈ ωstar),
      σ ∈ U az.1 ∧ (∀ j ≠ k₀, (fun i => (mkTup σ hd j i).val) ∈ I.constraints[j].relSet d) ∧
      Function.update (mkTup σ hd k₀) i₀ a' ∈ R₀ ∧ f ⟨(⟨σ x₀, hd x₀⟩, a'), hω⟩ = az.2}
  have hL_zero_iff (a) : (a, (0 : ZMod p)) ∈ L ↔ (I.solutionSet d ∩ U a).Nonempty := by
    refine ⟨?_, fun ⟨σ, ⟨hd, hcs⟩, hσU⟩ => ?_⟩
    · rintro ⟨σ, hd, a', hω, hσU, hother, hupd, hf0⟩
      refine ⟨σ, ⟨hd, fun c hm => ?_⟩, hσU⟩
      obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hm
      refine ⟨fun i => (hwf.2.2 _ (List.getElem_mem hj_lt)).1 _ (List.getElem_mem i.isLt), ?_⟩
      by_cases hj : ⟨j, hj_lt⟩ = k₀
      · cases hj
        have hmem : Function.update (mkTup σ hd ⟨j, hj_lt⟩) i₀ (mkTup σ hd ⟨j, hj_lt⟩ i₀) ∈ R₀ :=
          ((hf_zero ⟨_, hω⟩).mp hf0 (mkTup σ hd ⟨j, hj_lt⟩)).mpr hupd
        rwa [Function.update_eq_self] at hmem
      · exact hother ⟨j, hj_lt⟩ hj
    · have hωr := (irredCongCover_spec hirr).2.2.1.subset (hirr.1.1.refl (⟨σ x₀, hd x₀⟩))
      exact ⟨σ, hd, ⟨σ x₀, hd x₀⟩, hωr, hσU, fun j _ => (hcs _ (List.getElem_mem j.isLt)).2,
        Eq.mpr (congrArg (· ∈ R₀) (Function.update_eq_self i₀ (mkTup σ hd k₀)))
          (hcs c₀ (List.getElem_mem k₀.isLt)).2, (hf_zero ⟨_, hωr⟩).mpr (hirr.1.1.refl _)⟩
  have hL_tot (a) : ∃ z : ZMod p, (a, z) ∈ L :=
    if hne : (I.solutionSet d ∩ U a).Nonempty then ⟨0, (hL_zero_iff a).mpr hne⟩
    else let ⟨σ, hσU, hd, hother, a', hupd, hω⟩ :=
      ((hcruc_all a (Set.not_nonempty_iff_eq_empty.mp hne)).2 k₀).2.2 _ hR'_sub hR'_ss
      ⟨f ⟨(⟨σ x₀, hd x₀⟩, a'), hω⟩, σ, hd, a', hω, hσU, hother, hupd, rfl⟩
  have hfst_sum (u : Fin m → (∀ r : Fin k, ZMod (q r)) × ZMod p) :
      (∑ l, u l).1 = fun r => ∑ l, (u l).1 r :=
    Prod.fst_sum.trans <| funext fun r => Finset.sum_apply r Finset.univ fun l => (u l).1
  have hL_sum (u : Fin m → (∀ r : Fin k, ZMod (q r)) × ZMod p) (hu : ∀ l, u l ∈ L) :
      (∑ l, u l) ∈ L := by
    choose σ hd a' hω hσU hother hupd hf_eq using hu
    let σ' x := w fun l => σ l x
    have hd' x := hpoly.1 x.val x.isLt (fun l => σ l x) fun l => hd l x
    refine ⟨σ', hd', (A i₀).op (wnuOp m) a', hc.2.op_mem (wnuOp m) (fun l => (_, a' l)) hω,
      fun x => ⟨hd' x, by
        let hq := isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)
        rw [hfst_sum u, congrFun (hφ fun l => (u l).1) x, pi_op]
        exact (hq.quotAlg_op_mk (wnuOp m) fun l => ⟨σ l x, hd l x⟩).symm.trans
          (congrArg (hq.quotAlg.op (wnuOp m)) (funext fun l => (hσU l x).2))⟩,
      fun j hj => hpoly.2 _ (List.getElem_mem j.isLt)
        (fun l i => (mkTup (σ l) (hd l) j i).val) fun l => hother l j hj,
      (update_pi_op A (wnuOp m) (fun l => mkTup (σ l) (hd l) k₀) i₀ a').symm ▸
        ((hcruc_all b hbE).2 k₀).2.1.2.1.1.op_mem (wnuOp m)
          (fun l => Function.update (mkTup (σ l) (hd l) k₀) i₀ (a' l)) hupd,
      (hf_sum fun l => ⟨(_, a' l), hω l⟩).trans
        ((Finset.sum_congr rfl fun l _ => hf_eq l).trans Prod.snd_sum.symm)⟩
  have hM := Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum hm hL_sum
  have ha₀L : (a₀, (0 : ZMod p)) ∈ L := (hL_zero_iff a₀).mpr ha₀
  have hb0 : (b, (0 : ZMod p)) ∉ L := fun h =>
    ((hL_zero_iff b).mp h).elim fun σ hσ => Set.notMem_empty σ (hbE ▸ hσ)
  have hL_a0 (z : ZMod p) (hz : (a₀, z) ∈ L) : z = 0 := by_contra fun hne => by
    have hnsmul : ∀ n : ℕ, (a₀, n • z) ∈ L := Nat.rec (by simpa only [zero_nsmul] using ha₀L)
      fun n ih => by simpa only [Prod.mk_sub_mk, Prod.mk_add_mk, sub_self, zero_add, sub_zero,
        succ_nsmul] using hM (a₀, n • z) ih (a₀, 0) ha₀L (a₀, z) hz
    obtain ⟨zb, hzb⟩ := hL_tot b
    have hsm : (zb * z⁻¹).val • z = zb := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    exact hb0 (by
      simpa only [Prod.mk_sub_mk, Prod.mk_add_mk, sub_add_cancel, sub_self, zero_add] using
        hM (b, zb) hzb (a₀, zb) (hsm ▸ hnsmul (zb * z⁻¹).val) (a₀, 0) ha₀L)
  have hL_fun {a} {z₁ z₂ : ZMod p} (h1 : (a, z₁) ∈ L) (h2 : (a, z₂) ∈ L) : z₁ = z₂ :=
    sub_eq_zero.mp <| hL_a0 (z₁ - z₂) <| by
      simpa only [Prod.mk_sub_mk, Prod.mk_add_mk, sub_self, zero_add, add_zero] using
        hM (a, z₁) h1 (a, z₂) h2 (a₀, 0) ha₀L
  let ℓ a : ZMod p := (hL_tot a).choose
  have hℓ_spec a : (a, ℓ a) ∈ L := (hL_tot a).choose_spec
  have hℓ_eq := wnuSumMap_shift_spec hm hq hp ℓ fun t => hL_fun (hℓ_spec _) <|
    (Prod.ext (hfst_sum fun l => (t l, ℓ (t l))) Prod.snd_sum :
      (∑ l, (t l, ℓ (t l))) = (fun r => ∑ l, t l r, ∑ l, ℓ (t l))) ▸
      hL_sum (fun l => (t l, ℓ (t l))) fun l => hℓ_spec (t l)
  have hS_iff a : a ∈ {a | (I.solutionSet d ∩ U a).Nonempty} ↔ ℓ a = 0 :=
    (hL_zero_iff a).symm.trans ⟨fun h => hL_fun (hℓ_spec a) h, fun h => h ▸ hℓ_spec a⟩
  refine Or.inr (Or.inr ⟨p, hp, fun r _ => ℓ (Pi.single r 1) - ℓ 0, -ℓ 0, ?_,
    fun a => (hS_iff a).trans (by rw [hℓ_eq a, add_eq_zero_iff_eq_neg'])⟩)
  by_contra! hall
  have hconst a : ℓ a = ℓ 0 := (hℓ_eq a).trans <| by
    rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with hr; exacts [mul_eq_zero_of_left (hall r hr) _, rfl], add_zero]
  exact hb0 (((hconst b).trans ((hconst a₀).symm.trans ((hS_iff a₀).mp ha₀))) ▸ hℓ_spec b)

public section

/-- Empty, universal, or single-prime codimension-1 affine hyperplane characterization of feasible
minimal-linear fibres for `2 ≤ m`. -/
theorem soundness_linear_hyperplane_internal
    {d m k : ℕ} [NeZero m] (hm : 2 ≤ m) {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hcc : I.IsCycleConsistent d) (hirr : I.IsIrreducible d)
    (hlink : I.IsActiveLinked d) (hpoly : I.HasPolymorphism d w)
    (hspec : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSpecialWNUTerm (wnuTerm m))
    (hBAF : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpoly x).IsBinAbsFree)
    (hsub_covers : ∀ (x : Fin I.numVars) (a : I.domSet d x.val),
      ∃ σ ∈ I.allCoversSolutionSet d w hw_idem hwf hpoly, σ x = a.val)
    {q : Fin k → ℕ} (hq : ∀ r, (q r).Prime)
    (φ : (∀ r : Fin k, ZMod (q r)) → ∀ x : Fin I.numVars,
      Quotient (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid)
    (hφ : ∀ t : Fin m → (∀ r : Fin k, ZMod (q r)),
      φ (fun r => ∑ i : Fin m, t i r) =
        (IdemAlg.pi fun x =>
          (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).quotAlg).op
            (wnuOp m) (φ ∘ t)) :
    let U := fun a => {σ : Fin I.numVars → Fin d | ∀ x : Fin I.numVars,
      ∃ hx : σ x ∈ I.domSet d x.val,
        Quotient.mk (isCong_minLinearCong (I.domWNUAlg d w hw_idem hpoly x)).setoid
          ⟨σ x, hx⟩ = φ a x}
    (∀ a, I.solutionSet d ∩ U a = ∅ → I.IsCrucialFor d w hw_idem hwf hpoly (U a)) →
      IsEmptyFullOrCodimOne {a | (I.solutionSet d ∩ U a).Nonempty} := by
  intro U hcruc_all
  let S := {a | (I.solutionSet d ∩ U a).Nonempty}
  rcases S.eq_empty_or_nonempty with hE | ⟨a₀, ha₀⟩
  · exact Or.inl hE
  by_cases hU : S = Set.univ
  · exact Or.inr (Or.inl hU)
  obtain ⟨b, hb⟩ := Set.nonempty_compl.mpr hU
  have hbE : I.solutionSet d ∩ U b = ∅ := Set.not_nonempty_iff_eq_empty.mp hb
  obtain ⟨k₀, i₀, hrect, hperf⟩ := exists_perfect_coord_of_crucial_minLinearFibre hw_idem hwf hcc
    hirr hlink hpoly hspec hBAF hsub_covers ⟨ha₀.choose, ha₀.choose_spec.1⟩ (φ b)
    (hcruc_all b hbE)
  exact isEmptyFullOrCodimOne_of_perfect_coord hm hw_idem hwf hpoly hq φ hφ hcruc_all
    a₀ ha₀ b hbE k₀ i₀ hrect hperf

end

end Cslib.Complexity.FinCSP
