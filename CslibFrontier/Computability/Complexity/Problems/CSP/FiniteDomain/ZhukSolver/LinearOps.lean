/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine.MultiPrime
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Defs
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.LinearCore
public import CslibFrontier.Logics.Polymorphism.Rectangularity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import CslibFrontier.Foundations.Data.ZMod.SubgroupEquations
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Linear Quotient Projection, Origin Shifting, and Pivot Cuts

Internal linear-algebra operations module for the finite-domain CSP Zhuk solver building on
`ZhukSolver.LinearCore` (multi-coordinate solving and affine hull) with semantic specifications
and uniform multi-tape `ComputableInPolyTime` certificates for:
1. Uniform affine projection of a minimal-linear coset onto any valid output quotient
   (`multiPrimeLinearProject`), handling constant coordinates on singleton or nontrivial domains
   and primes absent from the source coset's moduli.
2. Origin shifting (`shiftBlockOrigin`), frame-point evaluation (`evalFramePoint`), and exact
   pivot hyperplane cutting (`multiPrimePivotCut`) with strict `sumFinrank` descent.

## Main definitions

No new public definitions.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.multiPrimeLinearProject_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.shiftBlockOrigin_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.multiPrimePivotCut_spec`
* `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_multiPrimeLinearProject`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_multiPrimePivotCut`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_shiftBlockOrigin`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_evalFramePoint`

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [H. Chen, *A Rendezvous of Logic, Complexity, and Algebra*][Chen2006CSP]
-/

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.FieldOps Cslib.Logic Cslib.Logic.Polymorphism Turing.MultiTapeTM


/-- Existence of `ZMod p`-linear coefficients expressing `c_out.eval - c_out.eval a₀` in terms of
the same-variable same-prime coordinates of a minimal prime-linear quotient `q_min`. -/
theorem exists_linearCoord_coeffs {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hm : 2 ≤ m) (hpoly : I.HasPolymorphism d w) {q_min : MultiLinearQuot} {c_out : LinearCoord}
    (hqmin : IsValidLinearQuot d I w q_min)
    (hmin : ∀ x : Fin I.numVars, (I.domSet d x.val).Nontrivial →
      ∀ a b : I.domSet d x.val,
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) →
        (a, b) ∈ IdemAlg.minLinearCong (I.domWNUAlg d w hw_idem hpoly x))
    (hcout : IsValidLinearQuot d I w [c_out]) {b₀ : Fin d} (hb₀ : b₀ ∈ I.domSet d c_out.var) :
    let inCoords := (List.range q_min.length).filter fun k =>
      let ck := q_min.getD k default
      decide (ck.var = c_out.var) && decide (ck.prime = c_out.prime)
    ∃ μ : Fin inCoords.length → ZMod c_out.prime,
      ∀ a ∈ I.domSet d c_out.var,
        ∑ j : Fin inCoords.length, μ j *
          ((((q_min.getD (inCoords.getD j.val 0) default).table.getD a.val 0 : ℕ) :
              ZMod c_out.prime) -
            (((q_min.getD (inCoords.getD j.val 0) default).table.getD b₀.val 0 : ℕ) :
              ZMod c_out.prime)) =
          c_out.eval a.val - c_out.eval b₀.val := by
  obtain ⟨hx, hp, _, _, _, hc_hom⟩ := hcout c_out (List.mem_singleton_self _)
  intro inCoords
  by_cases hconst : ∀ a ∈ I.domSet d c_out.var, c_out.eval a.val = c_out.eval b₀.val
  · exact ⟨0, fun a ha => by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, hconst a ha, sub_self]⟩
  push Not at hconst
  obtain ⟨b₁, hb₁, hb₁_ne⟩ := hconst
  have : Fact c_out.prime.Prime := ⟨hp⟩
  let x : Fin I.numVars := ⟨c_out.var, hx⟩
  let A := I.domWNUAlg d w hw_idem hpoly x
  let f_out : I.domSet d c_out.var → ZMod c_out.prime := fun a => c_out.eval a.val.val
  have hf_op (t : Fin m → I.domSet d c_out.var) :
      f_out (A.op (IdemAlg.wnuOp m) t) = ∑ k : Fin m, f_out (t k) :=
    hc_hom (fun k => (t k).val) (fun k => (t k).property)
  have hsub_θ := IdemAlg.minLinearCong_subset_ker_of_wnuSum A hm hp f_out hf_op
  let Q := {k : Fin q_min.length // q_min[k.val].var = c_out.var}
  have hqP (k : Q) : q_min[k.val.val].prime.Prime := (hqmin _ (List.getElem_mem k.val.isLt)).2.1
  have : ∀ k : Q, Fact q_min[k.val.val].prime.Prime := fun k => ⟨hqP k⟩
  let ψ : I.domSet d c_out.var → (∀ k : Q, ZMod q_min[k.val.val].prime) × ZMod c_out.prime :=
    fun a => (fun k => q_min[k.val.val].eval a.val.val, f_out a)
  obtain ⟨K, hK, _, _⟩ := IdemAlg.exists_shiftedProjSubgroup hm A (IdemAlg.isSubalg_univ A) ψ
    (fun t => Prod.ext (funext fun r => by
      have hhom := (hqmin _ (List.getElem_mem r.val.isLt)).2.2.2.2.2 (fun k => (t k).val)
        (fun k => r.property.symm ▸ (t k).property)
      simpa only [ψ, Prod.fst_sum, Finset.sum_apply, A, MultiSortedCSP.domWNUAlg,
        IdemAlg.wnuAlg_op] using hhom)
      (by simpa only [ψ, Prod.snd_sum] using hf_op t)) (Set.mem_univ ⟨b₀, hb₀⟩)
  have hin (j : Fin inCoords.length) : inCoords.getD j.val 0 < q_min.length ∧
      (q_min.getD (inCoords.getD j.val 0) default).var = c_out.var ∧
      (q_min.getD (inCoords.getD j.val 0) default).prime = c_out.prime := by
    have hm' := List.mem_filter.mp
      (List.getD_eq_getElem inCoords 0 j.isLt ▸ List.getElem_mem j.isLt)
    exact ⟨List.mem_range.mp hm'.1, of_decide_eq_true ((Bool.and_eq_true _ _).mp hm'.2).1,
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hm'.2).2⟩
  let idxQ (j : Fin inCoords.length) : Q :=
    ⟨⟨inCoords.getD j.val 0, (hin j).1⟩, by
      simpa only [List.getD_eq_getElem q_min default (hin j).1] using (hin j).2.1⟩
  have hidxP (j : Fin inCoords.length) : q_min[(idxQ j).val.val].prime = c_out.prime := by
    simpa only [idxQ, List.getD_eq_getElem q_min default (hin j).1] using (hin j).2.2
  let castZ : ∀ {m₁ m₂ : ℕ}, m₁ = m₂ → ZMod m₁ →+ ZMod m₂ := fun h => h ▸ AddMonoidHom.id _
  let proj : ((∀ k : Q, ZMod q_min[k.val.val].prime) × ZMod c_out.prime) →+
      (Fin inCoords.length → ZMod c_out.prime) :=
    { toFun := fun z j => castZ (hidxP j) (z.1 (idxQ j))
      map_zero' := funext fun j => (castZ (hidxP j)).map_zero
      map_add' := fun _ _ => funext fun j => (castZ (hidxP j)).map_add _ _ }
  have hcast_inj {m₁ m₂ : ℕ} (h : m₁ = m₂) : Function.Injective (castZ h) := by
    cases h
    exact Function.injective_id
  have hker : ∀ z ∈ K, proj z = 0 → z.2 = 0 := fun z hz hpz =>
    Cslib.ForMathlib.ZMod.addSubgroup_snd_eq_zero_of_samePrime (Set.finite_range _) hp K
      (fun w hw h0 => by
        obtain ⟨a₃, _, ha₃⟩ := (hK w).mp hw
        have hnt : (I.domSet d c_out.var).Nontrivial :=
          ⟨b₀, hb₀, b₁, hb₁, fun he => hb₁_ne (he ▸ rfl)⟩
        have hf₃ := hsub_θ a₃ ⟨b₀, hb₀⟩ (hmin x hnt a₃ ⟨b₀, hb₀⟩ fun c hc hcv => by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
          simpa only [ψ, Prod.fst_add, Pi.add_apply, h0 ⟨⟨idx, hidx⟩, hcv⟩, add_zero] using
            congrFun (congrArg Prod.fst ha₃) ⟨⟨idx, hidx⟩, hcv⟩)
        simpa only [ψ, Prod.snd_add, hf₃, add_eq_left] using (congrArg Prod.snd ha₃).symm)
      hz fun k hkp => by
        have hi : k.val.val ∈ inCoords := List.mem_filter.mpr ⟨List.mem_range.mpr k.val.isLt, by
          simp only [Bool.and_eq_true, decide_eq_true_eq,
            List.getD_eq_getElem q_min default k.val.isLt, k.property, hkp, and_self]⟩
        have hlt := List.idxOf_lt_length_of_mem hi
        have hidx : idxQ ⟨inCoords.idxOf k.val.val, hlt⟩ = k := Subtype.ext (Fin.ext
          ((List.getD_eq_getElem inCoords 0 hlt).trans (List.getElem_idxOf hlt)))
        exact hidx ▸ hcast_inj (hidxP ⟨inCoords.idxOf k.val.val, hlt⟩)
          ((congrFun hpz _).trans (castZ _).map_zero.symm)
  obtain ⟨μ, hμ⟩ := Cslib.ForMathlib.ZMod.exists_linear_extend_of_ker_trivial hp K proj
    (AddMonoidHom.snd _ _) hker
  refine ⟨μ, fun a ha => ?_⟩
  have hcast_n : ∀ {m₁ : ℕ} (h : m₁ = c_out.prime) (n : ℕ),
      castZ h (n : ZMod m₁) = (n : ZMod c_out.prime)
    | _, rfl, _ => rfl
  have hpr (y : I.domSet d c_out.var) (j : Fin inCoords.length) : proj (ψ y) j =
      (((q_min.getD (inCoords.getD j.val 0) default).table.getD y.val.val 0 : ℕ) :
        ZMod c_out.prime) := by
    have hget : q_min.getD (inCoords.getD j.val 0) default = q_min[(idxQ j).val.val] :=
      List.getD_eq_getElem q_min default (hin j).1
    change castZ (hidxP j) ((q_min[(idxQ j).val.val].table.getD y.val.val 0 : ℕ) : ZMod _) = _
    rw [hget]
    exact hcast_n (hidxP j) _
  simpa only [map_sub, Pi.sub_apply, hpr, AddMonoidHom.snd_apply] using
    hμ (ψ ⟨a, ha⟩ - ψ ⟨b₀, hb₀⟩) ((hK _).mpr ⟨⟨a, ha⟩, Set.mem_univ _, (add_sub_cancel _ _).symm⟩)

/-- Affine-map coefficient extraction correctness for `linearCoordAffineCoeffs` on a minimal
prime-linear quotient (uniformly covering constant and non-constant coordinates). -/
theorem linearCoordAffineCoeffs_spec {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hm : 2 ≤ m) (hpoly : I.HasPolymorphism d w) {q_min : MultiLinearQuot} {c_out : LinearCoord}
    (hne : (I.domSet d c_out.var).Nonempty)
    (hqmin : IsValidLinearQuot d I w q_min)
    (hmin : ∀ x : Fin I.numVars, (I.domSet d x.val).Nontrivial →
      ∀ a b : I.domSet d x.val,
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) →
        (a, b) ∈ IdemAlg.minLinearCong (I.domWNUAlg d w hw_idem hpoly x))
    (hcout : IsValidLinearQuot d I w [c_out]) :
    let (off, pairs) := linearCoordAffineCoeffs d I q_min c_out
    (∀ p ∈ pairs, p.1 < q_min.length ∧ (q_min.getD p.1 default).prime = c_out.prime ∧
      (q_min.getD p.1 default).var = c_out.var) ∧
    ∀ a ∈ I.domSet d c_out.var,
      c_out.eval a.val =
        ((off : ℕ) : ZMod c_out.prime) +
          (pairs.map fun p =>
            ((p.2 : ℕ) : ZMod c_out.prime) *
              (((q_min.getD p.1 default).table.getD a.val 0 : ℕ) : ZMod c_out.prime)).sum := by
  obtain ⟨hx, hp, _, _, _, _⟩ := hcout c_out (List.mem_singleton_self _)
  have : Fact c_out.prime.Prime := ⟨hp⟩
  let hLaw : (zmodBinOps c_out.prime).Lawful (Nat.cast : ℕ → ZMod c_out.prime) c_out.prime :=
    zmodBinOps_lawful
  dsimp only [linearCoordAffineCoeffs]
  set p := c_out.prime
  set ops := zmodBinOps p
  set dom := canonDom d (I.domains.getD c_out.var [])
  set a₀ := dom.getD 0 0
  set inCoords := (List.range q_min.length).filter fun k =>
    let ck := q_min.getD k default
    decide (ck.var = c_out.var) && decide (ck.prime = p)
  set rows := inCoords.map fun k =>
    let ck := q_min.getD k default
    let u₀ := ops.norm (ck.table.getD a₀ 0)
    dom.map fun a => ops.sub (ops.norm (ck.table.getD a 0)) u₀
  set rhs := dom.map fun a =>
    ops.sub (ops.norm (c_out.table.getD a 0)) (ops.norm (c_out.table.getD a₀ 0))
  set lam := ops.vecMulSolveWord dom.length rows rhs
  refine ⟨fun pair hpair => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hpair
    have hm' := List.mem_filter.mp
      (List.getD_eq_getElem inCoords 0 (List.mem_range.mp hj) ▸ List.getElem_mem _)
    exact ⟨List.mem_range.mp hm'.1, of_decide_eq_true ((Bool.and_eq_true _ _).mp hm'.2).2,
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hm'.2).1⟩
  have hdom_mem (a : ℕ) : a ∈ dom ↔ ∃ b : Fin d, b.val = a ∧ b ∈ I.domSet d c_out.var := by
    simp only [dom, canonDom, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq,
      MultiSortedCSP.domSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, b, hb, hba⟩ => ⟨⟨a, ha⟩, rfl, hba ▸ hb⟩,
      fun ⟨b, hba, hb⟩ => hba ▸ ⟨b.isLt, b.val, hb, rfl⟩⟩
  have hdom_ne : 0 < dom.length := by
    obtain ⟨b, hb⟩ := hne
    exact List.length_pos_of_mem ((hdom_mem b.val).mpr ⟨b, rfl, hb⟩)
  obtain ⟨b₀, hb₀_val, hb₀_mem⟩ := (hdom_mem a₀).mp
    (by simpa only [a₀, List.getD_eq_getElem dom 0 hdom_ne] using List.getElem_mem hdom_ne)
  let u (j : Fin inCoords.length) (a : ℕ) : ZMod p :=
    (((q_min.getD (inCoords.getD j.val 0) default).table.getD a 0 : ℕ) : ZMod p)
  let lamF : Fin inCoords.length → ZMod p := fun j => ((lam.getD j.val ops.zero : ℕ) : ZMod p)
  let M : Matrix (Fin rows.length) (Fin dom.length) (ZMod p) :=
    Matrix.of fun j l => ((rows[j].getD l.val ops.zero : ℕ) : ZMod p)
  let rhsF : Fin dom.length → ZMod p := fun l => ((rhs.getD l.val ops.zero : ℕ) : ZMod p)
  have hrows_len : rows.length = inCoords.length := List.length_map _
  have hM_eq (j : Fin rows.length) (l : Fin dom.length) :
      M j l = u (j.cast hrows_len) dom[l.val] - u (j.cast hrows_len) a₀ := by
    have hj : j.val < inCoords.length := hrows_len ▸ j.isLt
    simp only [M, Matrix.of_apply, Fin.getElem_fin, rows, List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l.isLt,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
      hLaw.toRing_sub, hLaw.toRing_norm, u, Fin.val_cast]
  have hrhs_eq (l : Fin dom.length) : rhsF l = c_out.eval dom[l.val] - c_out.eval a₀ := by
    simp only [rhsF, rhs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem l.isLt, Option.map_some, Option.getD_some,
      hLaw.toRing_sub, hLaw.toRing_norm, LinearCoord.eval]
  obtain ⟨μ, hμ⟩ := exists_linearCoord_coeffs hw_idem hm hpoly hqmin hmin hcout hb₀_mem
  have hsol : Matrix.vecMul (fun j : Fin rows.length => lamF (j.cast hrows_len)) M = rhsF := by
    refine (congrArg (fun ν => Matrix.vecMul ν M) (funext fun j =>
      hLaw.toField_getD_vecMulSolveWord dom.length rows rhs j)).trans
      (Cslib.LinearAlgebra.vecMul_vecMulSolve M rhsF
        ⟨fun j => μ (j.cast hrows_len), funext fun l => ?_⟩)
    obtain ⟨b, hb_val, hb_mem⟩ := (hdom_mem dom[l.val]).mp (List.getElem_mem l.isLt)
    rw [Matrix.vecMul, dotProduct, hrhs_eq l, ← hb_val, ← hb₀_val, ← hμ b hb_mem,
      ← Equiv.sum_comp (finCongr hrows_len)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hM_eq j l, hb_val, hb₀_val]
      rfl
  intro a ha
  let l : Fin dom.length :=
    ⟨dom.idxOf a.val, List.idxOf_lt_length_of_mem ((hdom_mem a.val).mpr ⟨a, rfl, ha⟩)⟩
  have hl_val : dom[l.val] = a.val := List.getElem_idxOf l.isLt
  have hdot := congrFun hsol l
  rw [Matrix.vecMul, dotProduct, hrhs_eq l, hl_val] at hdot
  have hmap : ((List.range inCoords.length).map fun j =>
        (inCoords.getD j 0, lam.getD j ops.zero)).map
      (fun pr => ((pr.2 : ℕ) : ZMod p) *
        (((q_min.getD pr.1 default).table.getD a.val 0 : ℕ) : ZMod p)) =
      List.ofFn (fun j : Fin inCoords.length => lamF j * u j a.val) :=
    List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
      fun _ _ _ => by
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, lamF, u]
  rw [hLaw.toRing_sub, hLaw.toRing_norm, hLaw.toRing_foldl_add, hLaw.toRing_zero, zero_add, hmap,
    List.sum_ofFn, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  simp only [hLaw.toRing_mul, hLaw.toRing_norm]
  have hsub_eq : ∑ j : Fin inCoords.length, lamF j * u j a.val -
      ∑ j : Fin inCoords.length, lamF j * u j a₀ = c_out.eval a.val - c_out.eval a₀ := by
    rw [← Finset.sum_sub_distrib, ← hdot, ← Equiv.sum_comp (finCongr hrows_len)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hM_eq j l, hl_val, mul_sub]
      rfl
  dsimp only [LinearCoord.eval, lamF, u] at hsub_eq ⊢
  linear_combination -hsub_eq

/-- Polynomial-time certificate for `linearCoordAffineCoeffs d`. -/
theorem computableInPolyTime_linearCoordAffineCoeffs (d : ℕ) :
    ComputableInPolyTime
      (fun p : (MultiSortedCSP × MultiLinearQuot) × LinearCoord =>
        linearCoordAffineCoeffs d p.1.1 p.1.2 p.2)
      (encProd encSolverInput encLinearCoord)
      (encProd encNat (encList (encProd encUnary encNat))) := by
  open ComputableInPolyTime in
  let α := (MultiSortedCSP × MultiLinearQuot) × LinearCoord
  let encIn := encProd encSolverInput encLinearCoord
  let ops (p : α) := zmodBinOps p.2.prime
  let dom (p : α) := canonDom d (p.1.1.domains.getD p.2.var [])
  let a₀ (p : α) := (dom p).getD 0 0
  let y₀ (p : α) := (ops p).norm (p.2.table.getD (a₀ p) 0)
  let inCoords (p : α) := (List.range p.1.2.length).filter fun k =>
    let ck := p.1.2.getD k default
    decide (ck.var = p.2.var) && decide (ck.prime = p.2.prime)
  let rows (p : α) := (inCoords p).map fun k =>
    let ck := p.1.2.getD k default
    (dom p).map fun a => (ops p).sub ((ops p).norm (ck.table.getD a 0))
      ((ops p).norm (ck.table.getD (a₀ p) 0))
  let rhs (p : α) := (dom p).map fun a => (ops p).sub ((ops p).norm (p.2.table.getD a 0)) (y₀ p)
  let lam (p : α) := (ops p).vecMulSolveWord (dom p).length (rows p) (rhs p)
  let u0s (p : α) := (inCoords p).map fun k =>
    (ops p).norm ((p.1.2.getD k default).table.getD (a₀ p) 0)
  have hprime : ComputableInPolyTime (fun p : α => p.2.prime) encIn encNat := by
    polytime
  have hzero := zmodBinOps_isPolyTime.zero hprime
  have hdom : ComputableInPolyTime dom encIn (encList encUnary) :=
    filterWithInput (const (List.range d)) (anyWithInput (by polytime) (by polytime))
  have ha₀ := listGetDWithInput hdom (const 0) 0
  have hy₀ : ComputableInPolyTime y₀ encIn encNat :=
    zmodBinOps_isPolyTime.norm hprime (listGetDWithInput (by polytime) ha₀ 0)
  have hinCoords : ComputableInPolyTime inCoords encIn (encList encUnary) :=
    filterWithInput (by polytime)
      (bool_and' (decide_eq' (encB := encUnary) (by polytime) (by polytime))
        (decide_eq' (encB := encNat) (by polytime) (by polytime)))
  have hrows : ComputableInPolyTime rows encIn (encList (encList encNat)) :=
    mapWithInput hinCoords <| mapWithInput (hdom.comp (fst encIn encUnary)) <|
      zmodBinOps_isPolyTime.sub (by polytime)
        (zmodBinOps_isPolyTime.norm (by polytime) (listGetDWithInput (by polytime) (by polytime) 0))
        (zmodBinOps_isPolyTime.norm (by polytime)
          (listGetDWithInput (by polytime) (ha₀.comp (by polytime)) 0))
  have hrhs : ComputableInPolyTime rhs encIn (encList encNat) :=
    mapWithInput hdom <| zmodBinOps_isPolyTime.sub (by polytime)
      (zmodBinOps_isPolyTime.norm (by polytime) (by polytime)) (hy₀.comp (fst encIn encUnary))
  have hlam : ComputableInPolyTime lam encIn (encList encNat) :=
    FieldOps.IsPolyTime.vecMulSolveWord zmodBinOps_isPolyTime hprime
      ((length_list encUnary).comp hdom) hrows hrhs
  have hu0s : ComputableInPolyTime u0s encIn (encList encNat) :=
    mapWithInput hinCoords <| zmodBinOps_isPolyTime.norm (by polytime)
      (listGetDWithInput (by polytime) (ha₀.comp (by polytime)) 0)
  have hshift := (FieldOps.IsPolyTime.dot zmodBinOps_isPolyTime hprime hlam hu0s).of_enc_eq
    (g := fun p : α => (List.range (inCoords p).length).foldl (fun acc j =>
      let ck := p.1.2.getD ((inCoords p).getD j 0) default
      (ops p).add acc ((ops p).mul ((lam p).getD j (ops p).zero)
        ((ops p).norm (ck.table.getD (a₀ p) 0)))) (ops p).zero) fun p => by
      refine congrArg encNat ?_
      rw [FieldOps.dot, show min (lam p).length (u0s p).length = (inCoords p).length by
        simp [lam, rows, u0s]]
      simpa only [List.foldl_map] using (congrArg (List.foldl (ops p).add (ops p).zero)
        (List.map_congr_left (l := List.range (inCoords p).length) fun j hj => by
          simp [ops, u0s, List.mem_range.mp hj])).symm
  have hrange : ComputableInPolyTime (fun p : α => List.range (inCoords p).length)
      encIn (encList encUnary) := range.comp ((length_list encUnary).comp hinCoords)
  have hpairs : ComputableInPolyTime
      (fun p : α => (List.range (inCoords p).length).map fun j =>
        ((inCoords p).getD j 0, (lam p).getD j (ops p).zero))
      encIn (encList (encProd encUnary encNat)) :=
    mapWithInput hrange <|
      (listGetDWithInput (hinCoords.comp (fst encIn encUnary)) (snd encIn encUnary) 0).prod
        (listGetD_dyn (hlam.comp (fst encIn encUnary)) (snd encIn encUnary)
          (hzero.comp (fst encIn encUnary)))
  exact (zmodBinOps_isPolyTime.sub hprime hy₀ hshift).prod hpairs

/-- Single-block update used by `shiftBlockOrigin`. -/
def shiftBlock (p r : ℕ) (b : PrimeCosetBlock) : PrimeCosetBlock :=
  if b.prime == p then
    let ops := zmodBinOps p
    ⟨b.prime, b.coords, ⟨b.coords.length, (List.range b.coords.length).map
      fun c => ops.add (b.coset.origin.getD c ops.zero) ((b.coset.basis.getD r []).getD c ops.zero),
      b.coset.basis⟩⟩
  else b

/-- `shiftBlock p r` preserves `PrimeCosetBlock.Holds moduli x`. -/
theorem shiftBlock_holds_iff {moduli : List ℕ} {p r : ℕ} {b : PrimeCosetBlock} [NeZero p]
    (hblen : b.coset.basis.length = b.coords.length) (x : MultiPrimeAssignment moduli) :
    (shiftBlock p r b).Holds moduli x ↔ b.Holds moduli x := by
  dsimp only [shiftBlock]
  split_ifs with hbp
  · rcases b with ⟨bp, bc, bcos⟩
    have : bp = p := beq_iff_eq.mp hbp
    subst this
    let dec := decodeVec (zmodBinOps bp) (Nat.cast : ℕ → ZMod bp) bc.length
    have horig : dec ((List.range bc.length).map fun c =>
        (zmodBinOps bp).add (bcos.origin.getD c (zmodBinOps bp).zero)
          ((bcos.basis.getD r []).getD c (zmodBinOps bp).zero)) =
        dec bcos.origin + dec (bcos.basis.getD r []) := funext fun j => by
      simp only [dec, decodeVec, Pi.add_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
        (zmodBinOps_ringLawful (p := bp)).toRing_add]
    dsimp only [dec] at horig
    simp only [PrimeCosetBlock.Holds, AffineCoset.toSet, Set.mem_ofPred_eq, horig]
    by_cases hr : r < bc.length
    · let rf : Fin bc.length := ⟨r, hr⟩
      have hsingle : ∑ i : Fin bc.length, Pi.single (M := fun _ => ZMod bp) rf 1 i •
          decodeVec (zmodBinOps bp) (Nat.cast : ℕ → ZMod bp) bc.length (bcos.basis.getD i.val []) =
          decodeVec (zmodBinOps bp) (Nat.cast : ℕ → ZMod bp) bc.length (bcos.basis.getD r []) := by
        rw [Fintype.sum_eq_single rf fun _ hi => by simp only [Pi.single_eq_of_ne hi, zero_smul],
          Pi.single_eq_same, one_smul]
      refine ⟨fun ⟨a, ha⟩ => ⟨a + Pi.single rf 1, ?_⟩, fun ⟨a, ha⟩ => ⟨a - Pi.single rf 1, ?_⟩⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsingle, ha]
        abel
      · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsingle, ha]
        abel
    · have hzero : decodeVec (zmodBinOps bp) (Nat.cast : ℕ → ZMod bp) bc.length
          (bcos.basis.getD r []) = 0 := funext fun j => by
        rw [List.getD_eq_default _ _ (hblen.symm ▸ Nat.le_of_not_lt hr)]
        simp only [decodeVec, List.getD_nil, (zmodBinOps_ringLawful (p := bp)).toRing_zero,
          Pi.zero_apply]
      rw [hzero, add_zero]
  · exact Iff.rfl

/-- `shiftBlockOrigin B p r` moves `witnessAssignment` to `evalFramePoint B p r 1`. -/
theorem shiftBlockOrigin_witnessAssignment {p r : ℕ} {moduli : List ℕ} {B : MultiPrimeCoset}
    [NeZero p] (hBwf : B.WellFormed moduli) :
    (shiftBlockOrigin B p r).witnessAssignment moduli =
      fun k => (((evalFramePoint B p r 1).getD k.val 0 : ℕ) : ZMod moduli[k]) := by
  by_cases hp : p ∈ moduli
  swap
  · have hne : ∀ b ∈ B.blocks, b.prime ≠ p := fun b hb he =>
      hp (List.mem_dedup.mp (hBwf.2.1 ▸ List.mem_map.mpr ⟨b, hb, he⟩))
    have hnone : B.blocks.find? (fun b => decide (b.prime = p)) = none :=
      List.find?_eq_none.mpr fun b hb => by simpa only [decide_eq_true_eq] using hne b hb
    have hsh : shiftBlockOrigin B p r = B := by
      cases B with
      | mk mods blks =>
        simp only [shiftBlockOrigin, MultiPrimeCoset.mk.injEq, true_and]
        exact (List.map_congr_left (g := id) fun b hb => by
          simp only [beq_false_of_ne (hne b hb), Bool.false_eq_true, ↓reduceIte, id_eq]).trans
          (List.map_id blks)
    simp only [hsh, evalFramePoint, hnone]
    rfl
  obtain ⟨bₚ, hbₚ, hfp, hbp_p, _, _⟩ := hBwf.find?_block_prime hp
  funext k
  have hk_lt : k.val < B.moduli.length := hBwf.1.symm ▸ k.isLt
  have hsh_pc (b : PrimeCosetBlock) : (shiftBlock p r b).prime = b.prime ∧
      (shiftBlock p r b).coords = b.coords := by
    dsimp only [shiftBlock]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hfs : (shiftBlockOrigin B p r).blocks.find? (fun b => decide (k.val ∈ b.coords)) =
      (B.blocks.find? fun b => decide (k.val ∈ b.coords)).map (shiftBlock p r) :=
    List.find?_map.trans (congrArg (Option.map (shiftBlock p r))
      (congrArg (List.find? · B.blocks) (funext fun b => congrArg (fun l => decide (k.val ∈ l))
        (hsh_pc b).2)))
  change ((MultiPrimeCoset.witness (shiftBlockOrigin B p r)).getD k.val 0 : ZMod moduli[k]) = _
  simp only [MultiPrimeCoset.witness, evalFramePoint, hfp, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (show k.val < (shiftBlockOrigin B p r).moduli.length
      from hk_lt), List.getElem?_range hk_lt, Option.map_some, Option.getD_some, hfs]
  cases hf : B.blocks.find? (fun b => decide (k.val ∈ b.coords)) with
  | none =>
    have hno : k.val ∉ bₚ.coords := by
      simpa only [decide_eq_true_eq] using List.find?_eq_none.mp hf bₚ hbₚ
    simp only [Option.map_none, decide_eq_true_eq, hno, ↓reduceIte]
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    have hkb : k.val ∈ b.coords := of_decide_eq_true
      (List.find?_some (p := fun b : PrimeCosetBlock => decide (k.val ∈ b.coords)) hf)
    have hmo {b'} (hb' : b' ∈ B.blocks) (hm : k.val ∈ b'.coords) : moduli[k] = b'.prime :=
      (((coordsOf_spec moduli b'.prime).2 k.val).mp ((hBwf.2.2 b' hb').1 ▸ hm)).2
    by_cases hbp : b.prime = p
    · have hbeq := hBwf.block_prime_inj hb hbₚ (hbp.trans hbp_p.symm)
      subst hbeq
      have hpl := List.idxOf_lt_length_of_mem hkb
      have hpo := (hBwf.2.2 b hb).2.2.1.symm ▸ hpl
      simp only [Option.map_some, shiftBlock, hbp, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq,
        hkb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpl,
        Option.map_some, Option.getD_some, List.getElem?_eq_getElem hpo]
      have hcast : ∀ {m₁ : ℕ} (h : m₁ = p) {a₁ a₂ : ℕ},
          (a₁ : ZMod p) = a₂ → (a₁ : ZMod m₁) = a₂
        | _, rfl, _, _, h => h
      refine hcast ((hmo hb hkb).trans hbp) ?_
      have hr := zmodBinOps_ringLawful (p := p)
      rw [hr.toRing_add, hr.toRing_add, hr.toRing_mul, Nat.cast_one, one_mul]
    · have hno : k.val ∉ bₚ.coords :=
        fun hm => hbp ((hmo hb hkb).symm.trans ((hmo hbₚ hm).trans hbp_p))
      simp only [Option.map_some, shiftBlock, beq_false_of_ne hbp, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, hno]

/-- Single-block pivot-cut update used by `multiPrimePivotCut`. -/
def pivotCutBlock (p j₀ : ℕ) (α : List ℕ) (b : PrimeCosetBlock) : PrimeCosetBlock :=
  if b.prime == p then
    let ops := zmodBinOps p
    let cols := b.coords.length
    let invPiv := ops.inv (α.getD j₀ ops.zero)
    let pivRow := b.coset.basis.getD j₀ []
    ⟨b.prime, b.coords, ⟨cols,
      (List.range cols).map fun c =>
        ops.add (b.coset.origin.getD c ops.zero) (ops.mul invPiv (pivRow.getD c ops.zero)),
      (List.range cols).map fun j =>
        if j == j₀ then List.replicate cols ops.zero
        else (List.range cols).map fun c =>
          ops.sub ((b.coset.basis.getD j []).getD c ops.zero)
            (ops.mul (ops.mul (α.getD j ops.zero) invPiv) (pivRow.getD c ops.zero))⟩⟩
  else b

/-- Decoded origin, basis, and linear-combination re-indexing for `pivotCutBlock`. -/
theorem pivotCutBlock_comb {p j₀ : ℕ} {α : List ℕ} {b : PrimeCosetBlock}
    (hp : p.Prime) (hbp : b.prime = p) (hj₀ : j₀ < b.coords.length)
    (hα_nz : ((α.getD j₀ 0 : ℕ) : ZMod p) ≠ 0) :
    let dec := decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
    let cb := pivotCutBlock p j₀ α b
    (dec cb.coset.origin = dec b.coset.origin +
      (((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹) • dec (b.coset.basis.getD j₀ [])) ∧
    (∀ j : Fin b.coords.length, dec (cb.coset.basis.getD j.val []) =
      dec (b.coset.basis.getD j.val []) -
        (((α.getD j.val 0 : ℕ) : ZMod p) * ((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹) •
          dec (b.coset.basis.getD j₀ [])) ∧
    (∀ a : Fin b.coords.length → ZMod p,
      let a' := fun j : Fin b.coords.length => a j + if j = ⟨j₀, hj₀⟩ then
        ((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹ *
          (1 - ∑ k : Fin b.coords.length, ((α.getD k.val 0 : ℕ) : ZMod p) * a k) else 0
      dec cb.coset.origin + ∑ j, a j • dec (cb.coset.basis.getD j.val []) =
        dec b.coset.origin + ∑ j, a' j • dec (b.coset.basis.getD j.val []) ∧
      (∑ j : Fin b.coords.length, ((α.getD j.val 0 : ℕ) : ZMod p) * a' j) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let hLaw := zmodBinOps_lawful (p := p)
  have hz : (zmodBinOps p).zero = 0 := rfl
  have hinv' : (((zmodBinOps p).inv (α[j₀]?.getD 0) : ℕ) : ZMod p) =
      ((α[j₀]?.getD 0 : ℕ) : ZMod p)⁻¹ := by
    simpa only [List.getD_eq_getElem?_getD] using hLaw.toField_inv hα_nz
  have ho' : decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
      (pivotCutBlock p j₀ α b).coset.origin =
      decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length b.coset.origin +
        (((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹) •
          decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
            (b.coset.basis.getD j₀ []) := funext fun c => by
    simp only [pivotCutBlock, hbp, beq_self_eq_true, ↓reduceIte, decodeVec,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.isLt, Option.map_some,
      Option.getD_some, hLaw.toRing_add, hLaw.toRing_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hz, hinv']
  have hv' (j : Fin b.coords.length) :
      decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
        ((pivotCutBlock p j₀ α b).coset.basis.getD j.val []) =
      decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
        (b.coset.basis.getD j.val []) -
        (((α.getD j.val 0 : ℕ) : ZMod p) * ((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹) •
          decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
            (b.coset.basis.getD j₀ []) := funext fun c => by
    simp only [pivotCutBlock, hbp, beq_self_eq_true, ↓reduceIte, decodeVec,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt, Option.map_some,
      Option.getD_some, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j.val = j₀
    · have hnz' : ((α[j₀]?.getD 0 : ℕ) : ZMod p) ≠ 0 := by
        simpa only [List.getD_eq_getElem?_getD] using hα_nz
      simp only [hj, beq_self_eq_true, ↓reduceIte, List.getElem?_replicate, c.isLt,
        Option.getD_some, hLaw.toRing_zero, mul_inv_cancel₀ hnz', one_mul, sub_self]
    · simp only [beq_false_of_ne hj, Bool.false_eq_true, ↓reduceIte, List.getElem?_map,
        List.getElem?_range c.isLt, Option.map_some, Option.getD_some, hLaw.toRing_sub,
        hLaw.toRing_mul, hz, hinv', mul_assoc]
  refine ⟨ho', hv', fun a => ⟨?_, ?_⟩⟩
  · dsimp only
    simp_rw [ho', hv', smul_sub, Finset.sum_sub_distrib, add_smul, Finset.sum_add_distrib,
      ite_smul, zero_smul, smul_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_smul]
    rw [show ∑ x : Fin b.coords.length,
          a x * (((α.getD x.val 0 : ℕ) : ZMod p) * ((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹) =
        (∑ x : Fin b.coords.length, ((α.getD x.val 0 : ℕ) : ZMod p) * a x) *
          ((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring]
    module
  · dsimp only
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hα_nz, one_mul, add_sub_cancel]

/-- Strict `cosetSumFinrank` drop of `multiPrimePivotCut` when `B.witnessAssignment` is excluded. -/
theorem cosetSumFinrank_pivotCut_lt {p j₀ : ℕ} {moduli : List ℕ} {B : MultiPrimeCoset}
    {α : List ℕ} (hp : p.Prime) (hBwf : B.WellFormed moduli)
    (hj₀ : j₀ < (coordsOf moduli p).length) (hα_nz : ((α.getD j₀ 0 : ℕ) : ZMod p) ≠ 0)
    (hnot : B.witnessAssignment moduli ∉ (multiPrimePivotCut B p j₀ α).toSet moduli) :
    cosetSumFinrank (multiPrimePivotCut B p j₀ α) < cosetSumFinrank B := by
  have : Fact p.Prime := ⟨hp⟩
  let cut := pivotCutBlock p j₀ α
  have hB'_eq : multiPrimePivotCut B p j₀ α = { B with blocks := B.blocks.map cut } := rfl
  rw [hB'_eq] at hnot ⊢
  have hcut_pc (b : PrimeCosetBlock) : (cut b).prime = b.prime ∧ (cut b).coords = b.coords := by
    cases h : b.prime == p <;>
      simp only [cut, pivotCutBlock, h, Bool.false_eq_true, ↓reduceIte, and_self]
  have hcut_ne {b : PrimeCosetBlock} (hne : b.prime ≠ p) : cut b = b := by
    simp only [cut, pivotCutBlock, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hp_mem : p ∈ moduli := by
    obtain ⟨hlt, hme⟩ := ((coordsOf_spec moduli p).2 _).mp (List.getElem_mem hj₀)
    exact hme ▸ List.getElem_mem hlt
  obtain ⟨b₀, hb₀, _, hb₀p, _, _⟩ := hBwf.find?_block_prime hp_mem
  let sp (n : ℕ) (c : AffineCoset ℕ) : Submodule (ZMod p) (Fin n → ZMod p) :=
    Submodule.span (ZMod p) (Set.range fun i : Fin n =>
      decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) n (c.basis.getD i.val []))
  let fr (b : PrimeCosetBlock) : ℕ :=
    Module.finrank (ZMod b.prime) (Submodule.span (ZMod b.prime)
      (Set.range fun i : Fin b.coords.length =>
        decodeVec (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length
          (b.coset.basis.getD i.val [])))
  have hWle {b : PrimeCosetBlock} (hb : b ∈ B.blocks) (hbp : b.prime = p) :
      sp b.coords.length (cut b).coset ≤ sp b.coords.length b.coset := Submodule.span_le.2 <| by
    have hjl : j₀ < b.coords.length := by rw [(hBwf.2.2 b hb).1, hbp]; exact hj₀
    rintro _ ⟨j, rfl⟩
    dsimp only [cut]
    rw [(pivotCutBlock_comb hp hbp hjl hα_nz).2.1 j]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j₀, hjl⟩, rfl⟩))
  have hfr_eq {b : PrimeCosetBlock} (hbp : b.prime = p) :
      fr b = Module.finrank (ZMod p) (sp b.coords.length b.coset) := by cases hbp; rfl
  have hfr_le : ∀ b ∈ B.blocks, fr (cut b) ≤ fr b := fun b hb => by
    by_cases hbp : b.prime = p
    · rw [hfr_eq ((hcut_pc b).1.trans hbp), hfr_eq hbp, (hcut_pc b).2]
      exact Submodule.finrank_mono (hWle hb hbp)
    · rw [hcut_ne hbp]
  have hfr_lt : fr (cut b₀) < fr b₀ := by
    have hne : sp b₀.coords.length (cut b₀).coset ≠ sp b₀.coords.length b₀.coset := fun hWeq => by
      have hjl : j₀ < b₀.coords.length := by rw [(hBwf.2.2 b₀ hb₀).1, hb₀p]; exact hj₀
      have hw := MultiPrimeCoset.witnessAssignment_mem hBwf b₀ hb₀
      rw [PrimeCosetBlock.Holds, hb₀p] at hw
      obtain ⟨a₀, ha₀⟩ := hw
      have hmem : (∑ j : Fin b₀.coords.length, a₀ j • decodeVec (zmodBinOps p)
          (Nat.cast : ℕ → ZMod p) b₀.coords.length (b₀.coset.basis.getD j.val [])) -
          ((α.getD j₀ 0 : ℕ) : ZMod p)⁻¹ • decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p)
            b₀.coords.length (b₀.coset.basis.getD j₀ []) ∈ sp b₀.coords.length (cut b₀).coset :=
        hWeq ▸ Submodule.sub_mem _
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j₀, hjl⟩, rfl⟩))
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hmem
      refine hnot fun b' hb' => ?_
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.1 hb'
      by_cases hbp₁ : b₁.prime = p
      · rw [hBwf.block_prime_inj hb₁ hb₀ (hbp₁.trans hb₀p.symm),
          PrimeCosetBlock.Holds, (hcut_pc b₀).1, (hcut_pc b₀).2, hb₀p]
        refine ⟨a, ?_⟩
        rw [ha₀, (pivotCutBlock_comb hp hb₀p hjl hα_nz).1, ha]
        module
      · rw [hcut_ne hbp₁]
        exact MultiPrimeCoset.witnessAssignment_mem hBwf b₁ hb₁
    rw [hfr_eq ((hcut_pc b₀).1.trans hb₀p), hfr_eq hb₀p, (hcut_pc b₀).2]
    exact Submodule.finrank_lt_finrank_of_lt ((hWle hb₀ hb₀p).lt_of_ne hne)
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.1 hb₀
  have hsum_eq (g : PrimeCosetBlock → ℕ) :
      (B.blocks.map g).sum = ∑ i : Fin B.blocks.length, g B.blocks[i] := by
    rw [show B.blocks.map g = List.ofFn (fun i : Fin B.blocks.length => g B.blocks[i]) from
      List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun _ _ _ => by
        simp only [List.getElem_map, List.getElem_ofFn]
        rfl,
      List.sum_ofFn]
  change ((B.blocks.map cut).map fr).sum < (B.blocks.map fr).sum
  rw [List.map_map, hsum_eq (fr ∘ cut), hsum_eq fr]
  exact Finset.sum_lt_sum (fun i _ => hfr_le _ (List.getElem_mem i.isLt))
    ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, hfr_lt⟩

/-- Single `(coordIdx, coeff)` summand evaluated on a prime-block vector `u`. -/
def linearProjectTerm {p : ℕ} (inCoords : List ℕ) (u : Fin inCoords.length → ZMod p)
    (pr : ℕ × ℕ) : ZMod p :=
  (pr.2 : ZMod p) *
    if h : inCoords.idxOf pr.1 < inCoords.length then u ⟨inCoords.idxOf pr.1, h⟩ else 0

/-- Linear map induced by `affineSpecs` from an input block's `ZMod p` coordinates to `cols`
output coordinates. -/
def linearProjectMap (p cols : ℕ) (inCoords : List ℕ) (specs : List (ℕ × List (ℕ × ℕ))) :
    (Fin inCoords.length → ZMod p) →ₗ[ZMod p] (Fin cols → ZMod p) where
  toFun u j := ((specs.getD j.val (0, [])).2.map (linearProjectTerm inCoords u)).sum
  map_add' u₁ u₂ := funext fun j => by
    have hadd (l : List (ℕ × ℕ)) :
        (l.map (linearProjectTerm inCoords (u₁ + u₂))).sum =
          (l.map (linearProjectTerm inCoords u₁)).sum +
            (l.map (linearProjectTerm inCoords u₂)).sum := by
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, add_zero]
      | cons pr ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, linearProjectTerm]
        split_ifs
        · dsimp only [Pi.add_apply]
          ring
        · ring
    exact hadd _
  map_smul' r u := funext fun j => by
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsmul (l : List (ℕ × ℕ)) :
        (l.map (linearProjectTerm inCoords (r • u))).sum =
          r * (l.map (linearProjectTerm inCoords u)).sum := by
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
      | cons pr ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, linearProjectTerm]
        split_ifs
        · dsimp only [Pi.smul_apply, smul_eq_mul]
          ring
        · ring
    exact hsmul _

/-- Offset vector `o₀` of `specs` decoded in `Fin cols → ZMod p`. -/
def linearProjectOffset (p cols : ℕ) (specs : List (ℕ × List (ℕ × ℕ))) : Fin cols → ZMod p :=
  fun j => ((specs.getD j.val (0, [])).1 : ZMod p)

/-- Affine evaluation over `specs` with optional offset, matching `multiPrimeLinearProject`. -/
def linearProjectEvalAffine (p : ℕ) (inCoords : List ℕ) (specs : List (ℕ × List (ℕ × ℕ)))
    (v : List ℕ) (withOffset : Bool) : List ℕ :=
  let ops := zmodBinOps p
  specs.map fun (off, pairs) =>
    pairs.foldl (fun acc (k, lam) =>
      ops.add acc (ops.mul lam (v.getD (inCoords.idxOf k) ops.zero)))
      (if withOffset then off else ops.zero)

/-- Decoding `linearProjectEvalAffine` yields `(if withOffset then o₀ else 0) + L (decodeVec v)`. -/
theorem linearProjectEvalAffine_decode {p : ℕ} [NeZero p] {inCoords : List ℕ}
    {specs : List (ℕ × List (ℕ × ℕ))} {v : List ℕ} (hv : v.length = inCoords.length)
    (withOffset : Bool) :
    decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) specs.length
        (linearProjectEvalAffine p inCoords specs v withOffset) =
      (if withOffset then linearProjectOffset p specs.length specs else 0) +
        linearProjectMap p specs.length inCoords specs
          (decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) inCoords.length v) := by
  funext j
  have hget : (linearProjectEvalAffine p inCoords specs v withOffset).getD j.val
      (zmodBinOps p).zero = specs[j.val].2.foldl (fun acc (k, lam) =>
        (zmodBinOps p).add acc ((zmodBinOps p).mul lam
          (v.getD (inCoords.idxOf k) (zmodBinOps p).zero)))
        (if withOffset then specs[j.val].1 else (zmodBinOps p).zero) := by
    rw [List.getD_eq_getElem _ _ (by simp only [linearProjectEvalAffine, List.length_map, j.isLt])]
    simp only [linearProjectEvalAffine, List.getElem_map]
  simp only [decodeVec, hget, Pi.add_apply, linearProjectMap, LinearMap.coe_mk, AddHom.coe_mk,
    List.getD_eq_getElem _ _ j.isLt]
  have hLaw := zmodBinOps_ringLawful (p := p)
  rw [hLaw.toRing_foldl_add specs[j.val].2
    (fun pr => (zmodBinOps p).mul pr.2 (v.getD (inCoords.idxOf pr.1) (zmodBinOps p).zero))]
  simp only [hLaw.toRing_mul]
  have hsum_eq : (specs[j.val].2.map fun pr => (pr.2 : ZMod p) *
      ((v.getD (inCoords.idxOf pr.1) (zmodBinOps p).zero : ℕ) : ZMod p)).sum =
    (specs[j.val].2.map (linearProjectTerm inCoords (fun i : Fin inCoords.length =>
      ((v.getD i.val (zmodBinOps p).zero : ℕ) : ZMod p)))).sum :=
    congrArg List.sum (List.map_congr_left fun pr _ => by
      dsimp only [linearProjectTerm]
      split_ifs with h
      · rfl
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (hv.le.trans (Nat.le_of_not_lt h)), Option.getD_none,
          (zmodBinOps_ringLawful (p := p)).toRing_zero, mul_zero])
  rw [hsum_eq]
  cases withOffset
  · simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, zero_add,
      (zmodBinOps_ringLawful (p := p)).toRing_zero]
    rfl
  · simp only [↓reduceIte, linearProjectOffset, List.getD_eq_getElem _ _ j.isLt]
    rfl

/-- Coordinatewise affine-coefficient specification on `coordsOf (coordModuli q_out) p`. -/
theorem linearProject_specs_spec {d m p : ℕ} [NeZero m] [Fact p.Prime] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hm : 2 ≤ m) (hne : ∀ x : Fin I.numVars, (I.domSet d x.val).Nonempty)
    (hpoly : I.HasPolymorphism d w) {q_min q_out : MultiLinearQuot}
    (hqmin : IsValidLinearQuot d I w q_min)
    (hmin : ∀ x : Fin I.numVars, (I.domSet d x.val).Nontrivial →
      ∀ a b : I.domSet d x.val,
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) →
        (a, b) ∈ IdemAlg.minLinearCong (I.domWNUAlg d w hw_idem hpoly x))
    (hqout : IsValidLinearQuot d I w q_out) :
    let mIn := coordModuli q_min
    let mOut := coordModuli q_out
    let outCoords := coordsOf mOut p
    let specs := outCoords.map fun i => linearCoordAffineCoeffs d I q_min (q_out.getD i default)
    (∀ j : Fin outCoords.length, ∀ pr ∈ (specs.getD j.val (0, [])).2,
      pr.1 < q_min.length ∧ (q_min.getD pr.1 default).prime = p) ∧
    (∀ (σ : Fin I.numVars → Fin d), (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val) →
      ∀ j : Fin outCoords.length,
        linearProjectOffset p outCoords.length specs j +
          ((specs.getD j.val (0, [])).2.map fun pr => (pr.2 : ZMod p) *
            if hk : pr.1 < mIn.length then
              ((evalMultiLinear d I q_min σ ⟨pr.1, hk⟩).val : ZMod p) else 0).sum =
          restrictToCoords mOut p outCoords (evalMultiLinear d I q_out σ) j) := by
  intro mIn mOut outCoords specs
  have hcast_nat : ∀ {p₁ : ℕ} (_ : p₁ = p) (a : ℕ),
      (((a : ZMod p₁).val : ℕ) : ZMod p) = (a : ZMod p)
    | _, rfl, _ => ZMod.natCast_zmod_val _
  have hat (j : Fin outCoords.length) :
      ∃ (hlt : outCoords[j.val] < mOut.length),
        mOut[outCoords[j.val]]'hlt = p ∧
        ∃ (hqlt : outCoords[j.val] < q_out.length),
          q_out[outCoords[j.val]].prime = p ∧
          ∃ (_ : q_out[outCoords[j.val]].var < I.numVars),
            specs.getD j.val (0, []) =
              linearCoordAffineCoeffs d I q_min q_out[outCoords[j.val]] ∧
            (∀ pr ∈ (linearCoordAffineCoeffs d I q_min q_out[outCoords[j.val]]).2,
              pr.1 < q_min.length ∧
              (q_min.getD pr.1 default).prime = q_out[outCoords[j.val]].prime ∧
              (q_min.getD pr.1 default).var = q_out[outCoords[j.val]].var) ∧
            ∀ a ∈ I.domSet d q_out[outCoords[j.val]].var,
              q_out[outCoords[j.val]].eval a.val =
                (((linearCoordAffineCoeffs d I q_min q_out[outCoords[j.val]]).1 : ℕ) :
                  ZMod q_out[outCoords[j.val]].prime) +
                ((linearCoordAffineCoeffs d I q_min q_out[outCoords[j.val]]).2.map fun pr =>
                  ((pr.2 : ℕ) : ZMod q_out[outCoords[j.val]].prime) *
                    (((q_min.getD pr.1 default).table.getD a.val 0 : ℕ) :
                      ZMod q_out[outCoords[j.val]].prime)).sum := by
    obtain ⟨hlt, hme⟩ := ((coordsOf_spec mOut p).2 outCoords[j.val]).mp (List.getElem_mem j.isLt)
    have hqlt : outCoords[j.val] < q_out.length := by
      simpa only [mOut, coordModuli, List.length_map] using hlt
    have hpeq : q_out[outCoords[j.val]].prime = p :=
      (List.getElem_map (f := LinearCoord.prime)).symm.trans hme
    have hc := hqout q_out[outCoords[j.val]] (List.getElem_mem hqlt)
    have hsp : specs.getD j.val (0, []) =
        linearCoordAffineCoeffs d I q_min q_out[outCoords[j.val]] := by
      rw [List.getD_eq_getElem _ _ (by simp only [specs, List.length_map, j.isLt])]
      simp only [specs, List.getElem_map, List.getD_eq_getElem q_out default hqlt]
    exact ⟨hlt, hme, hqlt, hpeq, hc.1, hsp,
      linearCoordAffineCoeffs_spec hw_idem hm hpoly (hne ⟨_, hc.1⟩) hqmin hmin
        (fun c hcm => List.mem_singleton.mp hcm ▸ hc)⟩
  refine ⟨fun j pr hpr => ?_, fun σ hdomσ j => ?_⟩
  · obtain ⟨_, _, _, hpeq, _, hsp, hlin⟩ := hat j
    obtain ⟨hpk, hpp', _⟩ := hlin.1 pr (hsp ▸ hpr)
    exact ⟨hpk, hpp'.trans hpeq⟩
  · obtain ⟨hlt, hme, _, hpeq, hx, hsp, hlin⟩ := hat j
    have htr : ∀ {p₁ : ℕ} (_ : p₁ = p) (c : LinearCoord) (hcv : c.var < I.numVars)
        (_ : c.prime = p₁) (off : ℕ) (ps : List (ℕ × ℕ)),
        c.eval (σ ⟨c.var, hcv⟩).val = ((off : ℕ) : ZMod c.prime) + (ps.map fun pr =>
          ((pr.2 : ℕ) : ZMod c.prime) *
            (((q_min.getD pr.1 default).table.getD (σ ⟨c.var, hcv⟩).val 0 : ℕ) :
              ZMod c.prime)).sum →
        ((c.table.getD (σ ⟨c.var, hcv⟩).val 0 : ℕ) : ZMod p) =
          ((off : ℕ) : ZMod p) + (ps.map fun pr =>
            ((pr.2 : ℕ) : ZMod p) *
              (((q_min.getD pr.1 default).table.getD (σ ⟨c.var, hcv⟩).val 0 : ℕ) :
                ZMod p)).sum := by
      rintro _ rfl c hcv rfl _ _ h
      exact h
    have hrhs : restrictToCoords mOut p outCoords (evalMultiLinear d I q_out σ) j =
        ((q_out[outCoords[j.val]].table.getD
          (σ ⟨q_out[outCoords[j.val]].var, hx⟩).val 0 : ℕ) : ZMod p) := by
      simp only [restrictToCoords, dite_eq_left hlt, evalMultiLinear, dite_eq_left hx]
      exact hcast_nat hme _
    rw [linearProjectOffset, hsp, hrhs,
      htr hpeq q_out[outCoords[j.val]] hx rfl _ _ (hlin.2 _ (hdomσ _))]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun pr hpr => ?_)
    obtain ⟨hpk, hpp', hpv⟩ := hlin.1 pr hpr
    have hkm : pr.1 < mIn.length := by simpa only [mIn, coordModuli, List.length_map] using hpk
    have hqget := List.getD_eq_getElem q_min default hpk
    have hvlt : q_min[pr.1].var < I.numVars := by rwa [← hqget, hpv]
    have hmI : mIn[pr.1] = p :=
      (List.getElem_map (f := LinearCoord.prime)).trans (hqget ▸ hpp'.trans hpeq)
    simp only [dite_eq_left hkm, evalMultiLinear, dite_eq_left hvlt]
    have hvar_eq : q_min[pr.1].var = q_out[outCoords[j.val]].var := by rwa [← hqget]
    have hσ_eq : σ ⟨q_min[pr.1].var, hvlt⟩ = σ ⟨q_out[outCoords[j.val]].var, hx⟩ :=
      congrArg σ (Fin.ext hvar_eq)
    rw [hcast_nat hmI _, hσ_eq, hqget]

/-- Absent-prime branch (`p ∉ coordModuli q_min`) of `multiPrimeLinearProject`: every output
coordinate at prime `p` is constant on `I.solutionSet d` and `affineHull_block_spec` returns the
corresponding singleton coset. -/
theorem linearProject_block_none_spec {d p : ℕ} (hp : p.Prime) {I : MultiSortedCSP}
    {q_min q_out : MultiLinearQuot}
    (hp_not : p ∉ coordModuli q_min) (hsol_ne : (I.solutionSet d).Nonempty)
    (hpairs : ∀ j : Fin (coordsOf (coordModuli q_out) p).length,
      ∀ pr ∈ (((coordsOf (coordModuli q_out) p).map fun i =>
        linearCoordAffineCoeffs d I q_min (q_out.getD i default)).getD j.val (0, [])).2,
      pr.1 < q_min.length ∧ (q_min.getD pr.1 default).prime = p)
    (heval : ∀ σ : Fin I.numVars → Fin d, (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val) →
      ∀ j : Fin (coordsOf (coordModuli q_out) p).length,
        let specs := (coordsOf (coordModuli q_out) p).map fun i =>
          linearCoordAffineCoeffs d I q_min (q_out.getD i default)
        linearProjectOffset p (coordsOf (coordModuli q_out) p).length specs j +
          ((specs.getD j.val (0, [])).2.map fun pr => (pr.2 : ZMod p) *
            if hk : pr.1 < (coordModuli q_min).length then
              ((evalMultiLinear d I q_min σ ⟨pr.1, hk⟩).val : ZMod p) else 0).sum =
          restrictToCoords (coordModuli q_out) p (coordsOf (coordModuli q_out) p)
            (evalMultiLinear d I q_out σ) j) :
    let outCoords := coordsOf (coordModuli q_out) p
    let specs := outCoords.map fun i => linearCoordAffineCoeffs d I q_min (q_out.getD i default)
    let ops := zmodBinOps p
    ∃ cos : AffineCoset ℕ,
      ops.addEquationsWith id (fun a => ops.dot a (specs.map Prod.fst))
        (ops.kernelBasisWord outCoords.length [])
        (some (ops.affineCosetUniv outCoords.length)) = some cos ∧
      cos.WellFormed outCoords.length ∧ cos.EntriesSatisfy (· < p) ∧
      cos.toSet ops (Nat.cast : ℕ → ZMod p) outCoords.length =
        restrictToCoords (coordModuli q_out) p outCoords ''
          (evalMultiLinear d I q_out '' I.solutionSet d) := by
  intro outCoords specs ops
  have : Fact p.Prime := ⟨hp⟩
  have hnil (j : Fin outCoords.length) : (specs.getD j.val (0, [])).2 = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun pr hpr => hp_not <| by
      obtain ⟨hpk, hpp'⟩ := hpairs j pr hpr
      rw [List.getD_eq_getElem q_min default hpk] at hpp'
      exact List.mem_map.mpr ⟨q_min[pr.1], List.getElem_mem hpk, hpp'⟩
  obtain ⟨cos, hadd, hwf', hent', hset'⟩ := affineHull_block_spec (cols := outCoords.length) hp
    (specs.map Prod.fst) []
  refine ⟨cos, hadd, hwf', hent', ?_⟩
  rw [hset']
  obtain ⟨σ₀, hσ₀⟩ := hsol_ne
  have hpt (σ) (hσ : σ ∈ I.solutionSet d) :
      restrictToCoords (coordModuli q_out) p outCoords (evalMultiLinear d I q_out σ) =
        decodeVec ops (Nat.cast : ℕ → ZMod p) outCoords.length (specs.map Prod.fst) :=
    funext fun j => by
      have hj : j.val < specs.length := by simp only [specs, List.length_map, j.isLt]
      have hnilj := hnil j
      dsimp only [specs, outCoords] at hnilj
      rw [← heval σ hσ.1 j, hnilj]
      simp only [List.map_nil, List.sum_nil, add_zero, decodeVec, linearProjectOffset]
      change ((specs.getD j.val (0, [])).1 : ZMod p) =
        (((specs.map Prod.fst).getD j.val ops.zero : ℕ) : ZMod p)
      rw [List.getD_eq_getElem specs (0, []) hj,
        List.getD_eq_getElem (specs.map Prod.fst) ops.zero (by simp only [List.length_map, hj]),
        List.getElem_map (f := Prod.fst)]
  have hemp : (Set.range fun i : Fin ([] : List (List ℕ)).length =>
      decodeVec ops (Nat.cast : ℕ → ZMod p) outCoords.length ([] : List (List ℕ))[i]) = ∅ :=
    Set.range_eq_empty_iff.mpr ⟨fun i => Fin.elim0 i⟩
  ext y
  change (y - _ ∈ Submodule.span (ZMod p) (Set.range _)) ↔ y ∈ _
  rw [hemp, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero, Set.mem_image]
  exact ⟨fun hy => ⟨_, ⟨σ₀, hσ₀, rfl⟩, (hpt σ₀ hσ₀).trans hy.symm⟩,
    fun ⟨_, ⟨σ, hσ, rfl⟩, hu⟩ => hu.symm.trans (hpt σ hσ)⟩

/-- Span-image characterization of `affineHull_block_spec` applied to the affine pushforward of a
well-formed input `AffineCoset`. -/
theorem linearProject_span_iff_image {p cols : ℕ} [NeZero p] {inCoords : List ℕ}
    {specs : List (ℕ × List (ℕ × ℕ))} (hslen : specs.length = cols)
    {cosIn : AffineCoset ℕ} (hcos : cosIn.WellFormed inCoords.length)
    (y : Fin cols → ZMod p) :
    let ops := zmodBinOps p
    let genOut := cosIn.basis.map fun v => linearProjectEvalAffine p inCoords specs v false
    y - decodeVec ops (Nat.cast : ℕ → ZMod p) cols
        (linearProjectEvalAffine p inCoords specs cosIn.origin true) ∈
      Submodule.span (ZMod p) (Set.range fun i : Fin genOut.length =>
        decodeVec ops (Nat.cast : ℕ → ZMod p) cols genOut[i]) ↔
      ∃ v ∈ cosIn.toSet ops (Nat.cast : ℕ → ZMod p) inCoords.length,
        linearProjectOffset p cols specs +
          linearProjectMap p cols inCoords specs v = y := by
  subst hslen
  intro ops genOut
  let L := linearProjectMap p specs.length inCoords specs
  have hml : genOut.length = inCoords.length := (List.length_map _).trans hcos.2.2.1
  have hs (a : Fin inCoords.length → ZMod p) :
      ∑ i : Fin genOut.length, a (i.cast hml) •
        decodeVec ops (Nat.cast : ℕ → ZMod p) specs.length genOut[i] =
      L (∑ i : Fin inCoords.length, a i •
        decodeVec ops (Nat.cast : ℕ → ZMod p) inCoords.length (cosIn.basis.getD i.val [])) := by
    rw [map_sum, ← Equiv.sum_comp (finCongr hml)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt_b : i.val < cosIn.basis.length := hcos.2.2.1.symm ▸ (i.cast hml).isLt
    rw [map_smul]
    simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getD_eq_getElem _ _ hlt_b,
      genOut, List.getElem_map]
    rw [linearProjectEvalAffine_decode (hcos.2.2.2 _ (List.getElem_mem hlt_b)) false]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, L, ops]
  rw [linearProjectEvalAffine_decode hcos.2.1 true, ite_eq_left rfl,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨a, ha⟩ => ⟨_, ⟨fun i => a (i.cast hml.symm), rfl⟩, ?_⟩,
    fun ⟨_, ⟨a, rfl⟩, hy⟩ => ⟨fun i => a (i.cast hml), ?_⟩⟩
  · change linearProjectOffset p specs.length specs + L _ = y
    rw [map_add, ← hs (fun i => a (i.cast hml.symm))]
    simpa only [Fin.cast_cast, Fin.cast_refl, id_eq, ← add_assoc, add_sub_cancel, ops, L] using
      congrArg (fun t => linearProjectOffset p specs.length specs +
        L (decodeVec ops (Nat.cast : ℕ → ZMod p) inCoords.length cosIn.origin) + t) ha
  · rw [hs, ← hy]
    change L _ = linearProjectOffset p specs.length specs + L _ - _
    rw [map_add]
    abel

/-- Present-prime branch (`B.blocks.find? ... = some bIn`) of `multiPrimeLinearProject`. -/
theorem linearProject_block_some_spec {d p : ℕ} (hp : p.Prime) {I : MultiSortedCSP}
    {q_min q_out : MultiLinearQuot} {B : MultiPrimeCoset} {bIn : PrimeCosetBlock}
    (hBwf : B.WellFormed (coordModuli q_min))
    (hBeq : B.toSet (coordModuli q_min) = evalMultiLinear d I q_min '' I.solutionSet d)
    (hbIn : bIn ∈ B.blocks) (hbp : bIn.prime = p)
    (hpairs : ∀ j : Fin (coordsOf (coordModuli q_out) p).length,
      ∀ pr ∈ (((coordsOf (coordModuli q_out) p).map fun i =>
        linearCoordAffineCoeffs d I q_min (q_out.getD i default)).getD j.val (0, [])).2,
      pr.1 < q_min.length ∧ (q_min.getD pr.1 default).prime = p)
    (heval : ∀ σ : Fin I.numVars → Fin d, (∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val) →
      ∀ j : Fin (coordsOf (coordModuli q_out) p).length,
        let specs := (coordsOf (coordModuli q_out) p).map fun i =>
          linearCoordAffineCoeffs d I q_min (q_out.getD i default)
        linearProjectOffset p (coordsOf (coordModuli q_out) p).length specs j +
          ((specs.getD j.val (0, [])).2.map fun pr => (pr.2 : ZMod p) *
            if hk : pr.1 < (coordModuli q_min).length then
              ((evalMultiLinear d I q_min σ ⟨pr.1, hk⟩).val : ZMod p) else 0).sum =
          restrictToCoords (coordModuli q_out) p (coordsOf (coordModuli q_out) p)
            (evalMultiLinear d I q_out σ) j) :
    let outCoords := coordsOf (coordModuli q_out) p
    let specs := outCoords.map fun i => linearCoordAffineCoeffs d I q_min (q_out.getD i default)
    let ops := zmodBinOps p
    let originOut := linearProjectEvalAffine p bIn.coords specs bIn.coset.origin true
    let genOut := bIn.coset.basis.map fun v => linearProjectEvalAffine p bIn.coords specs v false
    ∃ cos : AffineCoset ℕ,
      ops.addEquationsWith id (fun a => ops.dot a originOut)
        (ops.kernelBasisWord outCoords.length genOut)
        (some (ops.affineCosetUniv outCoords.length)) = some cos ∧
      cos.WellFormed outCoords.length ∧ cos.EntriesSatisfy (· < p) ∧
      cos.toSet ops (Nat.cast : ℕ → ZMod p) outCoords.length =
        restrictToCoords (coordModuli q_out) p outCoords ''
          (evalMultiLinear d I q_out '' I.solutionSet d) := by
  intro outCoords specs ops originOut genOut
  have : Fact p.Prime := ⟨hp⟩
  have hbc : bIn.coords = coordsOf (coordModuli q_min) p := hbp ▸ (hBwf.2.2 bIn hbIn).1
  have hpsi (σ : Fin I.numVars → Fin d) (hσ : σ ∈ I.solutionSet d) :
      linearProjectOffset p outCoords.length specs +
        linearProjectMap p outCoords.length bIn.coords specs
          (restrictToCoords (coordModuli q_min) p bIn.coords (evalMultiLinear d I q_min σ)) =
        restrictToCoords (coordModuli q_out) p outCoords (evalMultiLinear d I q_out σ) := by
    funext j
    rw [← heval σ hσ.1 j]
    simp only [Pi.add_apply, linearProjectMap, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun pr hpr => ?_)
    obtain ⟨hpk, hpp'⟩ := hpairs j pr hpr
    have hkm : pr.1 < (coordModuli q_min).length := by
      simpa only [coordModuli, List.length_map] using hpk
    have hpm : (coordModuli q_min)[pr.1] = p :=
      (List.getElem_map (f := LinearCoord.prime)).trans
        (List.getD_eq_getElem q_min default hpk ▸ hpp')
    have hidx := List.idxOf_lt_length_of_mem
      (hbc ▸ ((coordsOf_spec (coordModuli q_min) p).2 pr.1).mpr ⟨hkm, hpm⟩)
    have hidx_eq : bIn.coords[bIn.coords.idxOf pr.1]'hidx = pr.1 := List.getElem_idxOf hidx
    have hlt_idx : bIn.coords[bIn.coords.idxOf pr.1]'hidx < (coordModuli q_min).length :=
      hidx_eq.symm ▸ hkm
    simp only [linearProjectTerm, dite_eq_left hidx, restrictToCoords, dite_eq_left hlt_idx,
      dite_eq_left hkm]
    have hve : ∀ {i₁ i₂ : Fin (coordModuli q_min).length}, i₁.val = i₂.val →
        (evalMultiLinear d I q_min σ i₁).val = (evalMultiLinear d I q_min σ i₂).val :=
      fun h => by rw [Fin.ext h]
    rw [hve (i₁ := ⟨_, hlt_idx⟩) (i₂ := ⟨pr.1, hkm⟩) hidx_eq]
  obtain ⟨cos, hadd, hwf', hent', hset'⟩ := affineHull_block_spec hp originOut genOut
  refine ⟨cos, hadd, hwf', hent', ?_⟩
  rw [hset']
  ext y
  have hsp_iff :=
    linearProject_span_iff_image (p := p) (cols := outCoords.length)
      (inCoords := bIn.coords) (specs := specs) (by simp only [specs, List.length_map])
      (hBwf.2.2 bIn hbIn).2 y
  dsimp only at hsp_iff
  rw [Set.mem_ofPred_eq, hsp_iff, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hxB, hrx⟩ := hBwf.exists_mem_of_block hbIn (hbp ▸ hp.ne_zero)
      (hbp.symm ▸ v) (by
        cases hbp
        exact hv)
    obtain ⟨σ, hσ, hσx⟩ := hBeq ▸ hxB
    refine ⟨_, ⟨σ, hσ, rfl⟩, (hpsi σ hσ).symm.trans ?_⟩
    rw [hσx]
    cases hbp
    exact congrArg _ (congrArg _ hrx)
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    have hb := (hBeq ▸ ⟨σ, hσ, rfl⟩ : evalMultiLinear d I q_min σ ∈ B.toSet _) bIn hbIn
    exact ⟨_, by
      cases hbp
      exact hb, hpsi σ hσ⟩

/-- Single-prime block specification of `multiPrimeLinearProject`, dispatching to the absent-prime
and present-prime branches. -/
theorem linearProject_block_spec {d m p : ℕ} [NeZero m] (hp : p.Prime) {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hm : 2 ≤ m)
    (hpoly : I.HasPolymorphism d w) {q_min q_out : MultiLinearQuot} {B : MultiPrimeCoset}
    (hqmin : IsValidLinearQuot d I w q_min)
    (hmin : ∀ x : Fin I.numVars, (I.domSet d x.val).Nontrivial →
      ∀ a b : I.domSet d x.val,
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) →
        (a, b) ∈ IdemAlg.minLinearCong (I.domWNUAlg d w hw_idem hpoly x))
    (hqout : IsValidLinearQuot d I w q_out)
    (hBwf : B.WellFormed (coordModuli q_min))
    (hBeq : B.toSet (coordModuli q_min) = evalMultiLinear d I q_min '' I.solutionSet d) :
    let mOut := coordModuli q_out
    let ops := zmodBinOps p
    let outCoords := coordsOf mOut p
    let specs := outCoords.map fun i => linearCoordAffineCoeffs d I q_min (q_out.getD i default)
    let (originOut, genOut) :=
      match B.blocks.find? fun b => decide (b.prime = p) with
      | none => (specs.map Prod.fst, [])
      | some bIn => (linearProjectEvalAffine p bIn.coords specs bIn.coset.origin true,
          bIn.coset.basis.map fun v => linearProjectEvalAffine p bIn.coords specs v false)
    ∃ cos : AffineCoset ℕ,
      (ops.addEquationsWith id (fun a => ops.dot a originOut)
        (ops.kernelBasisWord outCoords.length genOut)
        (some (ops.affineCosetUniv outCoords.length))).map (fun c => ⟨p, outCoords, c⟩) =
        some (⟨p, outCoords, cos⟩ : PrimeCosetBlock) ∧
      cos.WellFormed outCoords.length ∧ cos.EntriesSatisfy (· < p) ∧
      cos.toSet ops (Nat.cast : ℕ → ZMod p) outCoords.length =
        restrictToCoords mOut p outCoords ''
          (evalMultiLinear d I q_out '' I.solutionSet d) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ₀, hσ₀, _⟩ := hBeq ▸ MultiPrimeCoset.witnessAssignment_mem hBwf
  obtain ⟨hpairs, heval⟩ :=
    linearProject_specs_spec (p := p) hw_idem hm (fun x => ⟨σ₀ x, hσ₀.1 x⟩) hpoly hqmin hmin hqout
  dsimp only
  cases hf : B.blocks.find? fun b => decide (b.prime = p) with
  | none =>
    have hp_not : p ∉ coordModuli q_min := fun hin => by
      obtain ⟨_, _, hbf, _⟩ := hBwf.find?_block_prime hin
      rw [hf] at hbf
      cases hbf
    obtain ⟨cos, hadd, h1, h2, h3⟩ :=
      linearProject_block_none_spec hp hp_not ⟨σ₀, hσ₀⟩ hpairs heval
    refine ⟨cos, ?_, h1, h2, h3⟩
    dsimp only
    rw [hadd]
    rfl
  | some bIn =>
    have hbp : bIn.prime = p := of_decide_eq_true
      (List.find?_some (p := fun b : PrimeCosetBlock => decide (b.prime = p)) hf)
    obtain ⟨cos, hadd, h1, h2, h3⟩ := linearProject_block_some_spec hp hBwf hBeq
      (List.mem_of_find?_eq_some hf) hbp hpairs heval
    refine ⟨cos, ?_, h1, h2, h3⟩
    dsimp only
    rw [hadd]
    rfl

/-- Exactness of `multiPrimeLinearProject`: pushes a solved minimal-linear coset `B` (covering
`evalMultiLinear d I q_min '' I.solutionSet d`) forward to `evalMultiLinear d I q_out ''
I.solutionSet d`, uniformly handling constant coordinates and primes absent from `B.moduli`. -/
public theorem multiPrimeLinearProject_spec {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hm : 2 ≤ m)
    (hpoly : I.HasPolymorphism d w)
    {q_min q_out : MultiLinearQuot} {B : MultiPrimeCoset}
    (hqmin : IsValidLinearQuot d I w q_min)
    (hmin : ∀ x : Fin I.numVars, (I.domSet d x.val).Nontrivial →
      ∀ a b : I.domSet d x.val,
        (∀ c ∈ q_min, c.var = x.val → c.eval a.val.val = c.eval b.val.val) →
        (a, b) ∈ IdemAlg.minLinearCong (I.domWNUAlg d w hw_idem hpoly x))
    (hqout : IsValidLinearQuot d I w q_out)
    (hBwf : B.WellFormed (coordModuli q_min))
    (hBeq : B.toSet (coordModuli q_min) = evalMultiLinear d I q_min '' I.solutionSet d) :
    ∃ C : MultiPrimeCoset,
      multiPrimeLinearProject d I q_min q_out B = some C ∧
      C.WellFormed (coordModuli q_out) ∧
      cosetEntriesLt d C ∧
      C.toSet (coordModuli q_out) = evalMultiLinear d I q_out '' I.solutionSet d := by
  let mOut := coordModuli q_out
  let R_out := evalMultiLinear d I q_out '' I.solutionSet d
  let buildBlock (p : ℕ) : Option PrimeCosetBlock :=
    let ops := zmodBinOps p
    let outCoords := coordsOf mOut p
    let specs := outCoords.map fun i => linearCoordAffineCoeffs d I q_min (q_out.getD i default)
    let (originOut, genOut) :=
      match B.blocks.find? fun b => decide (b.prime = p) with
      | none => (specs.map Prod.fst, [])
      | some bIn => (linearProjectEvalAffine p bIn.coords specs bIn.coset.origin true,
          bIn.coset.basis.map fun v => linearProjectEvalAffine p bIn.coords specs v false)
    (ops.addEquationsWith id (fun a => ops.dot a originOut)
      (ops.kernelBasisWord outCoords.length genOut)
      (some (ops.affineCosetUniv outCoords.length))).map fun cos => ⟨p, outCoords, cos⟩
  have hmOut_p (p : ℕ) (hp : p ∈ mOut) : p.Prime ∧ p ≤ d := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact ⟨(hqout c hc).2.1, (hqout c hc).2.2.1⟩
  have hblock (p : ℕ) (hp : p ∈ mOut) :
      ∃ cos : AffineCoset ℕ, buildBlock p = some ⟨p, coordsOf mOut p, cos⟩ ∧
        cos.WellFormed (coordsOf mOut p).length ∧ cos.EntriesSatisfy (· < p) ∧
        cos.toSet (zmodBinOps p) (Nat.cast : ℕ → ZMod p) (coordsOf mOut p).length =
          restrictToCoords mOut p (coordsOf mOut p) '' R_out :=
    linearProject_block_spec (hmOut_p p hp).1 hw_idem hm hpoly hqmin hmin hqout hBwf hBeq
  let blocks := (mOut.dedup.map buildBlock).flatMap fun o => o.elim [] ([·])
  have hall : (mOut.dedup.map buildBlock).all Option.isSome = true :=
    List.all_eq_true.mpr fun _ ho => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
      obtain ⟨_, hc, _⟩ := hblock p (List.mem_dedup.mp hp)
      rw [hc]
      rfl
  have hmem_blk (b : PrimeCosetBlock) (hb : b ∈ blocks) :
      b.prime ∈ mOut ∧ b.coords = coordsOf mOut b.prime ∧ b.coset.WellFormed b.coords.length ∧
      b.coset.EntriesSatisfy (· < b.prime) ∧
      b.coset.toSet (zmodBinOps b.prime) (Nat.cast : ℕ → ZMod b.prime) b.coords.length =
        restrictToCoords mOut b.prime b.coords '' R_out := by
    obtain ⟨_, ho, hbo⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    obtain ⟨_, hc, h1, h2, h3⟩ := hblock p (List.mem_dedup.mp hp)
    rw [hc, Option.elim_some, List.mem_singleton] at hbo
    subst hbo
    exact ⟨List.mem_dedup.mp hp, rfl, h1, h2, h3⟩
  have : ∀ k : Fin (coordModuli q_out).length, Fact (coordModuli q_out)[k].Prime :=
    fun k => ⟨(hmOut_p _ (List.getElem_mem k.isLt)).1⟩
  obtain ⟨σ₀, hσ₀, _⟩ := hBeq ▸ MultiPrimeCoset.witnessAssignment_mem hBwf
  refine ⟨⟨mOut, blocks⟩, by
      change (if (mOut.dedup.map buildBlock).all Option.isSome = true then
          some ({ moduli := mOut, blocks := blocks } : MultiPrimeCoset) else none) = _
      rw [ite_eq_left hall],
    ⟨rfl, ?_, fun b hb => ⟨(hmem_blk b hb).2.1, (hmem_blk b hb).2.2.1⟩⟩, fun b hb => ?_,
    MultiPrimeCoset.toSet_eq_of_blocks (fun p hp => (hmOut_p p hp).1)
      (Cslib.ForMathlib.AddSubgroup.affineMaltsev_of_closed_sum hm
        (evalMultiLinear_closed_sum hpoly fun c hc _ => (hqout c hc).2.2.2.2.2))
      ⟨_, σ₀, hσ₀, rfl⟩
      (fun b hb => ⟨(hmem_blk b hb).2.1, (hmem_blk b hb).2.2.2.2⟩)
      fun p hp => by
        obtain ⟨cos, hc, _⟩ := hblock p hp
        refine ⟨⟨p, coordsOf mOut p, cos⟩, List.mem_flatMap.mpr
          ⟨_, List.mem_map.mpr ⟨p, List.mem_dedup.mpr hp, rfl⟩, ?_⟩, rfl⟩
        rw [hc]
        exact List.mem_singleton_self _⟩
  · rw [List.map_flatMap, List.flatMap_map]
    conv_rhs => rw [← List.flatMap_singleton' mOut.dedup]
    exact List.flatMap_congr fun p hp => by
      obtain ⟨_, hc, _⟩ := hblock p (List.mem_dedup.mp hp)
      simp only [hc, Option.elim_some, List.map_singleton]
  · have hpd := (hmOut_p _ (hmem_blk b hb).1).2
    have he := (hmem_blk b hb).2.2.2.1
    exact ⟨hpd, fun v hv => (he.1 v hv).trans_le hpd,
      fun r hr v hv => (he.2 r hr v hv).trans_le hpd⟩

/-- `shiftBlockOrigin` preserves `WellFormed`, `cosetEntriesLt d`, `toSet`, and `cosetSumFinrank`,
while moving `witnessAssignment` to `evalFramePoint B p r 1`. -/
public theorem shiftBlockOrigin_spec {d p r : ℕ} {moduli : List ℕ} {B : MultiPrimeCoset}
    [NeZero p] (hBwf : B.WellFormed moduli) (hBent : cosetEntriesLt d B) :
    let B' := shiftBlockOrigin B p r
    B'.WellFormed moduli ∧
    cosetEntriesLt d B' ∧
    B'.toSet moduli = B.toSet moduli ∧
    cosetSumFinrank B' = cosetSumFinrank B ∧
    B'.witnessAssignment moduli =
      fun k => (((evalFramePoint B p r 1).getD k.val 0 : ℕ) : ZMod moduli[k]) := by
  have hsh (b : PrimeCosetBlock) : (shiftBlock p r b).prime = b.prime ∧
      (shiftBlock p r b).coords = b.coords := by
    dsimp only [shiftBlock]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hblk_eq : (shiftBlockOrigin B p r).blocks = B.blocks.map (shiftBlock p r) := rfl
  refine ⟨⟨hBwf.1,
    by simpa only [hblk_eq, List.map_map, Function.comp_def, (hsh _).1] using hBwf.2.1,
    fun _ hb' => ?_⟩, fun _ hb' => ?_, ?_, ?_,
    shiftBlockOrigin_witnessAssignment hBwf⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hblk_eq ▸ hb')
    obtain ⟨hbc, hbwf⟩ := hBwf.2.2 b hb
    dsimp only [shiftBlock]
    split_ifs
    · exact ⟨hbc, rfl, by simp only [List.length_map, List.length_range], hbwf.2.2.1, hbwf.2.2.2⟩
    · exact ⟨hbc, hbwf⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hblk_eq ▸ hb')
    obtain ⟨hbple, ho, hbs⟩ := hBent b hb
    dsimp only [shiftBlock]
    split_ifs with hbp
    · exact ⟨hbple, fun _ hv => let ⟨_, _, h⟩ := List.mem_map.mp hv
        h ▸ (zmodBinOps_add_lt (q := p) (NeZero.pos p) _ _).trans_le
          (beq_iff_eq.mp hbp ▸ hbple), hbs⟩
    · exact ⟨hbple, ho, hbs⟩
  · ext x
    simp only [MultiPrimeCoset.toSet, Set.mem_ofPred_eq, hblk_eq, List.mem_map]
    exact ⟨fun h b hb => (shiftBlock_holds_iff (hBwf.2.2 b hb).2.2.2.1 x).1
        (h (shiftBlock p r b) ⟨b, hb, rfl⟩),
      fun h _ ⟨b, hb, hbe⟩ =>
        hbe ▸ (shiftBlock_holds_iff (hBwf.2.2 b hb).2.2.2.1 x).2 (h b hb)⟩
  · unfold cosetSumFinrank
    rw [hblk_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    let fr (c : PrimeCosetBlock) : ℕ := Module.finrank (ZMod c.prime)
      (Submodule.span (ZMod c.prime) (Set.range fun i : Fin c.coords.length =>
        decodeVec (zmodBinOps c.prime) (Nat.cast : ℕ → ZMod c.prime) c.coords.length
          (c.coset.basis.getD i.val [])))
    change fr (shiftBlock p r b) = fr b
    dsimp only [shiftBlock]
    split_ifs <;> rfl

/-- Exactness and strict `cosetSumFinrank` drop of `multiPrimePivotCut` (valid even for dependent
`AffineCoset.basis` rows). -/
public theorem multiPrimePivotCut_spec {d p j₀ : ℕ} {moduli : List ℕ} {B : MultiPrimeCoset}
    {α : List ℕ}
    (hp : p.Prime) (hBwf : B.WellFormed moduli) (hBent : cosetEntriesLt d B)
    (hj₀ : j₀ < (coordsOf moduli p).length)
    (hα_nz : ((α.getD j₀ 0 : ℕ) : ZMod p) ≠ 0) :
    let B' := multiPrimePivotCut B p j₀ α
    B'.WellFormed moduli ∧
    cosetEntriesLt d B' ∧
    B'.toSet moduli ⊆ B.toSet moduli ∧
    (B.witnessAssignment moduli ∉ B'.toSet moduli → cosetSumFinrank B' < cosetSumFinrank B) ∧
    ∀ b ∈ B.blocks, b.prime = p →
      ∀ x : MultiPrimeAssignment moduli,
        x ∈ B'.toSet moduli ↔
          x ∈ B.toSet moduli ∧
          ∃ a : Fin b.coords.length → ZMod p,
            (∑ j : Fin b.coords.length, ((α.getD j.val 0 : ℕ) : ZMod p) * a j) = 1 ∧
            restrictToCoords moduli p b.coords x =
              decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length b.coset.origin +
                ∑ j : Fin b.coords.length, a j •
                  decodeVec (zmodBinOps p) (Nat.cast : ℕ → ZMod p) b.coords.length
                    (b.coset.basis.getD j.val []) := by
  let cut := pivotCutBlock p j₀ α
  let B' : MultiPrimeCoset := { B with blocks := B.blocks.map cut }
  have hB'_eq : multiPrimePivotCut B p j₀ α = B' := rfl
  have hcut_pc (b : PrimeCosetBlock) : (cut b).prime = b.prime ∧ (cut b).coords = b.coords := by
    cases h : b.prime == p <;> simp only [cut, pivotCutBlock, h, Bool.false_eq_true, ↓reduceIte,
      and_self]
  have hcut_ne {b : PrimeCosetBlock} (hne : b.prime ≠ p) : cut b = b := by
    simp only [cut, pivotCutBlock, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hj₀_lt {b : PrimeCosetBlock} (hb : b ∈ B.blocks) (hbp : b.prime = p) :
      j₀ < b.coords.length := by
    rw [(hBwf.2.2 b hb).1, hbp]
    exact hj₀
  have hsub : B'.toSet moduli ⊆ B.toSet moduli := fun x hx b hb => by
    have hxc := hx (cut b) (List.mem_map_of_mem hb)
    by_cases hbp : b.prime = p
    · rw [PrimeCosetBlock.Holds, (hcut_pc b).1, (hcut_pc b).2, hbp] at hxc
      rw [PrimeCosetBlock.Holds, hbp]
      obtain ⟨a, ha⟩ := hxc
      exact ⟨_, ha.trans ((pivotCutBlock_comb hp hbp (hj₀_lt hb hbp) hα_nz).2.2 a).1⟩
    · rwa [hcut_ne hbp] at hxc
  dsimp only
  have hlt := cosetSumFinrank_pivotCut_lt hp hBwf hj₀ hα_nz
  rw [hB'_eq] at hlt ⊢
  refine ⟨⟨hBwf.1, by simpa only [B', List.map_map, Function.comp_def, (hcut_pc _).1]
      using hBwf.2.1, fun _ hb' => ?_⟩, fun _ hb' => ?_, hsub, hlt, fun b hb hbp x => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    by_cases hbp : b.prime = p
    · refine ⟨by rw [(hcut_pc b).1, (hcut_pc b).2, (hBwf.2.2 b hb).1], ?_⟩
      simp only [cut, pivotCutBlock, hbp, beq_self_eq_true, ↓reduceIte, AffineCoset.WellFormed,
        List.length_map, List.length_range, true_and]
      rintro row hrow
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hrow
      split_ifs <;> simp only [List.length_replicate, List.length_map, List.length_range]
    · rw [hcut_ne hbp]
      exact hBwf.2.2 b hb
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    by_cases hbp : b.prime = p
    · have hpd : p ≤ d := hbp ▸ (hBent b hb).1
      refine ⟨by simpa only [(hcut_pc b).1, hbp] using hpd, fun v hv => ?_, fun row hrow v hv => ?_⟩
      · simp only [cut, pivotCutBlock, hbp, beq_self_eq_true, ↓reduceIte, List.mem_map] at hv
        obtain ⟨_, _, rfl⟩ := hv
        exact (zmodBinOps_add_lt hp.pos _ _).trans_le hpd
      · simp only [cut, pivotCutBlock, hbp, beq_self_eq_true, ↓reduceIte, List.mem_map] at hrow
        obtain ⟨_, _, rfl⟩ := hrow
        split_ifs at hv
        · exact (List.mem_replicate.1 hv).2 ▸ (zmodBinOps_zero_lt hp.pos).trans_le hpd
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv
          exact (zmodBinOps_sub_lt hp.pos _ _).trans_le hpd
    · rw [hcut_ne hbp]
      exact hBent b hb
  · constructor
    · intro hx'
      refine ⟨hsub hx', ?_⟩
      have hx_cut := hx' (cut b) (List.mem_map_of_mem hb)
      rw [PrimeCosetBlock.Holds, (hcut_pc b).1, (hcut_pc b).2, hbp] at hx_cut
      obtain ⟨a, ha⟩ := hx_cut
      exact ⟨_, ((pivotCutBlock_comb hp hbp (hj₀_lt hb hbp) hα_nz).2.2 a).2,
        ha.trans ((pivotCutBlock_comb hp hbp (hj₀_lt hb hbp) hα_nz).2.2 a).1⟩
    · rintro ⟨hx, a, hsum, heq⟩ b' hb'
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.1 hb'
      by_cases hbp₁ : b₁.prime = p
      · rw [hBwf.block_prime_inj hb₁ hb (hbp₁.trans hbp.symm),
          PrimeCosetBlock.Holds, (hcut_pc b).1, (hcut_pc b).2, hbp]
        have hc := ((pivotCutBlock_comb hp hbp (hj₀_lt hb hbp) hα_nz).2.2 a).1
        simp only [hsum, sub_self, mul_zero, ite_self, add_zero] at hc
        exact ⟨a, heq.trans hc.symm⟩
      · rw [hcut_ne hbp₁]
        exact hx b₁ hb₁

/-- Uniform multi-tape polynomial-time certificate for `multiPrimeLinearProject d`. -/
public theorem computableInPolyTime_multiPrimeLinearProject (d : ℕ) :
    ComputableInPolyTime
      (fun p : ((MultiSortedCSP × MultiLinearQuot) × MultiLinearQuot) × MultiPrimeCoset =>
        multiPrimeLinearProject d p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encSolverInput encMultiLinearQuot) encMultiPrimeCoset)
      encOptMultiPrimeCoset := by
  open ComputableInPolyTime in
  let P := ((MultiSortedCSP × MultiLinearQuot) × MultiLinearQuot) × MultiPrimeCoset
  let encP := encProd (encProd encSolverInput encMultiLinearQuot) encMultiPrimeCoset
  let Q := P × ℕ
  let encQ := encProd encP encNat
  let ESpec := encProd encNat (encList (encProd encUnary encNat))
  let EEv := encProd (encProd (encProd encNat (encList ESpec)) (encList encUnary))
    (encProd (encList encNat) encBool)
  let specOf (q : Q) := (coordsOf (coordModuli q.1.1.2) q.2).map fun i =>
    linearCoordAffineCoeffs d q.1.1.1.1 q.1.1.1.2 (q.1.1.2.getD i default)
  let evalOf (p : ℕ) (specs : List (ℕ × List (ℕ × ℕ))) (coords v : List ℕ) (wo : Bool) :=
    specs.map fun sp => sp.2.foldl
      (fun acc kl => (zmodBinOps p).add acc
        ((zmodBinOps p).mul kl.2 (v.getD (coords.idxOf kl.1) (zmodBinOps p).zero)))
      (if wo then sp.1 else (zmodBinOps p).zero)
  let ogOf (q : Q) := (q.1.2.blocks.find? fun b => decide (b.prime = q.2)).elim
    ((specOf q).map Prod.fst, ([] : List (List ℕ)))
    (fun bIn => (evalOf q.2 (specOf q) bIn.coords bIn.coset.origin true,
      bIn.coset.basis.map fun v => evalOf q.2 (specOf q) bIn.coords v false))
  have hp : ComputableInPolyTime (fun q : Q => q.2) encQ encNat := by polytime
  have hcoords : ComputableInPolyTime (fun q : Q => coordsOf (coordModuli q.1.1.2) q.2)
      encQ (encList encUnary) := by polytime [coordsOf, coordModuli]
  have hspecs : ComputableInPolyTime specOf encQ (encList ESpec) :=
    mapWithInput hcoords (((computableInPolyTime_linearCoordAffineCoeffs d).comp
      ((fst encQ encUnary).fst'.fst'.fst'.prod
        (listGetDWithInput (fst encQ encUnary).fst'.fst'.snd' (snd encQ encUnary) default)))
      |>.of_enc_eq fun _ => by simp only [Function.comp_def, ESpec])
  have heval : ComputableInPolyTime
      (fun t : ((ℕ × List (ℕ × List (ℕ × ℕ))) × List ℕ) × (List ℕ × Bool) =>
        evalOf t.1.1.1 t.1.1.2 t.1.2 t.2.1 t.2.2) EEv (encList encNat) := by
    obtain ⟨B, hB, _, hadd_le, _, _⟩ := zmodBinOps_isPolyTime.elemBound
    refine mapWithInput (fst _ _).fst'.snd' ?_
    have hp' := (fst EEv ESpec).fst'.fst'.fst'
    have hz := zmodBinOps_isPolyTime.zero hp'
    exact foldlWithInput_of_bounded_growth (encA := encProd encUnary encNat)
      (encL := encList (encProd encUnary encNat)) (ite (by polytime) (by polytime) hz)
      ⟨(snd _ _).snd', zmodBinOps_isPolyTime.add (by polytime) (by polytime)
        (zmodBinOps_isPolyTime.mul (by polytime) (by polytime)
          (listGetD_dyn (by polytime) (by polytime) (zmodBinOps_isPolyTime.zero (by polytime)))),
        inferInstance, inferInstance⟩
      ⟨hB.comp hp'.polyBounded_length, fun _ _ _ _ => (hadd_le _ _ _).trans (Nat.le_add_left _ _)⟩
  have hctx := ((hp.comp (fst _ _)).prod (hspecs.comp (fst _ _))).prod
    (encPrimeCosetBlock_coords_polyTime (snd encQ encPrimeCosetBlock))
  have hcos := encPrimeCosetBlock_coset_polyTime (snd encQ encPrimeCosetBlock)
  have hfind := findWithInput (test := fun (q : Q) b => decide (b.prime = q.2))
    (encMultiPrimeCoset_blocks_polyTime (fst encP encNat).snd')
    (decide_eq' (encPrimeCosetBlock_prime_polyTime (snd _ _)) (hp.comp (fst _ _)))
  have hog : ComputableInPolyTime ogOf encQ
      (encProd (encList encNat) (encList (encList encNat))) :=
    optionElimWithInput hfind ((mapWithInput hspecs (snd _ _).fst').prod (const []))
      ((heval.comp (hctx.prod ((encAffineCoset_origin_polyTime encNat hcos).prod
          (const true)))).prod
        (mapWithInput (encAffineCoset_basis_polyTime encNat hcos)
          (heval.comp ((hctx.comp (fst _ _)).prod ((snd _ _).prod (const false))))))
  have hann := zmodBinOps_isPolyTime.kernelBasisWord hp hcoords.length_list' ((snd _ _).comp hog)
  have heqs := mapWithInput (f := fun q a => (⟨a, (zmodBinOps q.2).dot a (ogOf q).1⟩ :
      LinearEquation ℕ)) hann (encLinearEquation_mk_polyTime encNat (snd _ _)
    (zmodBinOps_isPolyTime.dot (hp.comp (fst _ _)) (snd _ _)
      (((fst _ _).comp hog).comp (fst _ _))))
  let buildFn (x : P) (p : ℕ) :=
    ((zmodBinOps p).affineCosetOfEquations (coordsOf (coordModuli x.1.2) p).length
      (((zmodBinOps p).kernelBasisWord (coordsOf (coordModuli x.1.2) p).length (ogOf (x, p)).2).map
        fun a => ⟨a, (zmodBinOps p).dot a (ogOf (x, p)).1⟩)).map
      fun cos => (⟨p, coordsOf (coordModuli x.1.2) p, cos⟩ : PrimeCosetBlock)
  have hbuild : ComputableInPolyTime (fun q : Q => buildFn q.1 q.2)
      encQ (encSilentOption encPrimeCosetBlock) :=
    optionMapWithInput (f := fun q cos => (⟨q.2, coordsOf (coordModuli q.1.1.2) q.2, cos⟩ :
      PrimeCosetBlock))
      (FieldOps.IsPolyTime.affineCosetOfEquations zmodBinOps_isPolyTime
        hp hcoords.length_list' heqs)
      (encPrimeCosetBlock_mk_polyTime (hp.comp (fst _ _)) (hcoords.comp (fst _ _)) (snd _ _))
  have hmodOut : ComputableInPolyTime (fun x : P => coordModuli x.1.2) encP (encList encNat) := by
    polytime [coordModuli]
  have hbuilt := mapWithInput (f := buildFn) (dedup hmodOut) hbuild
  have hres := (allWithInput (test := fun _ o => o.isSome) hbuilt (optionIsSome (snd _ _))).ite
    ((optionSome encMultiPrimeCoset).comp (encMultiPrimeCoset_mk_polyTime hmodOut
      (flatMapWithInput (f := fun _ o => o.elim [] ([·])) hbuilt
        (optionElimWithInput (snd _ _) (const []) (cons' (snd _ _) (const []))))))
    (const none)
  refine hres.of_enc_eq fun x => congrArg encOptMultiPrimeCoset ?_
  unfold multiPrimeLinearProject
  dsimp only [Function.comp_def, buildFn, specOf, evalOf, ogOf]
  refine congrArg (fun l : List (Option PrimeCosetBlock) => if l.all Option.isSome then
      some (⟨coordModuli x.1.2, l.flatMap fun o => o.elim [] ([·])⟩ : MultiPrimeCoset) else none)
    (List.map_congr_left fun p _ => ?_)
  cases x.2.blocks.find? fun b => decide (b.prime = p) <;>
    simp only [Option.elim_none, Option.elim_some, affineCosetOfEquations, addEquationsWith,
      List.foldl_map, id_eq]

/-- Uniform multi-tape polynomial-time certificate for `multiPrimePivotCut`. -/
public theorem computableInPolyTime_multiPrimePivotCut :
    ComputableInPolyTime
      (fun p : ((MultiPrimeCoset × ℕ) × ℕ) × List ℕ =>
        multiPrimePivotCut p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd encCosetBlockIdx (encList encNat))
      encMultiPrimeCoset := by
  open ComputableInPolyTime in
  unfold multiPrimePivotCut
  dsimp only
  refine encMultiPrimeCoset_mk_polyTime (by polytime) ?_
  refine mapWithInput (by polytime) ?_
  refine ite (by polytime) ?_ (by polytime)
  let encQ := encProd (encProd encCosetBlockIdx (encList encNat)) encPrimeCosetBlock
  let encR := encProd encQ encUnary
  let encS := encProd encR encUnary
  let Q := (((MultiPrimeCoset × ℕ) × ℕ) × List ℕ) × PrimeCosetBlock
  have hp : ComputableInPolyTime (fun q : Q => q.1.1.1.2) encQ encNat := by polytime
  have hj₀ : ComputableInPolyTime (fun q : Q => q.1.1.2) encQ encUnary := by polytime
  have hα : ComputableInPolyTime (fun q : Q => q.1.2) encQ (encList encNat) := by polytime
  have hbas : ComputableInPolyTime (fun q : Q => q.2.coset.basis)
      encQ (encList (encList encNat)) := by polytime
  have hz : ComputableInPolyTime (fun q : Q => (zmodBinOps q.1.1.1.2).zero) encQ encNat :=
    zmodBinOps_isPolyTime.zero hp
  have hinv := zmodBinOps_isPolyTime.inv hp (listGetD_dyn hα hj₀ hz)
  have hpiv := listGetD_dyn hbas hj₀ (const [])
  have horigin : ComputableInPolyTime
      (fun q : Q =>
        (List.range q.2.coords.length).map fun c =>
          (zmodBinOps q.1.1.1.2).add (q.2.coset.origin.getD c (zmodBinOps q.1.1.1.2).zero)
            ((zmodBinOps q.1.1.1.2).mul
              ((zmodBinOps q.1.1.1.2).inv (q.1.2.getD q.1.1.2 (zmodBinOps q.1.1.1.2).zero))
              ((q.2.coset.basis.getD q.1.1.2 []).getD c (zmodBinOps q.1.1.1.2).zero)))
      encQ (encList encNat) := by
    refine listTabulate (by polytime) ?_
    have hp1 := hp.comp (fst encQ encUnary)
    have hz1 := hz.comp (fst encQ encUnary)
    have hc1 : ComputableInPolyTime (fun r : Q × ℕ => r.2) encR encUnary := by polytime
    have hor1 : ComputableInPolyTime (fun r : Q × ℕ => r.1.2.coset.origin)
        encR (encList encNat) := by polytime
    exact zmodBinOps_isPolyTime.add hp1
      (listGetD_dyn hor1 hc1 hz1)
      (zmodBinOps_isPolyTime.mul hp1 (hinv.comp (fst encQ encUnary))
        (listGetD_dyn (hpiv.comp (fst encQ encUnary)) hc1 hz1))
  have hbasis : ComputableInPolyTime
      (fun q : Q =>
        (List.range q.2.coords.length).map fun j =>
          if j == q.1.1.2 then
            List.replicate q.2.coords.length (zmodBinOps q.1.1.1.2).zero
          else
            (List.range q.2.coords.length).map fun c =>
              (zmodBinOps q.1.1.1.2).sub
                ((q.2.coset.basis.getD j []).getD c (zmodBinOps q.1.1.1.2).zero)
                ((zmodBinOps q.1.1.1.2).mul
                  ((zmodBinOps q.1.1.1.2).mul
                    (q.1.2.getD j (zmodBinOps q.1.1.1.2).zero)
                    ((zmodBinOps q.1.1.1.2).inv (q.1.2.getD q.1.1.2 (zmodBinOps q.1.1.1.2).zero)))
                  ((q.2.coset.basis.getD q.1.1.2 []).getD c (zmodBinOps q.1.1.1.2).zero)))
      encQ (encList (encList encNat)) := by
    refine listTabulate (by polytime) ?_
    have hz1 := hz.comp (fst encQ encUnary)
    have hcols1 : ComputableInPolyTime (fun r : Q × ℕ => r.1.2.coords.length)
        encR encUnary := by polytime
    refine ite (by polytime) (replicate hcols1 hz1) ?_
    refine listTabulate hcols1 ?_
    have f1 := fst encR encUnary
    have hp2 := (hp.comp (fst encQ encUnary)).comp f1
    have hz2 := hz1.comp f1
    have hj2 : ComputableInPolyTime (fun s : (Q × ℕ) × ℕ => s.1.2) encS encUnary := by polytime
    have hc2 : ComputableInPolyTime (fun s : (Q × ℕ) × ℕ => s.2) encS encUnary := by polytime
    have hα2 := (hα.comp (fst encQ encUnary)).comp f1
    have hrow := listGetD_dyn ((hbas.comp (fst encQ encUnary)).comp f1) hj2 (const [])
    have hscale := zmodBinOps_isPolyTime.mul hp2
      (listGetD_dyn hα2 hj2 hz2)
      ((hinv.comp (fst encQ encUnary)).comp f1)
    exact zmodBinOps_isPolyTime.sub hp2
      (listGetD_dyn hrow hc2 hz2)
      (zmodBinOps_isPolyTime.mul hp2 hscale
        (listGetD_dyn ((hpiv.comp (fst encQ encUnary)).comp f1) hc2 hz2))
  exact encPrimeCosetBlock_mk_polyTime (by polytime) (by polytime)
    (encAffineCoset_mk_polyTime encNat (by polytime) horigin hbasis)

/-- Uniform multi-tape polynomial-time certificate for `shiftBlockOrigin`. -/
public theorem computableInPolyTime_shiftBlockOrigin :
    ComputableInPolyTime
      (fun p : (MultiPrimeCoset × ℕ) × ℕ => shiftBlockOrigin p.1.1 p.1.2 p.2)
      encCosetBlockIdx encMultiPrimeCoset := by
  polytime [shiftBlockOrigin]

/-- Uniform multi-tape polynomial-time certificate for `evalFramePoint`. -/
public theorem computableInPolyTime_evalFramePoint :
    ComputableInPolyTime
      (fun p : ((MultiPrimeCoset × ℕ) × ℕ) × ℕ => evalFramePoint p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd encCosetBlockIdx encNat)
      (encList encNat) := by
  unfold evalFramePoint MultiPrimeCoset.witness
  option_match_to_elim
  polytime


end Cslib.Complexity.FinCSP.ZhukSolver
