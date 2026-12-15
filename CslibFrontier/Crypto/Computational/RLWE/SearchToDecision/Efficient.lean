/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Probabilistic.Repeat
public import CslibFrontier.Computability.Probabilistic.Traverse
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Word-level PPT RLWE Search-to-Decision Reduction

Lifts the idealized power-of-two Ring-LWE search-to-decision reduction of
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision` onto bit-encoded ciphertexts with
uniform strict polynomial-time (`IsPPTOn` / `IsPPT`) certificates (building on the pure native
residue arithmetic in `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native`) and
eliminates the existential hybrid-index and orientation advice `(i₀, flip)` via uniform
randomized selection.

## Main definitions

* `Cslib.Crypto.RLWE.rlweSlotShiftWord`, `Cslib.Crypto.RLWE.rlweS2DTrialWord`,
  `Cslib.Crypto.RLWE.rlweS2DSolverWithAdviceWord`,
  `Cslib.Crypto.RLWE.reduceRLWESearchToDecisionWord`: uniform strict-PPT word-level
  counterparts of `rlweSlotShift`, `rlweS2DTrial`, and `rlweS2DSolver` using
  `ProbComp.sampleModNat` and `ProbComp.sampleDyadicCoin`.
* `Cslib.Crypto.RLWE.rlweS2DSolverWithAdviceExact`, `Cslib.Crypto.RLWE.rlweTrueCount`:
  block-partitioned ideal multi-trial CRT search solver matching the loop order of
  `rlweS2DSolverWithAdviceWord`.

## Main results

* `Cslib.Crypto.RLWE.isPPTOn_rlweSlotShiftWord`, `Cslib.Crypto.RLWE.isPPTOn_rlweS2DTrialWord`,
  `Cslib.Crypto.RLWE.isPPTOn_rlweS2DSolverWithAdviceWord`,
  `Cslib.Crypto.RLWE.isPPTOn_reduceRLWESearchToDecisionWord`,
  `Cslib.Crypto.RLWE.isPPT_reduceRLWESearchToDecisionWord`: uniform strict-PPT certificates.
* `Cslib.Crypto.RLWE.closeTo_rlweSlotShift_word`, `Cslib.Crypto.RLWE.closeTo_rlweS2DTrial_word`,
  `Cslib.Crypto.RLWE.closeTo_rlweS2DSolverWithAdvice_word`,
  `Cslib.Crypto.RLWE.rlwe_searchToDecision_word_concrete`: total-variation bridges and concrete
  advice-free RLWE search-to-decision failure/success bounds.
* `Cslib.Crypto.RLWE.decisionRLWE_of_searchRLWE`,
  `Cslib.Crypto.RLWE.decisionModuleLWE_of_searchRLWE`: asymptotic reductions from `DecisionRLWE`
  (equivalently rank-`1` `DecisionModuleLWE`) to `SearchRLWE` for polynomial-time unary
  dimension, modulus, and batch schedules.
-/

@[expose] public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability Probability Turing.MultiTapeTM
open scoped BigOperators NNReal _root_.Matrix

/-! ### Part 2: Word-level probabilistic programs, `IsPPTOn`/`IsPPT`, and `CloseTo` bridges -/

/-- Exact evaluation of the unbiased dyadic coin `sampleDyadicCoin 0 1`. -/
theorem eval_sampleDyadicCoin_0_1 :
    (ProbComp.sampleDyadicCoin 0 1).eval = PMF.uniformOfFintype Bool := by
  ext b
  have htrue : (ProbComp.sampleDyadicCoin 0 1).eval true = 1 / 2 := by
    rw [ProbComp.eval_sampleDyadicCoin_true 0 1]
    have hsz : dyadicSize 0 = 2 := by decide
    simp [hsz]
  have hsum : (1 / 2 : ENNReal) + (ProbComp.sampleDyadicCoin 0 1).eval false = 1 := by
    have ht := (ProbComp.sampleDyadicCoin 0 1).eval.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, htrue] at ht
    exact ht
  cases b
  · have hfalse : (ProbComp.sampleDyadicCoin 0 1).eval false = 1 / 2 :=
      (ENNReal.add_right_inj (by norm_num : (1 / 2 : ENNReal) ≠ ⊤)).mp
        (hsum.trans (ENNReal.add_halves 1).symm)
    rw [hfalse, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  · rw [htrue, PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num

private theorem closeTo_congr {γ : Type*} {μ₁ μ₂ ν₁ ν₂ : PMF γ} {ε₁ ε₂ : ENNReal}
    (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) (hε : ε₁ = ε₂) (h : CloseTo μ₂ ν₂ ε₂) :
    CloseTo μ₁ ν₁ ε₁ := by
  subst hμ hν hε
  exact h

private theorem pmf_pi_succ {α : Type*} [Finite α] (μ : PMF α) (k : ℕ) :
    (PMF.pi fun _ : Fin (k + 1) => μ) =
      μ.bind fun x => (PMF.pi fun _ : Fin k => μ).map fun xs => Fin.cons x xs := by
  ext f
  rw [PMF.bind_apply, PMF.pi_apply, Fin.prod_univ_succ]
  have huniq : ∀ x : α, ∀ xs : Fin k → α,
      f = Fin.cons x xs ↔ x = f 0 ∧ xs = Fin.tail f := by
    intro x xs
    constructor
    · intro h
      subst h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact (Fin.cons_self_tail f).symm
  rw [tsum_eq_single (f 0)]
  · rw [PMF.map_apply, tsum_eq_single (Fin.tail f)]
    · simp only [PMF.pi_apply, Fin.cons_self_tail]
      rfl
    · intro xs hxs
      rw [ite_eq_right]
      intro h
      exact hxs ((huniq (f 0) xs).mp h).2
  · intro x hx
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
    · simp
    · intro xs
      rw [ite_eq_right]
      intro h
      exact hx ((huniq x xs).mp h).1

private theorem closeTo_replicate_map {α : Type*} {β : Type} [Finite α] (ideal : PMF α)
    (prog : ProbComp β) (dflt : β) (dec : β → α) (ε : ENNReal)
    (h : CloseTo ideal ((ProbComp.eval prog).map dec) ε) (k : ℕ) :
    CloseTo (PMF.pi fun _ : Fin k => ideal)
      ((ProbComp.eval (OracleComp.replicate k prog)).map
        fun (l : List β) (i : Fin k) => dec (l.getD i.val dflt))
      ((k : ENNReal) * ε) := by
  induction k with
  | zero =>
    have heq : (PMF.pi fun _ : Fin 0 => ideal) =
        ((ProbComp.eval (OracleComp.replicate 0 prog)).map
          fun (l : List β) (i : Fin 0) => dec (l.getD i.val dflt)) := by
      ext f
      have hf : f = default := Subsingleton.elim f default
      subst hf
      have lhs1 : (PMF.pi fun _ : Fin 0 => ideal) default = 1 := by
        simp [PMF.pi_apply]
      have rhs1 : ((ProbComp.eval (OracleComp.replicate 0 prog)).map
          fun (l : List β) (i : Fin 0) => dec (l.getD i.val dflt)) default = 1 := by
        rw [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.pure_map, PMF.pure_apply]
        exact ite_eq_left (Subsingleton.elim default _)
      rw [lhs1, rhs1]
    rw [Nat.cast_zero, zero_mul, heq]
    exact CloseTo.refl _
  | succ k ih =>
    let consK : α → (Fin k → α) → (Fin (k + 1) → α) := fun x xs => Fin.cons x xs
    have hrhs : ((ProbComp.eval (OracleComp.replicate (k + 1) prog)).map
          fun (l : List β) (i : Fin (k + 1)) => dec (l.getD i.val dflt)) =
        ((ProbComp.eval prog).map dec).bind fun x =>
          ((ProbComp.eval (OracleComp.replicate k prog)).map
              fun (xs : List β) (j : Fin k) => dec (xs.getD j.val dflt)).map
            (consK x) := by
      rw [OracleComp.replicate_succ, ProbComp.eval_bind, PMF.map_bind]
      simp only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun x => ?_)
      refine congrArg (PMF.bind _) (funext fun xs => ?_)
      refine congrArg PMF.pure (funext fun i => ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hlhs : (PMF.pi fun _ : Fin (k + 1) => ideal) =
        ideal.bind fun x => (PMF.pi fun _ : Fin k => ideal).map (consK x) :=
      pmf_pi_succ ideal k
    have hε : ((k + 1 : ℕ) : ENNReal) * ε = ε + (k : ENNReal) * ε := by
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact closeTo_congr hlhs hrhs hε (CloseTo.bind h fun x _ => CloseTo.map ih (consK x))

private theorem closeTo_sampleModVec (k width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Fin k → ZMod q))
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat width q))).map
        fun l i => (l.getD i.val 0 : ZMod q))
      ((k : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
  rw [← PMF.pi_uniformOfFintype]
  exact closeTo_replicate_map _ (ProbComp.sampleModNat width q) 0 Nat.cast _
    (closeTo_uniform_sampleModNat width q) k

private theorem closeTo_sampleModPoly (d width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Negacyclic (ZMod q) d))
      ((ProbComp.eval (OracleComp.replicate d (ProbComp.sampleModNat width q))).map
        fun l => (⟨fun j => (l.getD j.val 0 : ZMod q)⟩ : Negacyclic (ZMod q) d))
      ((d : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
  let eqPoly : (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
    { toFun := fun f => ⟨f⟩
      invFun := Negacyclic.coeffs
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }
  have hunif : PMF.uniformOfFintype (Negacyclic (ZMod q) d) =
      (PMF.uniformOfFintype (Fin d → ZMod q)).map eqPoly :=
    (PMF.uniformOfFintype_map_equiv eqPoly).symm
  have hmap : (fun l : List ℕ => eqPoly fun j => (l.getD j.val 0 : ZMod q)) =
      fun l => (⟨fun j => (l.getD j.val 0 : ZMod q)⟩ : Negacyclic (ZMod q) d) := rfl
  rw [hunif, ← hmap]
  simpa only [PMF.map_comp, Function.comp_def] using
    (closeTo_sampleModVec d width q).map eqPoly

private theorem closeTo_sampleModMat (n_samp d width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Fin n_samp → Fin d → ZMod q))
      ((ProbComp.eval
          (OracleComp.replicate n_samp
            (OracleComp.replicate d (ProbComp.sampleModNat width q)))).map
        fun ll t j => ((ll.getD t.val []).getD j.val 0 : ZMod q))
      ((n_samp : ENNReal) * ((d : ENNReal) * ((q : ENNReal) / 2 ^ width))) := by
  rw [← PMF.pi_uniformOfFintype]
  exact closeTo_replicate_map (PMF.uniformOfFintype (Fin d → ZMod q))
    (OracleComp.replicate d (ProbComp.sampleModNat width q)) []
    (fun (l : List ℕ) (j : Fin d) => (l.getD j.val 0 : ZMod q))
    ((d : ENNReal) * ((q : ENNReal) / 2 ^ width)) (closeTo_sampleModVec d width q) n_samp

/-- Word/residue-level PPT implementation of `rlweSlotShift`. -/
noncomputable def rlweSlotShiftWord (d q ζ i₀ g width : ℕ) (a b : List ℕ) :
    ProbComp (List ℕ × List ℕ) := do
  let r ← ProbComp.sampleModNat width q
  let u ← OracleComp.replicate d (ProbComp.sampleModNat width q)
  pure (rlweSlotShiftDetResidues d q ζ i₀ g r u a b)

@[fun_prop]
theorem isPPTOn_rlweSlotShiftWord {α : Type} {enc : α ↪ List Bool}
    {d q ζ i₀ g width : α → ℕ} {a b : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hg : ComputableInPolyTime g enc encNat)
    (hw : ComputableInPolyTime width enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    IsPPTOn enc (encProd (encList encNat) (encList encNat))
      fun x => rlweSlotShiftWord (d x) (q x) (ζ x) (i₀ x) (g x) (width x) (a x) (b x) := by
  unfold rlweSlotShiftWord
  refine IsPPTOn.bind_with (isPPTOn_sampleModNat hw hq) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate
      (isPPTOn_sampleModNat (hw.comp (ComputableInPolyTime.fst _ _))
        (hq.comp (ComputableInPolyTime.fst _ _)))
      (hd.comp (ComputableInPolyTime.fst _ _))) ?_
  apply ComputableInPolyTime.isPPTOn
  realize_ppt

theorem closeTo_rlweSlotShift_word {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) (g : ZMod q)
    (width : ℕ) (ct : Ciphertext (2 ^ m) q) :
    CloseTo ((rlweSlotShift ζ hprim i₀ g ct).eval.map
        fun ct' => (polyResidues ct'.mask.coeffs, polyResidues ct'.body.coeffs))
      (rlweSlotShiftWord (2 ^ m) q ζ.val i₀.val g.val width
        (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs)).eval
      (((2 ^ m : ENNReal) + 1) * ((q : ENNReal) / 2 ^ width)) := by
  have hr : CloseTo (PMF.uniformOfFintype (ZMod q))
      (PMF.map Nat.cast (ProbComp.sampleModNat width q).eval) ((q : ENNReal) / 2 ^ width) :=
    closeTo_uniform_sampleModNat width q
  have hu := closeTo_sampleModVec (2 ^ m) width q
  have hDet : ∀ (rNat : ℕ) (uList : List ℕ),
      rlweSlotShiftDetResidues (2 ^ m) q ζ.val i₀.val g.val rNat uList
        (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      (polyResidues (rlweSlotShiftDet ζ hprim i₀ g (rNat : ZMod q)
          (fun j => (uList.getD j.val 0 : ZMod q)) ct).mask.coeffs,
        polyResidues (rlweSlotShiftDet ζ hprim i₀ g (rNat : ZMod q)
          (fun j => (uList.getD j.val 0 : ZMod q)) ct).body.coeffs) := by
    intro rNat uList
    let rZ : ZMod q := (rNat : ZMod q)
    let uZ : Fin (2 ^ m) → ZMod q := fun j => (uList.getD j.val 0 : ZMod q)
    have hrEq : rNat % q = rZ.val := by simp [rZ, ZMod.val_natCast]
    have huEq : ((List.range (2 ^ m)).map fun j => if j < i₀.val then uList.getD j 0 % q else 0) =
        ((List.range (2 ^ m)).map fun j =>
          if j < i₀.val then (polyResidues uZ).getD j 0 % q else 0) := by
      apply List.ext_getElem (by simp) fun j hj _ => ?_
      have hjlt : j < 2 ^ m := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, polyResidues, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hjlt, ↓reduceDIte, Option.getD_some, uZ, ZMod.val_natCast,
        Nat.mod_mod]
    have hres := rlweSlotShiftDetResidues_eq ζ hprim i₀ g rZ uZ ct
    dsimp only [rlweSlotShiftDetResidues] at hres ⊢
    rw [Nat.mod_eq_of_lt (ZMod.val_lt rZ)] at hres
    rw [hrEq, huEq]
    exact hres
  have hlhs : (rlweSlotShift ζ hprim i₀ g ct).eval.map
        (fun ct' => (polyResidues ct'.mask.coeffs, polyResidues ct'.body.coeffs)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).map fun u =>
          (polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).mask.coeffs,
            polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).body.coeffs) := by
    simp only [rlweSlotShift, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    rfl
  have hrhs : (rlweSlotShiftWord (2 ^ m) q ζ.val i₀.val g.val width
        (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs)).eval =
      (PMF.map Nat.cast (ProbComp.sampleModNat width q).eval).bind fun r =>
        ((ProbComp.eval (OracleComp.replicate (2 ^ m) (ProbComp.sampleModNat width q))).map
            fun l (j : Fin (2 ^ m)) => (l.getD j.val 0 : ZMod q)).map fun u =>
          (polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).mask.coeffs,
            polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).body.coeffs) := by
    simp only [rlweSlotShiftWord, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun rNat => ?_)
    refine congrArg (PMF.bind _) (funext fun uList => ?_)
    exact congrArg PMF.pure (hDet rNat uList)
  rw [hlhs, hrhs, add_mul, one_mul, add_comm]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    CloseTo.bind hr fun r _ =>
      hu.map fun u =>
        (polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).mask.coeffs,
          polyResidues (rlweSlotShiftDet ζ hprim i₀ g r u ct).body.coeffs)

/-- Word/residue-level PPT implementation of `rlweS2DTrial` with flip orientation. -/
noncomputable def rlweS2DTrialWord (d q ζ i₀ k g : ℕ) (flip : Bool) (width : ℕ)
    (adversary : List Bool → ProbComp Bool) (aRes bRes : List (List ℕ)) : ProbComp Bool := do
  let s'Raw ← OracleComp.replicate d (ProbComp.sampleModNat width q)
  let rRaw ← OracleComp.replicate aRes.length (ProbComp.sampleModNat width q)
  let uLists ← OracleComp.replicate aRes.length
    (OracleComp.replicate d (ProbComp.sampleModNat width q))
  let s' := (List.range d).map fun j => s'Raw.getD j 0 % q
  let r := (List.range aRes.length).map fun t => rRaw.getD t 0 % q
  let u := ((List.range aRes.length).map fun t =>
    (List.range d).map fun j => (uLists.getD t []).getD j 0 % q).flatten
  let b ← adversary (rlweTrialTransformResidues d q ζ i₀ k g s' r u aRes bRes)
  pure (if flip then !b else b)

@[fun_prop]
theorem isPPTOn_rlweS2DTrialWord {α : Type} {enc : α ↪ List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {κ d q ζ i₀ k g width : α → ℕ} {flip : α → Bool} {aRes bRes : α → List (List ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hflip : ComputableInPolyTime flip enc encBool)
    (hw : ComputableInPolyTime width enc encUnary)
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    IsPPTOn enc encBool fun x =>
      rlweS2DTrialWord (d x) (q x) (ζ x) (i₀ x) (k x) (g x) (flip x) (width x)
        (adversary (κ x)) (aRes x) (bRes x) := by
  unfold rlweS2DTrialWord
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate (isPPTOn_sampleModNat hw hq) hd) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate
      (isPPTOn_sampleModNat (hw.comp (ComputableInPolyTime.fst _ _))
        (hq.comp (ComputableInPolyTime.fst _ _)))
      (by realize_ppt)) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate
      (IsPPTOn.replicate
        (isPPTOn_sampleModNat
          (hw.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (hq.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
        (hd.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
      (by realize_ppt)) ?_
  have hDet : ComputableInPolyTime
      (fun x : (((α × List ℕ) × List ℕ) × List (List ℕ)) =>
        rlweTrialTransformResidues (d x.1.1.1) (q x.1.1.1) (ζ x.1.1.1) (i₀ x.1.1.1)
          (k x.1.1.1) (g x.1.1.1)
          ((List.range (d x.1.1.1)).map fun j => x.1.1.2.getD j 0 % q x.1.1.1)
          ((List.range (aRes x.1.1.1).length).map fun t => x.1.2.getD t 0 % q x.1.1.1)
          (((List.range (aRes x.1.1.1).length).map fun t =>
            (List.range (d x.1.1.1)).map fun j =>
              (x.2.getD t []).getD j 0 % q x.1.1.1).flatten)
          (aRes x.1.1.1) (bRes x.1.1.1))
      (encProd (encProd (encProd enc (encList encNat)) (encList encNat))
        (encList (encList encNat)))
      encBits := by
    realize_ppt
  have hadvOn : IsPPTOn (encProd encUnary encBits) encBool
      (fun p => adversary p.1 p.2) := hadv
  have hκProd : ComputableInPolyTime
      (fun x : (((α × List ℕ) × List ℕ) × List (List ℕ)) => κ x.1.1.1)
      (encProd (encProd (encProd enc (encList encNat)) (encList encNat))
        (encList (encList encNat)))
      encUnary :=
    hκ.comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hadvPrep := IsPPTOn.preprocess hadvOn (hκProd.prod hDet)
  refine IsPPTOn.bind_with hadvPrep ?_
  apply ComputableInPolyTime.isPPTOn
  realize_ppt

private theorem rlweS2DTrial_eval_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (g : ZMod q)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    (rlweS2DTrial ζ hprim D' i₀ k hk g B).eval =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s' =>
        (PMF.uniformOfFintype (Fin n_samp → ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin n_samp → Fin (2 ^ m) → ZMod q)).bind fun u =>
            (D' fun t =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))).eval := by
  have hsampleEach (s' : Negacyclic (ZMod q) (2 ^ m)) :
      (ProbComp.sampleEach fun t : Fin n_samp =>
          rlweSlotShift ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))).eval =
        (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).map
            fun u => fun t =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
    rw [ProbComp.eval_sampleEach]
    have h1 : (PMF.pi fun t : Fin n_samp =>
          (rlweSlotShift ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))).eval) =
        (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (ZMod q)).bind fun r =>
          PMF.pi fun t : Fin n_samp =>
            (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).map fun u =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) u
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
      simp only [rlweSlotShift, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      rw [PMF.pi_bind]
      rfl
    rw [h1]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    simp only [← PMF.bind_pure_comp, PMF.pi_bind]
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    ext P
    simp only [Function.comp_apply]
    rw [PMF.pi_apply, PMF.pure_apply]
    by_cases hP : P = fun t => rlweSlotShiftDet ζ hprim i₀
        (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
        (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))
    · subst hP; simp [PMF.pure_apply]
    · have hne : ∃ t, P t ≠ rlweSlotShiftDet ζ hprim i₀
          (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
          (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
        by_contra hall
        push Not at hall
        exact hP (funext hall)
      rcases hne with ⟨t, ht⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ t)]
      · rw [ite_eq_right]
        exact hP
      · rw [PMF.pure_apply, ite_eq_right]
        exact ht
  simp only [rlweS2DTrial, ProbComp.eval_bind, ProbComp.eval_uniform, hsampleEach,
    PMF.bind_bind, PMF.bind_map]
  simp_rw [← PMF.pi_uniformOfFintype]
  rfl

private theorem rlweS2DTrialWord_eval_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k)
    (g : ZMod q) (flip : Bool) (width : ℕ) (adversary : List Bool → ProbComp Bool)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    (rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adversary
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs)).eval =
      ((ProbComp.eval (OracleComp.replicate (2 ^ m) (ProbComp.sampleModNat width q))).map
          fun l => (⟨fun j => (l.getD j.val 0 : ZMod q)⟩ : Negacyclic (ZMod q) (2 ^ m))).bind
        fun s' =>
      ((ProbComp.eval (OracleComp.replicate n_samp (ProbComp.sampleModNat width q))).map
          fun l (t : Fin n_samp) => (l.getD t.val 0 : ZMod q)).bind
        fun r =>
      ((ProbComp.eval (OracleComp.replicate n_samp
          (OracleComp.replicate (2 ^ m) (ProbComp.sampleModNat width q)))).map
          fun ll (t : Fin n_samp) (j : Fin (2 ^ m)) =>
            ((ll.getD t.val []).getD j.val 0 : ZMod q)).bind
        fun u =>
      ((adversary (encodeRLWEBatch fun t =>
        rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
          (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))))).eval).map
        fun b => if flip then !b else b := by
  dsimp only [rlweS2DTrialWord]
  rw [List.length_ofFn]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun s'Raw => ?_)
  refine congrArg (PMF.bind _) (funext fun rRaw => ?_)
  refine congrArg (PMF.bind _) (funext fun uLists => ?_)
  let s' : Negacyclic (ZMod q) (2 ^ m) := ⟨fun j => (s'Raw.getD j.val 0 : ZMod q)⟩
  let r : Fin n_samp → ZMod q := fun t => (rRaw.getD t.val 0 : ZMod q)
  let u : Fin n_samp → Fin (2 ^ m) → ZMod q := fun t j =>
    ((uLists.getD t.val []).getD j.val 0 : ZMod q)
  have hs' : ((List.range (2 ^ m)).map fun j => s'Raw.getD j 0 % q) = polyResidues s'.coeffs := by
    apply List.ext_getElem (by simp [polyResidues]) fun j hj _ => ?_
    have hj' : j < 2 ^ m := by simpa using hj
    simp [polyResidues, s', ZMod.val_natCast]
  have hr' : ((List.range n_samp).map fun t => rRaw.getD t 0 % q) =
      List.ofFn fun t => (r t).val := by
    apply List.ext_getElem (by simp) fun t ht _ => ?_
    have ht' : t < n_samp := by simpa using ht
    simp [r, ZMod.val_natCast]
  have hu' : ((List.range n_samp).map fun t =>
        (List.range (2 ^ m)).map fun j => (uLists.getD t []).getD j 0 % q).flatten =
      (List.ofFn fun t => polyResidues (u t)).flatten := by
    congr 1
    apply List.ext_getElem (by simp) fun t ht _ => ?_
    have ht' : t < n_samp := by simpa using ht
    apply List.ext_getElem (by simp [polyResidues]) fun j hj _ => ?_
    have hj' : j < 2 ^ m := by simpa [ht'] using hj
    simp [polyResidues, u, ZMod.val_natCast]
  rw [hs', hr', hu', rlweTrialTransformResidues_eq ζ hprim i₀ hk g s' r u B]

theorem closeTo_rlweS2DTrial_word {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k)
    (g : ZMod q) (flip : Bool) (width : ℕ) (adversary : List Bool → ProbComp Bool)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    CloseTo
      (rlweS2DTrial ζ hprim (orientDistinguisher flip fun P => adversary (encodeRLWEBatch P))
        i₀ k hk g B).eval
      (rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adversary
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs)).eval
      (((2 ^ m : ENNReal) + (n_samp : ENNReal) + (n_samp : ENNReal) * (2 ^ m : ENNReal)) *
        ((q : ENNReal) / 2 ^ width)) := by
  let D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool :=
    orientDistinguisher flip fun P => adversary (encodeRLWEBatch P)
  have hlhs : (rlweS2DTrial ζ hprim D' i₀ k hk g B).eval =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s' =>
        (PMF.uniformOfFintype (Fin n_samp → ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin n_samp → Fin (2 ^ m) → ZMod q)).bind fun u =>
            ((adversary (encodeRLWEBatch fun t =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))))).eval).map
              fun b => if flip then !b else b := by
    rw [rlweS2DTrial_eval_eq]
    refine congrArg (PMF.bind _) (funext fun s' => ?_)
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    refine congrArg (PMF.bind _) (funext fun u => ?_)
    cases flip
    · have hid : (fun b : Bool => if (false = true) then !b else b) = id := rfl
      rw [hid, PMF.map_id]
      rfl
    · simp [D', orientDistinguisher, ProbComp.eval_map]
  rw [hlhs, rlweS2DTrialWord_eval_eq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, add_mul, mul_assoc, add_assoc, add_zero] using
    CloseTo.bind (closeTo_sampleModPoly (2 ^ m) width q) fun s' _ =>
      CloseTo.bind (closeTo_sampleModVec n_samp width q) fun r _ =>
        CloseTo.bind (closeTo_sampleModMat n_samp (2 ^ m) width q) fun u _ =>
          CloseTo.refl _

@[fun_prop]
theorem computableInPolyTime_rlweS2DSamples {α : Type} {enc : α ↪ List Bool}
    {d q N n_samp : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hn : ComputableInPolyTime n_samp enc encUnary) :
    ComputableInPolyTime (fun x => rlweS2DSamples (d x) (q x) (N x) (n_samp x)) enc encUnary := by
  unfold rlweS2DSamples
  realize_ppt

/-- Word/residue-level PPT RLWE search-to-decision solver given advice `(i₀, flip)`. -/
noncomputable def rlweS2DSolverWithAdviceWord (d q ζ n_samp N width : ℕ)
    (adversary : List Bool → ProbComp Bool) (i₀ : ℕ) (flip : Bool)
    (batchWord : List Bool) : ProbComp (List Bool) := do
  let ab := decodeRLWEBatchResidues (rlweS2DSamples d q N n_samp) d batchWord
  let sHat ← (List.range d).mapM fun j => do
    let k := findGaloisK d i₀ j
    let counts ← (List.range q).mapM fun g => do
      let results ← (List.range N).mapM fun rep =>
        let offset := ((j * q + g) * N + rep) * n_samp
        rlweS2DTrialWord d q ζ i₀ k g flip width adversary
          ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp)
      pure ((results.filter fun b => b).length)
    pure (maxCountGuess q counts)
  let coeffs := negacyclicInvEvalResidues d q ζ sHat
  pure ((Encoding.encList Turing.MultiTapeTM.encIntBin) (coeffs.map Nat.cast))

@[fun_prop]
theorem isPPTOn_rlweS2DSolverWithAdviceWord {α : Type} {enc : α ↪ List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {κ d q ζ n_samp N width i₀ : α → ℕ} {flip : α → Bool} {batchWord : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hflip : ComputableInPolyTime flip enc encBool)
    (hbatch : ComputableInPolyTime batchWord enc encBits) :
    IsPPTOn enc encBits fun x =>
      rlweS2DSolverWithAdviceWord (d x) (q x) (ζ x) (n_samp x) (N x) (width x)
        (adversary (κ x)) (i₀ x) (flip x) (batchWord x) := by
  unfold rlweS2DSolverWithAdviceWord
  have htrials : IsPPTOn (encProd (encProd (encProd enc encUnary) encUnary) encUnary) encBool
      fun p =>
        let x := p.1.1.1; let j := p.1.1.2; let g := p.1.2; let rep := p.2
        let ab := decodeRLWEBatchResidues (rlweS2DSamples (d x) (q x) (N x) (n_samp x))
          (d x) (batchWord x)
        let offset := ((j * q x + g) * N x + rep) * n_samp x
        rlweS2DTrialWord (d x) (q x) (ζ x) (i₀ x) (findGaloisK (d x) (i₀ x) j) g (flip x)
          (width x) (adversary (κ x))
          ((ab.1.drop offset).take (n_samp x)) ((ab.2.drop offset).take (n_samp x)) :=
    isPPTOn_rlweS2DTrialWord hadv (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hcounts : IsPPTOn (encProd enc encUnary) (encList encUnary) fun p =>
      (List.range (q p.1)).mapM (fun g => (do
        let results ← (List.range (N p.1)).mapM fun rep =>
          let ab := decodeRLWEBatchResidues (rlweS2DSamples (d p.1) (q p.1) (N p.1) (n_samp p.1))
            (d p.1) (batchWord p.1)
          let offset := ((p.2 * q p.1 + g) * N p.1 + rep) * n_samp p.1
          rlweS2DTrialWord (d p.1) (q p.1) (ζ p.1) (i₀ p.1)
            (findGaloisK (d p.1) (i₀ p.1) p.2) g (flip p.1) (width p.1) (adversary (κ p.1))
            ((ab.1.drop offset).take (n_samp p.1)) ((ab.2.drop offset).take (n_samp p.1))
        pure ((results.filter fun b => b).length))) := by
    refine IsPPTOn.mapMWith ?_ (by realize_ppt)
    refine IsPPTOn.bind_with (left := encList encBool)
      (IsPPTOn.mapMWith htrials (by realize_ppt)) ?_
    apply ComputableInPolyTime.isPPTOn
    realize_ppt
  have hsHat : IsPPTOn enc (encList encNat) fun x =>
      (List.range (d x)).mapM (fun j => (do
        let k := findGaloisK (d x) (i₀ x) j
        let counts ← (List.range (q x)).mapM (fun g => (do
          let results ← (List.range (N x)).mapM fun rep =>
            let ab := decodeRLWEBatchResidues (rlweS2DSamples (d x) (q x) (N x) (n_samp x))
              (d x) (batchWord x)
            let offset := ((j * q x + g) * N x + rep) * n_samp x
            rlweS2DTrialWord (d x) (q x) (ζ x) (i₀ x) k g (flip x) (width x) (adversary (κ x))
              ((ab.1.drop offset).take (n_samp x)) ((ab.2.drop offset).take (n_samp x))
          pure ((results.filter fun b => b).length)))
        pure (maxCountGuess (q x) counts))) := by
    refine IsPPTOn.mapMWith ?_ (by realize_ppt)
    refine IsPPTOn.bind_with (left := encList encUnary) hcounts ?_
    apply ComputableInPolyTime.isPPTOn
    exact ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  refine IsPPTOn.bind_with (left := encList encNat) hsHat ?_
  apply ComputableInPolyTime.isPPTOn
  have hq_bin : ComputableInPolyTime (fun p : α × List ℕ => q p.1)
      (encProd enc (encList encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hq.comp (ComputableInPolyTime.fst _ _))
  realize_ppt

/-- Advice-free uniform strict-PPT word-level RLWE search-to-decision solver: deterministically
finds a primitive `(2 * d)`-th root of unity in `ZMod q`, uniformly samples the hybrid index
`i₀ ∈ [0, d)` and orientation bit `flip : Bool`, and runs `rlweS2DSolverWithAdviceWord`. -/
noncomputable def reduceRLWESearchToDecisionWord (d q n_samp N width : ℕ)
    (adversary : List Bool → ProbComp Bool) (batchWord : List Bool) :
    ProbComp (List Bool) := do
  let ζ := findNegacyclicRoot d q
  let i₀Raw ← ProbComp.sampleModNat width d
  let flip ← ProbComp.sampleDyadicCoin 0 1
  let i₀ := toUnaryBounded d i₀Raw
  rlweS2DSolverWithAdviceWord d q ζ n_samp N width adversary i₀ flip batchWord

@[fun_prop]
theorem isPPTOn_reduceRLWESearchToDecisionWord {α : Type} {enc : α ↪ List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {κ d q n_samp N width : α → ℕ} {batchWord : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hbatch : ComputableInPolyTime batchWord enc encBits) :
    IsPPTOn enc encBits fun x =>
      reduceRLWESearchToDecisionWord (d x) (q x) (n_samp x) (N x) (width x)
        (adversary (κ x)) (batchWord x) := by
  unfold reduceRLWESearchToDecisionWord
  refine IsPPTOn.bind_with (left := encNat)
    (isPPTOn_sampleModNat hw (ComputableInPolyTime.unary_to_binary.comp hd)) ?_
  refine IsPPTOn.bind_with (left := encBool)
    (isPPTOn_sampleDyadicCoin (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)) ?_
  refine isPPTOn_rlweS2DSolverWithAdviceWord hadv
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

theorem isPPT_reduceRLWESearchToDecisionWord
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {d q n_samp N width : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hn : ComputableInPolyTime n_samp encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary) :
    IsPPT encBits fun κ batchWord =>
      reduceRLWESearchToDecisionWord (d κ) (q κ) (n_samp κ) (N κ) (width κ)
        (adversary κ) batchWord :=
  (isPPTOn_reduceRLWESearchToDecisionWord hadv
    (ComputableInPolyTime.fst encUnary encBits)
    (hd.comp (ComputableInPolyTime.fst encUnary encBits))
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
    (hn.comp (ComputableInPolyTime.fst encUnary encBits))
    (hN.comp (ComputableInPolyTime.fst encUnary encBits))
    (hw.comp (ComputableInPolyTime.fst encUnary encBits))
    (ComputableInPolyTime.snd encUnary encBits)).isPPT

/-! ### Part 3: Block partitioning, exact solver analysis, concrete and asymptotic reductions -/

private theorem pmf_pi_curry {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Finite α]
    (μ : ι₁ → ι₂ → PMF α) :
    (PMF.pi fun p : ι₁ × ι₂ => μ p.1 p.2).map Function.curry =
      PMF.pi fun i => PMF.pi fun j => μ i j := by
  classical
  ext g
  rw [PMF.map_apply, tsum_eq_single (Function.uncurry g)]
  · have hg : g = Function.curry (Function.uncurry g) := rfl
    split_ifs with h
    · simp only [PMF.pi_apply]
      exact Fintype.prod_prod_type fun p : ι₁ × ι₂ => μ p.1 p.2 (g p.1 p.2)
    · exact absurd hg h
  · intro f hf
    have hne : g ≠ Function.curry f := fun h => hf (by funext p; rw [h]; rfl)
    split_ifs with h
    · exact absurd h hne
    · rfl

/-- Count of `true` outcomes across `N` independent Boolean trial outputs. -/
def rlweTrueCount {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun t => x t = true).card

/-- Ideal CRT multi-trial search solver aligned slot-for-slot and guess-for-guess with
`rlweS2DSolverWithAdviceWord`. -/
noncomputable def rlweS2DSolverWithAdviceExact {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (n_samp N : ℕ) (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (B : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) :
    PMF (Negacyclic (ZMod q) (2 ^ m)) :=
  (PMF.pi fun j : Fin (2 ^ m) =>
    (PMF.pi fun g : Fin q =>
      PMF.pi fun rep : Fin N =>
        let k := findGaloisK (2 ^ m) i₀.val j.val
        let hk := (findGaloisK_spec m i₀ j).1
        let block : Fin n_samp → Ciphertext (2 ^ m) q :=
          fun t => B (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t))
        (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀ k hk g block).eval).map
      fun countsFn =>
        ((maxCountGuess q (List.ofFn fun g : Fin q => rlweTrueCount (countsFn g)) : ℕ) :
          ZMod q)).map
    (negacyclicInvEval ζ)

private noncomputable def recoverFromCoins {m q N : ℕ} (ζ : ZMod q)
    (ω : Fin (2 ^ m) × Fin q → Fin N → Bool) : Negacyclic (ZMod q) (2 ^ m) :=
  negacyclicInvEval ζ fun j =>
    ((maxCountGuess q (List.ofFn fun g : Fin q => rlweTrueCount (ω (j, g))) : ℕ) : ZMod q)

private theorem rlweBatchLaw_bind_rlweS2DSolverWithAdviceExact {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (flip : Bool) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
      (rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip) =
    (PMF.pi fun p : Fin (2 ^ m) × Fin q => PMF.pi fun _ : Fin N =>
      (rlweBatchLaw n_samp χ s).bind fun blk =>
        (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
          (findGaloisK (2 ^ m) i₀.val p.1.val) (findGaloisK_spec m i₀ p.1).1 p.2 blk).eval).map
      (recoverFromCoins ζ) := by
  let trialKernel := fun (j : Fin (2 ^ m)) (g : Fin q)
      (blk : Fin n_samp → Ciphertext (2 ^ m) q) =>
    (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
      (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 g blk).eval
  let slotGuess := fun (countsFn : Fin q → Fin N → Bool) =>
    ((maxCountGuess q (List.ofFn fun g : Fin q => rlweTrueCount (countsFn g)) : ℕ) : ZMod q)
  let inner := fun (f : Fin (2 ^ m) → Fin q → Fin N → Fin n_samp → Ciphertext (2 ^ m) q) =>
    (PMF.pi fun j : Fin (2 ^ m) =>
      (PMF.pi fun g : Fin q =>
        PMF.pi fun rep : Fin N => trialKernel j g (f j g rep)).map slotGuess).map
      (negacyclicInvEval ζ)
  have hsub : (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
      (rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip) =
      ((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).map
        (fun B j g rep t => B (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).bind
        inner := by
    unfold rlweS2DSolverWithAdviceExact
    rw [PMF.bind_map]; rfl
  rw [hsub, rlweBatchLaw_map_block]
  have hinner : ∀ f : Fin (2 ^ m) → Fin q → Fin N → Fin n_samp → Ciphertext (2 ^ m) q,
      inner f =
      ((PMF.pi fun j : Fin (2 ^ m) =>
        PMF.pi fun g : Fin q =>
          PMF.pi fun rep : Fin N => trialKernel j g (f j g rep))).map
        (fun h => negacyclicInvEval ζ fun j => slotGuess (h j)) := by
    intro f
    dsimp only [inner]
    rw [PMF.pi_map (fun j => PMF.pi fun g => PMF.pi fun rep => trialKernel j g (f j g rep))
      (fun _ => slotGuess), PMF.map_comp]
    rfl
  rw [show ((PMF.pi fun _ : Fin (2 ^ m) => PMF.pi fun _ : Fin q =>
      PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s).bind inner) =
      ((PMF.pi fun _ : Fin (2 ^ m) => PMF.pi fun _ : Fin q =>
        PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s).bind fun f => inner f) from rfl]
  simp_rw [hinner]
  rw [← PMF.map_bind]
  rw [← PMF.pi_bind (fun _ : Fin (2 ^ m) => PMF.pi fun _ : Fin q =>
      PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s)
      (fun j fj => PMF.pi fun g => PMF.pi fun rep => trialKernel j g (fj g rep))]
  have hslot : ∀ j : Fin (2 ^ m),
      ((PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s).bind fun fj =>
        PMF.pi fun g : Fin q => PMF.pi fun rep : Fin N => trialKernel j g (fj g rep)) =
      PMF.pi fun g : Fin q => PMF.pi fun _ : Fin N =>
        (rlweBatchLaw n_samp χ s).bind (trialKernel j g) := by
    intro j
    rw [← PMF.pi_bind (fun _ : Fin q => PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s)
      (fun g fg => PMF.pi fun rep => trialKernel j g (fg rep))]
    congr 1; funext g
    exact (PMF.pi_bind (fun _ : Fin N => rlweBatchLaw n_samp χ s)
      (fun _ blk => trialKernel j g blk)).symm
  simp_rw [hslot]
  have hcur := congrArg (PMF.map (fun h => recoverFromCoins ζ (Function.uncurry h)))
    (pmf_pi_curry (fun j g => PMF.pi fun _ : Fin N =>
      (rlweBatchLaw n_samp χ s).bind (trialKernel j g))).symm
  rw [PMF.map_comp] at hcur
  dsimp only [trialKernel, recoverFromCoins, slotGuess, Function.comp_def] at hcur ⊢
  exact hcur

private theorem recoverFromCoins_eq_of_not_bad {m q N : ℕ} [Fact q.Prime]
    {ζ : ZMod q} (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) {p₀ p₁ δ : ℝ} (_hδ : 0 < δ) (hgap : δ ≤ p₀ - p₁)
    (hN : 0 < N) {ω : Fin (2 ^ m) × Fin q → Fin N → Bool}
    (hgood : ∀ j : Fin (2 ^ m), ∀ g : Fin q,
      |((rlweTrueCount (ω (j, g)) : ℕ) : ℝ) / N -
        (if g = negacyclicCRTEquiv ζ hprim s j then p₀ else p₁)| < δ / 2) :
    recoverFromCoins ζ ω = s := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hslot : ∀ j : Fin (2 ^ m),
      ((maxCountGuess q (List.ofFn fun g : Fin q =>
        rlweTrueCount (ω (j, g))) : ℕ) : ZMod q) =
      negacyclicCRTEquiv ζ hprim s j := by
    intro j
    let gStar := negacyclicCRTEquiv ζ hprim s j
    have hgStar_lt : gStar.val < q := ZMod.val_lt gStar
    let gStarFin : Fin q := ⟨gStar.val, hgStar_lt⟩
    have hgStarFin_coe : (gStarFin : ZMod q) = gStar := by
      apply ZMod.val_injective; simp [gStarFin]
    have hg_lt : ∀ g : ℕ, g < q → g ≠ gStar.val →
        (List.ofFn fun g' : Fin q => rlweTrueCount (ω (j, g'))).getD g 0 <
        (List.ofFn fun g' : Fin q => rlweTrueCount (ω (j, g'))).getD gStar.val 0 := by
      intro g hg hne
      let gFin : Fin q := ⟨g, hg⟩
      have hgFin_coe : (gFin : ZMod q) = (g : ZMod q) := by
        apply ZMod.val_injective; simp [gFin, ZMod.val_natCast_of_lt hg]
      have hg_ne : (gFin : ZMod q) ≠ gStar := fun h => hne (by
        have := congrArg ZMod.val h
        simpa [hgFin_coe, ZMod.val_natCast_of_lt hg] using this)
      have h1 := hgood j gFin
      have h2 := hgood j gStarFin
      have hg_ne' : (gFin : ZMod q) ≠ negacyclicCRTEquiv ζ hprim s j := hg_ne
      have hgStar_eq' : (gStarFin : ZMod q) = negacyclicCRTEquiv ζ hprim s j := hgStarFin_coe
      simp only [hg_ne', ↓reduceIte, abs_lt] at h1
      simp only [hgStar_eq', ↓reduceIte, abs_lt] at h2
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hlt_real : ((rlweTrueCount (ω (j, gFin)) : ℕ) : ℝ) / N <
          ((rlweTrueCount (ω (j, gStarFin)) : ℕ) : ℝ) / N := by linarith
      have hlt_nat : rlweTrueCount (ω (j, gFin)) < rlweTrueCount (ω (j, gStarFin)) :=
        Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hNpos).mp hlt_real)
      simp [List.getD_eq_getElem?_getD, hg, hgStar_lt, gFin, gStarFin, hlt_nat]
    have hmax := maxCountGuess_eq_of_strict_max hq_pos
      (List.ofFn fun g' : Fin q => rlweTrueCount (ω (j, g'))) hgStar_lt hg_lt
    rw [hmax, ZMod.natCast_zmod_val]
  unfold recoverFromCoins
  simp_rw [hslot, ← negacyclicCRTEquiv_symm_apply ζ hprim]
  exact (negacyclicCRTEquiv ζ hprim).left_inv s

private theorem pmf_toOuterMeasure_univ_eq_one {α : Type*} (ν : PMF α) :
    ν.toOuterMeasure Set.univ = 1 := by
  rw [ν.toOuterMeasure_apply]
  simp [ν.tsum_coe]

private theorem rlweS2DSolverWithAdviceExact_ne_le_of_pos {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (flip : Bool) {δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
        fun B => (orientDistinguisher flip D B).eval] -
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
        fun B => (orientDistinguisher flip D B).eval])
    {N : ℕ} (hN : 0 < N) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
        (rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip)).toOuterMeasure
        {s' | s' ≠ s}).toReal ≤
      2 * 2 ^ m * ↑q * Real.exp (-↑N * δ ^ 2 / 2) := by
  rw [rlweBatchLaw_bind_rlweS2DSolverWithAdviceExact]
  let trialLaw := fun p : Fin (2 ^ m) × Fin q =>
    (rlweBatchLaw n_samp χ s).bind fun blk =>
      (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
        (findGaloisK (2 ^ m) i₀.val p.1.val) (findGaloisK_spec m i₀ p.1).1 p.2 blk).eval
  let p₀ := Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
    fun B => (orientDistinguisher flip D B).eval]
  let p₁ := Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
    fun B => (orientDistinguisher flip D B).eval]
  let bad := {ω : Fin (2 ^ m) × Fin q → Fin N → Bool |
    ∃ p : Fin (2 ^ m) × Fin q,
      δ / 2 ≤ |(∑ rep : Fin N, if ω p rep = true then (1 : ℝ) else 0) / N -
        (trialLaw p true).toReal|}
  have hsub : {ω | recoverFromCoins ζ ω ≠ s} ⊆ bad := by
    intro ω hne
    by_contra hnot
    apply hne
    refine recoverFromCoins_eq_of_not_bad hprim s hδ hgap hN fun j g => ?_
    have hnotp : ¬ δ / 2 ≤ |(∑ rep : Fin N, if ω (j, g) rep = true then (1 : ℝ) else 0) / N -
        (trialLaw (j, g) true).toReal| := fun h => hnot ⟨(j, g), h⟩
    have hsum : (∑ rep : Fin N, if ω (j, g) rep = true then (1 : ℝ) else 0) =
        ((rlweTrueCount (ω (j, g)) : ℕ) : ℝ) := by
      simp only [rlweTrueCount, Finset.card_filter, Nat.cast_sum]
      congr 1; ext rep; split_ifs <;> simp
    have hlaw : (trialLaw (j, g) true).toReal =
        if (g : ZMod q) = negacyclicCRTEquiv ζ hprim s j then p₀ else p₁ := by
      have ht := rlweBatchLaw_bind_trial ζ hprim hχ (orientDistinguisher flip D) i₀ j
        (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1
        (findGaloisK_spec m i₀ j).2 s g
      change ((trialLaw (j, g)) true).toReal = _
      dsimp only [trialLaw]
      rw [ht]; split_ifs <;> rfl
    rw [hsum, hlaw] at hnotp
    exact lt_of_not_ge hnotp
  let ν := PMF.pi fun p : Fin (2 ^ m) × Fin q => PMF.pi fun _ : Fin N => trialLaw p
  have hν_top : ν.toOuterMeasure bad ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ν.toOuterMeasure.mono (Set.subset_univ _)).trans_eq (pmf_toOuterMeasure_univ_eq_one ν))
  have hpre : ((ν.map (recoverFromCoins ζ)).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      (ν.toOuterMeasure bad).toReal := by
    rw [PMF.toOuterMeasure_map_apply (recoverFromCoins ζ) ν {s' | s' ≠ s}]
    exact ENNReal.toReal_mono hν_top (ν.toOuterMeasure.mono hsub)
  have hhoeff := Probability.PMF.pi_iid_freq_hoeffding_union (m := N) hN trialLaw
    (fun _ => true) (γ := δ / 2) (div_nonneg hδ.le (by norm_num))
  have hsimp : 2 * ↑(Fintype.card (Fin (2 ^ m) × Fin q)) * Real.exp (-2 * ↑N * (δ / 2) ^ 2) =
      2 * 2 ^ m * ↑q * Real.exp (-↑N * δ ^ 2 / 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring_nf
  exact hpre.trans (hhoeff.trans_eq hsimp)

private theorem rlweS2DSolverWithAdviceExact_ne_le {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (flip : Bool) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hgap : δ ≤
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
        fun B => (orientDistinguisher flip D B).eval] -
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
        fun B => (orientDistinguisher flip D B).eval])
    (N : ℕ) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
        (rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip)).toOuterMeasure
        {s' | s' ≠ s}).toReal ≤
      2 * 2 ^ m * ↑q * Real.exp (-↑N * δ ^ 2 / 2) := by
  by_cases hcase : N = 0 ∨ δ = 0
  · let μ := (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
      (rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip)
    have h_le_one : (μ.toOuterMeasure {s' | s' ≠ s}).toReal ≤ 1 := by
      have h1 : μ.toOuterMeasure {s' | s' ≠ s} ≤ 1 :=
        (μ.toOuterMeasure.mono (Set.subset_univ _)).trans_eq (pmf_toOuterMeasure_univ_eq_one μ)
      exact ENNReal.toReal_mono ENNReal.one_ne_top h1
    have hexp : Real.exp (-↑N * δ ^ 2 / 2) = 1 := by
      rcases hcase with rfl | rfl <;> simp
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le
    have hm1 : (1 : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.one_le_two_pow
    rw [hexp, mul_one]
    nlinarith
  push Not at hcase
  exact rlweS2DSolverWithAdviceExact_ne_le_of_pos ζ hprim χ hχ D i₀ flip
    (lt_of_le_of_ne hδ_nonneg (Ne.symm hcase.2)) hgap (Nat.pos_of_ne_zero hcase.1) s

private theorem pmf_pi_snoc {α : Type*} [Finite α] {k : ℕ} (μ : Fin (k + 1) → PMF α) :
    PMF.pi μ = (PMF.pi fun i : Fin k => μ i.castSucc).bind fun xs =>
      (μ (Fin.last k)).map fun y => Fin.snoc xs y := by
  classical
  ext z
  rw [PMF.bind_apply, tsum_eq_single (fun i : Fin k => z i.castSucc)]
  · rw [PMF.map_apply, tsum_eq_single (z (Fin.last k))]
    · have hz : z = Fin.snoc (fun i : Fin k => z i.castSucc) (z (Fin.last k)) := by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [← hz]
      simp only [↓reduceIte, PMF.pi_apply]
      exact Fin.prod_univ_castSucc fun i => μ i (z i)
    · intro y hy
      have hz : z ≠ Fin.snoc (fun i : Fin k => z i.castSucc) y := fun h =>
        hy (by have := congrFun h (Fin.last k); simpa using this.symm)
      simp [hz]
  · intro xs hxs
    have hz : ∀ y : α, z ≠ Fin.snoc xs y := fun y h => hxs (by
      funext i; have := congrFun h i.castSucc; simpa using this.symm)
    rw [PMF.map_apply]
    simp [hz]

private theorem closeTo_mapM_range {α : Type*} {β : Type} [Finite α]
    (k : ℕ) (ideal : Fin k → PMF α) (enc : α → β) (prog : ℕ → ProbComp β)
    {ε : ENNReal} (hstep : ∀ i : Fin k, CloseTo ((ideal i).map enc) (prog i.val).eval ε) :
    CloseTo ((PMF.pi ideal).map fun xs => List.ofFn fun i : Fin k => enc (xs i))
      ((List.range k).mapM prog).eval (k * ε) := by
  classical
  induction k with
  | zero =>
    have hid : ((PMF.pi ideal).map fun xs => List.ofFn fun i : Fin 0 => enc (xs i)) = pure [] := by
      ext l
      rw [PMF.map_apply]
      have h0 : ∀ x : Fin 0 → α, List.ofFn (fun i : Fin 0 => enc (x i)) = [] :=
        fun _ => List.ofFn_zero
      simp_rw [h0]
      change (∑' _ : Fin 0 → α, if l = [] then PMF.pi ideal _ else 0) = PMF.pure [] l
      by_cases hl : l = []
      · subst hl
        simp
      · simp [hl]
    have hpr : ((List.range 0).mapM prog).eval = pure [] := by simp
    rw [hid, hpr, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _
  | succ k ih =>
    have hsuc : ((List.range (k + 1)).mapM prog).eval =
        ((List.range k).mapM prog).eval.bind fun xs =>
          (prog k).eval.map fun y => xs ++ [y] := by
      rw [List.range_succ, List.mapM_append]
      simp [List.mapM_cons, List.mapM_nil, ProbComp.eval_bind, PMF.map]
    have hideal : ((PMF.pi ideal).map fun xs => List.ofFn fun i : Fin (k + 1) => enc (xs i)) =
        ((PMF.pi fun i : Fin k => ideal i.castSucc).map fun xs =>
          List.ofFn fun i : Fin k => enc (xs i)).bind fun xs =>
          ((ideal (Fin.last k)).map enc).map fun y => xs ++ [y] := by
      rw [pmf_pi_snoc]
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun xs => ?_)
      refine congrArg (PMF.bind _) (funext fun y => ?_)
      congr 1; funext y
      rw [List.ofFn_succ']
      simp [List.concat_eq_append]
    rw [hideal, hsuc]
    have ih' := ih (fun i => ideal i.castSucc) (fun i => hstep i.castSucc)
    have hlast := hstep (Fin.last k)
    have hk_cast : ((k + 1 : ℕ) : ENNReal) * ε = (k : ENNReal) * ε + ε := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [hk_cast]
    refine closeTo_congr ?_ rfl rfl
      (CloseTo.bind ih' fun xs _ => CloseTo.map hlast fun y => xs ++ [y])
    simp only [PMF.bind_map]

private theorem rlweTrueCount_eq_filter_length {N : ℕ} (x : Fin N → Bool) :
    ((List.ofFn x).filter fun b => b).length = rlweTrueCount x := by
  classical
  have h1 : ((List.ofFn x).filter fun b => b).length = (List.ofFn x).count true := by
    rw [List.count_eq_length_filter]
    simp
  rw [h1, rlweTrueCount]
  clear h1
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => x i.succ)]
    have hcard : (Finset.univ.filter fun t : Fin (N + 1) => x t = true).card =
        (Finset.univ.filter fun t : Fin N => x t.succ = true).card +
          if x 0 = true then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]
      ring_nf
    rw [hcard]; cases x 0 <;> simp

private theorem encList_polyResidues_eq_encZModVec {d q : ℕ} [NeZero q] (v : Fin d → ZMod q) :
    encList encIntBin ((polyResidues v).map Nat.cast) = PrimeLWE.encZModVec d q v := by
  change List.flatMap (delimit ∘ encIntBin) ((polyResidues v).map Nat.cast) =
    List.flatMap (delimit ∘ PrimeLWE.encZMod q) (List.ofFn v)
  rw [polyResidues, List.map_ofFn]
  have hl : (List.ofFn fun i : Fin d => ((v i).val : ℤ)) =
      (List.ofFn v).map (fun a : ZMod q => (a.val : ℤ)) := by
    simp [List.map_ofFn, Function.comp_def]
  change List.flatMap (delimit ∘ encIntBin) (List.ofFn fun i : Fin d => ((v i).val : ℤ)) = _
  rw [hl, List.flatMap_map]
  congr 1
  funext a
  change delimit (encIntBin (a.val : ℤ)) = delimit (encIntBin (a.cast : ℤ))
  rw [ZMod.cast_eq_val (R := ℤ)]

private theorem rlweS2DTrial_eval_congr {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D₁ D₂ : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (hD : ∀ B, (D₁ B).eval = (D₂ B).eval) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k)
    (g : ZMod q) (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    (rlweS2DTrial ζ hprim D₁ i₀ k hk g B).eval = (rlweS2DTrial ζ hprim D₂ i₀ k hk g B).eval := by
  rw [rlweS2DTrial_eval_eq, rlweS2DTrial_eval_eq]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun _ => hD _)))

private theorem closeTo_rlweS2DSolverWithAdvice_inner {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n_samp N width : ℕ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q)
    (j : Fin (2 ^ m)) (g : Fin q) :
    CloseTo
      ((PMF.pi fun rep : Fin N =>
        (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
          (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 g
          (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval).map
        rlweTrueCount)
      (do
        let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
          (encodeRLWEBatch P)
        let results ← (List.range N).mapM fun rep =>
          let offset := ((j.val * q + g.val) * N + rep) * n_samp
          rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val (findGaloisK (2 ^ m) i₀.val j.val)
            g.val flip width adv ((ab.1.drop offset).take n_samp)
            ((ab.2.drop offset).take n_samp)
        pure ((results.filter fun b => b).length)).eval
      ((N : ENNReal) * (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) *
        ((q : ENNReal) / 2 ^ width))) := by
  let k := findGaloisK (2 ^ m) i₀.val j.val
  let hk := (findGaloisK_spec m i₀ j).1
  have hrep : ∀ rep : Fin N,
      CloseTo
        (((rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀ k hk g
          (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval).map id)
        (let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
          (encodeRLWEBatch P)
         let offset := ((j.val * q + g.val) * N + rep.val) * n_samp
         rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adv
           ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp)).eval
        (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
    intro rep
    rw [PMF.map_id]
    have hD' : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
        (orientDistinguisher flip D B).eval =
          (orientDistinguisher flip (fun P => adv (encodeRLWEBatch P)) B).eval := by
      intro B; cases flip <;> simp [orientDistinguisher, hD]
    rw [rlweS2DTrial_eval_congr ζ hprim _ _ hD']
    have hab := decodeRLWEBatchResidues_encodeRLWEBatch P
    dsimp only
    rw [hab]
    change CloseTo _
      (rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adv
        (((List.ofFn fun t => polyResidues (P t).mask.coeffs).drop
          (((j.val * q + g.val) * N + rep.val) * n_samp)).take n_samp)
        (((List.ofFn fun t => polyResidues (P t).body.coeffs).drop
          (((j.val * q + g.val) * N + rep.val) * n_samp)).take n_samp)).eval _
    rw [slice_list_ofFn_rlweBlock (fun idx => polyResidues (P idx).mask.coeffs) j g rep]
    rw [slice_list_ofFn_rlweBlock (fun idx => polyResidues (P idx).body.coeffs) j g rep]
    have hct := closeTo_rlweS2DTrial_word ζ hprim i₀ hk (g : ZMod q) flip width adv
      (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))
    have hgv : ((g : ZMod q) : ZMod q).val = g.val := ZMod.val_natCast_of_lt g.isLt
    have herr : (((2 ^ m : ENNReal) + (n_samp : ENNReal) + (n_samp : ENNReal) * (2 ^ m : ENNReal)) *
        ((q : ENNReal) / 2 ^ width)) =
        (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hgv] at hct
    exact closeTo_congr rfl rfl herr.symm hct
  have hmapM := closeTo_mapM_range N
    (fun rep : Fin N =>
      (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀ k hk g
        (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval)
    id
    (fun rep =>
      let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
        (encodeRLWEBatch P)
      let offset := ((j.val * q + g.val) * N + rep) * n_samp
      rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adv
        ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp))
    hrep
  have hcnt := CloseTo.map hmapM (fun results => (results.filter fun b => b).length)
  refine closeTo_congr ?_ ?_ rfl hcnt
  · rw [PMF.map_comp]
    congr 1; funext res
    exact (rlweTrueCount_eq_filter_length res).symm
  · dsimp only [k]
    simp [PMF.map]

private theorem closeTo_rlweS2DSolverWithAdvice_slot {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n_samp N width : ℕ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q)
    (j : Fin (2 ^ m)) :
    CloseTo
      (((PMF.pi fun g : Fin q =>
        PMF.pi fun rep : Fin N =>
          (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
            (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 g
            (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval).map
        fun countsFn =>
          ((maxCountGuess q (List.ofFn fun g : Fin q => rlweTrueCount (countsFn g)) : ℕ) :
            ZMod q)).map ZMod.val)
      (do
        let k := findGaloisK (2 ^ m) i₀.val j.val
        let counts ← (List.range q).mapM fun g => do
          let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
            (encodeRLWEBatch P)
          let results ← (List.range N).mapM fun rep =>
            let offset := ((j.val * q + g) * N + rep) * n_samp
            rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g flip width adv
              ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp)
          pure ((results.filter fun b => b).length)
        pure (maxCountGuess q counts)).eval
      ((q : ENNReal) * ((N : ENNReal) *
        (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) * ((q : ENNReal) / 2 ^ width)))) := by
  have hm := closeTo_mapM_range q
    (fun g : Fin q =>
      PMF.pi fun rep : Fin N =>
        (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
          (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 g
          (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval)
    rlweTrueCount
    (fun g => do
      let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
        (encodeRLWEBatch P)
      let results ← (List.range N).mapM fun rep =>
        let offset := ((j.val * q + g) * N + rep) * n_samp
        rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val (findGaloisK (2 ^ m) i₀.val j.val)
          g flip width adv ((ab.1.drop offset).take n_samp)
          ((ab.2.drop offset).take n_samp)
      pure ((results.filter fun b => b).length))
    (fun g => closeTo_rlweS2DSolverWithAdvice_inner ζ hprim n_samp N width D adv hD i₀ flip P j g)
  have hm' := CloseTo.map hm (maxCountGuess q)
  refine closeTo_congr ?_ ?_ rfl hm'
  · simp only [PMF.map_comp, Function.comp_def]
    congr 1; funext countsFn
    exact ZMod.val_natCast_of_lt (maxCountGuess_lt (Fact.out : Nat.Prime q).pos _)
  · simp [PMF.map]

theorem closeTo_rlweS2DSolverWithAdvice_word {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n_samp N width : ℕ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) :
    CloseTo
      ((rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip P).map
        fun s => PrimeLWE.encZModVec (2 ^ m) q s.coeffs)
      (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ.val n_samp N width adv i₀.val flip
        (encodeRLWEBatch P)).eval
      (((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ENNReal) *
        ((q : ENNReal) / 2 ^ width)) := by
  have houter := closeTo_mapM_range (2 ^ m)
    (fun j : Fin (2 ^ m) =>
      (PMF.pi fun g : Fin q =>
        PMF.pi fun rep : Fin N =>
          (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
            (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 g
            (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval).map
        fun countsFn =>
          ((maxCountGuess q (List.ofFn fun g : Fin q => rlweTrueCount (countsFn g)) : ℕ) :
            ZMod q))
    ZMod.val
    (fun j => do
      let k := findGaloisK (2 ^ m) i₀.val j
      let counts ← (List.range q).mapM fun g => do
        let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
          (encodeRLWEBatch P)
        let results ← (List.range N).mapM fun rep =>
          let offset := ((j * q + g) * N + rep) * n_samp
          rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g flip width adv
            ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp)
        pure ((results.filter fun b => b).length)
      pure (maxCountGuess q counts))
    (fun j => closeTo_rlweS2DSolverWithAdvice_slot ζ hprim n_samp N width D adv hD i₀ flip P j)
  have hfin := CloseTo.map houter fun sHat =>
    encList encIntBin ((negacyclicInvEvalResidues (2 ^ m) q ζ.val sHat).map Nat.cast)
  refine closeTo_congr ?_ ?_ ?_ hfin
  · unfold rlweS2DSolverWithAdviceExact
    simp only [PMF.map_comp, Function.comp_def]
    congr 1; funext y
    rw [negacyclicInvEvalResidues_eq hprim y, encList_polyResidues_eq_encZModVec]
  · unfold rlweS2DSolverWithAdviceWord
    simp [PMF.map]
  · simp only [← mul_assoc, ← Nat.cast_mul]

private theorem word_solver_advice_term_le {m q n_samp N width : ℕ}
    (adv : List Bool → ProbComp Bool) (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) (target : List Bool) :
    ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val) * (1 / 2 : ENNReal) *
      ((rlweS2DSolverWithAdviceWord (2 ^ m) q (findNegacyclicRoot (2 ^ m) q) n_samp N width adv
        i₀.val flip (encodeRLWEBatch P)).eval target) ≤
      (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv (encodeRLWEBatch P)).eval
        target := by
  let ζ := findNegacyclicRoot (2 ^ m) q
  unfold reduceRLWESearchToDecisionWord
  simp only [ProbComp.eval_bind, PMF.bind_apply]
  refine le_trans ?_ (le_tsum (fun i₀Raw =>
    (ProbComp.sampleModNat width (2 ^ m)).eval i₀Raw *
      ∑' flip', (ProbComp.sampleDyadicCoin 0 1).eval flip' *
        (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ n_samp N width adv
          (toUnaryBounded (2 ^ m) i₀Raw) flip' (encodeRLWEBatch P)).eval target) i₀.val)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ENNReal) ≤ _)
  refine le_trans ?_ (le_tsum (fun flip' =>
    (ProbComp.sampleDyadicCoin 0 1).eval flip' *
      (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ n_samp N width adv
        (toUnaryBounded (2 ^ m) i₀.val) flip' (encodeRLWEBatch P)).eval target) flip)
  rw [eval_sampleDyadicCoin_0_1, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_two,
    one_div, toUnaryBounded_eq (Nat.two_pow_pos m), Nat.mod_eq_of_lt i₀.isLt]

private theorem word_solver_succ_ge_of_advice {m q n_samp N width : ℕ} [Fact q.Prime]
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (adv : List Bool → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (flip : Bool) :
    ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) *
      (∑ s : Negacyclic (ZMod q) (2 ^ m),
        ((PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal *
          (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
            (rlweS2DSolverWithAdviceWord (2 ^ m) q (findNegacyclicRoot (2 ^ m) q) n_samp N width
              adv i₀.val flip (encodeRLWEBatch P)).eval)
            (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).toReal)) ≤
      (Game.succProbability
        (rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
          (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv)) : ℝ) := by
  let ζ := findNegacyclicRoot (2 ^ m) q
  have henn :
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val) * (1 / 2 : ENNReal) *
        (∑ s : Negacyclic (ZMod q) (2 ^ m),
          PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s *
            ((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
              (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ n_samp N width adv i₀.val flip
                (encodeRLWEBatch P)).eval) (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)) ≤
      rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
        (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv) true := by
    dsimp only [rlweSearchGame, bind]
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_left_comm ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val * (1 / 2 : ENNReal))
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s)]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ENNReal) ≤ _)
    rw [PMF.bind_apply, tsum_fintype, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    rw [mul_left_comm ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val * (1 / 2 : ENNReal))
      (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s P)]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ENNReal) ≤ _)
    have hmap : ∀ (μ : PMF (List Bool)) (t : List Bool),
        (μ.bind fun guess => pure (decide (guess = t))) true = μ t := by
      intro μ t
      rw [PMF.bind_apply]
      have : ∀ x : List Bool, (μ x * (pure (decide (x = t)) : PMF Bool) true) =
          if x = t then μ x else 0 := fun x => by
        by_cases hx : x = t <;> simp [hx]
      rw [tsum_congr this, tsum_ite_eq]
    simpa [PMF.bind_apply, bind, pure] using
      (word_solver_advice_term_le adv i₀ flip P (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).trans_eq
        (hmap _ (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).symm
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ true) henn
  have hgame : (Game.succProbability
      (rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
        (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv)) : ℝ) =
      (rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
        (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv) true).toReal := rfl
  rw [hgame]
  refine le_trans ?_ hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_sum fun s _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun s _ => ENNReal.toReal_mul.symm))

private theorem exact_apply_eq_one_sub_ne {α : Type*} [Finite α]
    (μ : PMF α) (s : α) :
    (μ s).toReal = 1 - (μ.toOuterMeasure {s' | s' ≠ s}).toReal := by
  let _inst : Fintype α := Fintype.ofFinite α
  classical
  have hset : ({s' | s' ≠ s} : Set α) = (Finset.univ.erase s : Finset α) := by ext x; simp
  have hpart : μ s + μ.toOuterMeasure {s' | s' ≠ s} = 1 := by
    have hsum : ∑ x : α, μ x = 1 := by have := μ.tsum_coe; rwa [tsum_fintype] at this
    have hsplit : ∑ x : α, μ x = μ s + ∑ x ∈ Finset.univ.erase s, μ x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    rw [← hsum, hsplit, hset, μ.toOuterMeasure_apply_finset]
  have hne_top : μ.toOuterMeasure {s' | s' ≠ s} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans_eq (pmf_toOuterMeasure_univ_eq_one μ))
  have hreal := congrArg ENNReal.toReal hpart
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hne_top, ENNReal.toReal_one] at hreal
  linarith

private theorem rlwe_searchToDecision_word_advice_win {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hgap : δ ≤
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
        fun B => (orientDistinguisher flip D B).eval] -
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
        fun B => (orientDistinguisher flip D B).eval])
    (N width : ℕ) (s : Negacyclic (ZMod q) (2 ^ m)) :
    1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * δ ^ 2 / 2) -
        ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ.val n_samp N width adv i₀.val flip
          (encodeRLWEBatch P)).eval) (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).toReal := by
  let TV : ENNReal :=
    ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ENNReal) *
      ((q : ENNReal) / 2 ^ width)
  have hTV_top : TV ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
  have hTV_real : TV.toReal =
      ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) := by
    dsimp only [TV]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  let exactS := (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
    (rlweS2DSolverWithAdviceExact ζ hprim n_samp N D i₀ flip)
  let wordS := (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
    (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ.val n_samp N width adv i₀.val flip
      (encodeRLWEBatch P)).eval
  have hct : CloseTo (exactS.map fun s' => PrimeLWE.encZModVec (2 ^ m) q s'.coeffs) wordS TV := by
    dsimp only [exactS, wordS]
    rw [PMF.map_bind]
    exact CloseTo.bind_right _ fun P _ =>
      closeTo_rlweS2DSolverWithAdvice_word ζ hprim n_samp N width D adv hD i₀ flip P
  have hct' : CloseTo (exactS.map fun s' => PrimeLWE.encZModVec (2 ^ m) q s'.coeffs) wordS
      (ENNReal.ofReal TV.toReal) := by
    rwa [ENNReal.ofReal_toReal hTV_top]
  have hdiff := CloseTo.abs_toReal_sub_le ENNReal.toReal_nonneg hct'
    {PrimeLWE.encZModVec (2 ^ m) q s.coeffs}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hdiff
  have hinj : (exactS.map fun s' => PrimeLWE.encZModVec (2 ^ m) q s'.coeffs)
      (PrimeLWE.encZModVec (2 ^ m) q s.coeffs) = exactS s := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      have hne : PrimeLWE.encZModVec (2 ^ m) q s.coeffs ≠
          PrimeLWE.encZModVec (2 ^ m) q s'.coeffs :=
        fun he => hs' (Negacyclic.ext ((PrimeLWE.encZModVec (2 ^ m) q).injective he).symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hex : 1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * δ ^ 2 / 2) ≤ (exactS s).toReal := by
    rw [exact_apply_eq_one_sub_ne]
    linarith [rlweS2DSolverWithAdviceExact_ne_le ζ hprim χ hχ D i₀ flip hδ_nonneg hgap N s]
  have hsub := (abs_le.mp hdiff).2
  rw [hinj] at hsub
  linarith

/-- Concrete advice-free word-level RLWE search-to-decision reduction bound. -/
theorem rlwe_searchToDecision_word_concrete {m q n_samp : ℕ} [Fact q.Prime]
    (hsplit : 2 * 2 ^ m ∣ q - 1) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε : ε ≤ ↑(rlweDecisionAdvantage n_samp χ D))
    (N width : ℕ) :
    (1 / (2 * (2 ^ m : ℝ))) *
        (1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) -
          ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) *
            ((q : ℝ) / 2 ^ width)) -
      1 / (2 * (2 ^ width : ℝ)) ≤
      (Game.succProbability
        (rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
          (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv)) : ℝ) := by
  obtain ⟨hζ_lt, hprim⟩ := findNegacyclicRoot_spec (m := m) (q := q) hsplit
  let ζ_nat := findNegacyclicRoot (2 ^ m) q
  let ζ : ZMod q := (ζ_nat : ZMod q)
  have hζ_val : ζ.val = ζ_nat := ZMod.val_natCast_of_lt hζ_lt
  obtain ⟨i₀, flip, hgap⟩ := exists_rlweHybrid_gap ζ hprim χ D hε
  let TV_real : ℝ :=
    ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width)
  let p_win := ∑ s : Negacyclic (ZMod q) (2 ^ m),
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal *
      (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ_nat n_samp N width adv i₀.val flip
          (encodeRLWEBatch P)).eval) (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).toReal
  have hp_nonneg : 0 ≤ p_win :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum_unif : ∑ s : Negacyclic (ZMod q) (2 ^ m),
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal = 1 := by
    have hsum := (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).tsum_coe
    rw [tsum_fintype] at hsum
    rw [← ENNReal.toReal_sum fun s _ => PMF.apply_ne_top _ _, hsum, ENNReal.toReal_one]
  have hp_le_one : p_win ≤ 1 := by
    calc p_win ≤ ∑ s : Negacyclic (ZMod q) (2 ^ m),
          (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal * 1 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)) ENNReal.toReal_nonneg
      _ = 1 := by simp
  have hp_ge : 1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) - TV_real ≤
      p_win := by
    have hmul_sum := Finset.sum_mul Finset.univ (fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal)
      (1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) - TV_real)
    rw [hsum_unif, one_mul] at hmul_sum
    rw [hmul_sum]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
      simpa only [hζ_val] using rlwe_searchToDecision_word_advice_win ζ hprim χ hχ D adv hD
        i₀ flip (div_nonneg hε_nonneg (by positivity)) hgap N width s) ENNReal.toReal_nonneg
  have hmod := ProbComp.le_eval_sampleModNat_toReal (w := width) i₀.isLt
  have hcoin : 1 / (2 * (2 ^ m : ℝ)) - 1 / (2 * (2 ^ width : ℝ)) ≤
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) := by
    calc 1 / (2 * (2 ^ m : ℝ)) - 1 / (2 * (2 ^ width : ℝ))
        = (1 - (2 ^ m : ℝ) / 2 ^ width) * ((2 ^ m : ℝ))⁻¹ * (1 / 2) := by
          have hm : (2 ^ m : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa using hmod) (by norm_num)
  have h1 : (1 / (2 * (2 ^ m : ℝ)) - 1 / (2 * (2 ^ width : ℝ))) * p_win ≤
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) * p_win :=
    mul_le_mul_of_nonneg_right hcoin hp_nonneg
  have h2 : (1 / (2 * (2 ^ width : ℝ))) * p_win ≤ 1 / (2 * (2 ^ width : ℝ)) := by
    simpa using mul_le_mul_of_nonneg_left hp_le_one
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (2 ^ width : ℝ)))
  have h3 : (1 / (2 * (2 ^ m : ℝ))) *
        (1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) - TV_real) ≤
      (1 / (2 * (2 ^ m : ℝ))) * p_win := mul_le_mul_of_nonneg_left hp_ge (by positivity)
  have hprod : (1 / (2 * (2 ^ m : ℝ))) *
        (1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) - TV_real) -
      1 / (2 * (2 ^ width : ℝ)) ≤
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) * p_win := by
    linarith [sub_mul (1 / (2 * (2 ^ m : ℝ))) (1 / (2 * (2 ^ width : ℝ))) p_win]
  exact hprod.trans (word_solver_succ_ge_of_advice χ adv i₀ flip)

private theorem not_negligible_exists_poly_frequently {ε : ℕ → NNReal} (hnot : ¬ Negligible ε) :
    ∃ C k : ℕ, 0 < C ∧
      ∃ᶠ κ : ℕ in Filter.atTop, (1 : ℝ) / (C * ((κ : ℝ) + 1) ^ k) ≤ (ε κ : ℝ) := by
  rw [negligible_iff_coe, Asymptotics.SuperpolynomialDecay] at hnot
  push Not at hnot
  obtain ⟨k, hnot_tend⟩ := hnot
  rw [Metric.tendsto_atTop] at hnot_tend
  push Not at hnot_tend
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot_tend
  rw [← Filter.frequently_atTop] at hfreq
  obtain ⟨C, hC_lt⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨C + 1, k, Nat.succ_pos C, ?_⟩
  have hfreq1 : ∃ᶠ κ : ℕ in Filter.atTop, 1 ≤ κ ∧ δ ≤ (κ : ℝ) ^ k * (ε κ : ℝ) :=
    (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun κ ⟨h1, h2⟩ =>
      ⟨h2, by simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (κ : ℝ) ^ k * (ε κ : ℝ))]
        using h1⟩
  refine hfreq1.mono fun κ ⟨_, hle⟩ => ?_
  have hC1 : (1 : ℝ) / (C + 1 : ℕ) ≤ δ := by simpa using hC_lt.le
  have hpow : (κ : ℝ) ^ k ≤ ((κ : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  calc (1 : ℝ) / (↑(C + 1) * ((κ : ℝ) + 1) ^ k)
      = (1 / (C + 1 : ℕ)) / ((κ : ℝ) + 1) ^ k := by rw [div_div]
    _ ≤ δ / ((κ : ℝ) + 1) ^ k := div_le_div_of_nonneg_right hC1 (by positivity)
    _ ≤ ((κ : ℝ) ^ k * (ε κ : ℝ)) / ((κ : ℝ) + 1) ^ k :=
        div_le_div_of_nonneg_right hle (by positivity)
    _ ≤ (((κ : ℝ) + 1) ^ k * (ε κ : ℝ)) / ((κ : ℝ) + 1) ^ k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
    _ = (ε κ : ℝ) := mul_div_cancel_left₀ _ (by positivity)

private theorem poly_bound_width_ineq (a b c d e : ℕ) :
    8 * (a * b * c * d * e) ≤ 2 ^ (4 + a + b + c + d + e) := by
  have hpow : ∀ x : ℕ, x ≤ 2 ^ x := fun x => (Nat.lt_two_pow_self (n := x)).le
  calc 8 * (a * b * c * d * e)
      ≤ 2 ^ 4 * (2 ^ a * 2 ^ b * 2 ^ c * 2 ^ d * 2 ^ e) := by
        refine Nat.mul_le_mul (by norm_num) ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (hpow a) (hpow b)) (hpow c)) (hpow d)) (hpow e)
    _ = 2 ^ (4 + a + b + c + d + e) := by
        simp only [Nat.pow_add]; ring

private theorem exp_neg_poly_bound {d q N C k κ : ℕ} (hd : 0 < d) (hq : 0 < q) (hC : 0 < C)
    (hN : 32 * d ^ 3 * q * C ^ 2 * (κ + 1) ^ (2 * k) ≤ N) :
    let ε : ℝ := 1 / (C * ((κ : ℝ) + 1) ^ k)
    2 * (d : ℝ) * q * Real.exp (-↑N * (ε / d) ^ 2 / 2) ≤ 1 / 8 := by
  intro ε
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  let x : ℝ := ↑N * (ε / d) ^ 2 / 2
  have hx_ge : 16 * (d : ℝ) * q ≤ x := by
    have hN_real : (32 * (d : ℝ) ^ 3 * q * C ^ 2 * ((κ : ℝ) + 1) ^ (2 * k)) ≤ N := by
      exact_mod_cast hN
    have hpow2 : ((κ : ℝ) + 1) ^ (2 * k) = (((κ : ℝ) + 1) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    have hdiv_eq : 16 * (d : ℝ) * q =
        (32 * (d : ℝ) ^ 3 * q * C ^ 2 * ((κ : ℝ) + 1) ^ (2 * k)) * (ε / d) ^ 2 / 2 := by
      dsimp only [ε]; rw [hpow2]; field_simp; ring
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN_real (sq_nonneg _)) (by norm_num)
  have hexp : Real.exp (-x) ≤ 1 / (16 * (d : ℝ) * q) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
  have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) * q)
  have hEq : 2 * (d : ℝ) * q * (1 / (16 * (d : ℝ) * q)) = 1 / 8 := by field_simp; ring
  have hx_eq : -↑N * (ε / d) ^ 2 / 2 = -x := by dsimp only [x]; ring
  rw [hx_eq]
  exact hmul.trans_eq hEq

private theorem decisionRLWE_succ_lower_of_poly_adv {m q n_samp : ℕ → ℕ}
    [∀ κ, Fact (q κ).Prime]
    (hsplit : ∀ κ, 2 * 2 ^ m κ ∣ q κ - 1)
    (χ : ∀ κ, PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (hχ : ∀ κ, IsGaloisInvariant (χ κ))
    (adv : ℕ → List Bool → ProbComp Bool)
    {C k κ : ℕ} (hC_pos : 0 < C)
    (hpoly_le : (1 : ℝ) / (C * ((κ : ℝ) + 1) ^ k) ≤
      ((distinguishingGame (rlweRealEnsemble n_samp (fun κ => 2 ^ m κ) q χ κ)
        (adv κ)).advantage (distinguishingGame
        (rlweUniformEnsemble n_samp (fun κ => 2 ^ m κ) q κ) (adv κ)) : ℝ)) :
    let N := 32 * (2 ^ m κ) ^ 3 * q κ * C ^ 2 * (κ + 1) ^ (2 * k) + 1
    let width := 4 + 2 ^ m κ + q κ + N + (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) + q κ + 2 ^ m κ
    1 / (4 * (2 ^ m κ : ℝ)) ≤
      (Game.succProbability (rlweSearchGame (2 ^ m κ) (rlweS2DSamples (2 ^ m κ) (q κ) N (n_samp κ))
        (q κ) (χ κ) (reduceRLWESearchToDecisionWord (2 ^ m κ) (q κ) (n_samp κ) N width
          (adv κ))) : ℝ) := by
  intro N width
  let D : (Fin (n_samp κ) → Ciphertext (2 ^ m κ) (q κ)) → ProbComp Bool :=
    fun B => adv κ (encodeRLWEBatch B)
  have hadv_eq : ((distinguishingGame (rlweRealEnsemble n_samp (fun κ => 2 ^ m κ) q χ κ)
      (adv κ)).advantage (distinguishingGame
      (rlweUniformEnsemble n_samp (fun κ => 2 ^ m κ) q κ) (adv κ)) : ℝ) =
      ↑(rlweDecisionAdvantage (n_samp κ) (χ κ) D) :=
    congrArg NNReal.toReal (rlweDecisionAdvantage_ofWords_eq (d := 2 ^ m κ)
      (n_samp := n_samp κ) (q := q κ) (χ κ) (adv κ)).symm
  let ε : ℝ := 1 / (C * ((κ : ℝ) + 1) ^ k)
  have hconc := rlwe_searchToDecision_word_concrete (hsplit κ) (χ κ) (hχ κ) D (adv κ)
    (fun _ => rfl) (by positivity) (hadv_eq ▸ hpoly_le) N width
  have hfail : 2 * (2 ^ m κ : ℝ) * q κ * Real.exp (-↑N * (ε / 2 ^ m κ) ^ 2 / 2) ≤ 1 / 8 := by
    simpa [N, ε] using exp_neg_poly_bound (Nat.two_pow_pos (m κ))
      (Fact.out : Nat.Prime (q κ)).pos hC_pos
      (Nat.le_add_right (32 * (2 ^ m κ) ^ 3 * q κ * C ^ 2 * (κ + 1) ^ (2 * k)) 1)
  have hTV : ((2 ^ m κ * q κ * N * (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) : ℕ) : ℝ) *
      ((q κ : ℝ) / 2 ^ width) ≤ 1 / 8 := by
    have hnat : 8 * (2 ^ m κ * q κ * N * (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) * q κ) ≤
        2 ^ width := (poly_bound_width_ineq (2 ^ m κ) (q κ) N
          (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) (q κ)).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    have hreal : (8 : ℝ) * (((2 ^ m κ * q κ * N *
        (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) : ℕ) : ℝ) * q κ) ≤ 2 ^ width := by
      exact_mod_cast hnat
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hw2 : 1 / (2 * (2 ^ width : ℝ)) ≤ 1 / (16 * (2 ^ m κ : ℝ)) := by
    have hm_le : 8 * 2 ^ m κ ≤ 2 ^ width := by
      have hw_ge : 3 + 2 ^ m κ ≤ width := by
        dsimp only [width]
        simp only [add_assoc]
        exact Nat.add_le_add (by norm_num) (Nat.le_add_right _ _)
      calc 8 * 2 ^ m κ ≤ 2 ^ 3 * 2 ^ (2 ^ m κ) := Nat.mul_le_mul le_rfl Nat.lt_two_pow_self.le
        _ = 2 ^ (3 + 2 ^ m κ) := (Nat.pow_add 2 3 _).symm
        _ ≤ 2 ^ width := Nat.pow_le_pow_right (by norm_num) hw_ge
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show 16 * 2 ^ m κ ≤ 2 * 2 ^ width by linarith))
  have hm_pos : (0 : ℝ) < 2 ^ m κ := by positivity
  have hinner : (1 : ℝ) / (2 * 2 ^ m κ) * (1 - 1 / 8 - 1 / 8) ≤
      (1 / (2 * 2 ^ m κ)) *
        (1 - 2 * (2 ^ m κ : ℝ) * q κ * Real.exp (-↑N * (ε / 2 ^ m κ) ^ 2 / 2) -
          ((2 ^ m κ * q κ * N * (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) : ℕ) : ℝ) *
            ((q κ : ℝ) / 2 ^ width)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have harith : (1 : ℝ) / (4 * 2 ^ m κ) ≤
      1 / (2 * 2 ^ m κ) * (1 - 1 / 8 - 1 / 8) - 1 / (16 * 2 ^ m κ) := by
    field_simp; norm_num
  linarith

/-- Asymptotic word-level RLWE search-to-decision reduction: if Search-RLWE holds for every
polynomial-time unary batch schedule, then Decision-RLWE holds for `(n_samp, 2^m, q, χ)`. -/
theorem decisionRLWE_of_searchRLWE {m q n_samp : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    (hsplit : ∀ κ, 2 * 2 ^ m κ ∣ q κ - 1)
    (χ : ∀ κ, PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (hχ : ∀ κ, IsGaloisInvariant (χ κ))
    (hm_pow : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hn : ComputableInPolyTime n_samp encUnary encUnary)
    (hsearch : ∀ M, ComputableInPolyTime M encUnary encUnary →
      SearchRLWE (fun κ => 2 ^ m κ) M q χ) :
    DecisionRLWE n_samp (fun κ => 2 ^ m κ) q χ := by
  by_contra hnot
  unfold DecisionRLWE ComputationallyIndistinguishable Game.Indistinguishable at hnot
  push Not at hnot
  obtain ⟨adv, hadv, hnot_neg⟩ := hnot
  obtain ⟨C, k, hC_pos, hfreq⟩ := not_negligible_exists_poly_frequently hnot_neg
  let N : ℕ → ℕ := fun κ => 32 * (2 ^ m κ) ^ 3 * q κ * C ^ 2 * (κ + 1) ^ (2 * k) + 1
  let width : ℕ → ℕ :=
    fun κ => 4 + 2 ^ m κ + q κ + N κ + (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) + q κ + 2 ^ m κ
  let M : ℕ → ℕ := fun κ => rlweS2DSamples (2 ^ m κ) (q κ) (N κ) (n_samp κ)
  have hN_poly : ComputableInPolyTime N encUnary encUnary := by
    have hk2 : ComputableInPolyTime (fun κ => (κ + 1) ^ (2 * k)) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow (2 * k)).comp (by realize_ppt)
    dsimp only [N]; realize_ppt
  have hw_poly : ComputableInPolyTime width encUnary encUnary := by
    dsimp only [width]; realize_ppt
  have hM_poly : ComputableInPolyTime M encUnary encUnary := by
    dsimp only [M, rlweS2DSamples]; realize_ppt
  let solver : ℕ → List Bool → ProbComp (List Bool) :=
    fun κ => reduceRLWESearchToDecisionWord (2 ^ m κ) (q κ) (n_samp κ) (N κ) (width κ) (adv κ)
  have hnegl := hsearch M hM_poly solver
    (isPPT_reduceRLWESearchToDecisionWord hadv hm_pow hq hn hN_poly hw_poly)
  let p_search : ℕ → ℕ := fun κ => 4 * 2 ^ m κ + 1
  have hp_poly : PolynomiallyBounded p_search :=
    ComputableInPolyTime.polynomiallyBounded (by dsimp only [p_search]; realize_ppt)
  have hev := Negligible.eventually_le_inv_polynomial hnegl hp_poly (fun κ => by simp [p_search])
  obtain ⟨κ, hpoly_le, hsucc_le⟩ := (hfreq.and_eventually hev).exists
  have hlower := decisionRLWE_succ_lower_of_poly_adv hsplit χ hχ adv hC_pos hpoly_le
  have hupper : (Game.succProbability (rlweSearchGame (2 ^ m κ) (M κ) (q κ) (χ κ) (solver κ)) : ℝ) ≤
      1 / (4 * (2 ^ m κ : ℝ) + 1) := by
    simpa [p_search] using hsucc_le
  have hlt : (1 : ℝ) / (4 * (2 ^ m κ : ℝ) + 1) < 1 / (4 * (2 ^ m κ : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- Rank-`1` `DecisionModuleLWE` follows from `SearchRLWE` via
`decisionRLWE_iff_decisionModuleLWE`. -/
theorem decisionModuleLWE_of_searchRLWE {m q n_samp : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    (hsplit : ∀ κ, 2 * 2 ^ m κ ∣ q κ - 1)
    (χ : ∀ κ, PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (hχ : ∀ κ, IsGaloisInvariant (χ κ))
    (hm_pow : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hn : ComputableInPolyTime n_samp encUnary encUnary)
    (hsearch : ∀ M, ComputableInPolyTime M encUnary encUnary →
      SearchRLWE (fun κ => 2 ^ m κ) M q χ) :
    DecisionModuleLWE n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q fun κ =>
      (χ κ).map Negacyclic.coeffs :=
  (decisionRLWE_iff_decisionModuleLWE n_samp (fun κ => 2 ^ m κ) q χ).mp
    (decisionRLWE_of_searchRLWE hsplit χ hχ hm_pow hq hn hsearch)

end Cslib.Crypto.RLWE
