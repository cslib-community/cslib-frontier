/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.Cone
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.GaussF2
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal.QuadLock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Unconditional polynomial-time Range Avoidance for 2-local circuits (`NC⁰₂-Avoid ∈ FP`)

This module formalizes the unconditional, oracle-free polynomial-time algorithm for Range Avoidance
on 2-local Boolean circuits (`NC⁰₂-Avoid ∈ FP`) due to Guruswami, Lyu, and Wang
[GuruswamiLyuWang2022], combining:

1. **Syntactic backward-cone soundness (`TwoLocal.Cone`,
   `RangeAvoidanceInstance.dependsOn_of_isKLocal`):** every wire whose capped backward cone
   `coneInputsCap (t + 1) n gates` has length at most `t` semantically depends only on those `≤ t`
   input variables.
2. **Exact 2-variable `𝔽₂` ANF extraction and iterative quadratic variable locking
   (`TwoLocal.QuadLock`):** extracting `c ⊕ a x_u ⊕ b x_v ⊕ d x_u x_v` and fixing unfixed quadratic
   outputs with zero encoding growth until all remaining `m_rem > n_rem` outputs are affine.
3. **Augmented `𝔽₂` Gaussian elimination (`TwoLocal.GaussF2`):** row reduction finding a nonzero
   linear dependence `λ` (`λᵀ A = 0`) with zero encoding growth, yielding an avoided output string.
4. **Native multi-tape polynomial-time theorem (`exists_twoLocal_avoid_computableInPolyTime`):**
   `solveTwoLocal` is `ComputableInPolyTime` from `encRangeAvoidanceData` to `encBits` (no `NP`
   oracle) and solves every admitted `IsKLocal 2` `RangeAvoidanceInstance`.

## Main definitions

* `Cslib.Complexity.solveTwoLocal`: deterministic polynomial-time `NC⁰₂-Avoid` solver.

## Main results

* `Cslib.Complexity.RangeAvoidanceInstance.dependsOn_of_isKLocal`: semantic `t`-locality from
  syntactic `IsKLocal t` (re-exported from `TwoLocal.Cone`).
* `Cslib.Complexity.solveTwoLocal_rangeAvoidance`: correctness on all admitted `IsKLocal 2`
  instances.
* `Cslib.Complexity.computableInPolyTime_solveTwoLocal`: native multi-tape polynomial-time
  certificate.
* `Cslib.Complexity.exists_twoLocal_avoid_computableInPolyTime`: **`NC⁰₂-Avoid ∈ FP`**
  [GuruswamiLyuWang2022].

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Full GLW22 deterministic solver (`solveTwoLocal`) -/

/-- Build the `m_rem × n_rem` linear matrix `A` for the unfixed outputs `J` and unfixed variables
`I` from the post-locking affine equations `eqs`. -/
private def buildAffineMatrix (eqs : List QuadEq) (I J : List ℕ) : List (List Bool) :=
  J.map fun j =>
    let q := eqs.getD j ⟨0, 0, false, false, false, false⟩
    I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v))

/-- Initial quadratic equations extracted for all outputs of `d`. -/
private def initQuadEqs (d : RangeAvoidanceData) : List QuadEq :=
  let cones := coneInputs d.inputLen d.code.1
  (List.range d.outputLen).map fun j =>
    let o := d.code.2.getD j 0
    extractQuadEq d.inputLen d.code.1 (cones.getD o []) o

/-- Post-locking state after `d.inputLen` iterations of `lockStep`. -/
private def lockFinalState (d : RangeAvoidanceData) : LockState :=
  lockStep^[d.inputLen]
    ⟨List.replicate d.inputLen false, List.replicate d.inputLen false,
      List.replicate d.outputLen false, List.replicate d.outputLen false,
      initQuadEqs d⟩

/-- **Deterministic polynomial-time `NC⁰₂-Avoid` solver** [GuruswamiLyuWang2022]:
extracts 2-variable `𝔽₂` ANFs from backward cones, runs `inputLen` quadratic-locking steps, finds
a nonzero linear dependence over the remaining affine equations via augmented `𝔽₂` Gaussian
elimination, and constructs an output string outside the circuit's range. -/
def solveTwoLocal (d : RangeAvoidanceData) : List Bool :=
  let n := d.inputLen
  let m := d.outputLen
  let st := lockFinalState d
  let unfixedVars := (List.range n).filter fun i => !st.isFixed.getD i true
  let unfixedOuts := (List.range m).filter fun j => !st.isTarget.getD j true
  let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
  let cVec := unfixedOuts.map fun j =>
    (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
  let lam := findLinDep unfixedVars.length unfixedOuts.length A
  let parityC := xorDot lam cVec
  let rStar := lam.findIdx id
  let jStar := unfixedOuts.getD rStar m
  (List.range m).map fun j =>
    if st.isTarget.getD j false then st.targetVal.getD j false
    else if j == jStar then !parityC
    else false

/-- `solveTwoLocal d` outputs a bitstring of length `d.outputLen`. -/
@[simp] theorem length_solveTwoLocal (d : RangeAvoidanceData) :
    (solveTwoLocal d).length = d.outputLen := by
  unfold solveTwoLocal
  dsimp only
  rw [List.length_map, List.length_range]

private theorem count_false_eq_length_filter {l : List Bool} :
    ((List.range l.length).filter fun i => !l.getD i true).length + l.count true = l.length := by
  have h1 : ∀ (k : ℕ) (L : List Bool), k = L.length →
      ((List.range k).filter fun i => !L.getD i true).length + L.count true = k := by
    intro k L hk
    subst hk
    induction L with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.count_cons]
      have hfilt : (((List.range bs.length).map Nat.succ).filter fun i =>
            !(b :: bs).getD i true) =
          ((List.range bs.length).filter fun i => !bs.getD i true).map Nat.succ := by
        rw [List.filter_map]
        rfl
      rw [hfilt]
      cases b
      · have hft : ((false == true) = true) = False := by decide
        simp only [List.getD_cons_zero, Bool.not_false, ↓reduceIte, List.length_cons,
          List.length_map, hft]
        omega
      · simp only [List.getD_cons_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_map, beq_self_eq_true]
        omega
  exact h1 l.length l rfl

private theorem affine_row_dot_eq {q : QuadEq} (hd : q.d = false) {I : List ℕ} (hnd : I.Nodup)
    (hu : q.a = true → q.u ∈ I) (hv : q.b = true → q.v ∈ I) (x : List Bool) :
    xor q.c (xorDot (I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v)))
      (I.map fun i => x.getD i false)) = q.eval x := by
  have hsingle : ∀ (c : Bool) (w : ℕ) (L : List ℕ), L.Nodup → (c = true → w ∈ L) →
      xorDot (L.map fun i => c && decide (i = w)) (L.map fun i => x.getD i false) =
        (c && x.getD w false) := by
    intro c w L
    induction L with
    | nil =>
      intro _ hc
      cases c
      · rfl
      · exact False.elim (List.not_mem_nil (hc rfl))
    | cons i is ih =>
      intro hnd hc
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, xorDot]
      by_cases hiw : i = w
      · subst hiw
        have hzero : ∀ b ∈ (is.map fun j => c && decide (j = i)), b = false := by
          intro b hb
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
          have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
          simp [hji]
        rw [xorDot_eq_of_all_false hzero, Bool.xor_false]
        simp
      · have hdec : decide (i = w) = false := decide_eq_false hiw
        rw [hdec, Bool.and_false, Bool.false_and, Bool.false_xor]
        exact ih hnd.2 fun hc' => by
          rcases List.mem_cons.mp (hc hc') with rfl | hmem
          · exact absurd rfl hiw
          · exact hmem
  have hsplit : (I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v))) =
      (I.map fun i => q.a && decide (i = q.u)).zipWith Bool.xor
        (I.map fun i => q.b && decide (i = q.v)) := by
    induction I with
    | nil => rfl
    | cons i is ih => simp
  rw [hsplit, xorDot_xor_left (by simp), hsingle q.a q.u I hnd hu, hsingle q.b q.v I hnd hv]
  unfold QuadEq.eval
  dsimp only
  rw [hd, Bool.false_and, Bool.false_and, Bool.xor_false]
  generalize (q.a && x.getD q.u false) = p1
  generalize (q.b && x.getD q.v false) = p2
  cases q.c <;> cases p1 <;> cases p2 <;> decide

private theorem initQuadEqs_spec (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2)
    (j : ℕ) (hj : j < a.val.outputLen) :
    let o := a.val.code.2.getD j 0
    let q := (initQuadEqs a.val).getD j ⟨0, 0, false, false, false, false⟩
    (∀ x : List Bool, x.length = a.val.inputLen → q.eval x = evalOutput x a.val.code.1 o) ∧
    (q.a = true → q.u < a.val.inputLen) ∧ (q.b = true → q.v < a.val.inputLen) ∧
    (q.d = true → q.u < a.val.inputLen ∧ q.v < a.val.inputLen ∧ q.u ≠ q.v) := by
  obtain ⟨hcode, hout_len, hout_lt⟩ := Circuit.isSome_ofCode_iff.mp a.property.2
  have hj_out : j < a.val.code.2.length := hout_len.symm ▸ hj
  have ho_mem : a.val.code.2.getD j 0 ∈ a.val.code.2 := by
    rw [List.getD_eq_getElem _ _ hj_out]
    exact List.getElem_mem hj_out
  have ho_lt : a.val.code.2.getD j 0 < a.val.inputLen + a.val.code.1.length := hout_lt _ ho_mem
  have hcone_le := h2 _ ho_mem
  have hget : (initQuadEqs a.val).getD j ⟨0, 0, false, false, false, false⟩ =
      extractQuadEq a.val.inputLen a.val.code.1
        ((coneInputs a.val.inputLen a.val.code.1).getD (a.val.code.2.getD j 0) [])
        (a.val.code.2.getD j 0) := by
    unfold initQuadEqs
    exact List.getD_map_range _
      ({ u := 0, v := 0, c := false, a := false, b := false, d := false } : QuadEq) hj
  dsimp only
  rw [hget]
  exact extractQuadEq_spec hcode ho_lt hcone_le

private theorem lockInv_init (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2) :
    LockInv a.val.inputLen a.val.outputLen (initQuadEqs a.val)
      ⟨List.replicate a.val.inputLen false, List.replicate a.val.inputLen false,
        List.replicate a.val.outputLen false, List.replicate a.val.outputLen false,
        initQuadEqs a.val⟩ := by
  refine
    { len_isFixed := List.length_replicate
      len_fixedVal := List.length_replicate
      len_isTarget := List.length_replicate
      len_targetVal := List.length_replicate
      len_eqs := by simp [initQuadEqs]
      sound := fun _ _ _ i hi hf => by
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate] at hf
        cases hf
      agree := fun _ _ _ _ _ => rfl
      clean := fun j hj => by
        obtain ⟨-, ha, hb, hd⟩ := initQuadEqs_spec a h2 j hj
        have hrep (k : ℕ) (hk : k < a.val.inputLen) :
            (List.replicate a.val.inputLen false).getD k false = false := by
          rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
        refine ⟨fun h => ⟨ha h, hrep _ (ha h)⟩, fun h => ⟨hb h, hrep _ (hb h)⟩, fun h => ?_⟩
        obtain ⟨hu, hv, huv⟩ := hd h
        exact ⟨hu, hv, huv, hrep _ hu, hrep _ hv⟩
      gap := by simp [List.count_replicate, a.property.1] }

private theorem solveTwoLocal_yRem_eq_affine (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2)
    (hinv : LockInv a.val.inputLen a.val.outputLen (initQuadEqs a.val) (lockFinalState a.val))
    (hno_quad : ∀ j < a.val.outputLen, (lockFinalState a.val).isTarget.getD j false = false →
      ((lockFinalState a.val).eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false)
    {x : BitString a.val.inputLen}
    (hout_val : ∀ j < a.val.outputLen,
      evalOutput (List.ofFn x) a.val.code.1 (a.val.code.2.getD j 0) =
        (solveTwoLocal a.val).getD j false)
    (hx_fixed : ∀ i < a.val.inputLen, (lockFinalState a.val).isFixed.getD i false = true →
      (List.ofFn x).getD i false = (lockFinalState a.val).fixedVal.getD i false) :
    let st := lockFinalState a.val
    let unfixedVars := (List.range a.val.inputLen).filter fun i => !st.isFixed.getD i true
    let unfixedOuts := (List.range a.val.outputLen).filter fun j => !st.isTarget.getD j true
    let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
    let cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
    let xRem := unfixedVars.map fun i => (List.ofFn x).getD i false
    unfixedOuts.map (fun j => (solveTwoLocal a.val).getD j false) =
      cVec.zipWith Bool.xor (A.map fun row => xorDot row xRem) := by
  intro st unfixedVars unfixedOuts A cVec xRem
  have hnd_vars : unfixedVars.Nodup := (List.nodup_range).filter _
  refine List.ext_getElem (by simp [cVec, A, buildAffineMatrix]) fun r hr1 _ => ?_
  have hr_u : r < unfixedOuts.length := by simpa using hr1
  set j := unfixedOuts[r]'hr_u
  obtain ⟨hj_m, hj_unfixed⟩ := List.mem_filter.mp (List.getElem_mem hr_u)
  rw [List.mem_range] at hj_m
  simp only [Bool.not_eq_true'] at hj_unfixed
  have hj_unfixed' : st.isTarget.getD j false = false :=
    (List.getD_congr_default (hinv.len_isTarget.symm ▸ hj_m) false true).trans hj_unfixed
  have hqd := hno_quad j hj_m hj_unfixed'
  obtain ⟨hca, hcb, -⟩ := hinv.clean j hj_m
  have hmem_var (w : ℕ) (hw : w < a.val.inputLen) (hf : st.isFixed.getD w false = false) :
      w ∈ unfixedVars := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hw, ?_⟩
    rw [List.getD_congr_default (hinv.len_isFixed.symm ▸ hw) true false, hf]
    rfl
  have haff := affine_row_dot_eq hqd hnd_vars
    (fun ha => hmem_var _ (hca ha).1 (hca ha).2)
    (fun hb => hmem_var _ (hcb hb).1 (hcb hb).2) (List.ofFn x)
  simp only [cVec, A, buildAffineMatrix, List.getElem_map, List.getElem_zipWith]
  change (solveTwoLocal a.val).getD j false =
    xor (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
      (xorDot (unfixedVars.map fun i =>
        xor ((st.eqs.getD j ⟨0, 0, false, false, false, false⟩).a &&
          decide (i = (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).u))
          ((st.eqs.getD j ⟨0, 0, false, false, false, false⟩).b &&
            decide (i = (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).v))) xRem)
  rw [haff, hinv.agree (List.ofFn x) List.length_ofFn hx_fixed j hj_m,
    (initQuadEqs_spec a h2 j hj_m).1 (List.ofFn x) List.length_ofFn, hout_val j hj_m]

private theorem solveTwoLocal_yRem_getD (d : RangeAvoidanceData)
    (hlen_t : (lockFinalState d).isTarget.length = d.outputLen)
    {rStar : ℕ}
    (hrStar_eq : rStar =
      (findLinDep
        ((List.range d.inputLen).filter fun i => !(lockFinalState d).isFixed.getD i true).length
        ((List.range d.outputLen).filter fun j => !(lockFinalState d).isTarget.getD j true).length
        (buildAffineMatrix (lockFinalState d).eqs
          ((List.range d.inputLen).filter fun i => !(lockFinalState d).isFixed.getD i true)
          ((List.range d.outputLen).filter
            fun j => !(lockFinalState d).isTarget.getD j true))).findIdx id)
    (hrStar_lt : rStar <
      ((List.range d.outputLen).filter fun j => !(lockFinalState d).isTarget.getD j true).length)
    (r : ℕ)
    (hr : r <
      ((List.range d.outputLen).filter fun j => !(lockFinalState d).isTarget.getD j true).length) :
    let st := lockFinalState d
    let unfixedVars := (List.range d.inputLen).filter fun i => !st.isFixed.getD i true
    let unfixedOuts := (List.range d.outputLen).filter fun j => !st.isTarget.getD j true
    let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
    let cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
    let parityC := xorDot (findLinDep unfixedVars.length unfixedOuts.length A) cVec
    (unfixedOuts.map fun j => (solveTwoLocal d).getD j false).getD r false =
      if r = rStar then !parityC else false := by
  intro st unfixedVars unfixedOuts A cVec parityC
  set j := unfixedOuts[r]'hr
  obtain ⟨hj_m, hj_unfixed⟩ := List.mem_filter.mp (List.getElem_mem hr)
  rw [List.mem_range] at hj_m
  simp only [Bool.not_eq_true'] at hj_unfixed
  have hj_unfixed' : st.isTarget.getD j false = false :=
    (List.getD_congr_default (hlen_t.symm ▸ hj_m) false true).trans hj_unfixed
  have hyj : (unfixedOuts.map fun k => (solveTwoLocal d).getD k false).getD r false =
      (solveTwoLocal d).getD j false := by
    have hr_map : r < (unfixedOuts.map fun k => (solveTwoLocal d).getD k false).length := by
      rw [List.length_map]
      exact hr
    rw [List.getD_eq_getElem _ _ hr_map, List.getElem_map]
  rw [hyj]
  set jStar := unfixedOuts.getD rStar d.outputLen
  have hjStar_eq : jStar = unfixedOuts[rStar]'hrStar_lt := List.getD_eq_getElem _ _ hrStar_lt
  have hnd_outs : unfixedOuts.Nodup := (List.nodup_range).filter _
  have hsolve : (solveTwoLocal d).getD j false =
      (if st.isTarget.getD j false then st.targetVal.getD j false
        else if j == jStar then !parityC else false) := by
    have hfold : solveTwoLocal d = (List.range d.outputLen).map fun k =>
        if st.isTarget.getD k false then st.targetVal.getD k false
        else if k == jStar then !parityC else false := by
      unfold solveTwoLocal
      simp only [← hrStar_eq]
      rfl
    rw [hfold, List.getD_map_range _ false hj_m]
  rw [hsolve, hj_unfixed']
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hiff : j = jStar ↔ r = rStar := by
    rw [hjStar_eq]
    exact ⟨fun h =>
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_outs)
        (a₁ := ⟨r, hr⟩) (a₂ := ⟨rStar, hrStar_lt⟩) h),
      fun h => by
        subst h
        rfl⟩
  by_cases hrr : r = rStar
  · have hjj : j = jStar := hiff.mpr hrr
    simp [hrr, hjj]
  · have hjj : (j == jStar) = false := beq_false_of_ne (mt hiff.mp hrr)
    simp [hrr, hjj]

/-- **Correctness of `solveTwoLocal`**: for every admitted 2-local `RangeAvoidanceInstance`,
`solveTwoLocal a.val` solves `RangeAvoidance a`. -/
theorem solveTwoLocal_rangeAvoidance (a : RangeAvoidanceInstance) (h2 : a.val.IsKLocal 2) :
    RangeAvoidance a (solveTwoLocal a.val) := by
  rw [RangeAvoidance_iff_evalCircuitOutputs]
  obtain ⟨-, hout_len, -⟩ := Circuit.isSome_ofCode_iff.mp a.property.2
  set n := a.val.inputLen
  set m := a.val.outputLen
  obtain ⟨hinv, hno_quad⟩ := lockLoop_no_quad (lockInv_init a h2)
  set st := lockFinalState a.val
  change LockInv n m (initQuadEqs a.val) st at hinv
  change ∀ j < m, st.isTarget.getD j false = false →
    (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false at hno_quad
  set unfixedVars := (List.range n).filter fun i => !st.isFixed.getD i true
  set unfixedOuts := (List.range m).filter fun j => !st.isTarget.getD j true
  set A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
  set cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
  set lam := findLinDep unfixedVars.length unfixedOuts.length A
  set parityC := xorDot lam cVec
  set rStar := lam.findIdx id
  set jStar := unfixedOuts.getD rStar m
  refine ⟨length_solveTwoLocal a.val, fun x hx => ?_⟩
  have hout_val (j : ℕ) (hj : j < m) :
      evalOutput (List.ofFn x) a.val.code.1 (a.val.code.2.getD j 0) =
        (solveTwoLocal a.val).getD j false := by
    have hj_out : j < a.val.code.2.length := hout_len.symm ▸ hj
    rw [← hx]
    set vals := evalCode Boolean.interpretation false (List.ofFn x) a.val.code.1
    change vals.getD (a.val.code.2.getD j 0) false =
      (a.val.code.2.map fun o => vals.getD o false).getD j false
    rw [List.getD_eq_getElem (a.val.code.2.map fun o => vals.getD o false) false
        (by simpa using hj_out),
      List.getElem_map, List.getD_eq_getElem a.val.code.2 0 hj_out]
  have hmatch_target : ∀ j < m, st.isTarget.getD j false = true →
      ((initQuadEqs a.val).getD j ⟨0, 0, false, false, false, false⟩).eval (List.ofFn x) =
        st.targetVal.getD j false := by
    intro j hj ht
    rw [(initQuadEqs_spec a h2 j hj).1 (List.ofFn x) List.length_ofFn, hout_val j hj]
    unfold solveTwoLocal
    change (List.map (fun j => if st.isTarget.getD j false then st.targetVal.getD j false
      else if j == jStar then !parityC else false) (List.range m)).getD j false = _
    rw [List.getD_map_range _ false hj, ht]
    rfl
  have hx_fixed := hinv.sound (List.ofFn x) List.length_ofFn hmatch_target
  have hcnt_v : unfixedVars.length + st.isFixed.count true = n := by
    simpa [unfixedVars, hinv.len_isFixed] using count_false_eq_length_filter (l := st.isFixed)
  have hcnt_o : unfixedOuts.length + st.isTarget.count true = m := by
    simpa [unfixedOuts, hinv.len_isTarget] using count_false_eq_length_filter (l := st.isTarget)
  have hrem_lt : unfixedVars.length < unfixedOuts.length := by
    have := hinv.gap
    omega
  have hA_len : A.length = unfixedOuts.length := by simp [A, buildAffineMatrix]
  have hA_width : ∀ r ∈ A, r.length = unfixedVars.length := fun r hr => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    simp
  obtain ⟨hlam_len, ⟨r0, hr0_lt, hr0_true⟩, hlam_null⟩ := findLinDep_spec hrem_lt hA_len hA_width
  have hlam_len' : lam.length = unfixedOuts.length := hlam_len
  have hrStar_lt : rStar < unfixedOuts.length := by
    rw [← hlam_len']
    refine List.findIdx_lt_length.mpr ⟨true, ?_, rfl⟩
    rw [← hr0_true, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hlam_rStar : lam.getD rStar false = true := by
    have hsat : id lam[rStar] = true := List.findIdx_getElem (p := id) (xs := lam) (w := by omega)
    rwa [List.getD_eq_getElem _ _ (by omega)]
  set xRem := unfixedVars.map fun i => (List.ofFn x).getD i false
  set yRem := unfixedOuts.map fun j => (solveTwoLocal a.val).getD j false
  have hyRem_eq := solveTwoLocal_yRem_eq_affine a h2 hinv hno_quad hout_val hx_fixed
  change yRem = cVec.zipWith Bool.xor (A.map fun row => xorDot row xRem) at hyRem_eq
  have hrhs : xorDot lam yRem = parityC := by
    rw [hyRem_eq, xorDot_comm lam, xorDot_xor_left (by simp [cVec, A, buildAffineMatrix]),
      xorDot_comm cVec lam, xorDot_comm _ lam,
      hlam_null xRem (by simp [xRem]), Bool.xor_false]
  have hyRem_get :
      ∀ r < unfixedOuts.length, yRem.getD r false = if r = rStar then !parityC else false :=
    solveTwoLocal_yRem_getD a.val hinv.len_isTarget rfl hrStar_lt
  have hlhs : xorDot lam yRem = !parityC := by
    rw [xorDot_comm lam yRem,
      xorDot_eq_of_single_nonzero (k := rStar) (by simp [yRem, hlam_len'])
        (by simp [yRem, hrStar_lt]),
      hyRem_get rStar hrStar_lt, hlam_rStar]
    · simp
    · intro r hr hne
      have hru : r < unfixedOuts.length := by simpa [yRem] using hr
      rw [hyRem_get r hru]
      simp only [hne, ↓reduceIte]
  have hcontra := hlhs.symm.trans hrhs
  cases parityC <;> simp at hcontra

/-! ### Native multi-tape `ComputableInPolyTime` certificate for `solveTwoLocal` -/

section PolyTime

open ComputableInPolyTime

@[local fun_prop]
private theorem nat_eq_unary_binary {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool :=
  decide_eq' (unary_to_binary.comp hf) hg

@[local fun_prop]
private theorem bitsHead?_pt {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List Bool}
    (hl : ComputableInPolyTime l encIn encBits) (d : Bool) :
    ComputableInPolyTime (fun x => (l x).head?.getD d) encIn encBool :=
  (bitsGetDWithInput hl (const 0) d).of_enc_eq fun x => by cases l x <;> rfl

@[local fun_prop]
private theorem bitsFindIdx_pt {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List Bool} {p : γ → Bool → Bool}
    (hl : ComputableInPolyTime l encIn encBits)
    (hp : ComputableInPolyTime (fun q : γ × Bool => p q.1 q.2) (encProd encIn encBool) encBool) :
    ComputableInPolyTime (fun x => (l x).findIdx (p x)) encIn encUnary :=
  findIdxWithInput (bitsToList.comp hl) hp

@[local fun_prop]
private theorem listGetElem?_unary_dyn {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} {idx fallback : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encUnary))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hfb : ComputableInPolyTime fallback encIn encUnary) :
    ComputableInPolyTime (fun x => (xs x)[idx x]?.getD (fallback x)) encIn encUnary :=
  (ComputableInPolyTime.getElem? hxs hidx).optionGetDWithInput hfb

private theorem computableInPolyTime_insertCap3 :
    ComputableInPolyTime (fun p : List ℕ × ℕ => insertCap3 p.1 p.2)
      (encProd (encList encNat) encNat) (encList encNat) := by
  unfold insertCap3 insertCap
  fun_prop

private theorem length_encList_unionCap3_le (a b : List ℕ) :
    (encList encNat (unionCap3 a b)).length ≤
      (encList encNat a).length + (encList encNat b).length := by
  unfold unionCap3 unionCap
  induction b generalizing a with
  | nil => simp
  | cons y ys ih =>
    have h1 : (encList encNat (insertCap 3 a y)).length ≤
        (encList encNat a).length + (2 * (encNat y).length + 1) := by
      unfold insertCap
      split_ifs
      · omega
      · enc_len [encList_append, List.append_nil]
      · omega
    have h2 := ih (insertCap 3 a y)
    enc_len [encList_cons, List.foldl_cons] at *

@[local fun_prop]
private theorem computableInPolyTime_unionCap3 :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => unionCap3 p.1 p.2)
      (encProd (encList encNat) (encList encNat)) (encList encNat) := by
  unfold unionCap3 unionCap
  refine foldl' (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    (snd _ _) (fst _ _) computableInPolyTime_insertCap3
    (B := fun p => (encProd (encList encNat) (encList encNat) p).length)
    (PolyBounded.of_forall_le 1 1 fun p => by
      simp only [pow_one, one_mul]
      omega)
    fun p i _ => ?_
  have h1 := length_encList_unionCap3_le p.1 (p.2.take i)
  have h2 : (encList encNat (p.2.take i)).length ≤ (encList encNat p.2).length := by
    have hsplit : p.2 = p.2.take i ++ p.2.drop i := (List.take_append_drop i p.2).symm
    have hlen_app : (encList encNat p.2).length =
        (encList encNat (p.2.take i)).length + (encList encNat (p.2.drop i)).length := by
      conv_lhs => rw [hsplit]
      rw [encList_append, List.length_append]
    omega
  unfold unionCap3 unionCap at h1
  enc_len at *

@[local fun_prop]
private theorem computableInPolyTime_coneStep :
    ComputableInPolyTime
      (fun p : List (List ℕ) × (Boolean.Op × List ℕ) =>
        p.2.2.foldl (fun acc w => unionCap3 acc (p.1.getD w [])) [])
      (encProd (encList (encList encNat)) encGate) (encList encNat) := by
  refine foldlWith (par := Prod.fst) (encP := encList (encList encNat))
    (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    (step := fun tbl acc w => unionCap3 acc (tbl.getD w []))
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun p => (p.2.2.length + 1) * (encList (encList encNat) p.1).length)
    (by
      refine PolyBounded.of_forall_le 1 2 fun p => ?_
      rcases p with ⟨tbl, ⟨op, ws⟩⟩
      have h1 : (encList (encList encNat) tbl).length ≤
          (encProd (encList (encList encNat)) encGate (tbl, (op, ws))).length :=
        length_le_encProd_left _ _ (tbl, (op, ws))
      have h2 : ws.length ≤ (encList encNat ws).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) ws
      have h3 : (encList encNat ws).length ≤
          (encProd (encList (encList encNat)) encGate (tbl, (op, ws))).length := by
        enc_len [encGate]
      nlinarith)
    fun p i _ => ?_
  rcases p with ⟨tbl, ⟨op, ws⟩⟩
  have hfold_le : ∀ (us : List ℕ) (acc : List ℕ),
      (encList encNat (us.foldl (fun a w => unionCap3 a (tbl.getD w [])) acc)).length ≤
        (encList encNat acc).length + us.length * (encList (encList encNat) tbl).length := by
    intro us
    induction us with
    | nil =>
      intro acc
      simp
    | cons w us ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hle_elem : (encList encNat (tbl.getD w [])).length ≤
          (encList (encList encNat) tbl).length := by
        by_cases hw : w < tbl.length
        · rw [List.getD_eq_getElem _ _ hw]
          exact SizedListEncoding.length_elem_le (encA := encList encNat)
            (encL := encList (encList encNat)) tbl _ (List.getElem_mem hw)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw)]
          simp
      have h1 := length_encList_unionCap3_le acc (tbl.getD w [])
      have h2 := ih (unionCap3 acc (tbl.getD w []))
      nlinarith
  have hres := hfold_le (ws.take i) []
  have htake : (ws.take i).length ≤ ws.length := by simp
  simp only [encList_nil, List.length_nil, zero_add] at hres
  nlinarith

private theorem computableInPolyTime_coneInputs :
    ComputableInPolyTime (fun d : RangeAvoidanceData => coneInputs d.inputLen d.code.1)
      encRangeAvoidanceData (encList (encList encNat)) := by
  refine foldl' (encA := encGate) (encB := encList (encList encNat)) (encL := encList encGate)
    (by polytime) (by polytime) (by polytime)
    (B := fun d => (2 * (encRangeAvoidanceData d).length + 1) *
      (2 * (3 * (2 * (encRangeAvoidanceData d).length + 1)) + 1))
    (by
      refine PolyBounded.of_forall_le 24 2 fun d => by
        set L := (encRangeAvoidanceData d).length
        nlinarith)
    fun d i _ => ?_
  change (encList (encList encNat) (coneInputs d.inputLen (d.code.1.take i))).length ≤ _
  obtain ⟨hlen_c, hprops_c⟩ := coneInputs_basic d.inputLen (d.code.1.take i)
  have hL_n := d.inputLen_le_length_enc
  have hL_g := d.gates_length_le_length_enc
  have hbound_elem : ∀ c ∈ coneInputs d.inputLen (d.code.1.take i),
      (encList encNat c).length ≤ 3 * (2 * (encRangeAvoidanceData d).length + 1) := by
    intro c hc
    obtain ⟨-, hclen, hclt⟩ := hprops_c c hc
    have hle := length_encList_le encNat c (b := (encRangeAvoidanceData d).length) fun u hu =>
      (length_encNat_le_self u).trans ((hclt u hu).le.trans hL_n)
    nlinarith
  have htot := length_encList_le (encList encNat)
    (coneInputs d.inputLen (d.code.1.take i))
    (b := 3 * (2 * (encRangeAvoidanceData d).length + 1)) hbound_elem
  have hlen_le : (coneInputs d.inputLen (d.code.1.take i)).length ≤
      2 * (encRangeAvoidanceData d).length + 1 := by
    have := List.length_take_le i d.code.1
    omega
  exact htot.trans (Nat.mul_le_mul_right _ hlen_le)

@[local fun_prop]
private theorem computableInPolyTime_mkTwoAssign {α : Type} {enc : α ↪ List Bool}
    {n u v : α → ℕ} {bu bv : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat)
    (hbu : ComputableInPolyTime bu enc encBool)
    (hbv : ComputableInPolyTime bv enc encBool) :
    ComputableInPolyTime (fun a => mkTwoAssign (n a) (u a) (v a) (bu a) (bv a)) enc encBits := by
  polytime [mkTwoAssign]

@[local fun_prop]
private theorem computableInPolyTime_extractQuadEq {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {gates : α → List (Boolean.Op × List ℕ)} {cone : α → List ℕ} {outWire : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hgates : ComputableInPolyTime gates enc (encList encGate))
    (hcone : ComputableInPolyTime cone enc (encList encNat))
    (ho : ComputableInPolyTime outWire enc encNat) :
    ComputableInPolyTime
      (fun a => extractQuadEq (n a) (gates a) (cone a) (outWire a)) enc encQuadEq := by
  polytime [extractQuadEq]

@[local fun_prop]
private theorem computableInPolyTime_quadSubst {α : Type} {enc : α ↪ List Bool}
    {idx : α → ℕ} {val : α → Bool} {q : α → QuadEq}
    (hidx : ComputableInPolyTime idx enc encNat)
    (hval : ComputableInPolyTime val enc encBool)
    (hq : ComputableInPolyTime q enc encQuadEq) :
    ComputableInPolyTime (fun a => (q a).substVar (idx a) (val a)) enc encQuadEq := by
  polytime [QuadEq.substVar]

@[local fun_prop]
private theorem computableInPolyTime_findQuadOut :
    ComputableInPolyTime findQuadOut encLockState encUnary := by
  polytime [findQuadOut]

private theorem computableInPolyTime_lockStep :
    ComputableInPolyTime lockStep encLockState encLockState := by
  polytime [lockStep]

@[local fun_prop]
private theorem computableInPolyTime_augClear :
    ComputableInPolyTime (fun p : AugRow × AugRow => augClear p.1 p.2)
      (encProd encAugRow encAugRow) encAugRow := by
  unfold augClear
  fun_prop

private theorem computableInPolyTime_augStep :
    ComputableInPolyTime augStep (encList encAugRow) (encList encAugRow) := by
  have hpIdx : ComputableInPolyTime
      (fun R : List AugRow => R.findIdx fun e => (!e.used) && e.coeffs.headD false)
      (encList encAugRow) encUnary := by polytime
  unfold augStep
  exact ite_decide (unary_lt.comp (hpIdx.prod (length_list encAugRow))) (by polytime) (by polytime)

@[local fun_prop]
private theorem computableInPolyTime_xorDot {α : Type} {enc : α ↪ List Bool}
    {u v : α → List Bool} (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc (encList encBool)) :
    ComputableInPolyTime (fun a => xorDot (u a) (v a)) enc encBool := by
  have heq : ∀ p : List Bool × List Bool,
      xorDot p.1 p.2 = (p.1.zipWith (fun a b => a && b) p.2).foldl xor false := by
    rintro ⟨v, w⟩
    have hfold : ∀ (l : List Bool) (init : Bool),
        l.foldl xor init = xor init (l.foldl xor false) := by
      intro l
      induction l with
      | nil =>
        intro init
        simp
      | cons a as ih =>
        intro init
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor init a), ih a]
        generalize as.foldl xor false = r
        cases init <;> cases a <;> cases r <;> decide
    induction v generalizing w with
    | nil => simp [xorDot]
    | cons a as ih =>
      cases w with
      | nil => simp [xorDot]
      | cons b bs =>
        simp only [xorDot, List.zipWith_cons_cons, List.foldl_cons, Bool.false_xor]
        rw [hfold _ (a && b), ← ih bs]
  have hzip : ComputableInPolyTime (fun a => (u a).zipWith (· && ·) (v a)) enc encBits := by
    polytime
  exact (bitsFoldlWithInput xor hzip (const false)).of_enc_eq fun a =>
    congrArg encBool (heq (u a, v a))

@[local fun_prop]
private theorem computableInPolyTime_buildAffineMatrix {α : Type} {enc : α ↪ List Bool}
    {eqs : α → List QuadEq} {vars outs : α → List ℕ}
    (heqs : ComputableInPolyTime eqs enc (encList encQuadEq))
    (hvars : ComputableInPolyTime vars enc (encList encUnary))
    (houts : ComputableInPolyTime outs enc (encList encUnary)) :
    ComputableInPolyTime (fun a => buildAffineMatrix (eqs a) (vars a) (outs a))
      enc (encList encBits) := by
  polytime [buildAffineMatrix]

@[local fun_prop]
private theorem computableInPolyTime_lockFinalState :
    ComputableInPolyTime lockFinalState encRangeAvoidanceData encLockState := by
  have heqs0 : ComputableInPolyTime initQuadEqs encRangeAvoidanceData (encList encQuadEq) := by
    have _ : ComputableInPolyTime
        (fun p : RangeAvoidanceData × ℕ => coneInputs p.1.inputLen p.1.code.1)
        (encProd encRangeAvoidanceData encUnary) (encList (encList encNat)) :=
      computableInPolyTime_coneInputs.comp' (by polytime)
    polytime [initQuadEqs]
  exact iterate_of_bounded_growth (by polytime) (by polytime) computableInPolyTime_lockStep
    (growth := 0) fun st => by simpa using (length_encLockState_lockStep st).le

@[local fun_prop]
private theorem computableInPolyTime_findLinDep {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {A : α → List (List Bool)}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hA : ComputableInPolyTime A enc (encList encBits)) :
    ComputableInPolyTime (fun a => findLinDep (m a) (n a) (A a)) enc encBits := by
  have hinitAug : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => initAugRows p.1 p.2)
      (encProd encUnary (encList encBits)) (encList encAugRow) := by
    polytime [initAugRows]
  have hfinal : ComputableInPolyTime
      (fun a => augStep^[m a] (initAugRows (n a) (A a))) enc (encList encAugRow) :=
    iterate_of_bounded_growth hm (hinitAug.comp (hn.prod hA)) computableInPolyTime_augStep
      (growth := 0) fun R => by simpa using length_encList_encAugRow_step_le R
  have h : ∀ R : α → List AugRow, ComputableInPolyTime R enc (encList encAugRow) →
      ComputableInPolyTime (fun a => ((R a).getD ((R a).findIdx fun row => !row.used)
        ⟨[], [], true⟩).comb) enc encBits := fun _ _ => by polytime
  exact h _ hfinal

/-- `solveTwoLocal` is computable in polynomial time on native multi-tape Turing machines without
any oracle. -/
theorem computableInPolyTime_solveTwoLocal :
    ComputableInPolyTime solveTwoLocal encRangeAvoidanceData encBits := by
  unfold solveTwoLocal
  exact listToBits.comp (by polytime)

end PolyTime

/-- **Guruswami–Lyu–Wang (`NC⁰₂-Avoid ∈ FP`)** [GuruswamiLyuWang2022]: there is a deterministic
polynomial-time algorithm (no oracle) solving Range Avoidance on every admitted 2-local
`RangeAvoidanceInstance`. -/
theorem exists_twoLocal_avoid_computableInPolyTime :
    ∃ f : RangeAvoidanceInstance → List Bool,
      ComputableInPolyTime f encRangeAvoidance encBits ∧
      ∀ a : RangeAvoidanceInstance, a.val.IsKLocal 2 → RangeAvoidance a (f a) :=
  ⟨fun a => solveTwoLocal a.val,
    computableInPolyTime_solveTwoLocal.comp computableInPolyTime_RangeAvoidanceInstance_val,
    fun a h2 => solveTwoLocal_rangeAvoidance a h2⟩

end Cslib.Complexity
