/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Problems.QuadraticGaussSum.Algorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic

/-!
# Native `MultiTapeTM` Polynomial-Time Certificate for Quadratic Gauss Sums

Certifies that `solveQuadGauss` is computable in native deterministic polynomial time
(`Turing.MultiTapeTM.ComputableInPolyTime`) on multi-tape Turing machines via bounded iteration
over the dense `𝔽₂`-affine elimination state.

## Main results

* `computableInPolyTime_solveQuadGauss`: native polynomial-time certificate for `solveQuadGauss`.
-/

public section

namespace Cslib.Complexity.QuadraticGaussSum

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### Native `MultiTapeTM` Polynomial-Time Certificate for `solveQuadGauss` -/

private theorem computableInPolyTime_z4Add {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool × Bool}
    (hf : ComputableInPolyTime f enc encZ4) (hg : ComputableInPolyTime g enc encZ4) :
    ComputableInPolyTime (fun x ↦ z4Add (f x) (g x)) enc encZ4 := by
  polytime [z4Add]

private theorem computableInPolyTime_z4Mul {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool × Bool}
    (hf : ComputableInPolyTime f enc encZ4) (hg : ComputableInPolyTime g enc encZ4) :
    ComputableInPolyTime (fun x ↦ z4Mul (f x) (g x)) enc encZ4 := by
  polytime [z4Mul]

private theorem computableInPolyTime_natToZ4 {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ natToZ4 (f x)) enc encZ4 := by
  polytime [natToZ4]

private theorem computableInPolyTime_rotZ4 {α : Type} {enc : α ↪ List Bool}
    {ph : α → Bool × Bool} {a b : α → ℤ}
    (hph : ComputableInPolyTime ph enc encZ4)
    (ha : ComputableInPolyTime a enc encIntBin) (hb : ComputableInPolyTime b enc encIntBin) :
    ComputableInPolyTime (fun x ↦ rotZ4 (ph x) (a x) (b x)) enc (encPair encIntBin encIntBin) := by
  have heq (p : Bool × Bool) (u v : ℤ) :
      rotZ4 p u v = if p.2 then if p.1 then (v, -u) else (-u, -v)
        else if p.1 then (-v, u) else (u, v) := by
    rcases p with ⟨p1, p2⟩; cases p1 <;> cases p2 <;> rfl
  simp only [heq]
  polytime

private theorem computableInPolyTime_zipWith {δ α β γ : Type}
    {encD : δ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β → γ} {g : δ → List α} {h : δ → List β}
    (hg : ComputableInPolyTime g encD (encList encA))
    (hh : ComputableInPolyTime h encD (encList encB))
    (hf : ComputableInPolyTime (fun p : α × β ↦ f p.1 p.2) (encPair encA encB) encC) :
    ComputableInPolyTime (fun x ↦ List.zipWith f (g x) (h x)) encD (encList encC) :=
  (((ComputableInPolyTime.map hf).comp (ComputableInPolyTime.zip encA encB)).comp
    (hg.prod hh)).of_enc_eq fun _ ↦ by
    congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private theorem computableInPolyTime_zipWithBits {δ γ : Type}
    {encD : δ ↪ List Bool} {encC : γ ↪ List Bool}
    {f : Bool → Bool → γ} {g h : δ → List Bool}
    (hg : ComputableInPolyTime g encD encBits)
    (hh : ComputableInPolyTime h encD encBits)
    (hf : ComputableInPolyTime (fun p : Bool × Bool ↦ f p.1 p.2) (encPair encBool encBool) encC) :
    ComputableInPolyTime (fun x ↦ List.zipWith f (g x) (h x)) encD (encList encC) :=
  computableInPolyTime_zipWith
    (ComputableInPolyTime.bitsToList.comp hg) (ComputableInPolyTime.bitsToList.comp hh) hf

private theorem computableInPolyTime_mapBits {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List Bool} {f : α → Bool → β}
    (hl : ComputableInPolyTime l encA encBits)
    (hf : ComputableInPolyTime (fun p : α × Bool ↦ f p.1 p.2) (encPair encA encBool) encB) :
    ComputableInPolyTime (fun x ↦ (l x).map (f x)) encA (encList encB) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.bitsToList.comp hl) hf

private theorem computableInPolyTime_mapBitsToBits {α : Type}
    {encA : α ↪ List Bool} {l : α → List Bool} {f : α → Bool → Bool}
    (hl : ComputableInPolyTime l encA encBits)
    (hf : ComputableInPolyTime (fun p : α × Bool ↦ f p.1 p.2) (encPair encA encBool) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).map (f x)) encA encBits :=
  ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.bitsToList.comp hl) hf

attribute [local fun_prop] XORSAT.Dense.encRow_coeffs_polyTime
  XORSAT.Dense.encRow_rhs_polyTime XORSAT.Dense.encRow_mk_polyTime
  computableInPolyTime_z4Add computableInPolyTime_z4Mul
  computableInPolyTime_natToZ4 computableInPolyTime_rotZ4
  computableInPolyTime_zipWith
  computableInPolyTime_mapBits computableInPolyTime_mapBitsToBits

private theorem length_encZ4 (z : Bool × Bool) : (encZ4 z).length = 4 := by
  rcases z with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem length_encZ4List_le (l : List (Bool × Bool)) :
    (encZ4List l).length ≤ 9 * l.length := by
  have h := length_encList_le encZ4 l (b := 4) fun a _ ↦ (length_encZ4 a).le
  simpa [encZ4List, Nat.mul_comm] using h

private theorem length_encBoolMat_le (m : List (List Bool)) (w : ℕ)
    (hw : ∀ r ∈ m, r.length ≤ w) :
    (encBoolMat m).length ≤ m.length * (2 * w + 1) :=
  length_encList_le encBits m (b := w) fun r hr ↦ by simpa [encBits_apply] using hw r hr

private theorem length_encSystem_le (F : XORSAT.Dense.System) (w : ℕ)
    (hw : ∀ r ∈ F, r.coeffs.length ≤ w) :
    (XORSAT.Dense.encSystem F).length ≤ F.length * (4 * w + 5) := by
  have h := length_encList_le XORSAT.Dense.encRow F (b := 2 * w + 2) fun r hr ↦ by
    have := hw r hr; enc_len [XORSAT.Dense.encRow_apply]
  simpa [XORSAT.Dense.encSystem, show 2 * (2 * w + 2) + 1 = 4 * w + 5 by omega] using h

private theorem row_length_le_encBoolMat {m : List (List Bool)} {r : List Bool} (hr : r ∈ m) :
    r.length ≤ (encBoolMat m).length := by
  simpa [encBoolMat, encBits_apply] using SizedListEncoding.length_elem_le (encA := encBits)
      (encL := encList encBits) m r hr

private theorem row_length_le_encSystem {F : XORSAT.Dense.System} {r : XORSAT.Dense.Row}
    (hr : r ∈ F) : r.coeffs.length ≤ (XORSAT.Dense.encSystem F).length := by
  have h := SizedListEncoding.length_elem_le (encA := XORSAT.Dense.encRow)
      (encL := encList XORSAT.Dense.encRow) F r hr
  have hrow : r.coeffs.length ≤ (XORSAT.Dense.encRow r).length := by
    enc_len [XORSAT.Dense.encRow_apply]
  exact hrow.trans h

private theorem computableInPolyTime_gaussStep :
    ComputableInPolyTime gaussStep encGaussState encGaussState := by
  have hfind : ComputableInPolyTime
      (fun st : GaussState ↦ st.rows.find? fun r ↦ r.coeffs.headD false)
      encGaussState (encOption XORSAT.Dense.encRow) := by fun_prop
  have hpiv : ComputableInPolyTime
      (fun st : GaussState ↦ (st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩)
      encGaussState XORSAT.Dense.encRow := by fun_prop
  have hhasPivot : ComputableInPolyTime
      (fun st : GaussState ↦ (st.rows.find? fun r ↦ r.coeffs.headD false).isSome)
      encGaussState encBool := by fun_prop
  have hpt : ComputableInPolyTime
      (fun st : GaussState ↦
        ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail)
      encGaussState encBits := by fun_prop
  have hr0 : ComputableInPolyTime
      (fun st : GaussState ↦
        ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs)
      encGaussState encBool := by fun_prop
  have hc0 : ComputableInPolyTime (fun st : GaussState ↦ st.lin.headD (false, false))
      encGaussState encZ4 := by fun_prop
  have hq0 : ComputableInPolyTime (fun st : GaussState ↦ (st.qmat.headD []).tail)
      encGaussState encBits := by fun_prop
  have hlinRest : ComputableInPolyTime (fun st : GaussState ↦ st.lin.tail)
      encGaussState encZ4List := by fun_prop
  have hqmatRest : ComputableInPolyTime (fun st : GaussState ↦ st.qmat.tail.map List.tail)
      encGaussState encBoolMat := by fun_prop
  have hrowsPiv : ComputableInPolyTime
      (fun st : GaussState ↦
        st.rows.map fun r ↦
          XORSAT.Dense.clear ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩) r)
      encGaussState XORSAT.Dense.encSystem :=
    ComputableInPolyTime.mapWith XORSAT.Dense.clear_polyTime hpiv (by polytime)
  have hpivBranch : ComputableInPolyTime
      (fun st : GaussState ↦
        let c0 := st.lin.headD (false, false)
        let q0 := (st.qmat.headD []).tail
        let p := (st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩
        let cLin := z4Mul c0 (if p.rhs then (true, true) else (true, false))
        (⟨st.rows.map fun r ↦ XORSAT.Dense.clear p r,
          List.zipWith (List.zipWith xor)
            (List.zipWith (List.zipWith xor) (st.qmat.tail.map List.tail)
              (p.coeffs.tail.map fun a ↦ p.coeffs.tail.map fun b ↦ c0.1 && a && b))
            (List.zipWith (List.zipWith xor)
              (p.coeffs.tail.map fun a ↦ q0.map fun b ↦ a && b)
              (q0.map fun a ↦ p.coeffs.tail.map fun b ↦ a && b)),
          List.zipWith z4Add
            (List.zipWith z4Add st.lin.tail
              (p.coeffs.tail.map fun b ↦ if b then cLin else (false, false)))
            (List.zipWith z4Add (q0.map fun b ↦ (false, p.rhs && b))
              (List.zipWith (fun a b ↦ (false, a && b)) p.coeffs.tail q0)),
          z4Add st.phase (if p.rhs then c0 else (false, false)),
          st.cnt2, st.cntPos, st.cntNeg⟩ : GaussState))
      encGaussState encGaussState := by
    have hqP : ComputableInPolyTime
        (fun st : GaussState ↦
          let pt := ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail
          pt.map fun a ↦ pt.map fun b ↦ (st.lin.headD (false, false)).1 && a && b)
        encGaussState encBoolMat :=
      computableInPolyTime_mapBits hpt
        (computableInPolyTime_mapBitsToBits (hpt.comp (by fun_prop)) (by fun_prop))
    have hqPQ1 : ComputableInPolyTime
        (fun st : GaussState ↦
          let pt := ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail
          pt.map fun a ↦ (st.qmat.headD []).tail.map fun b ↦ a && b)
        encGaussState encBoolMat :=
      computableInPolyTime_mapBits hpt
        (computableInPolyTime_mapBitsToBits (hq0.comp (by fun_prop)) (by fun_prop))
    have hqPQ2 : ComputableInPolyTime
        (fun st : GaussState ↦
          let pt := ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail
          (st.qmat.headD []).tail.map fun a ↦ pt.map fun b ↦ a && b)
        encGaussState encBoolMat :=
      computableInPolyTime_mapBits hq0
        (computableInPolyTime_mapBitsToBits (hpt.comp (by fun_prop)) (by fun_prop))
    have hlinP : ComputableInPolyTime
        (fun st : GaussState ↦
          let p := (st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩
          let cLin := z4Mul (st.lin.headD (false, false))
            (if p.rhs then (true, true) else (true, false))
          p.coeffs.tail.map fun b ↦ if b then cLin else (false, false))
        encGaussState encZ4List :=
      computableInPolyTime_mapBits hpt (by fun_prop)
    have hlinQ : ComputableInPolyTime
        (fun st : GaussState ↦
          (st.qmat.headD []).tail.map fun b ↦
            (false, ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs && b))
        encGaussState encZ4List :=
      computableInPolyTime_mapBits hq0 (by fun_prop)
    have hdiag : ComputableInPolyTime
        (fun st : GaussState ↦
          List.zipWith (fun a b ↦ (false, a && b))
            ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail
            (st.qmat.headD []).tail)
        encGaussState encZ4List :=
      computableInPolyTime_zipWithBits hpt hq0 (by fun_prop)
    exact encGaussState_mk_polyTime hrowsPiv
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hfreeBranch : ComputableInPolyTime
      (fun st : GaussState ↦
        let c0 := st.lin.headD (false, false)
        let q0 := (st.qmat.headD []).tail
        let baseRows := st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row)
        if !c0.1 then
          (⟨⟨q0, c0.2⟩ :: baseRows, st.qmat.tail.map List.tail, st.lin.tail, st.phase,
            st.cnt2 + 1, st.cntPos, st.cntNeg⟩ : GaussState)
        else
          let lin' := List.zipWith z4Add st.lin.tail
            (q0.map fun b ↦ if b then (true, !c0.2) else (false, false))
          let qmat' := List.zipWith (List.zipWith xor) (st.qmat.tail.map List.tail)
            (q0.map fun a ↦ q0.map fun b ↦ a && b)
          if !c0.2 then
            ⟨baseRows, qmat', lin', st.phase, st.cnt2, st.cntPos + 1, st.cntNeg⟩
          else
            ⟨baseRows, qmat', lin', st.phase, st.cnt2, st.cntPos, st.cntNeg + 1⟩)
      encGaussState encGaussState := by
    have hbaseRows : ComputableInPolyTime
        (fun st : GaussState ↦ st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row))
        encGaussState XORSAT.Dense.encSystem := by fun_prop
    have hqQ : ComputableInPolyTime
        (fun st : GaussState ↦
          (st.qmat.headD []).tail.map fun a ↦ (st.qmat.headD []).tail.map fun b ↦ a && b)
        encGaussState encBoolMat :=
      computableInPolyTime_mapBits hq0
        (computableInPolyTime_mapBitsToBits (hq0.comp (by fun_prop)) (by fun_prop))
    have hlinQ : ComputableInPolyTime
        (fun st : GaussState ↦
          (st.qmat.headD []).tail.map fun b ↦
            if b then (true, !(st.lin.headD (false, false)).2) else (false, false))
        encGaussState encZ4List :=
      computableInPolyTime_mapBits hq0 (by fun_prop)
    have hqmat' : ComputableInPolyTime
        (fun st : GaussState ↦
          List.zipWith (List.zipWith xor) (st.qmat.tail.map List.tail)
            ((st.qmat.headD []).tail.map fun a ↦ (st.qmat.headD []).tail.map fun b ↦ a && b))
        encGaussState encBoolMat := by fun_prop
    have hlin' : ComputableInPolyTime
        (fun st : GaussState ↦
          List.zipWith z4Add st.lin.tail
            ((st.qmat.headD []).tail.map fun b ↦
              if b then (true, !(st.lin.headD (false, false)).2) else (false, false)))
        encGaussState encZ4List := by fun_prop
    exact ComputableInPolyTime.ite' (by fun_prop)
      (encGaussState_mk_polyTime (by fun_prop) hqmatRest hlinRest
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.ite' (by fun_prop)
        (encGaussState_mk_polyTime hbaseRows hqmat' hlin'
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (encGaussState_mk_polyTime hbaseRows hqmat' hlin'
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
  exact (ComputableInPolyTime.ite' hhasPivot hpivBranch hfreeBranch).of_enc_eq fun st ↦ by
    unfold gaussStep
    cases st.rows.find? fun r ↦ r.coeffs.headD false <;> rfl

private theorem computableInPolyTime_post :
    ComputableInPolyTime
      (fun st : GaussState ↦
        if st.rows.all fun r ↦ !r.rhs then
          gaussCollapse st.cnt2 st.cntPos st.cntNeg st.phase
        else ⟨true, 0, 0, 0⟩)
      encGaussState encGaussOutput := by
  have hcollapse : ComputableInPolyTime
      (fun st : GaussState ↦ gaussCollapse st.cnt2 st.cntPos st.cntNeg st.phase)
      encGaussState encGaussOutput := by
    unfold gaussCollapse; fun_prop
  fun_prop

/-- Native polynomial-time certificate for `solveQuadGauss`. -/
theorem computableInPolyTime_solveQuadGauss :
    ComputableInPolyTime solveQuadGauss encQuadGaussInput encGaussOutput := by
  -- Step 1: Bound `gaussStep^[q.width]` via `iterate_spec` on a width/row-count/counter invariant.
  let maxW (q : QuadGaussInput) : ℕ :=
    (encQuadGaussInput q).length
  let inv (q : QuadGaussInput) (t : ℕ) (st : GaussState) : Prop :=
    st.rows.length ≤ q.rows.length + t ∧
    (∀ r ∈ st.rows, r.coeffs.length ≤ maxW q) ∧
    st.qmat.length ≤ q.qmat.length ∧
    (∀ r ∈ st.qmat, r.length ≤ maxW q) ∧
    st.lin.length ≤ q.lin.length ∧
    st.cnt2 ≤ t ∧ st.cntPos ≤ t ∧ st.cntNeg ≤ t
  have hbase : ∀ q : QuadGaussInput, inv q 0 ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩ := by
    intro q
    have hsys : (XORSAT.Dense.encSystem q.rows).length ≤ maxW q := by
      dsimp only [maxW]; enc_len [encQuadGaussInput_apply]
    have hmat : (encBoolMat q.qmat).length ≤ maxW q := by
      dsimp only [maxW]; enc_len [encQuadGaussInput_apply]
    refine ⟨by simp, fun r hr ↦ (row_length_le_encSystem hr).trans hsys, le_rfl,
      fun r hr ↦ (row_length_le_encBoolMat hr).trans hmat, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hpres : ∀ q t st, t < q.width → inv q t st → inv q (t + 1) (gaussStep st) := by
    intro q t st _ ⟨hrl, hrc, hql, hqc, hll, hc2, hcp, hcn⟩
    have hq0_le : (st.qmat.headD []).tail.length ≤ maxW q := by
      cases hq : st.qmat with
      | nil => simp
      | cons r rs =>
        have hr := hqc r (by rw [hq]; exact List.mem_cons_self ..)
        simp; omega
    unfold gaussStep; dsimp only
    cases hfind : st.rows.find? fun r ↦ r.coeffs.headD false with
    | some p =>
      refine ⟨by simp; omega, fun r hr ↦ ?_, by simp; omega, fun r hr ↦ ?_, by simp; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        exact (XORSAT.Dense.length_clear_le p r0).trans (hrc r0 hr0)
      · rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
        have hi1 : i < (st.qmat.tail.map List.tail).length := by
          simp only [List.length_zipWith, lt_min_iff] at hi; exact hi.1.1
        have hmem : (st.qmat.tail.map List.tail)[i]'hi1 ∈ st.qmat.tail.map List.tail :=
          List.getElem_mem hi1
        rcases List.mem_map.mp hmem with ⟨r0, hr0, hr0_eq⟩
        have hr0_le := hqc r0 (List.mem_of_mem_tail hr0)
        simp only [List.getElem_zipWith, List.length_zipWith]
        have : r0.tail.length ≤ maxW q := by simp; omega
        rw [hr0_eq] at this
        exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans this)
    | none =>
      have hzip_le : ∀ (B : List (List Bool)) (r : List Bool),
          r ∈ List.zipWith (List.zipWith xor) (st.qmat.tail.map List.tail) B →
          r.length ≤ maxW q := by
        intro B r hr
        rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
        have hi1 : i < (st.qmat.tail.map List.tail).length := by
          simp only [List.length_zipWith, lt_min_iff] at hi; exact hi.1
        rcases List.mem_map.mp (List.getElem_mem hi1) with ⟨r0, hr0, hr0_eq⟩
        have hr0_le := hqc r0 (List.mem_of_mem_tail hr0)
        simp only [List.getElem_zipWith, List.length_zipWith]
        have : r0.tail.length ≤ maxW q := by simp; omega
        rw [hr0_eq] at this
        exact (Nat.min_le_left _ _).trans this
      split_ifs
      · refine ⟨by simp; omega, fun r hr ↦ ?_, by simp; omega, fun r hr ↦ ?_, by simp; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · rcases List.mem_cons.mp hr with rfl | hmem
          · exact hq0_le
          · rcases List.mem_map.mp hmem with ⟨r0, hr0, rfl⟩
            have := hrc r0 hr0; simp; omega
        · rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
          have := hqc r0 (List.mem_of_mem_tail hr0); simp; omega
      all_goals
        refine ⟨by simp; omega, fun r hr ↦ ?_, by simp; omega, fun r hr ↦ hzip_le _ r hr,
          by simp; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
        have := hrc r0 hr0; simp; omega
  let sizeFn (q : QuadGaussInput) : ℕ :=
    20 * (maxW q) ^ 2 + 120 * maxW q + 60
  have hpoly : PolyBounded (fun q ↦ (encQuadGaussInput q).length) sizeFn := by
    refine PolyBounded.of_forall_le 200 2 fun q ↦ ?_
    dsimp only [sizeFn, maxW]
    nlinarith
  have hbound : ∀ q t st, t ≤ q.width → inv q t st → (encGaussState st).length ≤ sizeFn q := by
    intro q t st ht ⟨hrl, hrc, hql, hqc, hll, hc2, hcp, hcn⟩
    have hw_le : q.width ≤ maxW q := by
      have : (encUnary q.width).length ≤ maxW q := by
        dsimp only [maxW]; enc_len [encQuadGaussInput_apply]
      simpa only [encUnary_apply, List.length_replicate] using this
    have hrl_q : q.rows.length ≤ maxW q :=
      (length_le_length_encList XORSAT.Dense.encRow q.rows).trans (by
        dsimp only [maxW]
        enc_len [encQuadGaussInput_apply, encBoolMat, encZ4List, XORSAT.Dense.encSystem])
    have hql_q : q.qmat.length ≤ maxW q :=
      (length_le_length_encList encBits q.qmat).trans (by
        dsimp only [maxW]
        enc_len [encQuadGaussInput_apply, encBoolMat, encZ4List, XORSAT.Dense.encSystem])
    have hll_q : q.lin.length ≤ maxW q :=
      (length_le_length_encList encZ4 q.lin).trans (by
        dsimp only [maxW]
        enc_len [encQuadGaussInput_apply, encBoolMat, encZ4List, XORSAT.Dense.encSystem])
    have hs1 : (XORSAT.Dense.encSystem st.rows).length ≤ (2 * maxW q) * (4 * maxW q + 5) :=
      (length_encSystem_le st.rows (maxW q) hrc).trans (Nat.mul_le_mul_right _ (by omega))
    have hs2 : (encBoolMat st.qmat).length ≤ maxW q * (2 * maxW q + 1) :=
      (length_encBoolMat_le st.qmat (maxW q) hqc).trans (Nat.mul_le_mul_right _ (by omega))
    have hs3 : (encZ4List st.lin).length ≤ 9 * maxW q :=
      (length_encZ4List_le st.lin).trans (by omega)
    have hs4 : (encZ4 st.phase).length = 4 := length_encZ4 st.phase
    have hs5 : (encUnary st.cnt2).length ≤ maxW q := by
      simp only [encUnary_apply, List.length_replicate]; omega
    have hs6 : (encUnary st.cntPos).length ≤ maxW q := by
      simp only [encUnary_apply, List.length_replicate]; omega
    have hs7 : (encUnary st.cntNeg).length ≤ maxW q := by
      simp only [encUnary_apply, List.length_replicate]; omega
    have henc : (encGaussState st).length ≤
        2 * (XORSAT.Dense.encSystem st.rows).length + 1 +
        (2 * (encBoolMat st.qmat).length + 1 +
          (2 * (encZ4List st.lin).length + 1 +
            (2 * (encZ4 st.phase).length + 1 +
              (2 * (encUnary st.cnt2).length + 1 +
                (2 * (encUnary st.cntPos).length + 1 + (encUnary st.cntNeg).length))))) := by
      enc_len [encGaussState_apply]
    dsimp only [sizeFn]
    nlinarith
  have hinit : ComputableInPolyTime
      (fun q : QuadGaussInput ↦ (⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩ : GaussState))
      encQuadGaussInput encGaussState := by fun_prop
  have hloop : ComputableInPolyTime
      (fun q : QuadGaussInput ↦ gaussStep^[q.width] ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩)
      encQuadGaussInput encGaussState :=
    (ComputableInPolyTime.iterate_spec (by fun_prop) hinit computableInPolyTime_gaussStep
      inv hbase hpres hpoly hbound).1
  exact computableInPolyTime_post.comp hloop

end Cslib.Complexity.QuadraticGaussSum
