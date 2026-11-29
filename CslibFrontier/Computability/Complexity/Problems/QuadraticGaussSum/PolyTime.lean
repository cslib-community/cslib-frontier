/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Problems.QuadraticGaussSum.Algorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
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

private theorem computableInPolyTime_z4Add :
    ComputableInPolyTime (fun p : (Bool × Bool) × (Bool × Bool) ↦ z4Add p.1 p.2)
      (encPair encZ4 encZ4) encZ4 := by
  unfold z4Add; fun_prop

private theorem computableInPolyTime_z4Mul :
    ComputableInPolyTime (fun p : (Bool × Bool) × (Bool × Bool) ↦ z4Mul p.1 p.2)
      (encPair encZ4 encZ4) encZ4 := by
  unfold z4Mul; fun_prop

private theorem length_encZ4 (z : Bool × Bool) : (encZ4 z).length = 4 := by
  rcases z with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem length_encZ4List_le (l : List (Bool × Bool)) :
    (encZ4List l).length ≤ 9 * l.length + 1 := by
  induction l with
  | nil => enc_len [encZ4List]
  | cons a l ih =>
    have ha := length_encZ4 a
    enc_len [encZ4List] at *

private theorem length_le_encZ4List (l : List (Bool × Bool)) :
    l.length ≤ (encZ4List l).length := by
  induction l with
  | nil => simp
  | cons a l ih => enc_len [encZ4List] at *

private theorem length_encBoolMat_le (m : List (List Bool)) (w : ℕ)
    (hw : ∀ r ∈ m, r.length ≤ w) :
    (encBoolMat m).length ≤ m.length * (2 * w + 1) + 1 := by
  induction m with
  | nil => enc_len [encBoolMat]
  | cons r rs ih =>
    have hr : r.length ≤ w := hw r (List.mem_cons_self ..)
    have hrs := ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
    have hmul : (rs.length + 1) * (2 * w + 1) = rs.length * (2 * w + 1) + (2 * w + 1) := by ring
    enc_len [encBoolMat] at *

private theorem length_encSystem_le (F : XORSAT.Dense.System) (w : ℕ)
    (hw : ∀ r ∈ F, r.coeffs.length ≤ w) :
    (XORSAT.Dense.encSystem F).length ≤ F.length * (4 * w + 5) + 1 := by
  induction F with
  | nil => enc_len [XORSAT.Dense.encSystem]
  | cons r rs ih =>
    have hr : r.coeffs.length ≤ w := hw r (List.mem_cons_self ..)
    have hrs := ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
    have hmul : (rs.length + 1) * (4 * w + 5) = rs.length * (4 * w + 5) + (4 * w + 5) := by ring
    enc_len [XORSAT.Dense.encSystem, XORSAT.Dense.encRow_apply] at *

private theorem length_le_encBoolMat (m : List (List Bool)) :
    m.length ≤ (encBoolMat m).length := by
  induction m with
  | nil => simp
  | cons _ _ ih => enc_len [encBoolMat] at *

private theorem row_length_le_encBoolMat {m : List (List Bool)} {r : List Bool} (hr : r ∈ m) :
    r.length ≤ (encBoolMat m).length := by
  induction m with
  | nil => simp at hr
  | cons a m ih =>
    rcases List.mem_cons.mp hr with rfl | hmem
    · enc_len [encBoolMat]
    · have := ih hmem; enc_len [encBoolMat] at *

private theorem length_le_encSystem (F : XORSAT.Dense.System) :
    F.length ≤ (XORSAT.Dense.encSystem F).length := by
  induction F with
  | nil => simp
  | cons _ _ ih => enc_len [XORSAT.Dense.encSystem] at *

private theorem row_length_le_encSystem {F : XORSAT.Dense.System} {r : XORSAT.Dense.Row}
    (hr : r ∈ F) : r.coeffs.length ≤ (XORSAT.Dense.encSystem F).length := by
  induction F with
  | nil => simp at hr
  | cons a F ih =>
    rcases List.mem_cons.mp hr with rfl | hmem
    · enc_len [XORSAT.Dense.encSystem, XORSAT.Dense.encRow_apply]
    · have := ih hmem; enc_len [XORSAT.Dense.encSystem] at *

private theorem computableInPolyTime_unary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ min p.1 p.2) (encPair encUnary encUnary) encUnary :=
  (ComputableInPolyTime.unary_sub.comp
    ((ComputableInPolyTime.fst encUnary encUnary).prod
      (ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.fst encUnary encUnary).prod
          (ComputableInPolyTime.snd encUnary encUnary))))).of_enc_eq fun p ↦ by
    dsimp only [Function.comp_apply]
    exact congrArg encUnary (by omega)

private theorem computableInPolyTime_row_coeffs :
    ComputableInPolyTime XORSAT.Dense.Row.coeffs XORSAT.Dense.encRow encBits :=
  (ComputableInPolyTime.fst encBits encBool).comp
    (ComputableInPolyTime.of_eq (f := fun r : XORSAT.Dense.Row ↦ (r.coeffs, r.rhs))
      (encIn := XORSAT.Dense.encRow) (encOut := encPair encBits encBool)
      fun r ↦ by simp [XORSAT.Dense.encRow_apply])

private theorem computableInPolyTime_row_rhs :
    ComputableInPolyTime XORSAT.Dense.Row.rhs XORSAT.Dense.encRow encBool :=
  (ComputableInPolyTime.snd encBits encBool).comp
    (ComputableInPolyTime.of_eq (f := fun r : XORSAT.Dense.Row ↦ (r.coeffs, r.rhs))
      (encIn := XORSAT.Dense.encRow) (encOut := encPair encBits encBool)
      fun r ↦ by simp [XORSAT.Dense.encRow_apply])

private theorem computableInPolyTime_row_mk :
    ComputableInPolyTime (fun p : List Bool × Bool ↦ (⟨p.1, p.2⟩ : XORSAT.Dense.Row))
      (encPair encBits encBool) XORSAT.Dense.encRow :=
  ComputableInPolyTime.of_eq fun p ↦ by simp [XORSAT.Dense.encRow_apply]

private theorem computableInPolyTime_clear :
    ComputableInPolyTime (fun p : XORSAT.Dense.Row × XORSAT.Dense.Row ↦ XORSAT.Dense.clear p.1 p.2)
      (encPair XORSAT.Dense.encRow XORSAT.Dense.encRow) XORSAT.Dense.encRow := by
  have hp1c := computableInPolyTime_row_coeffs.comp
    (ComputableInPolyTime.fst XORSAT.Dense.encRow XORSAT.Dense.encRow)
  have hp2c := computableInPolyTime_row_coeffs.comp
    (ComputableInPolyTime.snd XORSAT.Dense.encRow XORSAT.Dense.encRow)
  have hp1r := computableInPolyTime_row_rhs.comp
    (ComputableInPolyTime.fst XORSAT.Dense.encRow XORSAT.Dense.encRow)
  have hp2r := computableInPolyTime_row_rhs.comp
    (ComputableInPolyTime.snd XORSAT.Dense.encRow XORSAT.Dense.encRow)
  have hcond : ComputableInPolyTime
      (fun p : XORSAT.Dense.Row × XORSAT.Dense.Row ↦ p.2.coeffs.headD false)
      (encPair XORSAT.Dense.encRow XORSAT.Dense.encRow) encBool :=
    (ComputableInPolyTime.headD false).comp hp2c
  have ht1 := ComputableInPolyTime.bitsTail.comp hp1c
  have ht2 := ComputableInPolyTime.bitsTail.comp hp2c
  have hzip : ComputableInPolyTime (fun p : List Bool × List Bool ↦ List.zipWith xor p.1 p.2)
      (encPair encBits encBits) encBits := by fun_prop
  have hxor : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 ^^ p.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hbr1 := computableInPolyTime_row_mk.comp
    ((hzip.comp (ht2.prod ht1)).prod (hxor.comp (hp2r.prod hp1r)))
  have hbr2 := computableInPolyTime_row_mk.comp (ht2.prod hp2r)
  exact (ComputableInPolyTime.ite' hcond hbr1 hbr2).of_enc_eq fun p ↦ by
    unfold XORSAT.Dense.clear; rfl

private theorem computableInPolyTime_gaussStep :
    ComputableInPolyTime gaussStep encGaussState encGaussState := by
  -- Helper: zipWith on `List (Bool × Bool)` and `List (List Bool)` using `zipIdx` + `getD`.
  have hzipZ4 : ComputableInPolyTime
      (fun p : List (Bool × Bool) × List (Bool × Bool) ↦ List.zipWith z4Add p.1 p.2)
      (encPair encZ4List encZ4List) encZ4List := by
    have hz : ComputableInPolyTime
        (fun p : List (Bool × Bool) × List (Bool × Bool) ↦
          (List.range (min p.1.length p.2.length)).map fun i ↦
            z4Add (p.1.getD i (false, false)) (p.2.getD i (false, false)))
        (encPair encZ4List encZ4List) encZ4List :=
      ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp
          (computableInPolyTime_unary_min.comp
            (((ComputableInPolyTime.length_list encZ4).comp (by fun_prop)).prod
              ((ComputableInPolyTime.length_list encZ4).comp (by fun_prop)))))
        (computableInPolyTime_z4Add.comp
          ((ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (false, false)).prod
            (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (false, false))))
    exact hz.of_enc_eq fun p ↦ by
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp only [List.length_zipWith, lt_min_iff] at hi1
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hi1.1, List.getD_eq_getElem _ _ hi1.2]
  have hzipBool : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦ List.zipWith xor p.1 p.2)
      (encPair encBits encBits) encBits := by
    fun_prop
  have hzipMat : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) ↦ List.zipWith (List.zipWith xor) p.1 p.2)
      (encPair encBoolMat encBoolMat) encBoolMat := by
    have hz : ComputableInPolyTime
        (fun p : List (List Bool) × List (List Bool) ↦
          (List.range (min p.1.length p.2.length)).map fun i ↦
            List.zipWith xor (p.1.getD i []) (p.2.getD i []))
        (encPair encBoolMat encBoolMat) encBoolMat :=
      ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp
          (computableInPolyTime_unary_min.comp
            (((ComputableInPolyTime.length_list encBits).comp (by fun_prop)).prod
              ((ComputableInPolyTime.length_list encBits).comp (by fun_prop)))))
        (hzipBool.comp
          ((ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []).prod
            (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) [])))
    exact hz.of_enc_eq fun p ↦ by
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp only [List.length_zipWith, lt_min_iff] at hi1
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hi1.1, List.getD_eq_getElem _ _ hi1.2]
  have houter : ComputableInPolyTime
      (fun p : (Bool × List Bool) × List Bool ↦
        p.1.2.map fun a ↦ p.2.map fun b ↦ p.1.1 && a && b)
      (encPair (encPair encBool encBits) encBits) encBoolMat := by
    have hrow : ComputableInPolyTime
        (fun q : (Bool × List Bool) × Bool ↦
          q.1.2.map fun b ↦ q.1.1 && q.2 && b)
        (encPair (encPair encBool encBits) encBool) encBits := by
      have hq11 : ComputableInPolyTime (fun q : (Bool × List Bool) × Bool ↦ q.1.1)
          (encPair (encPair encBool encBits) encBool) encBool :=
        (ComputableInPolyTime.fst encBool encBits).comp
          (ComputableInPolyTime.fst (encPair encBool encBits) encBool)
      have hq12 : ComputableInPolyTime (fun q : (Bool × List Bool) × Bool ↦ q.1.2)
          (encPair (encPair encBool encBits) encBool) encBits :=
        (ComputableInPolyTime.snd encBool encBits).comp
          (ComputableInPolyTime.fst (encPair encBool encBits) encBool)
      have hq2 : ComputableInPolyTime (fun q : (Bool × List Bool) × Bool ↦ q.2)
          (encPair (encPair encBool encBits) encBool) encBool :=
        ComputableInPolyTime.snd (encPair encBool encBits) encBool
      have hflag := ComputableInPolyTime.bool_and' hq11 hq2
      have hzero : ComputableInPolyTime (fun q : (Bool × List Bool) × Bool ↦
          List.replicate q.1.2.length false)
          (encPair (encPair encBool encBits) encBool) encBits :=
        (ComputableInPolyTime.bitsReplicate false).comp
          ((ComputableInPolyTime.length_list encBool).comp
            (ComputableInPolyTime.bitsToList.comp hq12))
      exact (ComputableInPolyTime.ite' hflag hq12 hzero).of_enc_eq fun q ↦ by
        congr 1
        rcases q with ⟨⟨a, bs⟩, b⟩
        cases a <;> cases b <;>
          refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    have hp11 : ComputableInPolyTime (fun p : (Bool × List Bool) × List Bool ↦ p.1.1)
        (encPair (encPair encBool encBits) encBits) encBool :=
      (ComputableInPolyTime.fst encBool encBits).comp
        (ComputableInPolyTime.fst (encPair encBool encBits) encBits)
    have hp12 : ComputableInPolyTime (fun p : (Bool × List Bool) × List Bool ↦ p.1.2)
        (encPair (encPair encBool encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encBool encBits).comp
        (ComputableInPolyTime.fst (encPair encBool encBits) encBits)
    have hp2 : ComputableInPolyTime (fun p : (Bool × List Bool) × List Bool ↦ p.2)
        (encPair (encPair encBool encBits) encBits) encBits :=
      ComputableInPolyTime.snd (encPair encBool encBits) encBits
    exact (ComputableInPolyTime.mapWith hrow (hp11.prod hp2)
      (ComputableInPolyTime.bitsToList.comp hp12)).of_enc_eq fun _ ↦ rfl
  have hmapZ4 : ComputableInPolyTime
      (fun p : (Bool × Bool) × List Bool ↦
        p.2.map fun b ↦ if b then p.1 else (false, false))
      (encPair encZ4 encBits) encZ4List :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encZ4 encBool)
        (ComputableInPolyTime.fst encZ4 encBool)
        (ComputableInPolyTime.const (false, false)))
      (ComputableInPolyTime.fst encZ4 encBits)
      (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd encZ4 encBits))
  have hzipDiag : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦ List.zipWith (fun a b ↦ (false, a && b)) p.1 p.2)
      (encPair encBits encBits) encZ4List := by
    have hand : ComputableInPolyTime (fun p : List Bool × List Bool ↦ List.zipWith and p.1 p.2)
        (encPair encBits encBits) encBits := by fun_prop
    exact (hmapZ4.comp ((ComputableInPolyTime.const (false, true)).prod hand)).of_enc_eq fun p ↦ by
      congr 1
      rcases p with ⟨u, v⟩
      induction u generalizing v with
      | nil => cases v <;> rfl
      | cons a u ih =>
        cases v with
        | nil => rfl
        | cons b v =>
          simp only [List.zipWith_cons_cons, ih v]
          congr 1; cases a <;> cases b <;> rfl
  -- Now assemble `gaussStep` branches cleanly!
  have hrows : ComputableInPolyTime GaussState.rows encGaussState XORSAT.Dense.encSystem := by
    fun_prop
  have hfind : ComputableInPolyTime
      (fun st : GaussState ↦ st.rows.find? fun r ↦ r.coeffs.headD false)
      encGaussState (encOption XORSAT.Dense.encRow) :=
    ComputableInPolyTime.findWith
      ((ComputableInPolyTime.headD false).comp
        (computableInPolyTime_row_coeffs.comp
          (ComputableInPolyTime.snd encBool XORSAT.Dense.encRow)))
      (ComputableInPolyTime.const false) hrows
  have hhasPivot : ComputableInPolyTime
      (fun st : GaussState ↦ (st.rows.find? fun r ↦ r.coeffs.headD false).isSome)
      encGaussState encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' hfind
        (ComputableInPolyTime.const (encOut := encOption XORSAT.Dense.encRow) none))).of_enc_eq
      fun st ↦ by
      dsimp only [Function.comp_apply]
      cases st.rows.find? fun r ↦ r.coeffs.headD false <;> rfl
  have hpiv : ComputableInPolyTime
      (fun st : GaussState ↦ (st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩)
      encGaussState XORSAT.Dense.encRow :=
    (ComputableInPolyTime.optionGetD XORSAT.Dense.encRow).comp
      (hfind.prod (ComputableInPolyTime.const (⟨[], false⟩ : XORSAT.Dense.Row)))
  have hc0 : ComputableInPolyTime (fun st : GaussState ↦ st.lin.headD (false, false))
      encGaussState encZ4 :=
    (ComputableInPolyTime.headD (false, false)).comp (by fun_prop)
  have hq0 : ComputableInPolyTime (fun st : GaussState ↦ (st.qmat.headD []).tail)
      encGaussState encBits :=
    ComputableInPolyTime.bitsTail.comp ((ComputableInPolyTime.headD []).comp (by fun_prop))
  have hlinRest : ComputableInPolyTime (fun st : GaussState ↦ st.lin.tail)
      encGaussState encZ4List := by
    have := ComputableInPolyTime.listTail encZ4
    exact this.comp (by fun_prop)
  have hqmatRest : ComputableInPolyTime (fun st : GaussState ↦ st.qmat.tail.map List.tail)
      encGaussState encBoolMat :=
    (ComputableInPolyTime.map ComputableInPolyTime.bitsTail).comp
      ((ComputableInPolyTime.listTail encBits).comp (by fun_prop))
  have hrowsPiv : ComputableInPolyTime
      (fun st : GaussState ↦
        st.rows.map (XORSAT.Dense.clear
          ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩)))
      encGaussState XORSAT.Dense.encSystem :=
    ComputableInPolyTime.mapWith computableInPolyTime_clear hpiv hrows
  have hpt : ComputableInPolyTime
      (fun st : GaussState ↦
        ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail)
      encGaussState encBits :=
    ComputableInPolyTime.bitsTail.comp (computableInPolyTime_row_coeffs.comp hpiv)
  have hr0 : ComputableInPolyTime
      (fun st : GaussState ↦
        ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs)
      encGaussState encBool :=
    computableInPolyTime_row_rhs.comp hpiv
  have hphasePiv : ComputableInPolyTime
      (fun st : GaussState ↦
        z4Add st.phase (if ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs
          then st.lin.headD (false, false) else (false, false)))
      encGaussState encZ4 :=
    computableInPolyTime_z4Add.comp
      ((by fun_prop : ComputableInPolyTime GaussState.phase encGaussState encZ4).prod
        (ComputableInPolyTime.ite' hr0 hc0 (ComputableInPolyTime.const (false, false))))
  have hlinPiv : ComputableInPolyTime
      (fun st : GaussState ↦
        let c0 := st.lin.headD (false, false)
        let q0 := (st.qmat.headD []).tail
        let p := (st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩
        let cLin := z4Mul c0 (if p.rhs then (true, true) else (true, false))
        List.zipWith z4Add
          (List.zipWith z4Add st.lin.tail (p.coeffs.tail.map fun b ↦ if b then cLin else (false,
            false)))
          (List.zipWith z4Add (q0.map fun b ↦ (false, p.rhs && b))
            (List.zipWith (fun a b ↦ (false, a && b)) p.coeffs.tail q0)))
      encGaussState encZ4List := by
    have hcLin : ComputableInPolyTime
        (fun st : GaussState ↦
          z4Mul (st.lin.headD (false, false))
            (if ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs
              then (true, true) else (true, false)))
        encGaussState encZ4 :=
      computableInPolyTime_z4Mul.comp
        (hc0.prod (ComputableInPolyTime.ite' hr0
          (ComputableInPolyTime.const (true, true)) (ComputableInPolyTime.const (true, false))))
    have h1 := hmapZ4.comp (hcLin.prod hpt)
    have h2 : ComputableInPolyTime
        (fun st : GaussState ↦
          (st.qmat.headD []).tail.map fun b ↦
            (false, ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs && b))
        encGaussState encZ4List :=
      (hmapZ4.comp
        ((ComputableInPolyTime.ite' hr0 (ComputableInPolyTime.const (false, true))
          (ComputableInPolyTime.const (false, false))).prod hq0)).of_enc_eq fun st ↦ by
        dsimp only [Function.comp_apply]
        congr 1; refine List.map_congr_left fun b _ ↦ ?_
        cases ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).rhs <;>
          cases b <;> rfl
    have h3 := hzipDiag.comp (hpt.prod hq0)
    exact hzipZ4.comp ((hzipZ4.comp (hlinRest.prod h1)).prod (hzipZ4.comp (h2.prod h3)))
  have hqmatPiv : ComputableInPolyTime
      (fun st : GaussState ↦
        let c0 := st.lin.headD (false, false)
        let q0 := (st.qmat.headD []).tail
        let pt := ((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail
        List.zipWith (List.zipWith xor)
          (List.zipWith (List.zipWith xor) (st.qmat.tail.map List.tail)
            (pt.map fun a ↦ pt.map fun b ↦ c0.1 && a && b))
          (List.zipWith (List.zipWith xor)
            (pt.map fun a ↦ q0.map fun b ↦ a && b)
            (q0.map fun a ↦ pt.map fun b ↦ a && b)))
      encGaussState encBoolMat := by
    have hqP := houter.comp
      ((((ComputableInPolyTime.fst encBool encBool).comp hc0).prod hpt).prod hpt)
    have hqPQ1 : ComputableInPolyTime
        (fun st : GaussState ↦
          (((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail).map
            fun a ↦ (st.qmat.headD []).tail.map fun b ↦ a && b)
        encGaussState encBoolMat :=
      (houter.comp (((ComputableInPolyTime.const true).prod hpt).prod hq0)).of_enc_eq fun st ↦
        congrArg encBoolMat (by dsimp only [Function.comp_apply]; simp)
    have hqPQ2 : ComputableInPolyTime
        (fun st : GaussState ↦
          (st.qmat.headD []).tail.map fun a ↦
            (((st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩).coeffs.tail).map
              fun b ↦ a && b)
        encGaussState encBoolMat :=
      (houter.comp (((ComputableInPolyTime.const true).prod hq0).prod hpt)).of_enc_eq fun st ↦
        congrArg encBoolMat (by dsimp only [Function.comp_apply]; simp)
    exact hzipMat.comp ((hzipMat.comp (hqmatRest.prod hqP)).prod (hzipMat.comp (hqPQ1.prod hqPQ2)))
  have hpivBranch : ComputableInPolyTime
      (fun st : GaussState ↦
        let c0 := st.lin.headD (false, false)
        let q0 := (st.qmat.headD []).tail
        let p := (st.rows.find? fun r ↦ r.coeffs.headD false).getD ⟨[], false⟩
        let cLin := z4Mul c0 (if p.rhs then (true, true) else (true, false))
        (⟨st.rows.map (XORSAT.Dense.clear p),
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
      encGaussState encGaussState :=
    (hrowsPiv.prod (hqmatPiv.prod (hlinPiv.prod (hphasePiv.prod
      ((by fun_prop : ComputableInPolyTime GaussState.cnt2 encGaussState encUnary).prod
        ((by fun_prop : ComputableInPolyTime GaussState.cntPos encGaussState encUnary).prod
          (by fun_prop : ComputableInPolyTime GaussState.cntNeg encGaussState
            encUnary))))))).of_enc_eq fun st ↦ by simp [encGaussState_apply]
  have hbaseRows : ComputableInPolyTime
      (fun st : GaussState ↦ st.rows.map fun r ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row))
      encGaussState XORSAT.Dense.encSystem := by
    have hrowTail : ComputableInPolyTime
        (fun r : XORSAT.Dense.Row ↦ (⟨r.coeffs.tail, r.rhs⟩ : XORSAT.Dense.Row))
        XORSAT.Dense.encRow XORSAT.Dense.encRow :=
      computableInPolyTime_row_mk.comp
        ((ComputableInPolyTime.bitsTail.comp computableInPolyTime_row_coeffs).prod
          computableInPolyTime_row_rhs)
    exact (ComputableInPolyTime.map hrowTail).comp hrows
  have hfreeEven : ComputableInPolyTime
      (fun st : GaussState ↦
        (⟨⟨(st.qmat.headD []).tail, (st.lin.headD (false, false)).2⟩ ::
            (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩),
          st.qmat.tail.map List.tail, st.lin.tail, st.phase,
          st.cnt2 + 1, st.cntPos, st.cntNeg⟩ : GaussState))
      encGaussState encGaussState := by
    have hnewRow : ComputableInPolyTime
        (fun st : GaussState ↦
          (⟨(st.qmat.headD []).tail, (st.lin.headD (false, false)).2⟩ : XORSAT.Dense.Row))
        encGaussState XORSAT.Dense.encRow :=
      (hq0.prod ((ComputableInPolyTime.snd encBool encBool).comp hc0)).of_enc_eq fun st ↦ by
        simp [XORSAT.Dense.encRow_apply]
    have hcons : ComputableInPolyTime
        (fun st : GaussState ↦
          (⟨(st.qmat.headD []).tail, (st.lin.headD (false, false)).2⟩ : XORSAT.Dense.Row) ::
            (st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩))
        encGaussState XORSAT.Dense.encSystem :=
      ComputableInPolyTime.cons' hnewRow hbaseRows
    exact (hcons.prod (hqmatRest.prod (hlinRest.prod
      ((by fun_prop : ComputableInPolyTime GaussState.phase encGaussState encZ4).prod
        ((ComputableInPolyTime.unary_add'
          (by fun_prop : ComputableInPolyTime GaussState.cnt2 encGaussState encUnary)
          (ComputableInPolyTime.const 1)).prod
          ((by fun_prop : ComputableInPolyTime GaussState.cntPos encGaussState encUnary).prod
            (by fun_prop : ComputableInPolyTime GaussState.cntNeg encGaussState
              encUnary))))))).of_enc_eq fun st ↦ by simp [encGaussState_apply]
  have hfreeOdd : ComputableInPolyTime
      (fun st : GaussState ↦
        let c0 := st.lin.headD (false, false)
        let q0 := (st.qmat.headD []).tail
        let lin' := List.zipWith z4Add st.lin.tail
          (q0.map fun b ↦ if b then (true, !c0.2) else (false, false))
        let qmat' := List.zipWith (List.zipWith xor) (st.qmat.tail.map List.tail)
          (q0.map fun a ↦ q0.map fun b ↦ a && b)
        (⟨st.rows.map fun r ↦ ⟨r.coeffs.tail, r.rhs⟩, qmat', lin', st.phase, st.cnt2,
          if !c0.2 then st.cntPos + 1 else st.cntPos,
          if !c0.2 then st.cntNeg else st.cntNeg + 1⟩ : GaussState))
      encGaussState encGaussState := by
    have hc02 : ComputableInPolyTime (fun st : GaussState ↦ !(st.lin.headD (false, false)).2)
        encGaussState encBool :=
      ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd encBool encBool).comp hc0)
    have hlin' := hzipZ4.comp
      (hlinRest.prod (hmapZ4.comp (((ComputableInPolyTime.const true).prod hc02).prod hq0)))
    have hqQ : ComputableInPolyTime
        (fun st : GaussState ↦
          (st.qmat.headD []).tail.map fun a ↦ (st.qmat.headD []).tail.map fun b ↦ a && b)
        encGaussState encBoolMat :=
      (houter.comp (((ComputableInPolyTime.const true).prod hq0).prod hq0)).of_enc_eq fun st ↦
        congrArg encBoolMat (by dsimp only [Function.comp_apply]; simp)
    have hqmat' := hzipMat.comp (hqmatRest.prod hqQ)
    have hcntP := ComputableInPolyTime.ite' hc02
      (ComputableInPolyTime.unary_add'
        (by fun_prop : ComputableInPolyTime GaussState.cntPos encGaussState encUnary)
        (ComputableInPolyTime.const 1))
      (by fun_prop : ComputableInPolyTime GaussState.cntPos encGaussState encUnary)
    have hcntN := ComputableInPolyTime.ite' hc02
      (by fun_prop : ComputableInPolyTime GaussState.cntNeg encGaussState encUnary)
      (ComputableInPolyTime.unary_add'
        (by fun_prop : ComputableInPolyTime GaussState.cntNeg encGaussState encUnary)
        (ComputableInPolyTime.const 1))
    exact (hbaseRows.prod (hqmat'.prod (hlin'.prod
      ((by fun_prop : ComputableInPolyTime GaussState.phase encGaussState encZ4).prod
        ((by fun_prop : ComputableInPolyTime GaussState.cnt2 encGaussState encUnary).prod
          (hcntP.prod hcntN)))))).of_enc_eq fun st ↦ by simp [encGaussState_apply]
  exact (ComputableInPolyTime.ite' hhasPivot hpivBranch
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.fst encBool encBool).comp hc0))
      hfreeEven hfreeOdd)).of_enc_eq fun st ↦ by
    unfold gaussStep
    dsimp only [Function.comp_apply]
    cases h : st.rows.find? fun r ↦ r.coeffs.headD false with
    | some p => simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      congr 1
      by_cases h1 : (st.lin.headD (false, false)).1 = true
      · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (st.lin.headD (false, false)).2 = true
        · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.not_false, ↓reduceIte]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.not_false, ↓reduceIte]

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
      split_ifs
      · refine ⟨by simp; omega, fun r hr ↦ ?_, by simp; omega, fun r hr ↦ ?_, by simp; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · rcases List.mem_cons.mp hr with rfl | hmem
          · exact hq0_le
          · rcases List.mem_map.mp hmem with ⟨r0, hr0, rfl⟩
            have := hrc r0 hr0; simp; omega
        · rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
          have := hqc r0 (List.mem_of_mem_tail hr0); simp; omega
      · refine ⟨by simp; omega, fun r hr ↦ ?_, by simp; omega, fun r hr ↦ ?_, by simp; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
          have := hrc r0 hr0; simp; omega
        · rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
          have hi1 : i < (st.qmat.tail.map List.tail).length := by
            simp only [List.length_zipWith, lt_min_iff] at hi; exact hi.1
          have hmem : (st.qmat.tail.map List.tail)[i]'hi1 ∈ st.qmat.tail.map List.tail :=
            List.getElem_mem hi1
          rcases List.mem_map.mp hmem with ⟨r0, hr0, hr0_eq⟩
          have hr0_le := hqc r0 (List.mem_of_mem_tail hr0)
          simp only [List.getElem_zipWith, List.length_zipWith]
          have : r0.tail.length ≤ maxW q := by simp; omega
          rw [hr0_eq] at this
          exact (Nat.min_le_left _ _).trans this
      · refine ⟨by simp; omega, fun r hr ↦ ?_, by simp; omega, fun r hr ↦ ?_, by simp; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
        · rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
          have := hrc r0 hr0; simp; omega
        · rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
          have hi1 : i < (st.qmat.tail.map List.tail).length := by
            simp only [List.length_zipWith, lt_min_iff] at hi; exact hi.1
          have hmem : (st.qmat.tail.map List.tail)[i]'hi1 ∈ st.qmat.tail.map List.tail :=
            List.getElem_mem hi1
          rcases List.mem_map.mp hmem with ⟨r0, hr0, hr0_eq⟩
          have hr0_le := hqc r0 (List.mem_of_mem_tail hr0)
          simp only [List.getElem_zipWith, List.length_zipWith]
          have : r0.tail.length ≤ maxW q := by simp; omega
          rw [hr0_eq] at this
          exact (Nat.min_le_left _ _).trans this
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
      (length_le_encSystem q.rows).trans (by dsimp only [maxW]; enc_len [encQuadGaussInput_apply])
    have hql_q : q.qmat.length ≤ maxW q :=
      (length_le_encBoolMat q.qmat).trans (by dsimp only [maxW]; enc_len [encQuadGaussInput_apply])
    have hll_q : q.lin.length ≤ maxW q :=
      (length_le_encZ4List q.lin).trans (by dsimp only [maxW]; enc_len [encQuadGaussInput_apply])
    have hs1 : (XORSAT.Dense.encSystem st.rows).length ≤
        (2 * maxW q) * (4 * maxW q + 5) + 1 :=
      (length_encSystem_le st.rows (maxW q) hrc).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    have hs2 : (encBoolMat st.qmat).length ≤ maxW q * (2 * maxW q + 1) + 1 :=
      (length_encBoolMat_le st.qmat (maxW q) hqc).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    have hs3 : (encZ4List st.lin).length ≤ 9 * maxW q + 1 :=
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
      encQuadGaussInput encGaussState :=
    ((by fun_prop : ComputableInPolyTime QuadGaussInput.rows encQuadGaussInput
        XORSAT.Dense.encSystem).prod
      ((by fun_prop : ComputableInPolyTime QuadGaussInput.qmat encQuadGaussInput encBoolMat).prod
        ((by fun_prop : ComputableInPolyTime QuadGaussInput.lin encQuadGaussInput encZ4List).prod
          ((by fun_prop : ComputableInPolyTime QuadGaussInput.phase encQuadGaussInput encZ4).prod
            ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
              ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
                (ComputableInPolyTime.const (encOut := encUnary) 0))))))).of_enc_eq fun q ↦ by
      simp [encGaussState_apply]
  have hloop : ComputableInPolyTime
      (fun q : QuadGaussInput ↦ gaussStep^[q.width] ⟨q.rows, q.qmat, q.lin, q.phase, 0, 0, 0⟩)
      encQuadGaussInput encGaussState :=
    (ComputableInPolyTime.iterate_spec (by fun_prop) hinit computableInPolyTime_gaussStep
      inv hbase hpres hpoly hbound).1
  -- Step 2: `gaussCollapse` is polynomial-time on `(cnt2, cntPos, cntNeg, phase)`.
  have hbit0 : ComputableInPolyTime (fun n : ℕ ↦ n.testBit 0) encUnary encBool := by
    have hnat : ComputableInPolyTime (fun n : ℕ ↦ (encNat n).headD false) encUnary encBool :=
      (ComputableInPolyTime.headD false).comp
        (ComputableInPolyTime.encoding_comp ComputableInPolyTime.unary_to_binary)
    exact hnat.of_enc_eq fun n ↦ by
      congr 1
      have ht : (encNat n).headD false = n.testBit 0 := by
        cases n using Nat.binaryRec with
        | zero => rfl
        | bit b' m =>
          by_cases h : b' = false ∧ m = 0
          · rcases h with ⟨rfl, rfl⟩; rfl
          · simp only [encNat_apply, Nat.bits_append_bit m b' (fun hm ↦ by cases b' <;> simp_all),
              List.headD_cons, Nat.testBit_zero]
            cases b' <;> simp [Nat.bit]
      exact ht.symm
  have hdiv2 : ComputableInPolyTime (fun n : ℕ ↦ n / 2) encUnary encUnary := by
    have hcnt : ComputableInPolyTime
        (fun n : ℕ ↦ ((List.range n).filter fun i ↦ i.testBit 0).length)
        encUnary encUnary :=
      (ComputableInPolyTime.length_list encUnary).comp
        ((ComputableInPolyTime.filter hbit0).comp ComputableInPolyTime.range)
    exact hcnt.of_enc_eq fun n ↦ by
      congr 1
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ← ih, List.filter_cons,
          List.filter_nil]
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
        · have ht : n.testBit 0 = false := by simp [Nat.testBit_zero, hn0]
          simp [ht]; omega
        · have ht : n.testBit 0 = true := by simp [Nat.testBit_zero, hn1]
          simp [ht]; omega
  have hnatZ4 : ComputableInPolyTime natToZ4 encUnary encZ4 :=
    (hbit0.prod (hbit0.comp hdiv2)).of_enc_eq fun n ↦ by
      simp [natToZ4, Nat.testBit_succ]
  have hrot : ComputableInPolyTime (fun p : (Bool × Bool) × (ℤ × ℤ) ↦ rotZ4 p.1 p.2.1 p.2.2)
      (encPair encZ4 (encPair encIntBin encIntBin)) (encPair encIntBin encIntBin) := by
    have hneg1 := ComputableInPolyTime.intBin_neg.comp
      ((ComputableInPolyTime.fst encIntBin encIntBin).comp
        (ComputableInPolyTime.snd encZ4 (encPair encIntBin encIntBin)))
    have hneg2 := ComputableInPolyTime.intBin_neg.comp
      ((ComputableInPolyTime.snd encIntBin encIntBin).comp
        (ComputableInPolyTime.snd encZ4 (encPair encIntBin encIntBin)))
    have ha : ComputableInPolyTime (fun p : (Bool × Bool) × (ℤ × ℤ) ↦ p.2.1)
        (encPair encZ4 (encPair encIntBin encIntBin)) encIntBin := by fun_prop
    have hb : ComputableInPolyTime (fun p : (Bool × Bool) × (ℤ × ℤ) ↦ p.2.2)
        (encPair encZ4 (encPair encIntBin encIntBin)) encIntBin := by fun_prop
    have hp1 : ComputableInPolyTime (fun p : (Bool × Bool) × (ℤ × ℤ) ↦ p.1.1)
        (encPair encZ4 (encPair encIntBin encIntBin)) encBool := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : (Bool × Bool) × (ℤ × ℤ) ↦ p.1.2)
        (encPair encZ4 (encPair encIntBin encIntBin)) encBool := by fun_prop
    exact (ComputableInPolyTime.ite' hp2
      (ComputableInPolyTime.ite' hp1 (hb.prod hneg1) (hneg1.prod hneg2))
      (ComputableInPolyTime.ite' hp1 (hneg2.prod ha) (ha.prod hb))).of_enc_eq fun p ↦ by
      rcases p with ⟨⟨p1, p2⟩, ⟨a, b⟩⟩
      cases p1 <;> cases p2 <;> rfl
  have hcollapse : ComputableInPolyTime
      (fun st : GaussState ↦ gaussCollapse st.cnt2 st.cntPos st.cntNeg st.phase)
      encGaussState encGaussOutput := by
    have hm : ComputableInPolyTime (fun st : GaussState ↦ min st.cntPos st.cntNeg)
        encGaussState encUnary :=
      computableInPolyTime_unary_min.comp
        ((by fun_prop : ComputableInPolyTime GaussState.cntPos encGaussState encUnary).prod
          (by fun_prop : ComputableInPolyTime GaussState.cntNeg encGaussState encUnary))
    have hp : ComputableInPolyTime (fun st : GaussState ↦ st.cntPos - min st.cntPos st.cntNeg)
        encGaussState encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((by fun_prop : ComputableInPolyTime GaussState.cntPos encGaussState encUnary).prod hm)
    have hq : ComputableInPolyTime (fun st : GaussState ↦ st.cntNeg - min st.cntPos st.cntNeg)
        encGaussState encUnary :=
      ComputableInPolyTime.unary_sub.comp
        ((by fun_prop : ComputableInPolyTime GaussState.cntNeg encGaussState encUnary).prod hm)
    have hp_pos : ComputableInPolyTime
        (fun st : GaussState ↦ decide (0 < st.cntPos - min st.cntPos st.cntNeg))
        encGaussState encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.unary_to_binary.comp hp)
    have hhalfP := hdiv2.comp hp
    have hhalfQ := hdiv2.comp hq
    have hremP := hbit0.comp hp
    have hremQ := hbit0.comp hq
    have hphP := computableInPolyTime_z4Add.comp
      ((by fun_prop : ComputableInPolyTime GaussState.phase encGaussState encZ4).prod
        (hnatZ4.comp hhalfP))
    have h3halfQ : ComputableInPolyTime
        (fun st : GaussState ↦ 3 * ((st.cntNeg - min st.cntPos st.cntNeg) / 2))
        encGaussState encUnary :=
      (ComputableInPolyTime.unary_add' hhalfQ
        (ComputableInPolyTime.unary_add' hhalfQ hhalfQ)).of_enc_eq fun st ↦
        congrArg encUnary (by dsimp only [Function.comp_apply]; omega)
    have hphQ := computableInPolyTime_z4Add.comp
      ((by fun_prop : ComputableInPolyTime GaussState.phase encGaussState encZ4).prod
        (hnatZ4.comp h3halfQ))
    have habP := hrot.comp
      (hphP.prod (ComputableInPolyTime.ite' hremP
        (ComputableInPolyTime.const ((1 : ℤ), (1 : ℤ)))
        (ComputableInPolyTime.const ((1 : ℤ), (0 : ℤ)))))
    have habQ := hrot.comp
      (hphQ.prod (ComputableInPolyTime.ite' hremQ
        (ComputableInPolyTime.const ((1 : ℤ), (-1 : ℤ)))
        (ComputableInPolyTime.const ((1 : ℤ), (0 : ℤ)))))
    have heP := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (by fun_prop : ComputableInPolyTime GaussState.cnt2 encGaussState encUnary) hm) hhalfP
    have heQ := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (by fun_prop : ComputableInPolyTime GaussState.cnt2 encGaussState encUnary) hm) hhalfQ
    have houtP : ComputableInPolyTime
        (fun st : GaussState ↦
          let m := min st.cntPos st.cntNeg
          let p := st.cntPos - m
          let ph := z4Add st.phase (natToZ4 (p / 2))
          let ab := rotZ4 ph 1 (if p.testBit 0 then 1 else 0)
          (⟨false, st.cnt2 + m + p / 2, ab.1, ab.2⟩ : GaussOutput))
        encGaussState encGaussOutput :=
      ((ComputableInPolyTime.const (encOut := encBool) false).prod (heP.prod habP)).of_enc_eq
        fun st ↦ by
        simp only [Function.comp_apply, encGaussOutput_apply, encGaussOutputFields]
        by_cases hbit : (st.cntPos - min st.cntPos st.cntNeg).testBit 0 = true <;> simp [hbit]
    have houtQ : ComputableInPolyTime
        (fun st : GaussState ↦
          let m := min st.cntPos st.cntNeg
          let q := st.cntNeg - m
          let ph := z4Add st.phase (natToZ4 (3 * (q / 2)))
          let ab := rotZ4 ph 1 (if q.testBit 0 then -1 else 0)
          (⟨false, st.cnt2 + m + q / 2, ab.1, ab.2⟩ : GaussOutput))
        encGaussState encGaussOutput :=
      ((ComputableInPolyTime.const (encOut := encBool) false).prod (heQ.prod habQ)).of_enc_eq
        fun st ↦ by
        simp only [Function.comp_apply, encGaussOutput_apply, encGaussOutputFields]
        by_cases hbit : (st.cntNeg - min st.cntPos st.cntNeg).testBit 0 = true <;> simp [hbit]
    exact (ComputableInPolyTime.ite' hp_pos houtP houtQ).of_enc_eq fun st ↦ by
      unfold gaussCollapse
      dsimp only
      by_cases hgt : 0 < st.cntPos - min st.cntPos st.cntNeg
      · simp only [gt_iff_lt, hgt, decide_true, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (st.cntPos - min st.cntPos st.cntNeg) with h0 | h1
        · simp [Nat.testBit_zero, h0]
        · simp [Nat.testBit_zero, h1]
      · simp only [gt_iff_lt, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (st.cntNeg - min st.cntPos st.cntNeg) with h0 | h1
        · simp [Nat.testBit_zero, h0]
        · simp [Nat.testBit_zero, h1]
  have hallOk : ComputableInPolyTime (fun st : GaussState ↦ st.rows.all fun r ↦ !r.rhs)
      encGaussState encBool := by
    have hrhs : ComputableInPolyTime (fun r : XORSAT.Dense.Row ↦ r.rhs)
        XORSAT.Dense.encRow encBool :=
      ((ComputableInPolyTime.snd encBits encBool).comp
        (ComputableInPolyTime.of_eq (f := fun r : XORSAT.Dense.Row ↦ (r.coeffs, r.rhs))
          (encIn := XORSAT.Dense.encRow) (encOut := encPair encBits encBool)
          fun r ↦ by simp [XORSAT.Dense.encRow_apply]))
    have htest : ComputableInPolyTime (fun p : Bool × XORSAT.Dense.Row ↦ !p.2.rhs)
        (encPair encBool XORSAT.Dense.encRow) encBool :=
      ComputableInPolyTime.bool_not.comp
        (hrhs.comp (ComputableInPolyTime.snd encBool XORSAT.Dense.encRow))
    exact ComputableInPolyTime.allWith htest (ComputableInPolyTime.const false) (by fun_prop)
  exact (ComputableInPolyTime.ite' hallOk hcollapse
    (ComputableInPolyTime.const ⟨true, 0, 0, 0⟩)).comp hloop

end Cslib.Complexity.QuadraticGaussSum
