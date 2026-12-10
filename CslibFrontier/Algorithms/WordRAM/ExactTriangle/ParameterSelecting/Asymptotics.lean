/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.ParameterSelecting.Prefix
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.DyadicCost
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Callee
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.ParameterSelecting.SourceBounds
import Mathlib.Data.List.OfFn

/-!
# Matrix-function interface, host callee, and strict-subcubic time bound

Adapts the parameter-selecting Exact Triangle solver to mathematical matrix-function inputs
(`exec_matrices`), discharges the `ThreeSum.Host.Callee 633` contract (`callee`) with uniform
original-scalar time allowance (`callerTime`), and proves the uniform strict-subcubic bound
`O_κ(n^(3 - 33/20000))` on `callee.time` (`exists_time_subcubic_bound`).

The threshold is chosen before all original weight bounds, matrices, layout, and physical width;
below the threshold, `callee` uses the real exhaustive branch. The repeated ordinary 3SUM host
calls and the tuned 1.9992 endpoint are in `ThreeSum.Decision.exists_one9992_runs`.

## Main definitions

* `ParameterSelecting.callerTime`: content-, layout-, and physical-width-independent time allowance.
* `ParameterSelecting.callee`: concrete `ThreeSum.Host.Callee 633` instance for `program`.

## Main results

* `ParameterSelecting.exec_matrices`: complete native matrix-function caller execution.
* `ParameterSelecting.timeBound_le_callerTime`, `ParameterSelecting.runs_input_uniform`: uniform
  original-scalar time bound for both host calls and initialized runs.
* `ParameterSelecting.exists_time_subcubic_bound`: uniform strict-subcubic bound on `callee.time`
  for polynomial original weights.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle

private def rowList {n : ℕ} (A : Fin n → Fin n → ℤ) : List ℤ :=
  List.ofFn fun q : Fin (n * n) => A (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

private theorem rowList_length {n : ℕ} (A : Fin n → Fin n → ℤ) :
    (rowList A).length = n * n := List.length_ofFn

private theorem rowList_get {n q : ℕ} (A : Fin n → Fin n → ℤ) (hq : q < n * n) :
    (rowList A).getD q 0 =
      A (finProdFinEquiv.symm (⟨q, hq⟩ : Fin (n * n))).1
        (finProdFinEquiv.symm (⟨q, hq⟩ : Fin (n * n))).2 := by
  rw [List.getD_eq_getElem _ _ (by simpa only [rowList_length] using hq)]
  simp only [rowList, List.getElem_ofFn]

private theorem rowList_pair {n : ℕ} (A : Fin n → Fin n → ℤ) (i j : Fin n) :
    (rowList A).getD (pairIndex (i, j)) 0 = A i j := by
  rw [rowList_get A (pairIndex_lt (i, j))]
  have eqidx : (⟨pairIndex (i, j), pairIndex_lt (i, j)⟩ : Fin (n * n)) = finProdFinEquiv (i, j) :=
    Fin.ext (pairIndex_eq_val_finProdFinEquiv (i, j))
  simp only [eqidx, Equiv.symm_apply_apply]

private theorem rowList_append_getD_left {n q : ℕ} (A : Fin n → Fin n → ℤ) (tl : List ℤ)
    (hq : q < n * n) : (rowList A ++ tl).getD q 0 = (rowList A).getD q 0 :=
  List.getD_append _ _ _ _ (by simpa only [rowList_length] using hq)

private theorem rowList_append_getD_right {n q : ℕ} (A : Fin n → Fin n → ℤ) (tl : List ℤ) :
    (rowList A ++ tl).getD (n * n + q) 0 = tl.getD q 0 := by
  rw [List.getD_append_right _ _ _ _ (by simp only [rowList_length]; omega)]
  simp only [rowList_length, Nat.add_sub_cancel_left]

private theorem getD_block_pair {n : ℕ} {values : List ℤ} {M : Fin n → Fin n → ℤ}
    (idx : ℕ → ℕ) (hget : ∀ q < n * n, values.getD (idx q) 0 = (rowList M).getD q 0) :
    (fun i j : Fin n => values.getD (idx (pairIndex (i, j))) 0) = M := by
  funext i j
  rw [hget _ (pairIndex_lt (i, j)), rowList_pair]

/-- Complete native matrix-function caller, using exactly the original host ABI. The
derived list and reference memory index an actual charge, never algorithm arguments. -/
theorem exec_matrices {W n F ap bp cp b : ℕ} (x : Data 640)
    (A B C : Fin n → Fin n → ℤ)
    (xn : x.regs Reg.side = n) (xF : x.regs Reg.bound = F)
    (xap : x.regs Reg.ab = ap) (xbp : x.regs Reg.bc = bp)
    (xcp : x.regs Reg.ac = cp) (xb : x.regs Reg.free = b)
    (hab : ap + n * n ≤ b) (hbc : bp + n * n ≤ b) (hac : cp + n * n ≤ b)
    (vab : ∀ i j, x.mem (ap + i.val * n + j.val) = Signed.encode (A i j))
    (vbc : ∀ i j, x.mem (bp + i.val * n + j.val) = Signed.encode (B i j))
    (vac : ∀ i j, x.mem (cp + i.val * n + j.val) = Signed.encode (C i j))
    (hA : ∀ i j, |A i j| ≤ F) (hB : ∀ i j, |B i j| ≤ F) (hC : ∀ i j, |C i j| ≤ F)
    (hW : 123357 * Nat.clog 2 (b + F + n + 2) ≤ W) :
    ∃ (values : List ℤ) (p : ℕ) (mem : ℕ → ℕ) (y : Data 640),
      values.length = 3 * (n * n) ∧ (∀ z ∈ values, z.natAbs ≤ F) ∧
      (∀ i j, values.getD (pairIndex (i, j)) 0 = A i j) ∧
      (∀ i j, values.getD (n * n + pairIndex (i, j)) 0 = B i j) ∧
      (∀ i j, values.getD (2 * (n * n) + pairIndex (i, j)) 0 = C i j) ∧
      ExecWithin W program x y (timeBound n p values mem) ∧
      (y.regs Reg.result = 0 ∨ y.regs Reg.result = 1) ∧
      (y.regs Reg.result = 1 ↔ HasZeroTriangle A B C) ∧
      (0 < ParameterChoice.blocks n → IsSelectedPrime A B C (ParameterChoice.window n) p) ∧
      (¬0 < ParameterChoice.blocks n → p = 0) ∧
      (∀ q, q < b ∨ workspaceEnd n b values ≤ q → y.mem q = x.mem q) ∧
      y.regs Reg.side = n ∧ y.regs Reg.bound = F ∧ y.regs Reg.ab = ap ∧
      y.regs Reg.bc = bp ∧ y.regs Reg.ac = cp ∧ y.regs Reg.free = b := by
  let values := rowList A ++ (rowList B ++ rowList C)
  have hlen : values.length = 3 * (n * n) := by
    simp only [values, List.length_append, rowList_length]; omega
  have bounded (M : Fin n → Fin n → ℤ) (hM : ∀ i j, |M i j| ≤ F) :
      ∀ z ∈ rowList M, z.natAbs ≤ F := by
    intro z hz
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hz
    exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le (hM _ _))
  have hv : ∀ z ∈ values, z.natAbs ≤ F := fun z hz => (List.mem_append.mp hz).elim
    (bounded A hA z) fun h => (List.mem_append.mp h).elim (bounded B hB z) (bounded C hC z)
  have getA (q : ℕ) (hq : q < n * n) : values.getD q 0 = (rowList A).getD q 0 :=
    rowList_append_getD_left A _ hq
  have getB (q : ℕ) (hq : q < n * n) :
      values.getD (n * n + q) 0 = (rowList B).getD q 0 :=
    (rowList_append_getD_right A _).trans (rowList_append_getD_left B _ hq)
  have getC (q : ℕ) (_ : q < n * n) :
      values.getD (2 * (n * n) + q) 0 = (rowList C).getD q 0 := by
    dsimp only [values]
    rw [two_mul, Nat.add_assoc, rowList_append_getD_right, rowList_append_getD_right]
  have word (M : Fin n → Fin n → ℤ) (a : ℕ)
      (read : ∀ i j, x.mem (a + i.val * n + j.val) = Signed.encode (M i j))
      (q : ℕ) (hq : q < n * n) : x.mem (a + q) = Signed.encode ((rowList M).getD q 0) := by
    have h := read (finProdFinEquiv.symm (⟨q, hq⟩ : Fin (n * n))).1
      (finProdFinEquiv.symm (⟨q, hq⟩ : Fin (n * n))).2
    rwa [Nat.add_assoc, ← pairIndex, pairIndex_eq_val_finProdFinEquiv,
      finProdFinEquiv.apply_symm_apply, ← rowList_get M hq] at h
  obtain ⟨p, mem, y, he, hf, hiff, hp, hz, frame, yn, yf, ya, yb, yc, yfree⟩ :=
    exec_at values hlen hv x xn xF xap xbp xcp xb hab hbc hac
      (fun q hq => by rw [getA q hq]; exact word A ap vab q hq)
      (fun q hq => by rw [getB q hq]; exact word B bp vbc q hq)
      (fun q hq => by rw [getC q hq]; exact word C cp vac q hq)
      ((executionWidth_le_host_log values hlen hv (by omega) (by omega) (by omega)).trans hW)
  have matrixA := getD_block_pair (fun q => q) getA
  have matrixB := getD_block_pair (n * n + ·) getB
  have matrixC := getD_block_pair (2 * (n * n) + ·) getC
  simp only [matrixA, matrixB, matrixC] at hiff hp
  exact ⟨values, p, mem, y, hlen, hv, congrFun₂ matrixA, congrFun₂ matrixB, congrFun₂ matrixC,
    he, hf, hiff, hp, hz, frame, yn, yf, ya, yb, yc, yfree⟩

/-- Content-, layout- and physical-width-independent allowance for the real native program.
Both branches conservatively include the initialized header and halt, even for host calls. -/
@[expose] noncomputable def callerTime (n F : ℕ) : ℕ :=
  if 0 < ParameterChoice.blocks n then CallableFixedPrime.dyadicTime n F
  else DyadicParameters.timeBound n + 39 * (n * (n * n)) + 49

/-- The actual selected-prime ledger is bounded by the original-scalar natural allowance.
The prime condition is a postcondition of real selection, not an algorithm argument. -/
theorem timeBound_le_callerTime {n F p : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (hp : 0 < ParameterChoice.blocks n → IsSelectedPrime
      (fun i j : Fin n => values.getD (pairIndex (i, j)) 0)
      (fun i j => values.getD (n * n + pairIndex (i, j)) 0)
      (fun i j => values.getD (2 * (n * n) + pairIndex (i, j)) 0)
      (ParameterChoice.window n) p) (mem : ℕ → ℕ) :
    timeBound n p values mem + 16 ≤ callerTime n F := by
  by_cases hf : 0 < ParameterChoice.blocks n
  · rw [timeBound_fast values mem hf, callerTime, ite_eq_left hf]
    simpa only [Nat.add_assoc] using
      CallableFixedPrime.timeBound_le_dyadicTime hf values hlen hv (hp hf) mem
  · rw [timeBound_slow values mem hf, callerTime, ite_eq_right hf]

/-- Actual original-ABI solver, with 633 scratch registers beyond the seven host protocol
registers. It restores arguments0–5 and returns raw Boolean6. The host receives the proved
code/time/width/frame contract, not an assumed solver implementation. -/
noncomputable def callee : ThreeSum.Host.Callee 633 where
  code := program
  time := callerTime
  widthCoefficient := 123357
  coefficient_pos := by decide
  not_readsWidth := program_not_readsWidth
  exec := by
    intro W n F ap bp cp b x A B C hn hF hab hbc hac hW xn xF xa xb xc xf vab vbc vac hA hB hC
    obtain ⟨values, p, mem, y, hlen, hv, readA, readB, readC, he, hf, hiff, hp, hz,
      frame, rest⟩ := exec_matrices x A B C xn xF xa xb xc xf (by omega) (by omega) hac
        vab vbc vac hA hB hC hW
    have matrixA : (fun i j : Fin n => values.getD (pairIndex (i, j)) 0) = A :=
      funext fun i => funext fun j => readA i j
    have matrixB : (fun i j : Fin n => values.getD (n * n + pairIndex (i, j)) 0) = B :=
      funext fun i => funext fun j => readB i j
    have matrixC : (fun i j : Fin n => values.getD (2 * (n * n) + pairIndex (i, j)) 0) = C :=
      funext fun i => funext fun j => readC i j
    have selected : 0 < ParameterChoice.blocks n → IsSelectedPrime
        (fun i j : Fin n => values.getD (pairIndex (i, j)) 0)
        (fun i j => values.getD (n * n + pairIndex (i, j)) 0)
        (fun i j => values.getD (2 * (n * n) + pairIndex (i, j)) 0)
        (ParameterChoice.window n) p := by
      simpa only [matrixA, matrixB, matrixC] using hp
    have budget := timeBound_le_callerTime values hlen hv selected mem
    refine ⟨y, he.mono (by omega), ?_, hiff, fun q hq => frame q (Or.inl (by omega))⟩
    change y.regs Reg.result ≤ 1
    rcases hf with h | h <;> omega

/-- The concrete host interface uses the proved original-input allowance. This projection
lemma lets asymptotic clients inspect the time field without exposing the whole certificate. -/
theorem callee_time (n F : ℕ) : callee.time n F = callerTime n F := by
  simp only [callee]

/-- The executable component is exactly the automatic native box program. -/
theorem callee_code : callee.code = program := by
  simp only [callee]

/-- The actual fixed logarithmic admission coefficient, available without unfolding the
semantic execution certificate. -/
theorem callee_widthCoefficient : callee.widthCoefficient = 123357 := by
  simp only [callee]

/-- Every admitted initialized run has the same original-scalar time allowance as the host
callee. Prefix, verdict, restored arguments and charged halt refer to the same final state. -/
theorem runs_input_uniform {W n F : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (hW : inputWidth n F values ≤ W) :
    let V := fun q => values.getD q 0
    let A := fun i j : Fin n => V (pairIndex (i, j))
    let B := fun i j : Fin n => V (n * n + pairIndex (i, j))
    let C := fun i j : Fin n => V (2 * (n * n) + pairIndex (i, j))
    InputFits W (CountPrime.inputWords n F values) ∧
      ∃ (p : ℕ) (y : Data 640) (t : ℕ), t + 1 ≤ callerTime n F ∧
        Runs W (entryProgram.program Reg.result) (State.init (CountPrime.inputWords n F values))
          ⟨entryProgram.size, y⟩ t ∧
        Executes W (entryProgram.program Reg.result)
          (State.init (CountPrime.inputWords n F values)) (y.regs Reg.result) (t + 1) ∧
        y.Bounded W ∧ (y.regs Reg.result = 0 ∨ y.regs Reg.result = 1) ∧
        (y.regs Reg.result = 1 ↔ HasZeroTriangle A B C) ∧
        (0 < ParameterChoice.blocks n → IsSelectedPrime A B C (ParameterChoice.window n) p) ∧
        (¬0 < ParameterChoice.blocks n → p = 0) ∧
        (∀ q, q < 3 + 3 * (n * n) ∨ workspaceEnd n (3 + 3 * (n * n)) values ≤ q →
          y.mem q = (Data.init (CountPrime.inputWords n F values) : Data 640).mem q) ∧
        y.regs Reg.side = n ∧ y.regs Reg.bound = F ∧ y.regs Reg.ab = 3 ∧
        y.regs Reg.bc = 3 + n * n ∧ y.regs Reg.ac = 3 + 2 * (n * n) ∧
        y.regs Reg.free = 3 + 3 * (n * n) := by
  obtain ⟨hi, p, mem, y, t, ht, hr, he, hb, hf, hiff, hp, rest⟩ :=
    runs_input values hlen hv hW
  exact ⟨hi, p, y, t, ht.trans (timeBound_le_callerTime values hlen hv hp mem),
    hr, he, hb, hf, hiff, hp, rest⟩

-- Normalize only the existing fixed fast-threshold numeral while transporting its bound.
set_option exponentiation.threshold 2394 in
/-- A single coefficient and dimension threshold per weight exponent bound the actual
Host.Callee time field, uniformly before every admitted original magnitude. -/
theorem exists_time_subcubic_bound {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ^ 2394 ≤ N ∧
      ∀ n ≥ N, ∀ F ≤ (n + 2) ^ κ,
        (callee.time n F : ℝ) ≤ C * (n : ℝ) ^ (3 - 33 / 20000 : ℝ) := by
  obtain ⟨C, hC, N, hN, ht⟩ := CallableFixedPrime.exists_dyadicTime_subcubic_bound hκ
  refine ⟨C, hC, N, hN, ?_⟩
  intro n hn F hF
  have hfast := (ParameterChoice.blocks_pos_iff n).mpr (hN.trans hn)
  rw [callee_time, callerTime, ite_eq_left hfast]
  exact ht n hn F hF

end Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting
