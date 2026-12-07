/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance
meta import CslibFrontier.Algorithms.WordRAM.LinearProgramming.CircuitImbalance
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests and Concrete Non-Vacuity Witnesses for `CircuitImbalance`

1. Multi-scale `Cslib.WordRAM` execution traces (`Code.eval`) on full-rank `1 × 3`, rank-deficient
   `2 × 3`, and full-rank `3 × 5` integer systems across `2 ^ 0` and `2 ^ 50` objective scales,
   confirming strict bit-length independence (`0` step-count sensitivity to `L`).
2. Closed concrete non-vacuity finite witnesses instantiating every hypothesis simultaneously for:
   * `IsSubspaceCircuit`, `HasMaxSubdetLe`, `circuitImbalance_le_maxSubdet`,
     `circuitImbalance_eq_dual`, and `exists_conformal_circuit_sum`,
   * `convexQP_kkt_cross_identity` and `convexQP_kkt_coord_bounds` on a rank-deficient PSD Hessian,
   * `optimal_eq_zero_of_circuit_slack_gt` and `optimal_slack_eq_zero_of_cocircuit_primal_gt`
     (paired with closed KKT-optimal witness `(![0, 1], ![10, 0])`),
   * `tardos_ceil_round_fixes_variable` on a `10 ^ 6`-scale objective rounded to `±8` (paired with
     closed KKT-optimal witness `(![0, 1], ![1000000, 0], ![0])`),
   * `ValidProjectionInput`, `ProjectionRegs`, `EncodesKernelProjection`, and
     `bareissKernelProjectCode_execWithin` on a concrete `Data 32` state.
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.LinearProgramming.CircuitImbalance

open Matrix Finset
open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.WordRAM.LinearProgramming

/-! ### 1. Multi-scale `Code.eval` WordRAM traces (strict `L`-independence) -/

/-- Construct an initial `Data 32` state encoding `matEntries` and `objEntries` in memory. -/
def loadProjectionData (rows cols : ℕ) (matEntries objEntries : List ℤ) : Data 32 :=
  let matBase := 10
  let objBase := matBase + rows * cols + 2
  let wsBase := objBase + cols + 2
  let d0 : Data 32 :=
    (((((Data.init []).set ProjReg.rows rows).set ProjReg.cols cols).set
      ProjReg.matBase matBase).set ProjReg.objBase objBase).set ProjReg.wsBase wsBase
  let d1 := (List.range matEntries.length).foldl
    (fun d k => d.write (matBase + k) (encode (matEntries.getD k 0))) d0
  (List.range objEntries.length).foldl
    (fun d j => d.write (objBase + j) (encode (objEntries.getD j 0))) d1

/-- Run `bareissKernelProjectCode` via `Code.eval` and decode `(steps, p_num, p_den)`. -/
private meta def runProjectionTrace (w fuel rows cols : ℕ) (matEntries objEntries : List ℤ) :
    Option (ℕ × List ℤ × ℤ) :=
  let matBase := 10
  let objBase := matBase + rows * cols + 2
  let wsBase := objBase + cols + 2
  let d0 : Data 32 :=
    (((((Data.init []).set ProjReg.rows rows).set ProjReg.cols cols).set
      ProjReg.matBase matBase).set ProjReg.objBase objBase).set ProjReg.wsBase wsBase
  let d1 := (List.range matEntries.length).foldl
    (fun d k => d.write (matBase + k) (encode (matEntries.getD k 0))) d0
  let x := (List.range objEntries.length).foldl
    (fun d j => d.write (objBase + j) (encode (objEntries.getD j 0))) d1
  match bareissKernelProjectCode.eval w fuel x with
  | none => none
  | some (y, t) =>
    let out := y.regs ProjReg.outBase
    let pNums := (List.range cols).map fun j => decode (y.mem (out + j))
    let pDen := decode (y.mem (out + cols))
    some (t, pNums, pDen)

/--
info: some (536, [9, 0, -9], 3)
-/
#guard_msgs in
#eval runProjectionTrace 48 5000 1 3 [1, 1, 1] [4, 1, -2]

/--
info: some (536, [9216, 0, -9216], 3)
-/
#guard_msgs in
#eval runProjectionTrace 48 5000 1 3 [1, 1, 1] [4096, 1024, -2048]

/--
info: some (536, [10133099161583616, 0, -10133099161583616], 3)
-/
#guard_msgs in
#eval runProjectionTrace 512 5000 1 3 [1, 1, 1]
  [4 * (2 : ℤ) ^ 50, 1 * (2 : ℤ) ^ 50, -2 * (2 : ℤ) ^ 50]

/--
info: some (1351, [2, -2, 10], 2)
-/
#guard_msgs in
#eval runProjectionTrace 48 5000 2 3 [1, 1, 0, 2, 2, 0] [3, 1, 5]

/--
info: some (5214, [4, 8, 0, -4, -8], 4)
-/
#guard_msgs in
#eval runProjectionTrace 64 20000 3 5
  [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] [2, 4, 3, 0, 0]

/--
info: some (5214, [4503599627370496, 9007199254740992, 0,
  -4503599627370496, -9007199254740992], 4)
-/
#guard_msgs (whitespace := lax) in
#eval runProjectionTrace 1024 20000 3 5
  [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
  [2 * (2 : ℤ) ^ 50, 4 * (2 : ℤ) ^ 50, 3 * (2 : ℤ) ^ 50, 0, 0]

/-! ### 2. Concrete Non-Vacuity Witnesses for Every Headline Theorem -/

/-- Concrete `1 × 2` incidence matrix `A = [[1, 1]]` has `HasMaxSubdetLe A 1`, hence circuit
imbalance `≤ 1` on both `ker(A)` and `range(Aᵀ)`. -/
private def mat1x2Int : Matrix (Fin 1) (Fin 2) ℤ :=
  Matrix.of fun _ _ => 1

private theorem mat1x2Int_hasMaxSubdetLe : HasMaxSubdetLe mat1x2Int 1 := by
  refine ⟨le_rfl, fun k rSub cSub hrSub _ => ?_⟩
  have hk : k ≤ 1 := by
    simpa using Fintype.card_le_of_injective rSub hrSub
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp
  · rw [det_fin_one]
    simp [mat1x2Int]

private def mat1x2Rat : Matrix (Fin 1) (Fin 2) ℚ :=
  Matrix.of fun _ _ => 1

private theorem mat1x2Rat_eq_map : mat1x2Rat = mat1x2Int.map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp [mat1x2Rat, mat1x2Int]

private theorem mat1x2Rat_imbalance :
    HasCircuitImbalanceLe (LinearMap.ker mat1x2Rat.mulVecLin) 1 ∧
      HasCircuitImbalanceLe (LinearMap.range mat1x2Ratᵀ.mulVecLin) 1 := by
  have hker : HasCircuitImbalanceLe (LinearMap.ker mat1x2Rat.mulVecLin) (1 : ℚ) := by
    rw [mat1x2Rat_eq_map]
    simpa using circuitImbalance_le_maxSubdet (K := ℚ) mat1x2Int mat1x2Int_hasMaxSubdetLe
  exact ⟨hker, (circuitImbalance_eq_dual mat1x2Rat 1).mp hker⟩

private theorem mat1x2_circuit_witness :
    IsSubspaceCircuit (LinearMap.ker mat1x2Rat.mulVecLin) (![(1 : ℚ), -1]) ∧
      IsSubspaceCircuit (LinearMap.range mat1x2Ratᵀ.mulVecLin) (![(1 : ℚ), 1]) := by
  constructor
  · refine ⟨?_, fun h => by simpa using congrFun h 0, fun h hh_mem hh_ne _ j _ => ?_⟩
    · rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i
      simp [mat1x2Rat, mulVec, dotProduct, Fin.sum_univ_two]
    · have hsum : h 0 + h 1 = 0 := by
        have hm : (mat1x2Rat *ᵥ h) 0 = 0 := congrFun hh_mem 0
        simpa [mat1x2Rat, mulVec, dotProduct, Fin.sum_univ_two] using hm
      intro hj0
      apply hh_ne
      ext k
      have hBoth : h 0 = 0 ∧ h 1 = 0 := by
        fin_cases j
        · have h0 : h 0 = 0 := hj0
          exact ⟨h0, by linarith⟩
        · have h1 : h 1 = 0 := hj0
          exact ⟨by linarith, h1⟩
      fin_cases k
      · exact hBoth.left
      · exact hBoth.right
  · refine ⟨⟨![(1 : ℚ)], ?_⟩, fun h => by simpa using congrFun h 0, fun h hh_mem hh_ne _ j _ => ?_⟩
    · ext k; fin_cases k <;> simp [mat1x2Rat, mulVec, dotProduct]
    · obtain ⟨y, hy⟩ := hh_mem
      have h0 : h 0 = y 0 := by
        simpa [mat1x2Rat, mulVec, dotProduct] using (congrFun hy 0).symm
      have h1 : h 1 = y 0 := by
        simpa [mat1x2Rat, mulVec, dotProduct] using (congrFun hy 1).symm
      intro hj0
      apply hh_ne
      ext k
      have hBoth : h 0 = 0 ∧ h 1 = 0 := by
        fin_cases j
        · have hz0 : h 0 = 0 := hj0
          exact ⟨hz0, by linarith⟩
        · have hz1 : h 1 = 0 := hj0
          exact ⟨by linarith, hz1⟩
      fin_cases k
      · exact hBoth.left
      · exact hBoth.right

/-- Concrete conformal circuit decomposition witness on `z = ![3, -3] ∈ ker([[1, 1]])`. -/
example :
    let z : Fin 2 → ℚ := ![3, -3]
    ∃ pcs : List (Fin 2 → ℚ),
      pcs.length ≤ 2 ∧ pcs.sum = z ∧
      ∀ g ∈ pcs, IsSubspaceCircuit (LinearMap.ker mat1x2Rat.mulVecLin) g ∧
        ∀ j, g j ≠ 0 → z j ≠ 0 ∧ 0 < g j * z j := by
  have hz : (![(3 : ℚ), -3]) ∈ LinearMap.ker mat1x2Rat.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext i; fin_cases i
    simp [mat1x2Rat, mulVec, dotProduct, Fin.sum_univ_two]
  simpa using exists_conformal_circuit_sum (LinearMap.ker mat1x2Rat.mulVecLin) (![(3 : ℚ), -3]) hz

/-- Concrete rank-deficient PSD convex QP witness (`Q = [[2, 0], [0, 0]]`) exercising both
`convexQP_kkt_cross_identity` and `convexQP_kkt_coord_bounds`. -/
example :
    let Q : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 2 else 0
    let x : Fin 2 → ℚ := ![1, 1]
    let xStar : Fin 2 → ℚ := ![1 / 2, 3 / 2]
    let s : Fin 2 → ℚ := ![3 / 2, 1 / 2]
    let sStar : Fin 2 → ℚ := ![0, 0]
    (xStar ⬝ᵥ s + sStar ⬝ᵥ x + (x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) = x ⬝ᵥ s) ∧
      ((x - xStar) ⬝ᵥ (Q *ᵥ (x - xStar)) ≤ x ⬝ᵥ s ∧
        (∀ j, 0 < s j → xStar j ≤ (x ⬝ᵥ s) / s j) ∧
        (∀ j, 0 < x j → sStar j ≤ (x ⬝ᵥ s) / x j)) := by
  intro Q x xStar s sStar
  let b : Fin 1 → ℚ := ![2]
  let c : Fin 2 → ℚ := ![0, 1]
  let y : Fin 1 → ℚ := ![1 / 2]
  let yStar : Fin 1 → ℚ := ![1]
  have hPSD : ∀ d : Fin 2 → ℚ, 0 ≤ d ⬝ᵥ (Q *ᵥ d) := fun d => by
    have hd : d ⬝ᵥ (Q *ᵥ d) = 2 * (d 0 * d 0) := by
      simp [Q, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hd]
    exact mul_nonneg (by norm_num) (mul_self_nonneg (d 0))
  have hx : 0 ≤ x := fun j => by fin_cases j <;> norm_num [x]
  have hs : 0 ≤ s := fun j => by fin_cases j <;> norm_num [s]
  have hxStar : 0 ≤ xStar := fun j => by fin_cases j <;> norm_num [xStar]
  have hsStar : 0 ≤ sStar := fun j => by fin_cases j <;> norm_num [sStar]
  have hAx : mat1x2Rat *ᵥ x = b := by
    ext i; fin_cases i
    simp [mat1x2Rat, x, b, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hAxStar : mat1x2Rat *ᵥ xStar = b := by
    ext i; fin_cases i
    simp [mat1x2Rat, xStar, b, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hDual : Q *ᵥ x - mat1x2Ratᵀ *ᵥ y - s = -c := by
    ext j; fin_cases j <;>
      (simp only [Q, mat1x2Rat, x, y, s, c, Pi.sub_apply, Pi.neg_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, transpose_apply, of_apply]; norm_num)
  have hDualStar : Q *ᵥ xStar - mat1x2Ratᵀ *ᵥ yStar - sStar = -c := by
    ext j; fin_cases j <;>
      (simp only [Q, mat1x2Rat, xStar, yStar, sStar, c, Pi.sub_apply, Pi.neg_apply, mulVec,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, transpose_apply, of_apply]; norm_num)
  have hComp : xStar ⬝ᵥ sStar = 0 := by simp [sStar]
  exact ⟨convexQP_kkt_cross_identity Q mat1x2Rat b c x xStar s sStar y yStar
      hAx hAxStar hDual hDualStar hComp,
    convexQP_kkt_coord_bounds hPSD hx hs hxStar hsStar hAx hAxStar hDual hDualStar hComp⟩

/-- Closed active-set crossover witness: proves joint satisfiability of the KKT optimality premises
at `(xStar, sStar) = (![0, 1], ![10, 0])` and certifies `xStar 0 = 0 ∧ sStar 1 = 0` across *every*
KKT-optimal pair `(xStar, sStar)` via `optimal_eq_zero_of_circuit_slack_gt` and
`optimal_slack_eq_zero_of_cocircuit_primal_gt`. -/
example :
    (let xStar : Fin 2 → ℚ := ![0, 1]
     let sStar : Fin 2 → ℚ := ![10, 0]
     0 ≤ xStar ∧ 0 ≤ sStar ∧ mat1x2Rat *ᵥ xStar = ![(1 : ℚ)] ∧
       ![(11 : ℚ), 1] - sStar ∈ LinearMap.range mat1x2Ratᵀ.mulVecLin ∧
       xStar ⬝ᵥ sStar = 0) ∧
    (∀ (xStar sStar : Fin 2 → ℚ),
      0 ≤ xStar → 0 ≤ sStar →
      mat1x2Rat *ᵥ xStar = ![(1 : ℚ)] →
      ![(11 : ℚ), 1] - sStar ∈ LinearMap.range mat1x2Ratᵀ.mulVecLin →
      xStar ⬝ᵥ sStar = 0 →
      xStar 0 = 0 ∧ sStar 1 = 0) := by
  refine ⟨?_, fun xStar sStar hxStar hsStar hAxStar hDualStar hComp => ?_⟩
  · refine ⟨fun j => by fin_cases j <;> norm_num,
      fun j => by fin_cases j <;> norm_num,
      by ext i; fin_cases i; simp [mat1x2Rat, mulVec, dotProduct, Fin.sum_univ_two],
      ⟨![(1 : ℚ)], by
        ext j; fin_cases j <;>
          (simp only [mat1x2Rat, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one,
            transpose_apply, of_apply, Pi.sub_apply]; norm_num)⟩,
      by simp [dotProduct, Fin.sum_univ_two]⟩
  · let x : Fin 2 → ℚ := ![1 / 20, 19 / 20]
    let s : Fin 2 → ℚ := ![11, 1]
    have hAx : mat1x2Rat *ᵥ x = ![(1 : ℚ)] := by
      ext i; fin_cases i
      simp [mat1x2Rat, x, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hx0 : xStar 0 = 0 :=
      optimal_eq_zero_of_circuit_slack_gt
        mat1x2Rat_imbalance.left mat1x2_circuit_witness.left (i := 0) rfl
        (fun j => by fin_cases j <;> norm_num [x])
        (fun j => by fin_cases j <;> norm_num [s])
        hxStar hsStar hAx hAxStar hDualStar hComp
        (by
          rw [show (univ.erase (0 : Fin 2)) = {1} by decide]
          simp [x, dotProduct, Fin.sum_univ_two]
          norm_num)
    let x2 : Fin 2 → ℚ := ![1 / 100, 99 / 100]
    let s2 : Fin 2 → ℚ := ![22, 12]
    have hAx2 : mat1x2Rat *ᵥ x2 = ![(1 : ℚ)] := by
      ext i; fin_cases i
      simp [mat1x2Rat, x2, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hDual2 : s2 - sStar ∈ LinearMap.range mat1x2Ratᵀ.mulVecLin := by
      have hdiff : s2 - s ∈ LinearMap.range mat1x2Ratᵀ.mulVecLin := by
        refine ⟨![(11 : ℚ)], ?_⟩
        ext j; fin_cases j <;> (simp [s2, s, mat1x2Rat, mulVec, dotProduct]; norm_num)
      simpa [s2, s] using Submodule.add_mem _ hdiff hDualStar
    have hs1 : sStar 1 = 0 :=
      optimal_slack_eq_zero_of_cocircuit_primal_gt
        mat1x2Rat_imbalance.left mat1x2_circuit_witness.right (i := 1) rfl
        (fun j => by fin_cases j <;> norm_num [x2])
        (fun j => by fin_cases j <;> norm_num [s2])
        hxStar hsStar hAx2 hAxStar hDual2 hComp
        (by
          rw [show (univ.erase (1 : Fin 2)) = {0} by decide]
          simp [x2, s2, dotProduct, Fin.sum_univ_two]
          norm_num)
    exact ⟨hx0, hs1⟩

/-- Closed `10 ^ 6`-scale Tardos ceiling-rounding contraction witness: proves joint satisfiability
of the unrounded KKT optimality premises at `(![0, 1], ![1000000, 0], ![0])`, rounds
`c = ![1000000, 0]` to `![8, -8]` (`M = 2 ^ 2 * 1 + 2 * 2 = 8`) with `sTilde 0 = 16 ≥ 3`, and
certifies `xStar 0 = 0` in every optimal solution of the unrounded `10 ^ 6`-scale LP. -/
example :
    (let xStar : Fin 2 → ℚ := ![0, 1]
     let sStar : Fin 2 → ℚ := ![1000000, 0]
     let yStar : Fin 1 → ℚ := ![0]
     0 ≤ xStar ∧ 0 ≤ sStar ∧ mat1x2Rat *ᵥ xStar = ![(1 : ℚ)] ∧
       mat1x2Ratᵀ *ᵥ yStar + sStar = ![(1000000 : ℚ), 0] ∧
       xStar ⬝ᵥ sStar = 0) ∧
    (∀ (xStar sStar : Fin 2 → ℚ) (yStar : Fin 1 → ℚ),
      0 ≤ xStar → 0 ≤ sStar →
      mat1x2Rat *ᵥ xStar = ![(1 : ℚ)] →
      mat1x2Ratᵀ *ᵥ yStar + sStar = ![(1000000 : ℚ), 0] →
      xStar ⬝ᵥ sStar = 0 →
      xStar 0 = 0) := by
  refine ⟨?_, fun xStar sStar yStar hxStar hsStar hAxStar hDualStar hCompStar => ?_⟩
  · refine ⟨fun j => by fin_cases j <;> norm_num,
      fun j => by fin_cases j <;> norm_num,
      by
        ext i
        fin_cases i
        simp [mat1x2Rat, mulVec, dotProduct, Fin.sum_univ_two],
      by
        ext j
        fin_cases j <;>
          simp only [mat1x2Rat, mulVec, dotProduct, Fin.sum_univ_one, transpose_apply, of_apply,
            Pi.add_apply] <;> norm_num,
      by simp [dotProduct, Fin.sum_univ_two]⟩
  · let c : Fin 2 → ℚ := ![1000000, 0]
    let p : Fin 2 → ℚ := ![500000, -500000]
    let xTilde : Fin 2 → ℚ := ![0, 1]
    let yTilde : Fin 1 → ℚ := ![-8]
    let sTilde : Fin 2 → ℚ := ![16, 0]
    have hp_ker : mat1x2Rat *ᵥ p = 0 := by
      ext i
      fin_cases i
      simp [mat1x2Rat, p, mulVec, dotProduct, Fin.sum_univ_two]
    have hp_ne : p ≠ 0 := fun h => by simpa [p] using congrFun h 0
    have hcp : c - p ∈ LinearMap.range mat1x2Ratᵀ.mulVecLin := by
      refine ⟨![(500000 : ℚ)], ?_⟩
      ext j
      fin_cases j <;>
        simp only [c, p, mat1x2Rat, mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one,
          transpose_apply, of_apply, Pi.sub_apply] <;> norm_num
    have hp_norm : vecInfNorm p = 500000 := by
      refine le_antisymm ?_ (by simpa [p] using abs_le_vecInfNorm p 0)
      unfold vecInfNorm
      refine Finset.max'_le _ _ _ fun v hv => ?_
      rcases Finset.mem_insert.mp hv with rfl | himg
      · norm_num
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp himg
        fin_cases j <;> norm_num [p]
    have hcTilde : (fun j : Fin 2 => (tardosCeilObj (1 : ℚ) p j : ℚ)) = ![(8 : ℚ), -8] := by
      ext j
      fin_cases j <;> simp [tardosCeilObj, tardosScale, hp_norm, p] <;> norm_num
    have hTardos := tardos_ceil_round_fixes_variable
      mat1x2Rat_imbalance.left hp_ker hp_ne hcp
      (xTilde := xTilde) (sTilde := sTilde) (yTilde := yTilde)
      (fun j => by fin_cases j <;> norm_num [xTilde])
      (fun j => by fin_cases j <;> norm_num [sTilde])
      (by
        ext i
        fin_cases i
        simp [mat1x2Rat, xTilde, mulVec, dotProduct, Fin.sum_univ_two])
      (by
        rw [hcTilde]
        ext j
        fin_cases j <;>
          simp only [mat1x2Rat, yTilde, sTilde, mulVec, dotProduct, Fin.sum_univ_one,
            transpose_apply, of_apply, Pi.add_apply] <;> norm_num)
      (by simp [xTilde, sTilde, dotProduct, Fin.sum_univ_two])
      hxStar hsStar hAxStar hDualStar hCompStar
    exact hTardos.right.right 0 (by simp [sTilde]; norm_num)

/-- Concrete non-vacuity instantiation of `ValidProjectionInput`, `ProjectionRegs`,
`EncodesKernelProjection`, and `bareissKernelProjectCode_execWithin` on a `1 × 2` integer
instance. -/
private def inst1x2 : ProjectionInstance where
  rows := 1
  cols := 2
  matEntries := [1, 1]
  objEntries := [3, -1]

example :
    let w := bareissGramWidth (inst1x2.rows + inst1x2.cols) 2
    let x := loadProjectionData 1 2 [1, 1] [3, -1]
    ∃ y, ExecWithin w bareissKernelProjectCode x y
        (184 * (inst1x2.rows + inst1x2.cols + 1) ^ 3) ∧
      ProjectionRegs inst1x2 x y ∧
      EncodesKernelProjection w y inst1x2 ∧
      Modifies (workspaceFootprint inst1x2 x) x.mem y.mem := by
  intro w x
  have hMagA : ∀ z ∈ inst1x2.matEntries, z.natAbs < 2 ^ 2 := by
    simp [inst1x2]
  have hMagC : ∀ z ∈ inst1x2.objEntries, z.natAbs < 2 ^ 2 := by
    simp [inst1x2]
  have hLayout : ValidProjectionInput w inst1x2 x := by
    have hw32 : 32 ≤ w := by decide
    have hpow : 64 ≤ 2 ^ w := le_trans (by decide : 64 ≤ 2 ^ 32)
      (Nat.pow_le_pow_right (by decide) hw32)
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 10 + 1 * 2 < 2 ^ w; omega
    · change 14 + 2 < 2 ^ w; omega
    · change 18 + (1 * 2 + 2 + 3) < 2 ^ w; omega
    · decide
    · decide
    · intro k hk
      dsimp only [inst1x2] at hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
    · intro j hj
      dsimp only [inst1x2] at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  exact bareissKernelProjectCode_execWithin inst1x2 2 w le_rfl hMagA hMagC x hLayout

end CslibFrontierTests.Algorithms.WordRAM.LinearProgramming.CircuitImbalance
