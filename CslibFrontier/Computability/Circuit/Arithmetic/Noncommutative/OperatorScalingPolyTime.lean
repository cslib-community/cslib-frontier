/-
Copyright (c) 2027 Swarat Chaudhuri, Alexey Cherepanov, Karn Seth,
  Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Alexey Cherepanov, Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.HigmanPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingTruncation
public import CslibFrontier.Computability.Circuit.Arithmetic.SDIT
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.ShrunkSubspace
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.BlowUpWitness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.BlowUpRegularity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NoncommutativeRank.WongSequence
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Polynomial-Time Noncommutative Rank and GGOW Algorithm G'

Executable rational implementation of GGOW Algorithm `G'`
([GargGurvitsOliveiraWigderson2020], Sec. 4.2, Algorithm 2, pp. 40-42) over
`Cslib.LinearAlgebra.RatTable` and multi-tape Turing machine polynomial-time complexity
certificates (`Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.Complexity.P`) for the headline
decision and search problems of [GargGurvitsOliveiraWigderson2020]:

1. **Executable Algorithm `G'` (`algGPrimeTable`)**: checks nonsingularity of `T(1)` and `T*(1)`
   via Bareiss-Jordan `ratRank`, runs the dyadic-truncated scaling recurrence with
   `ratMatrixInvViaSolve` and `truncRat`, agrees unconditionally with
   `OperatorScalingTruncation.algGPrimeDecide`, decides `IsFullNCRank (T.toMatrices ℚ)`
   unconditionally (combining `BlowUpWitness.exists_exactIter_dsDist_lt_iff_isFullNCRank` and
   `OperatorScalingTruncation.abs_dsDist_sub_truncDsDist_le`), maintains a polynomial `RatTable`
   state-encoding size bound (`length_enc_truncSeqU_le`), and runs in deterministic polynomial time
   under `encIntMatrixTuple`.
2. **`SINGULAR ∈ P` (Theorem 1.1)**: `NoncommFullRank` and its complement `NoncommSingular` belong
   to `Complexity.P encIntMatrixTuple`.
3. **Computing `nc_rank` in `P` and factor-2 commutative rank approximation (Theorem 1.18,
   Corollary 1.21)**: `ncRankCompute` executes the quantum `c`-to-`1` reduction via `barKrausTuple`
   in deterministic polynomial time (`encIntMatrixTuple → encUnary`), computes
   `ncRank (T.toMatrices ℚ)` exactly, and certifies a deterministic polynomial-time factor-2
   approximation to `maxRank` via Fortin-Reutenauer / GGOW Theorem 1.20.
4. **Noncommutative Edmonds' problem (`NoncommSDIT ∈ P`)**: decides full noncommutative rank on
   `SymbolicLinearMatrix` under `encSymbolicLinearMatrix` (contrasting with commutative `SDIT`).
5. **Finite matrix-evaluation full-rank decision for integer formula matrices in `P` (inspired by
   Appendix A.2, pp. 59-61)**: composes `HigmanPolyTime.higmanLinearize` with `algGPrimeTable` to
   decide whether a square integer division-free noncommutative formula matrix admits an
   invertible finite matrix evaluation over `ℚ`, together with the one-direction corollary that
   vanishing `Formula.noncommPolynomial` forces singularity. Unlike GGOW Appendix A.2 / Theorem
   A.4 ([GargGurvitsOliveiraWigderson2020, pp. 59-61], motivating background), which computes
   exact free-skew-field rank of rectangular matrices of noncommutative polynomials over `ℚ`
   (already using division-free formulas per Appendix A.1, Definition A.1 (p. 57) and Proposition
   A.2 (p. 58); the paper's rational-expression identity test with division is Corollary 1.10,
   p. 8), this is a finite-evaluation full-rank decision result restricted to square matrices with
   integer coefficients (without the free-skew-field rank correspondence).

## Main definitions

* `maxAbsEntry`: maximum entry magnitude of an `IntMatrixTuple`.
* `algGPrimeTable`: executable `RatTable` implementation of GGOW Algorithm `G'`.
* `gPrimeTableSizeBound`: explicit polynomial bit-length bound for `truncSeqU` `RatTable` states.
* `NoncommFullRank`, `NoncommSingular`: full noncommutative rank and `SINGULAR` languages on
  `IntMatrixTuple`.
* `barKrausTuple`, `ncRankCompute`: executable `c`-to-`1` reduction and `nc_rank` algorithm.
* `symbolicCoeffMatrix`, `NoncommSDIT`: variable coefficient matrices and noncommutative Edmonds'
  problem on `SymbolicLinearMatrix`.
* `SquareIntFormulaMatrix`, `encSquareIntFormulaMatrix`, `NoncommFormulaMatrixFullRank`:
  square integer division-free formula matrices and their finite matrix-evaluation full-rank
  language.

## Main results

* `algGPrimeTable_eq_algGPrimeDecide`, `algGPrimeTable_eq_true_iff`, `length_enc_truncSeqU_le`,
  `algGPrimeTable_computableInPolyTime`: exact specification agreement, unconditional correctness,
  polynomial state-encoding size invariant, and polynomial-time computability of Algorithm `G'`.
* `noncommFullRank_mem_P`, `noncommSingular_mem_P`: GGOW Theorem 1.1 (`SINGULAR ∈ P`,
  [GargGurvitsOliveiraWigderson2020, pp. 3-4]).
* `ncRankCompute_eq_ncRank`, `ncRankCompute_computableInPolyTime`: GGOW Theorem 1.18
  (`nc_rank` in `P`, [GargGurvitsOliveiraWigderson2020, p. 10 & App. A.3 Lemma A.5]).
* `commRankApprox_computableInPolyTime`: GGOW Corollary 1.21 (factor-2 commutative rank
  approximation in `P`, [GargGurvitsOliveiraWigderson2020, p. 10]; [FortinReutenauer2004]).
* `mem_noncommSDIT_of_mem_SDIT`, `noncommSDIT_mem_P`: noncommutative Edmonds' problem in `P` on
  `SymbolicLinearMatrix`.
* `algGPrimeTable_higmanLinearize_eq_true_iff`, `noncommFormulaMatrixFullRank_mem_P`,
  `evalZ_eq_zero_of_noncommPolynomial_eq_zero`,
  `not_mem_noncommFormulaMatrixFullRank_of_row_noncommPolynomial_eq_zero`,
  `not_mem_noncommFormulaMatrixFullRank_single_of_noncommPolynomial_eq_zero`: finite
  matrix-evaluation full-rank decision in `P` for square integer division-free formula matrices
  (inspired by [GargGurvitsOliveiraWigderson2020, App. A.2 & Thm. A.4, pp. 59-61], with
  Theorem A.4 as motivating background rather than exact free-skew-field rank of rectangular
  matrices of noncommutative polynomials over `ℚ`) and vanishing-polynomial corollaries.

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Found. Comput. Math. 20(2):223-290, 2020
  (arXiv:1511.03730v4, Thms. 1.1, 1.18, 1.20, Cor. 1.21, Sec. 4.2 Alg. 2, App. A.1 & A.3;
  App. A.2 & Thm. A.4, pp. 59-61 as motivating background; Cor. 1.10, p. 8 for rational
  expressions).
* [M. Fortin and C. Reutenauer, *Commutative/noncommutative rank of linear matrices and subspaces
  of matrices of low rank*][FortinReutenauer2004], Sem. Lothar. Combin. 52:B52f, 2004.
* [J. Edmonds, *Systems of distinct representatives and linear algebra*][Edmonds1967],
  J. Res. Nat. Bur. Standards 71B:241-245, 1967.
* Builds on `https://github.com/cslib-community/cslib-frontier` at commit
  `6ab053a743d1c016aea1cea3ee4a809e0f954bd9` (Apache-2.0):
  `OperatorScaling.lean`, `OperatorScalingDecision.lean`, `HigmanTrick.lean` (Swarat Chaudhuri),
  `SDIT.lean` (Alexey Cherepanov), `BareissElimination.lean`, `RationalElimination.lean`,
  `P.lean`, `ShrunkSubspace.lean`, `WongSequence.lean`, `BlowUpRegularity.lean`,
  `OperatorScalingTruncation.lean`, `BlowUpWitness.lean`, `HigmanPolyTime.lean`
  (Swarat Chaudhuri, Karn Seth, Samuel Schlesinger), `Rank.lean` (Samuel Schlesinger, Karn Seth,
  Sam McGuire), `Formula.lean` (Samuel Schlesinger, Olivia Daniels), `Rat.lean`
  (Christian Reitwiessner, Samuel Schlesinger), `Sum.lean` (Edward Lockhart), `BinaryLog.lean`,
  `Max.lean`, `Table.lean`, `OfFn.lean` (OpenAI, Samuel Schlesinger, Karn Seth, Anton Kovsharov),
  `BinaryOrder.lean`, `Automation.lean` (Samuel Schlesinger, Erik Demaine), `EraseDupsBy.lean`,
  `FoldBounds.lean`, and `FoldMax.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic
open Cslib.Circuits.Arithmetic.Noncommutative.Higman
open Cslib.Complexity Cslib.LinearAlgebra Cslib.NoncommutativeRank
open Finset Matrix Turing.MultiTapeTM
open scoped BigOperators Kronecker RatTable IntTable

/-! ### Shared list and rank helpers -/

section SharedHelpers

private theorem ncRank_eq_of_nonzero_range {K ι₁ ι₂ α : Type*} [Field K] [Fintype α]
    {A₁ : ι₁ → Matrix α α K} {A₂ : ι₂ → Matrix α α K}
    (h12 : ∀ i₁, A₁ i₁ = 0 ∨ ∃ i₂, A₂ i₂ = A₁ i₁)
    (h21 : ∀ i₂, A₂ i₂ = 0 ∨ ∃ i₁, A₁ i₁ = A₂ i₂) :
    ncRank A₁ = ncRank A₂ := by
  classical
  have himg (U : Submodule K (α → K)) : imageSubspace A₁ U = imageSubspace A₂ U := by
    refine le_antisymm ?_ ?_
    · rw [imageSubspace_le_iff]
      intro i₁
      rcases h12 i₁ with h0 | ⟨i₂, hi₂⟩
      · simp [h0]
      · rw [← hi₂, imageSubspace_eq]
        exact le_iSup (fun j => U.map (A₂ j).mulVecLin) i₂
    · rw [imageSubspace_le_iff]
      intro i₂
      rcases h21 i₂ with h0 | ⟨i₁, hi₁⟩
      · simp [h0]
      · rw [← hi₁, imageSubspace_eq]
        exact le_iSup (fun j => U.map (A₁ j).mulVecLin) i₁
  simp only [ncRank_eq]
  congr 1
  congr 1
  funext c
  exact propext <| by
    simp only [hasShrunkSubspace_iff, isShrunkSubspace_iff]
    exact exists_congr fun U => by rw [himg U]

private theorem toMatrices_map_rat (T : IntMatrixTuple) :
    (fun i => (T.toMatrices ℤ i).map (Int.cast : ℤ → ℚ)) = T.toMatrices ℚ :=
  funext fun _ => Matrix.ext fun _ _ => by simp

end SharedHelpers

/-! ### Executable `RatTable` matrix operations and GGOW Algorithm `G'` -/

section AlgGPrimeTable

/-- Maximum absolute value among the `T.dim × T.dim` entries of all matrices in `T`. -/
def maxAbsEntry (T : IntMatrixTuple) : ℕ :=
  (T.matrices.flatMap fun M =>
    (List.range T.dim).flatMap fun i =>
      (List.range T.dim).map fun j => (M.entry i j).natAbs).foldl max 0

/-- Defining equation for `maxAbsEntry`. -/
@[scoped grind =]
theorem maxAbsEntry_eq (T : IntMatrixTuple) :
    maxAbsEntry T =
      (T.matrices.flatMap fun M =>
        (List.range T.dim).flatMap fun i =>
          (List.range T.dim).map fun j => (M.entry i j).natAbs).foldl max 0 := by
  rfl

/-- Every in-bounds integer entry of `T.toMatrices ℤ` has absolute value at most `maxAbsEntry T`. -/
theorem abs_toMatrices_le_maxAbsEntry (T : IntMatrixTuple) (k : Fin T.matrices.length)
    (r c : Fin T.dim) : |T.toMatrices ℤ k r c| ≤ (maxAbsEntry T : ℤ) := by
  rw [IntMatrixTuple.toMatrices_apply, eq_intCast, Int.cast_id, Int.abs_eq_natAbs]
  exact_mod_cast List.mem_le_foldl_max (a := 0) <|
    List.mem_flatMap.mpr ⟨T.matrices[k], List.getElem_mem k.isLt,
      List.mem_flatMap.mpr ⟨r.val, List.mem_range.mpr r.isLt,
        List.mem_map.mpr ⟨c.val, List.mem_range.mpr c.isLt, rfl⟩⟩⟩

scoped grind_pattern abs_toMatrices_le_maxAbsEntry => T.toMatrices ℤ k r c, maxAbsEntry T

/-- `maxAbsEntry` is computable in deterministic polynomial time under binary natural output. -/
theorem maxAbsEntry_computableInPolyTime :
    ComputableInPolyTime maxAbsEntry encIntMatrixTuple encNat :=
  ComputableInPolyTime.binary_foldl_max 0 (by polytime)

private def ratTableId (n : ℕ) : RatTable :=
  RowTable.tabulate n n fun i j => if i = j then 1 else 0

private def ratTableTranspose (A : RatTable) : RatTable :=
  RowTable.tabulate A.numCols A.numRows fun i j => A.entry j i

private def ratTableMul (A B : RatTable) : RatTable :=
  RowTable.tabulate A.numRows B.numCols fun i j =>
    ((List.range A.numCols).map fun k => A.entry i k * B.entry k j).sum

private def ratTableSub (A B : RatTable) : RatTable :=
  RowTable.tabulate A.numRows A.numCols fun i j => A.entry i j - B.entry i j

private def ratTableTrace (A : RatTable) : ℚ :=
  ((List.range A.numRows).map fun i => A.entry i i).sum

private def ratTableTrunc (P : ℕ) (A : RatTable) : RatTable :=
  RowTable.tabulate A.numRows A.numCols fun i j => truncRat P (A.entry i j)

private def intTableToRat (n : ℕ) (M : IntTable) : RatTable :=
  RowTable.tabulate n n fun i j => (M.entry i j : ℚ)

private def cpOpTable (n : ℕ) (As : List RatTable) (X : RatTable) : RatTable :=
  let terms := As.map fun A => ratTableMul (ratTableMul A X) (ratTableTranspose A)
  RowTable.tabulate n n fun r c => (terms.map fun M => M.entry r c).sum

private def cpDualTable (n : ℕ) (As : List RatTable) (X : RatTable) : RatTable :=
  cpOpTable n (As.map ratTableTranspose) X

private def gPrimeStep (par : (ℕ × List RatTable) × ℕ) (st : (RatTable × RatTable) × Bool)
    (j : ℕ) : (RatTable × RatTable) × Bool :=
  let n := par.1.1
  let As := par.1.2
  let P := par.2
  let invCurr := ratMatrixInvViaSolve st.1.2
  let raw := if j % 2 == 0 then cpOpTable n As invCurr else cpDualTable n As invCurr
  let next := ratTableTrunc P raw
  let invPrev := ratMatrixInvViaSolve st.1.1
  let diff := ratTableSub (ratTableMul invPrev next) (ratTableId n)
  let dist := ratTableTrace (ratTableMul diff diff)
  ((st.1.2, next), st.2 || decide (6 * (n : ℚ) * dist < 1))

private def gPrimeNonsing (T : IntMatrixTuple) : Bool :=
  let n := T.dim
  let As := T.matrices.map (intTableToRat n)
  let I := ratTableId n
  ratRank (cpOpTable n As I) == n && ratRank (cpDualTable n As I) == n

/-- **Executable GGOW Algorithm `G'`** ([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2,
pp. 40-42]) implemented over `RatTable` using Bareiss-Jordan `ratRank` and `ratMatrixInvViaSolve`
with `ggowTruncBits`-bit dyadic truncation. -/
def algGPrimeTable (T : IntMatrixTuple) : Bool :=
  let n := T.dim
  let m := T.matrices.length
  let M := maxAbsEntry T
  let As := T.matrices.map (intTableToRat n)
  let P := ggowTruncBits n m M
  let I := ratTableId n
  let ns := gPrimeNonsing T
  let steps := if ns then List.range (ggowIterBound n m M + 1) else []
  let init : (RatTable × RatTable) × Bool :=
    ((I, if ns then ratTableTrunc P (cpDualTable n As I) else I), false)
  (steps.foldl (gPrimeStep ((n, As), P)) init).2

private theorem ratTable_ops_ofMatrix {m n : ℕ} (P : ℕ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (As : Fin m → Matrix (Fin n) (Fin n) ℚ) :
    ratTableId n = RowTable.ofMatrix (1 : Matrix (Fin n) (Fin n) ℚ) ∧
    ratTableTranspose (RowTable.ofMatrix A) = RowTable.ofMatrix Aᵀ ∧
    ratTableMul (RowTable.ofMatrix A) (RowTable.ofMatrix B) = RowTable.ofMatrix (A * B) ∧
    ratTableSub (RowTable.ofMatrix A) (RowTable.ofMatrix B) = RowTable.ofMatrix (A - B) ∧
    ratTableTrace (RowTable.ofMatrix A) = A.trace ∧
    ratTableTrunc P (RowTable.ofMatrix A) = RowTable.ofMatrix (A.map (truncRat P)) ∧
    cpOpTable n (List.ofFn fun i => RowTable.ofMatrix (As i)) (RowTable.ofMatrix A) =
      RowTable.ofMatrix (cpOp As A) ∧
    cpDualTable n (List.ofFn fun i => RowTable.ofMatrix (As i)) (RowTable.ofMatrix A) =
      RowTable.ofMatrix (cpDual As A) := by
  have heq {X : RatTable} {Y : Matrix (Fin n) (Fin n) ℚ} (hwf : X.WellFormed)
      (hr : X.numRows = n) (hc : X.numCols = n)
      (h : ∀ i j : Fin n, X.entry i.val j.val = Y i j) : X = RowTable.ofMatrix Y :=
    RowTable.eq_of_wellFormed_of_entry_eq hwf (RowTable.wellFormed_ofMatrix Y) hr hc
      fun r hr' c hc' => by
        rw [RowTable.entry_ofMatrix_of_lt Y (hr ▸ hr') (hc ▸ hc')]
        exact h ⟨r, hr ▸ hr'⟩ ⟨c, hc ▸ hc'⟩
  have htr (X : Matrix (Fin n) (Fin n) ℚ) :
      ratTableTranspose (RowTable.ofMatrix X) = RowTable.ofMatrix Xᵀ :=
    heq (RowTable.wellFormed_tabulate _ _ _) rfl rfl fun i j => by
      simp [ratTableTranspose, RowTable.entry_tabulate_of_lt, i.isLt, j.isLt]
  have hmul (X Y : Matrix (Fin n) (Fin n) ℚ) :
      ratTableMul (RowTable.ofMatrix X) (RowTable.ofMatrix Y) = RowTable.ofMatrix (X * Y) :=
    heq (RowTable.wellFormed_tabulate _ _ _) rfl rfl fun i j => by
      simp only [ratTableMul, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix,
        RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, Matrix.mul_apply, List.sum_map_range]
      exact Finset.sum_congr rfl fun k _ => by
        simp [RowTable.entry_ofMatrix_of_lt, i.isLt, j.isLt, k.isLt]
  have hcp (Bs : Fin m → Matrix (Fin n) (Fin n) ℚ) :
      cpOpTable n (List.ofFn fun i => RowTable.ofMatrix (Bs i)) (RowTable.ofMatrix A) =
        RowTable.ofMatrix (cpOp Bs A) :=
    heq (RowTable.wellFormed_tabulate _ _ _) rfl rfl fun r c => by
      simp only [cpOpTable, RowTable.entry_tabulate_of_lt _ r.isLt c.isLt, List.map_ofFn,
        Function.comp_def, cpOp, Matrix.sum_apply, List.sum_ofFn]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hmul, htr, hmul, RowTable.entry_ofMatrix_of_lt _ r.isLt c.isLt]
  refine ⟨heq (RowTable.wellFormed_tabulate _ _ _) rfl rfl fun i j => by
      simp [ratTableId, RowTable.entry_tabulate_of_lt, i.isLt, j.isLt, Matrix.one_apply,
        Fin.ext_iff],
    htr A, hmul A B,
    heq (RowTable.wellFormed_tabulate _ _ _) rfl rfl fun i j => by
      simp [ratTableSub, RowTable.entry_tabulate_of_lt, i.isLt, j.isLt],
    by simp only [ratTableTrace, RowTable.numRows_ofMatrix, Matrix.trace, Matrix.diag_apply,
         List.sum_map_range]
       exact Finset.sum_congr rfl fun i _ => RowTable.entry_ofMatrix_of_lt A i.isLt i.isLt,
    heq (RowTable.wellFormed_tabulate _ _ _) rfl rfl fun i j => by
      simp [ratTableTrunc, RowTable.entry_tabulate_of_lt, i.isLt, j.isLt],
    hcp As, ?_⟩
  rw [cpDualTable, cpDual_eq_cpOp_transpose, List.map_ofFn]
  simpa only [Function.comp_def, htr] using hcp (fun i => (As i)ᵀ)

private theorem ratMatrixInvViaSolve_ofMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : M.det ≠ 0) : ratMatrixInvViaSolve (RowTable.ofMatrix M) = RowTable.ofMatrix M⁻¹ :=
  RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_ofMatrix M⁻¹) rfl rfl fun r hr c hc => by
      rw [RowTable.entry_ofMatrix_of_lt M⁻¹ hr hc]
      exact ratMatrixInvViaSolve_entry M hM (RowTable.ofMatrix M) rfl rfl
        (RowTable.wellFormed_ofMatrix M)
        (fun i j => RowTable.entry_ofMatrix_of_lt M i.isLt j.isLt) ⟨r, hr⟩ ⟨c, hc⟩

private theorem map_intTableToRat_eq_ofFn (T : IntMatrixTuple) :
    T.matrices.map (intTableToRat T.dim) =
      List.ofFn fun k : Fin T.matrices.length => RowTable.ofMatrix (T.toMatrices ℚ k) := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  simp only [List.getElem_map, List.getElem_ofFn]
  refine RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_ofMatrix _) rfl rfl fun r hr c hc => ?_
  dsimp only [intTableToRat, RowTable.numRows_tabulate, RowTable.numCols_tabulate] at hr hc ⊢
  rw [RowTable.entry_tabulate_of_lt _ hr hc, RowTable.entry_ofMatrix_of_lt _ hr hc,
    IntMatrixTuple.toMatrices_apply, eq_intCast]
  rfl

private theorem gPrimeNonsing_eq_true_iff (T : IntMatrixTuple) :
    gPrimeNonsing T = true ↔
      (cpOp (T.toMatrices ℚ) 1).det ≠ 0 ∧ (cpDual (T.toMatrices ℚ) 1).det ≠ 0 := by
  have hops := ratTable_ops_ofMatrix 0 (1 : Matrix (Fin T.dim) (Fin T.dim) ℚ) 1 (T.toMatrices ℚ)
  unfold gPrimeNonsing
  simp only [map_intTableToRat_eq_ofFn, hops.1, hops.2.2.2.2.2.2.1, hops.2.2.2.2.2.2.2,
    Bool.and_eq_true, beq_iff_eq, ratRank_eq, RowTable.toMatrix_ofMatrix,
    Cslib.ForMathlib.Matrix.det_ne_zero_iff_rank_eq_card, Fintype.card_fin]
  rfl

private theorem gPrimeFold_spec (T : IntMatrixTuple) (hns : gPrimeNonsing T = true)
    {k : ℕ} (hk : k ≤ ggowIterBound T.dim T.matrices.length (maxAbsEntry T) + 1) :
    let n := T.dim
    let As := T.matrices.map (intTableToRat n)
    let P := ggowTruncBits n T.matrices.length (maxAbsEntry T)
    let st := (List.range k).foldl (gPrimeStep ((n, As), P))
      ((ratTableId n, ratTableTrunc P (cpDualTable n As (ratTableId n))), false)
    st.1.1 = RowTable.ofMatrix (truncSeqU (T.toMatrices ℚ) P k) ∧
    st.1.2 = RowTable.ofMatrix (truncSeqU (T.toMatrices ℚ) P (k + 1)) ∧
    (st.2 = true ↔ ∃ j < k, 6 * (n : ℚ) * truncDsDist (T.toMatrices ℚ) P j < 1) := by
  dsimp only
  set P := ggowTruncBits T.dim T.matrices.length (maxAbsEntry T)
  have hAs := map_intTableToRat_eq_ofFn T
  obtain ⟨hLdet, hRdet⟩ := (gPrimeNonsing_eq_true_iff T).mp hns
  have hL := (cpOp_posDef_iff_det_rat_ne_zero (T.toMatrices ℤ)).mpr
    (by simpa only [toMatrices_map_rat] using hLdet)
  have hR := (cpDual_posDef_iff_det_rat_ne_zero (T.toMatrices ℤ)).mpr
    (by simpa only [toMatrices_map_rat] using hRdet)
  have hdet (j : ℕ) (hj : j ≤ ggowIterBound T.dim T.matrices.length (maxAbsEntry T) + 2) :
      (truncSeqU (T.toMatrices ℚ) P j).det ≠ 0 := by
    rw [← toMatrices_map_rat]
    exact truncSeqU_det_ne_zero (T.toMatrices ℤ) (abs_toMatrices_le_maxAbsEntry T) hL hR
      (delta_ggowTruncBits_le T.dim T.matrices.length (maxAbsEntry T)) hj
  induction k with
  | zero =>
    have ho1 := ratTable_ops_ofMatrix P (1 : Matrix (Fin T.dim) (Fin T.dim) ℚ) 1 (T.toMatrices ℚ)
    have ho2 := ratTable_ops_ofMatrix P (cpDual (T.toMatrices ℚ) 1) 1 (T.toMatrices ℚ)
    simp [hAs, ho1.1, ho1.2.2.2.2.2.2.2, ho2.2.2.2.2.2.1]
  | succ k ih =>
    obtain ⟨hprev, hcurr, hacc⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [gPrimeStep]
    rw [hprev, hcurr, ratMatrixInvViaSolve_ofMatrix (hdet k (by omega)),
      ratMatrixInvViaSolve_ofMatrix (hdet (k + 1) (by omega)), hAs]
    set U0 := truncSeqU (T.toMatrices ℚ) P k
    set U1 := truncSeqU (T.toMatrices ℚ) P (k + 1)
    set U2 := truncSeqU (T.toMatrices ℚ) P (k + 2)
    have ho1 := ratTable_ops_ofMatrix P U1⁻¹ 1 (T.toMatrices ℚ)
    have hraw : (if (k % 2 == 0) = true then cpOpTable T.dim
          (List.ofFn fun i => RowTable.ofMatrix (T.toMatrices ℚ i)) (RowTable.ofMatrix U1⁻¹)
        else cpDualTable T.dim
          (List.ofFn fun i => RowTable.ofMatrix (T.toMatrices ℚ i)) (RowTable.ofMatrix U1⁻¹)) =
        RowTable.ofMatrix (if k % 2 = 0 then cpOp (T.toMatrices ℚ) U1⁻¹
          else cpDual (T.toMatrices ℚ) U1⁻¹) := by
      by_cases hm : k % 2 = 0 <;> simp [hm, ho1.2.2.2.2.2.2.1, ho1.2.2.2.2.2.2.2]
    have htr := (ratTable_ops_ofMatrix P
      (if k % 2 = 0 then cpOp (T.toMatrices ℚ) U1⁻¹ else cpDual (T.toMatrices ℚ) U1⁻¹) 1
      (T.toMatrices ℚ)).2.2.2.2.2.1
    have hdist : ratTableTrace (ratTableMul (ratTableSub (ratTableMul (RowTable.ofMatrix U0⁻¹)
        (RowTable.ofMatrix U2)) (ratTableId T.dim)) (ratTableSub (ratTableMul
          (RowTable.ofMatrix U0⁻¹) (RowTable.ofMatrix U2)) (ratTableId T.dim))) =
        truncDsDist (T.toMatrices ℚ) P k := by
      rw [ho1.1, (ratTable_ops_ofMatrix P U0⁻¹ U2 (T.toMatrices ℚ)).2.2.1,
        (ratTable_ops_ofMatrix P (U0⁻¹ * U2) 1 (T.toMatrices ℚ)).2.2.2.1,
        (ratTable_ops_ofMatrix P (U0⁻¹ * U2 - 1) (U0⁻¹ * U2 - 1) (T.toMatrices ℚ)).2.2.1,
        (ratTable_ops_ofMatrix P ((U0⁻¹ * U2 - 1) * (U0⁻¹ * U2 - 1)) 1 (T.toMatrices ℚ)).2.2.2.2.1,
        ← sq, truncDsDist_eq]
    rw [hraw, htr, ← truncSeqU_add_two (T.toMatrices ℚ) P k, hdist]
    rw [hAs] at hacc
    refine ⟨rfl, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, hacc, Nat.lt_succ_iff, le_iff_lt_or_eq]
    exact ⟨fun h => h.elim (fun ⟨j, hj, hlt⟩ => ⟨j, .inl hj, hlt⟩) fun hlt => ⟨k, .inr rfl, hlt⟩,
      fun ⟨j, hj, hlt⟩ => hj.elim (fun hj' => .inl ⟨j, hj', hlt⟩) fun hjeq => .inr (hjeq ▸ hlt)⟩

/-- **Exact agreement of executable `algGPrimeTable` with `algGPrimeDecide`** on every
`IntMatrixTuple`. -/
theorem algGPrimeTable_eq_algGPrimeDecide (T : IntMatrixTuple) :
    algGPrimeTable T = algGPrimeDecide (maxAbsEntry T) (T.toMatrices ℤ) := by
  apply Bool.eq_iff_iff.mpr
  rw [algGPrimeDecide_eq_true_iff, toMatrices_map_rat, ← and_assoc, ← gPrimeNonsing_eq_true_iff]
  unfold algGPrimeTable
  by_cases hns : gPrimeNonsing T = true
  · simp only [hns, ↓reduceIte, true_and]
    simpa only [Nat.lt_succ_iff] using (gPrimeFold_spec T hns le_rfl).2.2
  · simp [hns]

/-- **Unconditional correctness of executable GGOW Algorithm `G'`**
([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2, pp. 40-42]): `algGPrimeTable T = true`
if and only if `T.toMatrices ℚ` has full noncommutative rank. -/
@[simp, scoped grind =]
theorem algGPrimeTable_eq_true_iff (T : IntMatrixTuple) :
    algGPrimeTable T = true ↔ IsFullNCRank (T.toMatrices ℚ) := by
  rw [algGPrimeTable_eq_algGPrimeDecide, ← toMatrices_map_rat]
  refine ⟨fun h => (isFullNCRank_rat_iff_not_isRankDecreasing (T.toMatrices ℤ)).mpr
      (not_isRankDecreasing_of_algGPrimeDecide (T.toMatrices ℤ)
        (abs_toMatrices_le_maxAbsEntry T) h), fun hfull => ?_⟩
  rcases Nat.eq_zero_or_pos T.dim with hn0 | hn
  · rw [algGPrimeDecide_eq_true_iff]
    exact ⟨by simp [hn0], by simp [hn0], 0, Nat.zero_le _, by simp [hn0]⟩
  · exact algGPrimeDecide_eq_true_of_exists_exactIter_dsDist_lt (T.toMatrices ℤ)
      (abs_toMatrices_le_maxAbsEntry T)
      ((exists_exactIter_dsDist_lt_iff_isFullNCRank hn (T.toMatrices ℤ)
        (abs_toMatrices_le_maxAbsEntry T)).mpr hfull)

/-- Explicit polynomial upper bound on `(RatTable.enc U).length` for every truncated Algorithm `G'`
iterate `U = RowTable.ofMatrix (truncSeqU (T.toMatrices ℚ) P j)` as a function of the input
encoding length `L = (encIntMatrixTuple T).length`. -/
def gPrimeTableSizeBound (L : ℕ) : ℕ :=
  let tB := 2 + 648 * L ^ 3
  let pB := 12 * (tB + 1) ^ 2 * (1 + L * (5 * L + 1)) + 3 * (L + 1) + 8
  let bE := 2 * ((tB + 2) * (1 + L * (5 * L + 1)) + pB + 1) + (pB + 1) + 6
  tableMaxLen L L bE

/-- Defining equation for `gPrimeTableSizeBound`. -/
theorem gPrimeTableSizeBound_eq (L : ℕ) :
    gPrimeTableSizeBound L =
      let tB := 2 + 648 * L ^ 3
      let pB := 12 * (tB + 1) ^ 2 * (1 + L * (5 * L + 1)) + 3 * (L + 1) + 8
      let bE := 2 * ((tB + 2) * (1 + L * (5 * L + 1)) + pB + 1) + (pB + 1) + 6
      tableMaxLen L L bE := by
  rfl

private theorem tuple_enc_bounds (T : IntMatrixTuple) :
    let L := (encIntMatrixTuple T).length
    1 ≤ L ∧ T.dim ≤ L ∧ T.matrices.length ≤ L ∧ maxAbsEntry T ≤ 2 ^ L := by
  intro L
  have hL : (encProd encUnary (encList IntTable.enc) (T.dim, T.matrices)).length = L := by
    rw [← encIntMatrixTuple_apply]
  have hdim : T.dim ≤ L := by
    simpa only [encUnary_apply, List.length_replicate] using
      (length_le_encProd_left encUnary (encList IntTable.enc) (T.dim, T.matrices)).trans_eq hL
  have hlist : (encList IntTable.enc T.matrices).length ≤ L :=
    (length_le_encProd_right encUnary (encList IntTable.enc) (T.dim, T.matrices)).trans_eq hL
  have hL1 : 1 ≤ L := by
    rw [← hL, length_encProd]
    exact (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _)
  refine ⟨hL1, hdim,
    (length_le_length_encList IntTable.enc T.matrices).trans hlist, ?_⟩
  rw [maxAbsEntry_eq]
  refine List.foldl_max_le (Nat.zero_le _) fun x hx => ?_
  obtain ⟨M, hM, hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨i, _, hx''⟩ := List.mem_flatMap.mp hx'
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx''
  have hMlen :=
    (SizedListEncoding.length_elem_le (encA := IntTable.enc) T.matrices M hM).trans hlist
  exact (IntTable.natAbs_entry_lt_two_pow_enc M i j).le.trans
    (Nat.pow_le_pow_right (by omega) hMlen)

/-- **Polynomial state-encoding size invariant** for GGOW Algorithm `G'`: whenever `T(1)` and
`T*(1)` are nonsingular, every truncated iterate `j ≤ ggowIterBound + 2` encodes as a `RatTable`
of bit length at most `gPrimeTableSizeBound (encIntMatrixTuple T).length`. -/
theorem length_enc_truncSeqU_le (T : IntMatrixTuple)
    (hL : (cpOp (T.toMatrices ℚ) 1).det ≠ 0) (hR : (cpDual (T.toMatrices ℚ) 1).det ≠ 0)
    {j : ℕ} (hj : j ≤ ggowIterBound T.dim T.matrices.length (maxAbsEntry T) + 2) :
    (RatTable.enc (RowTable.ofMatrix
      (truncSeqU (T.toMatrices ℚ)
        (ggowTruncBits T.dim T.matrices.length (maxAbsEntry T)) j))).length
      ≤ gPrimeTableSizeBound (encIntMatrixTuple T).length := by
  set L := (encIntMatrixTuple T).length
  set n := T.dim
  set m := T.matrices.length
  set M := maxAbsEntry T
  set P := ggowTruncBits n m M
  obtain ⟨hL1, hnL, hmL, hML⟩ := tuple_enc_bounds T
  have hLpow : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  have hclog1 : Nat.clog 2 (M * m * n) ≤ 3 * L := Nat.clog_le_of_le_pow <|
    (Nat.mul_le_mul (Nat.mul_le_mul hML (hmL.trans hLpow)) (hnL.trans hLpow)).trans_eq
      (by rw [← pow_add, ← pow_add, show L + L + L = 3 * L by omega])
  have hclog2 : Nat.clog 2 (M ^ 2 * n ^ 2 * m + 2) ≤ 5 * L + 1 := Nat.clog_le_of_le_pow <| by
    have hprod : M ^ 2 * n ^ 2 * m ≤ 2 ^ (5 * L) :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hML 2)
        (Nat.pow_le_pow_left (hnL.trans hLpow) 2)) (hmL.trans hLpow)).trans_eq
        (by rw [← pow_mul, ← pow_add, ← pow_add, show L * 2 + L * 2 + L = 5 * L by omega])
    have h2 : 2 ≤ 2 ^ (5 * L) :=
      (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.add_le_add hprod h2).trans_eq (by rw [pow_succ, mul_two])
  have hclog3 : Nat.clog 2 (n + 2) ≤ L + 1 := Nat.clog_le_of_le_pow <|
    (Nat.add_le_add (hnL.trans hLpow) ((pow_one 2).symm.trans_le
      (Nat.pow_le_pow_right (by omega) hL1))).trans_eq (by rw [pow_succ, mul_two])
  set tB := 2 + 648 * L ^ 3
  have htB : ggowIterBound n m M ≤ tB := by
    have h2 : 216 * (n ^ 2 * Nat.clog 2 (M * m * n)) ≤ 648 * L ^ 3 :=
      (Nat.mul_le_mul_left 216 (Nat.mul_le_mul (Nat.pow_le_pow_left hnL 2) hclog1)).trans_eq
        (by ring)
    simpa only [ggowIterBound, tB, mul_assoc] using Nat.add_le_add_left h2 2
  set pB := 12 * (tB + 1) ^ 2 * (1 + L * (5 * L + 1)) + 3 * (L + 1) + 8
  have hpB : P ≤ pB := by
    dsimp only [P, pB]
    rw [ggowTruncBits_eq]
    gcongr
  set bE := 2 * ((tB + 2) * (1 + L * (5 * L + 1)) + pB + 1) + (pB + 1) + 6
  have hle := RatTable.length_enc_le (M := RowTable.ofMatrix (truncSeqU (T.toMatrices ℚ) P j))
    (RowTable.wellFormed_ofMatrix _) (b := bE) fun r hr c hc => by
      dsimp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] at hr hc
      rw [RowTable.entry_ofMatrix_of_lt _ hr hc]
      set q := truncSeqU (T.toMatrices ℚ) P j ⟨r, hr⟩ ⟨c, hc⟩
      have hLpd := (cpOp_posDef_iff_det_rat_ne_zero (T.toMatrices ℤ)).mpr
        (by simpa only [toMatrices_map_rat] using hL)
      have hRpd := (cpDual_posDef_iff_det_rat_ne_zero (T.toMatrices ℤ)).mpr
        (by simpa only [toMatrices_map_rat] using hR)
      have hden : q.den ≤ 2 ^ pB :=
        (Nat.le_of_dvd (by positivity) (truncSeqU_den_dvd _ P j ⟨r, hr⟩ ⟨c, hc⟩)).trans
          (Nat.pow_le_pow_right (by omega) hpB)
      have hnum : q.num.natAbs ≤ 2 ^ ((tB + 2) * (1 + L * (5 * L + 1)) + pB) := by
        have h1 := truncSeqU_num_natAbs_le (T.toMatrices ℤ) (abs_toMatrices_le_maxAbsEntry T)
          hLpd hRpd hj ⟨r, hr⟩ ⟨c, hc⟩
        rw [toMatrices_map_rat] at h1
        have hj' : j ≤ tB + 2 := hj.trans (Nat.add_le_add_right htB 2)
        exact h1.trans (Nat.pow_le_pow_right (by omega) (by gcongr))
      have hsz1 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self
        ((tB + 2) * (1 + L * (5 * L + 1)) + pB)))
      have hsz2 := Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self pB))
      exact (length_encRat_le q hnum hden).trans (by omega)
  rw [gPrimeTableSizeBound_eq, tableMaxLen]
  dsimp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix, bE, pB, tB] at hle ⊢
  exact hle.trans (by gcongr)

/-- Dyadic truncation `truncRat` is computable in deterministic polynomial time for unary bit
precision and rational input. -/
theorem truncRat_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ => truncRat p.1 p.2) (encProd encUnary encRat) encRat :=
  (show ComputableInPolyTime
      (fun p : ℕ × ℚ => (Rat.floor (p.2 * (2 : ℚ) ^ p.1) : ℚ) / (2 : ℚ) ^ p.1)
      (encProd encUnary encRat) encRat by polytime).of_enc_eq fun p =>
    congrArg encRat (truncRat_eq p.1 p.2)

/-- GGOW iteration bound `ggowIterBound` is computable in polynomial time with unary output. -/
theorem ggowIterBound_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ggowIterBound p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encNat) encUnary := by
  unfold ggowIterBound
  have hc := ComputableInPolyTime.binary_clog_two.comp
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 * p.1.2 * p.1.1)
      (encProd (encProd encUnary encUnary) encNat) encNat)
  polytime

/-- GGOW truncation bit-precision `ggowTruncBits` is computable in polynomial time with unary
output. -/
theorem ggowTruncBits_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ggowTruncBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encNat) encUnary := by
  have ht := ggowIterBound_computableInPolyTime
  have hc1 := ComputableInPolyTime.binary_clog_two.comp (by polytime : ComputableInPolyTime
    (fun p : (ℕ × ℕ) × ℕ => p.2 ^ 2 * p.1.1 ^ 2 * p.1.2 + 2)
    (encProd (encProd encUnary encUnary) encNat) encNat)
  have hc2 := ComputableInPolyTime.binary_clog_two.comp
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + 2)
      (encProd (encProd encUnary encUnary) encNat) encNat)
  exact (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      12 * (ggowIterBound p.1.1 p.1.2 p.2 + 1) ^ 2 *
        (1 + p.1.1 * Nat.clog 2 (p.2 ^ 2 * p.1.1 ^ 2 * p.1.2 + 2)) +
      3 * Nat.clog 2 (p.1.1 + 2) + 8)
    (encProd (encProd encUnary encUnary) encNat) encUnary).of_enc_eq fun p =>
    congrArg encUnary (ggowTruncBits_eq p.1.1 p.1.2 p.2)

private theorem length_enc_ratTableId_le (T : IntMatrixTuple) :
    (RatTable.enc (ratTableId T.dim)).length ≤
      gPrimeTableSizeBound (encIntMatrixTuple T).length := by
  have h1 := RatTable.length_enc_le (M := ratTableId T.dim)
    (RowTable.wellFormed_tabulate _ _ _) (b := 6) fun r hr c hc => by
      have hr' : r < T.dim := hr
      have hc' : c < T.dim := hc
      rw [ratTableId, RowTable.entry_tabulate_of_lt _ hr' hc']
      split_ifs <;> simp
  rw [gPrimeTableSizeBound_eq, tableMaxLen]
  dsimp only [ratTableId, RowTable.numRows_tabulate, RowTable.numCols_tabulate] at h1 ⊢
  have hdim := (tuple_enc_bounds T).2.1
  refine h1.trans ?_
  gcongr
  exact Nat.le_add_left 6 _

/-- **Polynomial-time computability of executable GGOW Algorithm `G'`**
([GargGurvitsOliveiraWigderson2020, Sec. 4.2, Algorithm 2, pp. 40-42]): `algGPrimeTable` runs in
deterministic polynomial time on a multi-tape Turing machine under `encIntMatrixTuple`. -/
theorem algGPrimeTable_computableInPolyTime :
    ComputableInPolyTime algGPrimeTable encIntMatrixTuple encBool := by
  have hM := maxAbsEntry_computableInPolyTime
  have htr := truncRat_computableInPolyTime
  have ht := ggowIterBound_computableInPolyTime
  have hP := ggowTruncBits_computableInPolyTime
  have hAs : ComputableInPolyTime (fun T : IntMatrixTuple => T.matrices.map (intTableToRat T.dim))
      encIntMatrixTuple (encList RatTable.enc) := by polytime [intTableToRat, RowTable.tabulate]
  have hns : ComputableInPolyTime gPrimeNonsing encIntMatrixTuple encBool := by
    polytime [gPrimeNonsing, cpDualTable, cpOpTable, ratTableMul, ratTableTranspose, ratTableId,
      RowTable.tabulate]
  refine (ComputableInPolyTime.snd (encProd RatTable.enc RatTable.enc) encBool).comp
    (ComputableInPolyTime.foldlWith_spec
      (encP := encProd (encProd encUnary (encList RatTable.enc)) encUnary) (encA := encUnary)
      (by polytime) (by polytime)
      (by polytime [ratTableTrunc, cpDualTable, cpOpTable, ratTableMul, ratTableTranspose,
        ratTableId, RowTable.tabulate])
      (by polytime [gPrimeStep, cpDualTable, cpOpTable, ratTableTrunc, ratTableSub, ratTableMul,
        ratTableTranspose, ratTableTrace, ratTableId, RowTable.tabulate])
      (fun T consumed st =>
        (gPrimeNonsing T = false ∧ st.1.1 = ratTableId T.dim ∧ st.1.2 = ratTableId T.dim) ∨
        (gPrimeNonsing T = true ∧ ∃ k ≤ ggowIterBound T.dim T.matrices.length (maxAbsEntry T) + 1,
          consumed = List.range k ∧
          let P := ggowTruncBits T.dim T.matrices.length (maxAbsEntry T)
          st.1.1 = RowTable.ofMatrix (truncSeqU (T.toMatrices ℚ) P k) ∧
          st.1.2 = RowTable.ofMatrix (truncSeqU (T.toMatrices ℚ) P (k + 1))))
      (fun T => by
        by_cases h : gPrimeNonsing T = true
        · have h0 := gPrimeFold_spec T h (Nat.zero_le _)
          exact .inr ⟨h, 0, Nat.zero_le _, rfl, by simpa [h] using h0.1, by simpa [h] using h0.2.1⟩
        · exact .inl ⟨Bool.eq_false_iff.mpr h, rfl, by simp [h]⟩)
      (fun T consumed st j hpre hinv => by
        rcases hinv with ⟨hf, -⟩ | ⟨ht', k, hk, hcon, hs1, hs2⟩
        · exact absurd hpre.length_le (by simp [hf])
        · simp only [ht', ↓reduceIte] at hpre
          have hlen : k + 1 ≤ ggowIterBound T.dim T.matrices.length (maxAbsEntry T) + 1 := by
            simpa [hcon] using hpre.length_le
          have hj : j = k := by
            simpa [hcon] using hpre.getElem (by simp [hcon] : k < (consumed ++ [j]).length)
          have hsp := gPrimeFold_spec T ht' (k := k + 1) (by omega)
          have hsp0 := gPrimeFold_spec T ht' (k := k) (by omega)
          dsimp only at hsp hsp0
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hsp
          refine .inr ⟨ht', k + 1, by omega, by simp [hcon, hj, List.range_succ], hs2, ?_⟩
          simpa only [gPrimeStep, hj, hs1, hs2, hsp0.1, hsp0.2.1] using hsp.2.1)
      (size := fun T => 2 * (2 * gPrimeTableSizeBound (encIntMatrixTuple T).length + 1 +
        gPrimeTableSizeBound (encIntMatrixTuple T).length) + 1 + 1)
      (by
        unfold gPrimeTableSizeBound tableMaxLen
        growth_poly)
      (fun T _ st _ hinv => by
        rw [length_encProd, length_encProd, encBool_apply, List.length_singleton]
        rcases hinv with ⟨_, hs1, hs2⟩ | ⟨ht', k, hk, _, hs1, hs2⟩
        · have hid := length_enc_ratTableId_le T
          rw [hs1, hs2]
          omega
        · obtain ⟨hL, hR⟩ := (gPrimeNonsing_eq_true_iff T).mp ht'
          have h1 := length_enc_truncSeqU_le T hL hR (j := k) (by omega)
          have h2 := length_enc_truncSeqU_le T hL hR (j := k + 1) (by omega)
          rw [hs1, hs2]
          omega)).1

end AlgGPrimeTable

/-! ### GGOW Theorem 1.1: `NoncommFullRank ∈ P` and `SINGULAR ∈ P` -/

section SingularInP

/-- Language of integer matrix tuples with full noncommutative rank over `ℚ`. -/
def NoncommFullRank : Set IntMatrixTuple :=
  {T | IsFullNCRank (T.toMatrices ℚ)}

/-- Membership characterization for `NoncommFullRank`. -/
@[simp, scoped grind =]
theorem mem_noncommFullRank_iff (T : IntMatrixTuple) :
    T ∈ NoncommFullRank ↔ IsFullNCRank (T.toMatrices ℚ) :=
  Iff.rfl

/-- **Noncommutative singularity language (`SINGULAR`)** ([GargGurvitsOliveiraWigderson2020,
Theorem 1.1, pp. 3-4]): integer matrix tuples with non-full noncommutative rank over `ℚ`. -/
def NoncommSingular : Set IntMatrixTuple :=
  {T | ¬ IsFullNCRank (T.toMatrices ℚ)}

/-- Membership characterization for `NoncommSingular`. -/
@[simp, scoped grind =]
theorem mem_noncommSingular_iff (T : IntMatrixTuple) :
    T ∈ NoncommSingular ↔ ¬ IsFullNCRank (T.toMatrices ℚ) :=
  Iff.rfl

/-- `NoncommSingular` is the exact complement of `NoncommFullRank`. -/
@[simp, scoped grind =]
theorem compl_noncommFullRank : NoncommFullRankᶜ = NoncommSingular := by
  ext T
  simp

/-- **GGOW Theorem 1.1 (full-rank form)** ([GargGurvitsOliveiraWigderson2020, Theorem 1.1,
pp. 3-4]): deciding full noncommutative rank of integer matrix tuples is in `P`. -/
theorem noncommFullRank_mem_P : NoncommFullRank ∈ Complexity.P encIntMatrixTuple :=
  ⟨algGPrimeTable, algGPrimeTable_computableInPolyTime, fun T =>
    (algGPrimeTable_eq_true_iff T).symm⟩

/-- **GGOW Theorem 1.1 (`SINGULAR ∈ P`)** ([GargGurvitsOliveiraWigderson2020, Theorem 1.1,
pp. 3-4]): the noncommutative singularity problem over `ℤ`/`ℚ` belongs to `P`. -/
theorem noncommSingular_mem_P : NoncommSingular ∈ Complexity.P encIntMatrixTuple :=
  compl_noncommFullRank ▸ Complexity.compl_mem_P noncommFullRank_mem_P

end SingularInP

/-! ### GGOW Theorem 1.18 (`nc_rank ∈ P`) and Corollary 1.21 (factor-2 `maxRank` approximation) -/

section NCRankCompute

/-- Executable `IntMatrixTuple` realization of Swarat Chaudhuri's `barKraus` reduction tuple on
dimension `T.dim + k`. -/
def barKrausTuple (T : IntMatrixTuple) (k : ℕ) : IntMatrixTuple :=
  let n := T.dim
  let padded := T.matrices.map fun M =>
    RowTable.tabulate (n + k) (n + k) fun r c => if r < n && c < n then M.entry r c else 0
  let topRight := (List.range n).flatMap fun i =>
    (List.range k).map fun j =>
      RowTable.tabulate (n + k) (n + k) fun r c => if r == i && c == n + j then 1 else 0
  let botLeft := (List.range k).flatMap fun j =>
    (List.range n).map fun i =>
      RowTable.tabulate (n + k) (n + k) fun r c => if r == n + j && c == i then 1 else 0
  ⟨n + k, padded ++ topRight ++ botLeft⟩

/-- Defining equation for `barKrausTuple`. -/
theorem barKrausTuple_eq (T : IntMatrixTuple) (k : ℕ) :
    barKrausTuple T k =
      ⟨T.dim + k,
        (T.matrices.map fun M =>
          RowTable.tabulate (T.dim + k) (T.dim + k) fun r c =>
            if r < T.dim && c < T.dim then M.entry r c else 0) ++
        ((List.range T.dim).flatMap fun i =>
          (List.range k).map fun j =>
            RowTable.tabulate (T.dim + k) (T.dim + k) fun r c =>
              if r == i && c == T.dim + j then 1 else 0) ++
        ((List.range k).flatMap fun j =>
          (List.range T.dim).map fun i =>
            RowTable.tabulate (T.dim + k) (T.dim + k) fun r c =>
              if r == T.dim + j && c == i then 1 else 0)⟩ := by
  rfl

/-- Dimension of `barKrausTuple T k` is `T.dim + k`. -/
@[simp, scoped grind =]
theorem barKrausTuple_dim (T : IntMatrixTuple) (k : ℕ) :
    (barKrausTuple T k).dim = T.dim + k := by
  rfl

/-- Matrix count of `barKrausTuple T k` is `T.matrices.length + (T.dim * k + k * T.dim)`. -/
@[simp, scoped grind =]
theorem barKrausTuple_matrices_length (T : IntMatrixTuple) (k : ℕ) :
    (barKrausTuple T k).matrices.length = T.matrices.length + (T.dim * k + k * T.dim) := by
  simp only [barKrausTuple_eq, List.length_append, List.length_map, List.length_flatMap,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

private theorem padTop_mul_padTop_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (r c : Fin (n + k)) :
    ((padTop ℚ n k)ᵀ * A * padTop ℚ n k) r c =
      if hr : r.val < n then if hc : c.val < n then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, padTop_apply]
  by_cases hc : c.val < n
  · rw [Finset.sum_eq_single ⟨c.val, hc⟩
      (fun b _ hb => by simp [Fin.ext_iff, Fin.val_ne_of_ne hb]) (by simp)]
    by_cases hr : r.val < n
    · rw [Finset.sum_eq_single ⟨r.val, hr⟩
        (fun a _ ha => by simp [Fin.ext_iff, Fin.val_ne_of_ne ha]) (by simp)]
      simp [hr, hc]
    · simp [hr, Fin.ext_iff, show ∀ a : Fin n, a.val ≠ r.val from fun a => by omega]
  · simp [hc, Fin.ext_iff, show ∀ b : Fin n, b.val ≠ c.val from fun b => by omega]

private theorem pad_single_apply {n k : ℕ} (i : Fin n) (j : Fin k) (r c : Fin (n + k)) :
    ((padTop ℚ n k)ᵀ * Matrix.single i j (1 : ℚ) * padBot ℚ n k) r c =
      (if r.val = i.val ∧ c.val = n + j.val then 1 else 0) ∧
    ((padBot ℚ n k)ᵀ * Matrix.single j i (1 : ℚ) * padTop ℚ n k) r c =
      (if r.val = n + j.val ∧ c.val = i.val then 1 else 0) := by
  have h1 (r c : Fin (n + k)) :
      ((padTop ℚ n k)ᵀ * Matrix.single i j (1 : ℚ) * padBot ℚ n k) r c =
        if r.val = i.val ∧ c.val = n + j.val then 1 else 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, padTop_apply, padBot_apply, Matrix.single]
    rw [Finset.sum_eq_single j (fun b _ hb => mul_eq_zero_of_left
          (Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb]) _) (by simp),
      Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    by_cases hr : r.val = i.val <;> by_cases hc : c.val = n + j.val <;>
      simp [hr, hc, Fin.ext_iff, eq_comm]
  have htr : (padBot ℚ n k)ᵀ * Matrix.single j i (1 : ℚ) * padTop ℚ n k =
      ((padTop ℚ n k)ᵀ * Matrix.single i j (1 : ℚ) * padBot ℚ n k)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.transpose_single]
  exact ⟨h1 r c, by simp only [htr, Matrix.transpose_apply, h1 c r, and_comm]⟩

/-- `barKrausTuple T k` has the same noncommutative rank as `barKraus (T.toMatrices ℚ) k`. -/
@[simp, scoped grind =]
theorem isFullNCRank_barKrausTuple_iff (T : IntMatrixTuple) (k : ℕ) :
    IsFullNCRank ((barKrausTuple T k).toMatrices ℚ) ↔
      IsFullNCRank (barKraus (T.toMatrices ℚ) k) := by
  let tab (f : ℕ → ℕ → ℤ) := RowTable.tabulate (T.dim + k) (T.dim + k) f
  have hget (idx : Fin (barKrausTuple T k).matrices.length) (r c : Fin (T.dim + k)) :
      (barKrausTuple T k).toMatrices ℚ idx r c =
        (((barKrausTuple T k).matrices[idx]).entry r.val c.val : ℚ) :=
    (IntMatrixTuple.toMatrices_apply (barKrausTuple T k) ℚ idx r c).trans (eq_intCast _ _)
  have hpad (t : Fin T.matrices.length) (r c : Fin (T.dim + k)) :
      ((tab fun r c => if r < T.dim && c < T.dim then (T.matrices[t.val]).entry r c else 0).entry
          r.val c.val : ℚ) =
        barKraus (T.toMatrices ℚ) k (Fin.castAdd (T.dim * k + k * T.dim) t) r c := by
    rw [barKraus, Fin.append_left, padTop_mul_padTop_apply,
      RowTable.entry_tabulate_of_lt _ r.isLt c.isLt]
    simp only [IntMatrixTuple.toMatrices_apply, eq_intCast, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> simp_all
  have hunit (i : Fin T.dim) (j : Fin k) (r c : Fin (T.dim + k)) :
      ((tab fun r c => if r == i.val && c == T.dim + j.val then 1 else 0).entry r.val c.val : ℚ) =
        barKraus (T.toMatrices ℚ) k (Fin.natAdd T.matrices.length
          (Fin.castAdd (k * T.dim) (finProdFinEquiv (i, j)))) r c ∧
      ((tab fun r c => if r == T.dim + j.val && c == i.val then 1 else 0).entry r.val c.val : ℚ) =
        barKraus (T.toMatrices ℚ) k (Fin.natAdd T.matrices.length
          (Fin.natAdd (T.dim * k) (finProdFinEquiv (j, i)))) r c := by
    simp only [tab, barKraus, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply,
      (pad_single_apply i j r c).1, (pad_single_apply i j r c).2,
      RowTable.entry_tabulate_of_lt _ r.isLt c.isLt]
    simp
  have hnc : ncRank ((barKrausTuple T k).toMatrices ℚ) = ncRank (barKraus (T.toMatrices ℚ) k) := by
    refine ncRank_eq_of_nonzero_range (α := Fin (T.dim + k))
      (fun idx => .inr ?_) (fun idx => .inr ?_)
    · generalize hX : (barKrausTuple T k).matrices[idx] = X
      have hmem : X ∈ (barKrausTuple T k).matrices := hX ▸ List.getElem_mem idx.isLt
      simp only [barKrausTuple_eq, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_range] at hmem
      rcases hmem with (⟨M, hM, hMeq⟩ | ⟨i, hi, j, hj, hMeq⟩) | ⟨j, hj, i, hi, hMeq⟩
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hM
        exact ⟨_, Matrix.ext fun r c => by rw [hget, hX, ← hMeq, hpad ⟨t, ht⟩ r c]⟩
      · exact ⟨_, Matrix.ext fun r c => by rw [hget, hX, ← hMeq, (hunit ⟨i, hi⟩ ⟨j, hj⟩ r c).1]⟩
      · exact ⟨_, Matrix.ext fun r c => by rw [hget, hX, ← hMeq, (hunit ⟨i, hi⟩ ⟨j, hj⟩ r c).2]⟩
    · have hfind {X} (hX : X ∈ (barKrausTuple T k).matrices) {Y}
          (heq : ∀ r c : Fin (T.dim + k), (X.entry r.val c.val : ℚ) = Y r c) :
          ∃ i₁, (barKrausTuple T k).toMatrices ℚ i₁ = Y :=
        let ⟨t, ht, hteq⟩ := List.getElem_of_mem hX
        ⟨⟨t, ht⟩, Matrix.ext fun r c => (hget ⟨t, ht⟩ r c).trans
          (by simpa only [Fin.getElem_fin, hteq] using heq r c)⟩
      induction idx using Fin.addCases with
      | left l => exact hfind (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.getElem_mem l.isLt, rfl⟩))) (hpad l)
      | right idx' =>
        induction idx' using Fin.addCases with
        | left p =>
          obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
          exact hfind (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr
              ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩⟩))) (hunit i j · · |>.1)
        | right p =>
          obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
          exact hfind (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j.val,
            List.mem_range.mpr j.isLt, List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩⟩))
            (hunit i j · · |>.2)
  simp only [isFullNCRank_iff, hnc, barKrausTuple_dim]

/-- **Executable deterministic polynomial-time `nc_rank` algorithm**
([GargGurvitsOliveiraWigderson2020, Theorem 1.18, p. 10 & Appendix A.3 Lemma A.5]): scans
`c = 0, …, T.dim` using `algGPrimeTable` on `barKrausTuple T (c - 1)` to find the maximum rank
decrease and subtracts it from `T.dim`. -/
def ncRankCompute (T : IntMatrixTuple) : ℕ :=
  T.dim - ((List.range (T.dim + 1)).filter fun c =>
    decide (c = 0) || !algGPrimeTable (barKrausTuple T (c - 1))).foldl max 0

/-- Defining equation for `ncRankCompute`. -/
theorem ncRankCompute_eq (T : IntMatrixTuple) :
    ncRankCompute T =
      T.dim - ((List.range (T.dim + 1)).filter fun c =>
        decide (c = 0) || !algGPrimeTable (barKrausTuple T (c - 1))).foldl max 0 := by
  rfl

/-- **Exact correctness of `ncRankCompute`** ([GargGurvitsOliveiraWigderson2020, Theorem 1.18,
p. 10 & Appendix A.3 Lemma A.5]): `ncRankCompute T = ncRank (T.toMatrices ℚ)`. -/
@[simp, scoped grind =]
theorem ncRankCompute_eq_ncRank (T : IntMatrixTuple) :
    ncRankCompute T = ncRank (T.toMatrices ℚ) := by
  classical
  let oracle : (N K : ℕ) → (Fin K → Matrix (Fin N) (Fin N) ℤ) → Bool :=
    fun N K B => algGPrimeTable ⟨N, List.ofFn fun i => RowTable.ofMatrix (B i)⟩
  have hor : ∀ N K (B : Fin K → Matrix (Fin N) (Fin N) ℤ),
      oracle N K B = true ↔ ¬ IsRankDecreasing (fun i => (B i).map (Int.cast : ℤ → ℝ)) 1 := by
    intro N K B
    dsimp only [oracle]
    rw [algGPrimeTable_eq_true_iff, ← isFullNCRank_rat_iff_not_isRankDecreasing]
    have hto (i : Fin (List.ofFn fun i : Fin K => RowTable.ofMatrix (B i)).length) :
        (⟨N, List.ofFn fun i => RowTable.ofMatrix (B i)⟩ : IntMatrixTuple).toMatrices ℚ i =
          (B (finCongr (List.length_ofFn) i)).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun r c => by
        simp only [IntMatrixTuple.toMatrices_apply, Fin.getElem_fin, List.getElem_ofFn,
          RowTable.entry_ofMatrix_of_lt _ r.isLt c.isLt, Matrix.map_apply, eq_intCast]
        rfl
    have hnc := ncRank_eq_of_nonzero_range (A₁ := (⟨N, List.ofFn fun i =>
        RowTable.ofMatrix (B i)⟩ : IntMatrixTuple).toMatrices ℚ)
      (A₂ := fun i => (B i).map (Int.cast : ℤ → ℚ))
      (fun i => .inr ⟨finCongr List.length_ofFn i, (hto i).symm⟩)
      (fun j => .inr ⟨(finCongr List.length_ofFn).symm j, by simp [hto]⟩)
    simp only [isFullNCRank_iff, hnc]
  have hsub := sub_maxRankDecreaseVia_eq_ncRank oracle hor (T.toMatrices ℤ)
  rw [toMatrices_map_rat] at hsub
  rw [← hsub, ncRankCompute_eq, maxRankDecreaseVia]
  congr 1
  let P (c : ℕ) : Prop := c = 0 ∨ oracle _ _ (barKraus (T.toMatrices ℤ) (c - 1)) = false
  have hPiff (c : ℕ) :
      (decide (c = 0) || !algGPrimeTable (barKrausTuple T (c - 1))) = true ↔ P c := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', P]
    refine or_congr_right ?_
    rw [Bool.eq_false_iff, Bool.eq_false_iff, ne_eq, ne_eq, algGPrimeTable_eq_true_iff,
      isFullNCRank_barKrausTuple_iff, hor, ← isFullNCRank_rat_iff_not_isRankDecreasing]
    have hmap : (fun i => (barKraus (T.toMatrices ℤ) (c - 1) i).map (Int.cast : ℤ → ℚ)) =
        barKraus (T.toMatrices ℚ) (c - 1) := by
      let f : ℤ →+* ℚ := Int.castRingHom ℚ
      have hE : (padTop ℤ T.dim (c - 1)).map f = padTop ℚ T.dim (c - 1) :=
        Matrix.ext fun i j => by simp [padTop, apply_ite f]
      have hF : (padBot ℤ T.dim (c - 1)).map f = padBot ℚ T.dim (c - 1) :=
        Matrix.ext fun i j => by simp [padBot, apply_ite f]
      funext l
      change (barKraus (T.toMatrices ℤ) (c - 1) l).map f = _
      induction l using Fin.addCases with
      | left l =>
        rw [barKraus, barKraus, Fin.append_left, Fin.append_left, Matrix.map_mul, Matrix.map_mul,
          transpose_map, hE]
        exact congrArg (fun X => (padTop ℚ T.dim (c - 1))ᵀ * X * padTop ℚ T.dim (c - 1))
          (congrFun (toMatrices_map_rat T) l)
      | right l =>
        induction l using Fin.addCases <;>
          simp [barKraus, Matrix.map_mul, transpose_map, hE, hF, Matrix.map_single]
    rw [hmap]
  refine le_antisymm (List.foldl_max_le (Nat.zero_le _) fun c hc => ?_) ?_
  · obtain ⟨hmem, hpred⟩ := List.mem_filter.mp hc
    exact Nat.le_findGreatest (Nat.lt_succ_iff.mp (List.mem_range.mp hmem)) ((hPiff c).mp hpred)
  · exact List.mem_le_foldl_max <| List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.findGreatest_le (P := P) T.dim)),
        (hPiff _).mpr (Nat.findGreatest_spec (P := P) (Nat.zero_le T.dim) (.inl rfl))⟩

/-- **GGOW Theorem 1.18** ([GargGurvitsOliveiraWigderson2020, Theorem 1.18, p. 10 & Appendix A.3
Lemma A.5]): computing `nc_rank` of an integer matrix tuple runs in deterministic polynomial time
on a multi-tape Turing machine. -/
theorem ncRankCompute_computableInPolyTime :
    ComputableInPolyTime ncRankCompute encIntMatrixTuple encUnary := by
  have hbar : ComputableInPolyTime (fun p : IntMatrixTuple × ℕ => barKrausTuple p.1 p.2)
      (encProd encIntMatrixTuple encUnary) encIntMatrixTuple := by
    unfold barKrausTuple
    refine encIntMatrixTuple_mk_polyTime (by polytime) <|
      ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ?_ ?_) ?_
    · refine ComputableInPolyTime.mapWithInput (by polytime) <|
        IntTable.enc_mk_polyTime (by polytime) (by polytime) <|
          Cslib.computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime)
    · refine ComputableInPolyTime.flatMapWithInput (by polytime) <|
        ComputableInPolyTime.mapWithInput (by polytime) <|
          IntTable.enc_mk_polyTime (by polytime) (by polytime) <|
            Cslib.computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime)
    · refine ComputableInPolyTime.flatMapWithInput (by polytime) <|
        ComputableInPolyTime.mapWithInput (by polytime) <|
          IntTable.enc_mk_polyTime (by polytime) (by polytime) <|
            Cslib.computableInPolyTime_tabulateTable (by polytime) (by polytime) (by polytime)
  have hfilt : ComputableInPolyTime (fun T : IntMatrixTuple =>
      (List.range (T.dim + 1)).filter fun c =>
        decide (c = 0) || !algGPrimeTable (barKrausTuple T (c - 1)))
      encIntMatrixTuple (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by polytime) <|
      ComputableInPolyTime.bool_or' (by polytime)
        (ComputableInPolyTime.bool_not.comp
          (algGPrimeTable_computableInPolyTime.comp
            (hbar.comp ((ComputableInPolyTime.fst encIntMatrixTuple encUnary).prod
              (ComputableInPolyTime.unary_sub'
                (ComputableInPolyTime.snd encIntMatrixTuple encUnary)
                (ComputableInPolyTime.const 1))))))
  unfold ncRankCompute
  exact ComputableInPolyTime.unary_sub' (by polytime)
    ((ComputableInPolyTime.unary_foldl_max 0).comp hfilt)

/-- `ncRankCompute T` upper-bounds the commutative maximum rank `maxRank (T.toMatrices ℚ)`. -/
theorem maxRank_le_ncRankCompute (T : IntMatrixTuple) :
    maxRank (T.toMatrices ℚ) ≤ ncRankCompute T :=
  (ncRankCompute_eq_ncRank T).symm ▸ maxRank_le_ncRank (T.toMatrices ℚ)

scoped grind_pattern maxRank_le_ncRankCompute => ncRankCompute T

/-- `ncRankCompute T` is at most twice the commutative maximum rank `maxRank (T.toMatrices ℚ)`
([FortinReutenauer2004]; [GargGurvitsOliveiraWigderson2020, Theorem 1.20 & Corollary 1.21,
p. 10]). -/
theorem ncRankCompute_le_two_mul_maxRank (T : IntMatrixTuple) :
    ncRankCompute T ≤ 2 * maxRank (T.toMatrices ℚ) :=
  (ncRankCompute_eq_ncRank T).symm ▸ ncRank_le_two_mul_maxRank (T.toMatrices ℚ) (by
    rw [ENat.card_eq_top_of_infinite]
    exact WithTop.coe_lt_top _)

scoped grind_pattern ncRankCompute_le_two_mul_maxRank => ncRankCompute T

/-- **GGOW Corollary 1.21** ([FortinReutenauer2004]; [GargGurvitsOliveiraWigderson2020,
Theorem 1.20 & Corollary 1.21, p. 10]): deterministic polynomial-time factor-2 approximation of
commutative maximum rank `maxRank` over `ℚ`. -/
theorem commRankApprox_computableInPolyTime :
    ∃ f : IntMatrixTuple → ℕ,
      ComputableInPolyTime f encIntMatrixTuple encUnary ∧
      ∀ T : IntMatrixTuple,
        maxRank (T.toMatrices ℚ) ≤ f T ∧ f T ≤ 2 * maxRank (T.toMatrices ℚ) :=
  ⟨ncRankCompute, ncRankCompute_computableInPolyTime,
    fun T => ⟨maxRank_le_ncRankCompute T, ncRankCompute_le_two_mul_maxRank T⟩⟩

end NCRankCompute

/-! ### Noncommutative Edmonds' problem (`NoncommSDIT ∈ P`) on `SymbolicLinearMatrix` -/

section NoncommSDITSection

/-- Rational `A.dim × A.dim` coefficient matrix of formal indeterminate `X v` in a
`SymbolicLinearMatrix`. -/
def symbolicCoeffMatrix (A : SymbolicLinearMatrix) (v : ℕ) :
    Matrix (Fin A.dim) (Fin A.dim) ℚ :=
  Matrix.of fun i j =>
    ((A.terms.map fun t =>
      if t.row = i.val ∧ t.col = j.val ∧ t.var = v then t.coeff else 0).sum : ℚ)

/-- Entrywise formula for `symbolicCoeffMatrix`. -/
@[simp, scoped grind =]
theorem symbolicCoeffMatrix_apply (A : SymbolicLinearMatrix) (v : ℕ) (i j : Fin A.dim) :
    symbolicCoeffMatrix A v i j =
      ((A.terms.map fun t =>
        if t.row = i.val ∧ t.col = j.val ∧ t.var = v then t.coeff else 0).sum : ℚ) := by
  rfl

/-- **Noncommutative Edmonds' problem (`NoncommSDIT`)** on `SymbolicLinearMatrix`: symbolic linear
matrices whose family of variable coefficient matrices has full noncommutative rank over `ℚ`. -/
def NoncommSDIT : Set SymbolicLinearMatrix :=
  {A | IsFullNCRank (symbolicCoeffMatrix A)}

/-- Membership characterization for `NoncommSDIT`. -/
@[simp, scoped grind =]
theorem mem_noncommSDIT_iff (A : SymbolicLinearMatrix) :
    A ∈ NoncommSDIT ↔ IsFullNCRank (symbolicCoeffMatrix A) :=
  Iff.rfl

private def symbolicToTuple (A : SymbolicLinearMatrix) : IntMatrixTuple :=
  let vars := (A.terms.map SymbolicMatrixTerm.var).dedup
  ⟨A.dim, vars.map fun v =>
    RowTable.tabulate A.dim A.dim fun i j =>
      (A.terms.map fun t =>
        if decide (t.row = i) && decide (t.col = j) && decide (t.var = v) then t.coeff else 0).sum⟩

private theorem symbolicToTuple_ncRank_eq (A : SymbolicLinearMatrix) :
    ncRank ((symbolicToTuple A).toMatrices ℚ) = ncRank (symbolicCoeffMatrix A) := by
  have hent (v : ℕ) (i j : Fin A.dim) :
      (((A.terms.map fun t =>
        if decide (t.row = i.val) && decide (t.col = j.val) && decide (t.var = v) then t.coeff
        else 0).sum : ℤ) : ℚ) = symbolicCoeffMatrix A v i j := by
    rw [symbolicCoeffMatrix_apply, Int.cast_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => by
      simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  have hto (idx : Fin (symbolicToTuple A).matrices.length) (i j : Fin A.dim) :
      (symbolicToTuple A).toMatrices ℚ idx i j =
        (((symbolicToTuple A).matrices[idx]).entry i.val j.val : ℚ) :=
    (IntMatrixTuple.toMatrices_apply (symbolicToTuple A) ℚ idx i j).trans (eq_intCast _ _)
  refine ncRank_eq_of_nonzero_range (α := Fin A.dim) (fun idx => .inr ?_) (fun v => ?_)
  · have hmem : (symbolicToTuple A).matrices[idx] ∈ (symbolicToTuple A).matrices :=
      List.getElem_mem idx.isLt
    obtain ⟨v, _, hveq⟩ := List.mem_map.mp hmem
    refine ⟨v, Matrix.ext fun i j => ?_⟩
    rw [hto, ← hveq, RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, hent]
  · by_cases hv : v ∈ (A.terms.map SymbolicMatrixTerm.var).dedup
    · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (show RowTable.tabulate A.dim A.dim
          (fun i j => (A.terms.map fun t =>
            if decide (t.row = i) && decide (t.col = j) && decide (t.var = v) then t.coeff
            else 0).sum) ∈ (symbolicToTuple A).matrices from List.mem_map.mpr ⟨v, hv, rfl⟩)
      refine .inr ⟨⟨idx, hidx⟩, Matrix.ext fun (i j : Fin A.dim) => ?_⟩
      rw [hto ⟨idx, hidx⟩ i j, Fin.getElem_fin, hget, RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
        hent]
    · left
      ext i j
      simp only [symbolicCoeffMatrix_apply]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        have hne : t.var ≠ v := fun h => hv (List.mem_dedup.mpr (List.mem_map.mpr ⟨t, ht, h⟩))
        simp [hne]

/-- Commutative symbolic nonsingularity implies noncommutative nonsingularity:
`SDIT ⊆ NoncommSDIT`. -/
theorem mem_noncommSDIT_of_mem_SDIT {A : SymbolicLinearMatrix} (h : A ∈ SDIT) :
    A ∈ NoncommSDIT := by
  obtain ⟨α, hα⟩ := (mem_SDIT_iff_exists_det_evalMatrix_ne_zero A).mp h
  rw [mem_noncommSDIT_iff, isFullNCRank_iff]
  set vars := (A.terms.map SymbolicMatrixTerm.var).dedup
  let B : Fin vars.length → Matrix (Fin A.dim) (Fin A.dim) ℚ :=
    fun k => symbolicCoeffMatrix A vars[k]
  have hnc : ncRank B = ncRank (symbolicCoeffMatrix A) :=
    ncRank_eq_of_nonzero_range (fun k => .inr ⟨vars[k], rfl⟩) fun v => by
      by_cases hv : v ∈ vars
      · obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
        exact .inr ⟨⟨k, hk⟩, by simp [B, hvk]⟩
      · left
        ext i j
        simp only [symbolicCoeffMatrix_apply]
        exact List.sum_eq_zero fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          have hne : t.var ≠ v := fun h => hv (List.mem_dedup.mpr (List.mem_map.mpr ⟨t, ht, h⟩))
          simp [hne]
  have hcomb : ∑ k : Fin vars.length, (α vars[k] : ℚ) • B k =
      (A.evalMatrix α).map (Int.cast : ℤ → ℚ) := by
    ext i j
    have hswap (l : List SymbolicMatrixTerm) (hl : ∀ t ∈ l, t.var ∈ vars) :
        ∑ k : Fin vars.length, (α vars[k] : ℚ) *
          (l.map fun t => if t.row = i.val ∧ t.col = j.val ∧ t.var = vars[k] then
            (t.coeff : ℚ) else 0).sum =
        (l.map fun t => ((if t.row = i.val ∧ t.col = j.val then
            t.coeff * α t.var else 0 : ℤ) : ℚ)).sum := by
      induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
        rw [ih fun u hu => hl u (List.mem_cons_of_mem t hu)]
        congr 1
        obtain ⟨k₀, hk₀, hvk₀⟩ := List.getElem_of_mem (hl t List.mem_cons_self)
        rw [Finset.sum_eq_single ⟨k₀, hk₀⟩
          (fun k _ hne => by
            have hvne : t.var ≠ vars[k.val] := fun h => hne <|
              (List.nodup_iff_injective_getElem.mp (List.nodup_dedup _)) (h.symm.trans hvk₀.symm)
            simp [hvne])
          (fun h => (h (Finset.mem_univ _)).elim)]
        by_cases hij : t.row = i.val ∧ t.col = j.val <;> simp [hvk₀, hij, mul_comm]
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, B, symbolicCoeffMatrix_apply,
      Matrix.map_apply, SymbolicLinearMatrix.evalMatrix, Matrix.of_apply, Int.cast_list_sum,
      List.map_map, Function.comp_def] using
        hswap A.terms fun t ht => List.mem_dedup.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hdetQ : ((A.evalMatrix α).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have hm : ((A.evalMatrix α).map (Int.castRingHom ℚ)).det = ((A.evalMatrix α).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) _).symm
    change ((A.evalMatrix α).map (Int.castRingHom ℚ)).det ≠ 0
    rw [hm, Int.cast_ne_zero]
    exact hα
  have hrk : Fintype.card (Fin A.dim) ≤ maxRank B := by
    have h1 := rank_sum_smul_le_maxRank B (fun k => (α vars[k] : ℚ))
    rw [hcomb, Matrix.rank_of_det_ne_zero hdetQ] at h1
    exact h1
  rw [← hnc]
  exact le_antisymm (ncRank_le_card _) (hrk.trans (maxRank_le_ncRank _))

/-- **Noncommutative Edmonds' problem is in `P`** (`NoncommSDIT ∈ P encSymbolicLinearMatrix`,
contrasting with commutative `SDIT` in `SDIT.lean`). -/
theorem noncommSDIT_mem_P : NoncommSDIT ∈ Complexity.P encSymbolicLinearMatrix := by
  have hvars : ComputableInPolyTime
      (fun A : SymbolicLinearMatrix => (A.terms.map SymbolicMatrixTerm.var).dedup)
      encSymbolicLinearMatrix (encList encNat) :=
    ComputableInPolyTime.dedup (by polytime)
  have hcomp : ComputableInPolyTime symbolicToTuple encSymbolicLinearMatrix encIntMatrixTuple := by
    unfold symbolicToTuple
    refine encIntMatrixTuple_mk_polyTime (by polytime) <|
      ComputableInPolyTime.mapWithInput hvars <|
        IntTable.enc_mk_polyTime (by polytime) (by polytime) <|
          Cslib.computableInPolyTime_tabulateTable (by polytime) (by polytime) <|
            ComputableInPolyTime.intBin_sum.comp <|
              ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
  refine ⟨fun A => algGPrimeTable (symbolicToTuple A),
    algGPrimeTable_computableInPolyTime.comp hcomp, fun A => ?_⟩
  rw [algGPrimeTable_eq_true_iff, mem_noncommSDIT_iff, isFullNCRank_iff, isFullNCRank_iff,
    symbolicToTuple_ncRank_eq]
  rfl

end NoncommSDITSection

/-! ### Finite-evaluation full rank of integer formula matrices (cf. GGOW App. A.2, pp. 59-61) -/

section FormulaMatrixFullRank

/-- Square matrix of division-free integer non-commutative arithmetic formulas. -/
@[ext]
structure SquareIntFormulaMatrix where
  /-- Matrix dimension `n`. -/
  dim : ℕ
  /-- Number of non-commutative variables `m`. -/
  numVars : ℕ
  /-- `n × n` matrix of division-free formulas over `ℤ`. -/
  entries : Matrix (Fin dim) (Fin dim) (Formula (arithSignature ℤ) numVars)

/-- Injective encoding of `SquareIntFormulaMatrix` (`dim`, `numVars`, RPN token kinds/variable
indices in `encUnary`; integer constants in `encIntBin`) via `IntFormulaMatrix.ofMatrix` and
`encIntFormulaMatrix`. -/
def encSquareIntFormulaMatrix : SquareIntFormulaMatrix ↪ List Bool where
  toFun M := encIntFormulaMatrix (IntFormulaMatrix.ofMatrix M.entries)
  inj' M₁ M₂ h := by
    have hof := encIntFormulaMatrix.injective h
    rcases M₁ with ⟨d₁, m₁, Φ₁⟩
    rcases M₂ with ⟨d₂, m₂, Φ₂⟩
    have hd : d₁ = d₂ := by
      simpa only [IntFormulaMatrix.numRows_ofMatrix] using congrArg IntFormulaMatrix.numRows hof
    have hm : m₁ = m₂ := by
      simpa only [IntFormulaMatrix.numVars_ofMatrix] using congrArg IntFormulaMatrix.numVars hof
    subst hd hm
    exact congrArg (SquareIntFormulaMatrix.mk d₁ m₁) (IntFormulaMatrix.ofMatrix_injective hof)

/-- Unfolding equation for `encSquareIntFormulaMatrix`. -/
@[simp, scoped grind =]
theorem encSquareIntFormulaMatrix_apply (M : SquareIntFormulaMatrix) :
    encSquareIntFormulaMatrix M = encIntFormulaMatrix (IntFormulaMatrix.ofMatrix M.entries) := by
  rfl

/-- **Finite matrix-evaluation full-rank language for square integer division-free formula
matrices** (inspired by [GargGurvitsOliveiraWigderson2020, Appendix A.2 & Theorem A.4, pp. 59-61],
with Theorem A.4 as motivating background): `M` is accepted iff `evalFormulaMatrix M.entries X` is
invertible over `ℚ` for some finite blow-up size `d > 0` and matrix tuple
`X : Fin M.numVars → M_d(ℚ)`. Relative to GGOW Appendix A.2 / Theorem A.4 (exact free-skew-field
rank of rectangular matrices of noncommutative polynomials over `ℚ`, already using division-free
formulas per Appendix A.1, Definition A.1 (p. 57) and Proposition A.2 (p. 58)), this predicate is
restricted to square matrices with integer coefficients, tests finite rational matrix-evaluation
invertibility, and does not assert a free-skew-field rank correspondence. -/
def NoncommFormulaMatrixFullRank : Set SquareIntFormulaMatrix :=
  {M | ∃ d : ℕ, 0 < d ∧
    ∃ X : Fin M.numVars → Matrix (Fin d) (Fin d) ℚ,
      (evalFormulaMatrix M.entries X).det ≠ 0}

/-- Membership characterization for `NoncommFormulaMatrixFullRank`. -/
@[simp, scoped grind =]
theorem mem_noncommFormulaMatrixFullRank_iff (M : SquareIntFormulaMatrix) :
    M ∈ NoncommFormulaMatrixFullRank ↔
      ∃ d : ℕ, 0 < d ∧
        ∃ X : Fin M.numVars → Matrix (Fin d) (Fin d) ℚ,
          (evalFormulaMatrix M.entries X).det ≠ 0 :=
  Iff.rfl

/-- **Unconditional correctness of `algGPrimeTable ∘ higmanLinearize`** on every square integer
division-free formula matrix: relates the linear-matrix full-rank algorithm to finite rational
matrix-evaluation invertibility `NoncommFormulaMatrixFullRank` via the finite-evaluation Higman
bridge (inspired by [GargGurvitsOliveiraWigderson2020, Appendix A.2 & Theorem A.4, pp. 59-61];
does not assert GGOW Theorem A.4's exact free-skew-field rank correspondence for rectangular
matrices of noncommutative polynomials over `ℚ`). -/
theorem algGPrimeTable_higmanLinearize_eq_true_iff (M : SquareIntFormulaMatrix) :
    algGPrimeTable (higmanLinearize (IntFormulaMatrix.ofMatrix M.entries)) = true ↔
      M ∈ NoncommFormulaMatrixFullRank := by
  rw [algGPrimeTable_eq_true_iff, mem_noncommFormulaMatrixFullRank_iff]
  set T := higmanLinearize (IntFormulaMatrix.ofMatrix M.entries)
  constructor
  · intro hfull
    obtain ⟨B, hB⟩ := (isFullNCRank_iff_exists_blowUp_det_ne_zero (T.toMatrices ℚ)
      (d := max 1 (T.dim - 1)) (Nat.lt_of_lt_of_le one_pos (le_max_left 1 _))
      (by simp)).mp hfull
    exact ⟨max 1 (T.dim - 1), Nat.lt_of_lt_of_le one_pos (le_max_left 1 _),
      (exists_det_higmanLinearize_toMatrices_ne_zero_iff (K := ℚ) M.entries).mpr
        ⟨B, by simpa [blowUp_eq] using hB⟩⟩
  · rintro ⟨d, hd, X, hX⟩
    obtain ⟨B, hB⟩ :=
      (exists_det_higmanLinearize_toMatrices_ne_zero_iff (K := ℚ) M.entries).mp ⟨X, hX⟩
    rw [isFullNCRank_iff_exists_blowUpRank_eq]
    refine ⟨d, hd, le_antisymm
      (by simpa [Nat.mul_comm] using blowUpRank_le_left (T.toMatrices ℚ) d d) ?_⟩
    have hrk : (blowUp (T.toMatrices ℚ) B).rank = Fintype.card (Fin T.dim) * d := by
      rw [Matrix.rank_of_det_ne_zero (by simpa [blowUp_eq] using hB), Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact hrk ▸ rank_blowUp_le_blowUpRank (T.toMatrices ℚ) B

/-- **Finite-evaluation full-rank decision for square integer division-free formula matrices is
in `P`** (inspired by [GargGurvitsOliveiraWigderson2020, Appendix A.2 & Theorem A.4, pp. 59-61],
with Theorem A.4 as motivating background): deciding whether a square integer division-free
noncommutative formula matrix admits an invertible finite rational matrix evaluation belongs to
`P`. Relative to GGOW Appendix A.2 / Theorem A.4 (which already uses division-free formulas for
rectangular matrices of noncommutative polynomials over `ℚ` per Appendix A.1, Definition A.1
(p. 57) and Proposition A.2 (p. 58); the paper's rational-expression identity test with division
is Corollary 1.10, p. 8), this result differs in square shape, integer coefficients, and testing
finite-evaluation full rank rather than computing exact free-skew-field rank. -/
theorem noncommFormulaMatrixFullRank_mem_P :
    NoncommFormulaMatrixFullRank ∈ Complexity.P encSquareIntFormulaMatrix :=
  ⟨fun M => algGPrimeTable (higmanLinearize (IntFormulaMatrix.ofMatrix M.entries)),
    (algGPrimeTable_computableInPolyTime.comp higmanLinearize_computableInPolyTime).comp
      (ComputableInPolyTime.of_eq fun _ => rfl),
    fun M => (algGPrimeTable_higmanLinearize_eq_true_iff M).symm⟩

/-- Evaluating a formula with vanishing `noncommPolynomial` yields `0` in every ring `R`
(one-direction noncommutative PIT soundness). -/
theorem evalZ_eq_zero_of_noncommPolynomial_eq_zero {R : Type*} [Ring R] {m : ℕ}
    {F : Formula (arithSignature ℤ) m} (hF : F.noncommPolynomial = 0) (x : Fin m → R) :
    evalZ x F = 0 := by
  have hlift : ∀ G : Formula (arithSignature ℤ) m,
      FreeAlgebra.lift ℤ x G.noncommPolynomial = evalZ x G := fun G => by
    induction G with
    | input i => simp [evalZ, Formula.eval]
    | gate op args ih =>
      cases op with
      | const c => simp [evalZ, Formula.eval, arithInterpretationWith]
      | add => simp [evalZ, Formula.eval, arithInterpretationWith, ih 0, ih 1]
      | mul => simp [evalZ, Formula.eval, arithInterpretationWith, ih 0, ih 1]
  rw [← hlift F, hF, map_zero]

/-- If a row of `M : SquareIntFormulaMatrix` vanishes identically in `FreeAlgebra ℤ`, then `M`
cannot achieve invertible matrix evaluation over `ℚ` (hence `algGPrimeTable ∘ higmanLinearize`
rejects `M`). -/
theorem not_mem_noncommFormulaMatrixFullRank_of_row_noncommPolynomial_eq_zero
    (M : SquareIntFormulaMatrix) {i : Fin M.dim}
    (hrow : ∀ j : Fin M.dim, (M.entries i j).noncommPolynomial = 0) :
    M ∉ NoncommFormulaMatrixFullRank := by
  rintro ⟨d, hd, X, hdet⟩
  apply hdet
  refine Matrix.det_eq_zero_of_row_eq_zero (i, ⟨0, hd⟩) fun ⟨j, b⟩ => ?_
  simp [evalFormulaMatrix_apply, evalZ_eq_zero_of_noncommPolynomial_eq_zero (hrow j) X]

/-- One-direction `1 × 1` formula-matrix singularity corollary: if `F.noncommPolynomial = 0`, then
the `1 × 1` formula matrix `[F]` is singular (`∉ NoncommFormulaMatrixFullRank`). -/
theorem not_mem_noncommFormulaMatrixFullRank_single_of_noncommPolynomial_eq_zero {m : ℕ}
    {F : Formula (arithSignature ℤ) m} (hF : F.noncommPolynomial = 0) :
    (⟨1, m, fun _ _ => F⟩ : SquareIntFormulaMatrix) ∉ NoncommFormulaMatrixFullRank :=
  not_mem_noncommFormulaMatrixFullRank_of_row_noncommPolynomial_eq_zero ⟨1, m, fun _ _ => F⟩
    (i := 0) fun _ => hF

end FormulaMatrixFullRank

/-! ### Concrete boundary witnesses (`n = 0, 1`, zero tuple, `3 × 3` skew-symmetric, formula) -/

section BoundaryWitnesses

/-- `n = 0` empty tuple boundary witness: full rank `0`, accepted by `algGPrimeTable`. -/
private example :
    let T0 : IntMatrixTuple := ⟨0, []⟩
    algGPrimeTable T0 = true ∧ ncRankCompute T0 = 0 ∧ T0 ∈ NoncommFullRank := by
  intro T0
  have hfull : IsFullNCRank (T0.toMatrices ℚ) := by
    rw [isFullNCRank_iff]
    exact le_antisymm (ncRank_le_card _) (Nat.zero_le _)
  exact ⟨(algGPrimeTable_eq_true_iff T0).mpr hfull,
    (ncRankCompute_eq_ncRank T0).trans (by simpa [isFullNCRank_iff] using hfull), hfull⟩

/-- `n = 1` boundary witness (`[[3]]`, exercising the `ggowAlpha` `n = 1` fix): accepted with
`ncRankCompute = 1`. -/
private example :
    let T1 : IntMatrixTuple := ⟨1, [⟨1, 1, [[3]]⟩]⟩
    algGPrimeTable T1 = true ∧ ncRankCompute T1 = 1 ∧ T1 ∈ NoncommFullRank := by
  intro T1
  have hdet : (T1.toMatrices ℚ ⟨0, by decide⟩).det ≠ 0 := by
    simp [T1, RowTable.entry]
  have hfull : IsFullNCRank (T1.toMatrices ℚ) := by
    rw [isFullNCRank_iff]
    have hrk : 1 ≤ maxRank (T1.toMatrices ℚ) := by
      have h := rank_sum_smul_le_maxRank (T1.toMatrices ℚ) (fun _ => (1 : ℚ))
      have hsum : (∑ i : Fin T1.matrices.length, (1 : ℚ) • T1.toMatrices ℚ i) =
          T1.toMatrices ℚ ⟨0, by decide⟩ := by
        simp [T1]
      rw [hsum, Matrix.rank_of_det_ne_zero hdet] at h
      exact h
    exact le_antisymm (ncRank_le_card _) (hrk.trans (maxRank_le_ncRank _))
  exact ⟨(algGPrimeTable_eq_true_iff T1).mpr hfull,
    (ncRankCompute_eq_ncRank T1).trans (by simpa [isFullNCRank_iff] using hfull), hfull⟩

/-- Singular `2 × 2` zero tuple witness: rejected by `algGPrimeTable` with `ncRankCompute = 0`. -/
private example :
    let Z2 : IntMatrixTuple := ⟨2, [⟨2, 2, [[0, 0], [0, 0]]⟩]⟩
    algGPrimeTable Z2 = false ∧ ncRankCompute Z2 = 0 ∧ Z2 ∈ NoncommSingular := by
  intro Z2
  have hz : ∀ k : Fin Z2.matrices.length, Z2.toMatrices ℚ k = 0 := fun k => by
    ext r c
    fin_cases k
    fin_cases r <;> fin_cases c <;> simp [Z2, RowTable.entry]
  have hnc : ncRank (Z2.toMatrices ℚ) = 0 := (ncRank_eq_zero_iff _).mpr hz
  have hns : ¬ IsFullNCRank (Z2.toMatrices ℚ) := by simp [isFullNCRank_iff, hnc, Z2]
  exact ⟨Bool.eq_false_iff.mpr fun h => hns ((algGPrimeTable_eq_true_iff Z2).mp h),
    (ncRankCompute_eq_ncRank Z2).trans hnc, hns⟩

/-- `3 × 3` skew-symmetric tuple witness (`maxRank = 2`, `ncRank = 3`): accepted by
`algGPrimeTable`, `ncRankCompute = 3`, and separates `NoncommSDIT` from commutative `SDIT`. -/
private example :
    let S3 : IntMatrixTuple := ⟨3, List.ofFn fun i => RowTable.ofMatrix (skewSym3 ℤ i)⟩
    algGPrimeTable S3 = true ∧ ncRankCompute S3 = 3 ∧ maxRank (S3.toMatrices ℚ) = 2 := by
  intro S3
  have heq : S3.toMatrices ℚ = fun k : Fin S3.matrices.length =>
      skewSym3 ℚ (finCongr (by simp [S3]) k) := funext fun ⟨k, hk⟩ => Matrix.ext fun r c => by
    have hk' : k < 3 := by simpa [S3] using hk
    interval_cases k <;> fin_cases r <;> fin_cases c <;>
      simp [S3, skewSym3_zero, skewSym3_one, skewSym3_two, RowTable.entry_ofMatrix_of_lt]
  have hnc : ncRank (S3.toMatrices ℚ) = 3 := by
    rw [heq, ncRank_eq_of_nonzero_range (A₂ := skewSym3 ℚ)
      (fun k => .inr ⟨finCongr (by simp [S3]) k, rfl⟩)
      (fun j => .inr ⟨(finCongr (by simp [S3])).symm j, by simp⟩), ncRank_skewSym3]
  have hmax : maxRank (S3.toMatrices ℚ) = 2 := by
    rw [heq]
    have hcomp (c : Fin S3.matrices.length → ℚ) :
        ∑ k, c k • skewSym3 ℚ (finCongr (by simp [S3]) k) =
          ∑ j : Fin 3, c ((finCongr (by simp [S3])).symm j) • skewSym3 ℚ j :=
      Fintype.sum_equiv (finCongr (by simp [S3])) _ _ fun k => by simp
    refine le_antisymm ?_ ?_
    · obtain ⟨c, hc⟩ := exists_rank_sum_smul_eq_maxRank (fun k : Fin S3.matrices.length =>
        skewSym3 ℚ (finCongr (by simp [S3]) k))
      rw [← hc, hcomp]
      exact (rank_sum_smul_le_maxRank (skewSym3 ℚ) _).trans_eq maxRank_skewSym3
    · obtain ⟨c, hc⟩ := exists_rank_sum_smul_eq_maxRank (skewSym3 ℚ)
      have h2 := rank_sum_smul_le_maxRank
        (fun k : Fin S3.matrices.length => skewSym3 ℚ (finCongr (by simp [S3]) k))
        (fun k => c (finCongr (by simp [S3]) k))
      rw [hcomp] at h2
      simpa [maxRank_skewSym3, hc] using h2
  have hfull : IsFullNCRank (S3.toMatrices ℚ) := by simp [isFullNCRank_iff, hnc, S3]
  exact ⟨(algGPrimeTable_eq_true_iff S3).mpr hfull, (ncRankCompute_eq_ncRank S3).trans hnc, hmax⟩

/-- One-direction vanishing `noncommPolynomial` boundary witness (`x + (-1) * x` is singular). -/
private example :
    let F : Formula (arithSignature ℤ) 1 :=
      .gate .add ![.input 0, .gate .mul ![.gate (.const (-1)) Fin.elim0, .input 0]]
    F.noncommPolynomial = 0 ∧
      (⟨1, 1, fun _ _ => F⟩ : SquareIntFormulaMatrix) ∉ NoncommFormulaMatrixFullRank := by
  intro F
  have h0 : F.noncommPolynomial = 0 := by simp [F]
  exact ⟨h0, not_mem_noncommFormulaMatrixFullRank_single_of_noncommPolynomial_eq_zero h0⟩

end BoundaryWitnesses

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
