/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Sequence
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM Fraction-Free Gram–Bareiss Kernel Projection

This module formalizes Tardos's unweighted orthogonal kernel projection `(A * Aᵀ) y = A c`,
`p = c - Aᵀ y` on `Cslib.WordRAM` (`Basis.standard`) via fraction-free Sylvester–Bareiss
elimination (`CslibFrontier.Algorithms.LinearAlgebra.BareissElimination`), pairing with the pure
linear-algebra circuit-imbalance and Tardos rounding theory in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance`.

**Model and scope boundary:** Zero **layered least-squares (LLS)** scaling layers or weighted
least-squares steps ([VavasisYe1996], [DadushHuibertsNaturaVegh2024]) are formalized here.
Specifically, `bareissKernelProjectCode` implements Tardos's [Tardos1986] **unweighted**
orthogonal kernel projection in the super-logarithmic single-word regime
`w ≥ bareissGramWidth (m + n) L = Θ((m + n) · (L + log(m + n)))`, where `L` bounds the binary
bit-length of *both* `A` and `c` (`|entry| < 2 ^ L`) so that `m × m` Gram–Bareiss
subdeterminants execute in unit-cost `Basis.standard` instructions (not transdichotomous
`O(log N)` words or `L_c`-free word width). Paper-level citations are used; internal theorem and
page locators were not locally verified.

## Main definitions

* `Cslib.Algorithms.WordRAM.LinearProgramming.ProjectionInstance`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissGramWidth`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.workspaceLen`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.workspaceFootprint`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.ValidProjectionInput`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.ProjectionRegs`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.EncodesKernelProjection`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode`: input/output
  specifications and structured `Code .standard 32` routine for fraction-free Gram–Bareiss kernel
  projection on `Cslib.WordRAM`.

## Main results

* `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_not_readsWidth`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_isRandFree`,
  `Cslib.Algorithms.WordRAM.LinearProgramming.bareissKernelProjectCode_execWithin`: deterministic,
  width-oblivious execution of unweighted Gram–Bareiss kernel projection within
  `184 * (m + n + 1) ^ 3` `Basis.standard` instructions at word width
  `w ≥ bareissGramWidth (m + n) L`, preserving caller registers, framing memory writes to
  `workspaceFootprint`, and certifying `Signed.Fits (w - 2)` on output numerators/denominator.

## References

Formalized sources:
* [É. Tardos, *A strongly polynomial algorithm to solve combinatorial linear programs*][Tardos1986]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]

Background literature (context and unformalized extensions):
* [S. A. Vavasis and Y. Ye, *A primal-dual interior point method whose running time depends only on
  the constraint matrix*][VavasisYe1996]
* [D. Dadush, S. Huiberts, B. Natura, and L. A. Végh, *A scaling-invariant algorithm for linear
  programming whose running time depends only on the constraint
  matrix*][DadushHuibertsNaturaVegh2024]
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearProgramming

open Matrix Finset Submodule Cslib.LinearAlgebra.CircuitImbalance
open scoped Matrix BigOperators

/-! ## Section 4: WordRAM Fraction-Free Gram–Bareiss Kernel Projection Specification -/

/-- Packed WordRAM problem record for an `m × n` integer matrix `A` (`matEntries` in row-major
order) and `n`-vector objective `c` (`objEntries`); indices past the end of either list default to
`0` via `List.getD`. -/
structure ProjectionInstance where
  /-- Number of constraint rows `m`. -/
  rows : ℕ
  /-- Number of variables / columns `n`. -/
  cols : ℕ
  /-- Row-major integer entries of `A` (entries beyond `matEntries.length` default to `0`). -/
  matEntries : List ℤ
  /-- Integer entries of objective `c` (entries beyond `objEntries.length` default to `0`). -/
  objEntries : List ℤ

/-- Matrix `A : Matrix (Fin inst.rows) (Fin inst.cols) ℤ` decoded from `inst`. -/
@[expose] def ProjectionInstance.toMatrix (inst : ProjectionInstance) :
    Matrix (Fin inst.rows) (Fin inst.cols) ℤ :=
  Matrix.of fun i j => inst.matEntries.getD (i.val * inst.cols + j.val) 0

/-- Objective vector `c : Fin inst.cols → ℤ` decoded from `inst`. -/
@[expose] def ProjectionInstance.objVec (inst : ProjectionInstance) : Fin inst.cols → ℤ :=
  fun j => inst.objEntries.getD j.val 0

/-- Super-logarithmic single-word width certificate
`4 * (d + 2) * (2 * max L 1 + ⌈log₂(d + 3)⌉ + 2) = Θ(d · (L + log d))` for unweighted Gram–Bareiss
kernel projection at dimension budget `d = m + n` and entry bit-length `L` (bounding both `A` and
`c`) so that `m × m` Bareiss subdeterminants fit in single unit-cost `Basis.standard` machine
words. -/
@[expose] def bareissGramWidth (d L : ℕ) : ℕ :=
  4 * (d + 2) * (2 * max L 1 + Nat.clog 2 (d + 3) + 2)

/-! ### Register bank layout for `bareissKernelProjectCode` (`Code .standard 32`) -/

namespace ProjReg

/-- Row count `m = inst.rows` (caller input). -/
abbrev rows : Fin 32 := 9
/-- Column count `n = inst.cols` (caller input). -/
abbrev cols : Fin 32 := 10
/-- Base address of `m * n` encoded entries of `A` (caller input). -/
abbrev matBase : Fin 32 := 11
/-- Base address of `n` encoded entries of `c` (caller input). -/
abbrev objBase : Fin 32 := 12
/-- Base address of contiguous workspace block (caller input; holds `m × (m + 1)` table). -/
abbrev wsBase : Fin 32 := 13
/-- Sub-array of length `m` mapping each column `col < m` to its pivot row `< m` (or `m`). -/
private abbrev pivColBase : Fin 32 := 14
/-- Sub-array of length `m` marking used pivot rows (`0` or `1`). -/
private abbrev rowUsedBase : Fin 32 := 15
/-- Output sub-array of length `n + 1` storing `p_num[0..n-1]` and `p_den` at `outBase + n`. -/
abbrev outBase : Fin 32 := 16
/-- Table row stride `m + 1`. -/
private abbrev stride : Fin 32 := 17
/-- Constant `1`. -/
private abbrev one : Fin 32 := 18
/-- Constant `0` (`= Signed.encode 0`). -/
private abbrev zero : Fin 32 := 19
/-- Current Bareiss pivot determinant (`Signed.encode st.pivotDet`). -/
private abbrev prevDet : Fin 32 := 20
/-- Loop index `i`. -/
private abbrev idxI : Fin 32 := 21
/-- Loop index `j`. -/
private abbrev idxJ : Fin 32 := 22
/-- Loop index `k` / column index. -/
private abbrev idxK : Fin 32 := 23
/-- Selected pivot row for the active column (`rows` if none). -/
private abbrev pivRow : Fin 32 := 24
/-- Encoded pivot entry `T[pivRow, col]`. -/
private abbrev pivVal : Fin 32 := 25
/-- Saved encoded entry `T[i, col]` prior to updating row `i`. -/
private abbrev rowIC : Fin 32 := 26
/-- Signed accumulator register. -/
private abbrev acc : Fin 32 := 27
/-- Address temporary 1. -/
private abbrev addr1 : Fin 32 := 28
/-- Address temporary 2. -/
private abbrev addr2 : Fin 32 := 29
/-- Arithmetic temporary 1. -/
private abbrev tmp1 : Fin 32 := 30
/-- Arithmetic temporary 2. -/
private abbrev tmp2 : Fin 32 := 31

end ProjReg

/-- Number of workspace words `m * (m + 1) + 2 * m + (n + 1)` used by `bareissKernelProjectCode`. -/
@[expose] def workspaceLen (inst : ProjectionInstance) : ℕ :=
  inst.rows * (inst.rows + 1) + 2 * inst.rows + (inst.cols + 1)

/-- Finite memory footprint owned by the workspace of `bareissKernelProjectCode`. -/
@[expose] def workspaceFootprint (inst : ProjectionInstance) (x : Cslib.WordRAM.Data 32) :
    Finset ℕ :=
  (Cslib.WordRAM.Block.mk (x.regs ProjReg.wsBase) (workspaceLen inst)).footprint

/-- Calling-convention precondition for `bareissKernelProjectCode`: registers hold `(m, n)` and
disjoint input/workspace pointers whose address ranges fit in word size `w`, and input memory holds
the `Signed.encode`d entries of `A` and `c`. -/
@[expose] def ValidProjectionInput (w : ℕ) (inst : ProjectionInstance)
    (x : Cslib.WordRAM.Data 32) : Prop :=
  x.regs ProjReg.rows = inst.rows ∧
    x.regs ProjReg.cols = inst.cols ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.matBase + inst.rows * inst.cols) ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.objBase + inst.cols) ∧
    Cslib.WordRAM.Fits w (x.regs ProjReg.wsBase + workspaceLen inst) ∧
    Disjoint
      (Cslib.WordRAM.Block.mk (x.regs ProjReg.matBase) (inst.rows * inst.cols)).footprint
      (workspaceFootprint inst x) ∧
    Disjoint
      (Cslib.WordRAM.Block.mk (x.regs ProjReg.objBase) inst.cols).footprint
      (workspaceFootprint inst x) ∧
    (∀ k < inst.rows * inst.cols,
      x.mem (x.regs ProjReg.matBase + k) =
        Cslib.WordRAM.Signed.encode (inst.matEntries.getD k 0)) ∧
    (∀ j < inst.cols,
      x.mem (x.regs ProjReg.objBase + j) =
        Cslib.WordRAM.Signed.encode (inst.objEntries.getD j 0))

/-- Post-execution caller-register specification for `bareissKernelProjectCode`: input registers
`rows`, `cols`, `matBase`, `objBase`, and `wsBase` are preserved, and `outBase` addresses the
trailing `(cols + 1)`-word output slice inside `workspaceFootprint inst x`. (Registers `0 .. 8` are
scratch for `Cslib.WordRAM.Signed` subroutines, and registers `14, 15, 17 .. 31` are internal
scratch.) -/
structure ProjectionRegs (inst : ProjectionInstance)
    (x y : Cslib.WordRAM.Data 32) : Prop where
  /-- Row count register `ProjReg.rows` holds `inst.rows`. -/
  rows : y.regs ProjReg.rows = inst.rows
  /-- Column count register `ProjReg.cols` holds `inst.cols`. -/
  cols : y.regs ProjReg.cols = inst.cols
  /-- Matrix base pointer `ProjReg.matBase` is preserved. -/
  matBase : y.regs ProjReg.matBase = x.regs ProjReg.matBase
  /-- Objective base pointer `ProjReg.objBase` is preserved. -/
  objBase : y.regs ProjReg.objBase = x.regs ProjReg.objBase
  /-- Workspace base pointer `ProjReg.wsBase` is preserved. -/
  wsBase : y.regs ProjReg.wsBase = x.regs ProjReg.wsBase
  /-- Output pointer `ProjReg.outBase` addresses the trailing `cols + 1` words of workspace. -/
  outBase : y.regs ProjReg.outBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows

/-- Postcondition certifying that `y` stores at `y.regs ProjReg.outBase` (within unsigned word
width `w`) an exact integer representation `(p_num, p_den)` (`p_den ≠ 0`) of the unweighted
orthogonal projection of `c` onto `ker(A)` over `ℚ`, with every output integer fitting in signed
range `w - 2` for downstream `Cslib.WordRAM.Signed` arithmetic. -/
@[expose] def EncodesKernelProjection (w : ℕ) (y : Cslib.WordRAM.Data 32)
    (inst : ProjectionInstance) : Prop :=
  Cslib.WordRAM.Fits w (y.regs ProjReg.outBase + (inst.cols + 1)) ∧
    ∃ (pNum : Fin inst.cols → ℤ) (pDen : ℤ),
      pDen ≠ 0 ∧
        (∀ j : Fin inst.cols, Cslib.GenericRAM.Signed.Fits (w - 2) (pNum j)) ∧
        Cslib.GenericRAM.Signed.Fits (w - 2) pDen ∧
        (∀ j : Fin inst.cols,
          y.mem (y.regs ProjReg.outBase + j.val) = Cslib.WordRAM.Signed.encode (pNum j)) ∧
        y.mem (y.regs ProjReg.outBase + inst.cols) = Cslib.WordRAM.Signed.encode pDen ∧
        let p : Fin inst.cols → ℚ := fun j => (pNum j : ℚ) / (pDen : ℚ)
        let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ :=
          inst.toMatrix.map (Int.cast : ℤ → ℚ)
        let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
        AQ *ᵥ p = 0 ∧ cQ - p ∈ LinearMap.range AQᵀ.mulVecLin

section WordRAMCode

open Cslib.WordRAM

namespace BareissCode

/-- Initialize scalar constants, workspace sub-array bases, and `idxI = 0`. -/
private def initWorkspaceSetup : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.one ← #1;
  ProjReg.zero ← #0;
  ProjReg.prevDet ← #2;
  ProjReg.stride ← ProjReg.rows + ProjReg.one;
  ProjReg.tmp1 ← ProjReg.rows * ProjReg.stride;
  ProjReg.pivColBase ← ProjReg.wsBase + ProjReg.tmp1;
  ProjReg.rowUsedBase ← ProjReg.pivColBase + ProjReg.rows;
  ProjReg.outBase ← ProjReg.rowUsedBase + ProjReg.rows;
  ProjReg.idxI ← #0 ]

/-- Clear `pivColBase[i] ← rows` and `rowUsedBase[i] ← 0` for one row `i`. -/
private def initWorkspaceBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxI;
  *ProjReg.addr1 ← ProjReg.rows;
  ProjReg.addr2 ← ProjReg.rowUsedBase + ProjReg.idxI;
  *ProjReg.addr2 ← ProjReg.zero;
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Complete workspace initialization phase. -/
private def initWorkspaceCode : Cslib.WordRAM.Code .standard 32 :=
  .seq initWorkspaceSetup (.loop (.lt ProjReg.idxI ProjReg.rows) initWorkspaceBody)

/-- Accumulate `A[i, k] * c[k]` into `acc`. -/
private def gramRhsInnerBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.cols;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
  ProjReg.addr1 ← ProjReg.matBase + ProjReg.tmp1;
  Cslib.WordRAM.Signed.left ← *ProjReg.addr1;
  ProjReg.addr2 ← ProjReg.objBase + ProjReg.idxK;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← ProjReg.acc;
  Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
  ⟪Cslib.WordRAM.Signed.add (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]

/-- Accumulate `A[i, k] * A[j, k]` into `acc`. -/
private def gramMatInnerBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.cols;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
  ProjReg.addr1 ← ProjReg.matBase + ProjReg.tmp1;
  Cslib.WordRAM.Signed.left ← *ProjReg.addr1;
  ProjReg.tmp2 ← ProjReg.idxJ * ProjReg.cols;
  ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.idxK;
  ProjReg.addr2 ← ProjReg.matBase + ProjReg.tmp2;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← ProjReg.acc;
  Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
  ⟪Cslib.WordRAM.Signed.add (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]

/-- Compute entry `(i, j)` of `A * Aᵀ` and write to `wsBase + i * stride + j`. -/
private def gramMatColBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.acc ← #0;
  ProjReg.idxK ← #0;
  while ProjReg.idxK < ProjReg.cols do [ ⟪gramMatInnerBody⟫ ];
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  *ProjReg.addr1 ← ProjReg.acc;
  ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]

/-- Compute row `i` of the augmented Gram matrix `[A * Aᵀ | A *ᵥ c]`. -/
private def gramRowBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.acc ← #0;
  ProjReg.idxK ← #0;
  while ProjReg.idxK < ProjReg.cols do [ ⟪gramRhsInnerBody⟫ ];
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.rows;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  *ProjReg.addr1 ← ProjReg.acc;
  ProjReg.idxJ ← #0;
  while ProjReg.idxJ < ProjReg.rows do [ ⟪gramMatColBody⟫ ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Build the full `m × (m + 1)` augmented Gram matrix in `wsBase`. -/
private def buildGramCode : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.idxI ← #0;
  while ProjReg.idxI < ProjReg.rows do [ ⟪gramRowBody⟫ ] ]

/-- Scan row `idxI` to record the first unpivoted row with nonzero entry in column `idxK`. -/
private def findPivotBody : Cslib.WordRAM.Code .standard 32 := ram[
  if ProjReg.pivRow = ProjReg.rows then [
    ProjReg.addr1 ← ProjReg.rowUsedBase + ProjReg.idxI;
    ProjReg.tmp1 ← *ProjReg.addr1;
    if ProjReg.tmp1 = ProjReg.zero then [
      ProjReg.tmp2 ← ProjReg.idxI * ProjReg.stride;
      ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.idxK;
      ProjReg.addr2 ← ProjReg.wsBase + ProjReg.tmp2;
      ProjReg.tmp2 ← *ProjReg.addr2;
      if ProjReg.zero < ProjReg.tmp2 then [ ProjReg.pivRow ← ProjReg.idxI ]
      else [ ProjReg.pivRow ← ProjReg.pivRow ] ]
    else [ ProjReg.pivRow ← ProjReg.pivRow ] ]
  else [ ProjReg.pivRow ← ProjReg.pivRow ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Execute one Sylvester–Bareiss exact division update on cell `(idxI, idxJ)`. -/
private def bareissCellBody : Cslib.WordRAM.Code .standard 32 := ram[
  Cslib.WordRAM.Signed.left ← ProjReg.pivVal;
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr1;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  Cslib.WordRAM.Signed.left ← ProjReg.rowIC;
  ProjReg.tmp2 ← ProjReg.pivRow * ProjReg.stride;
  ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.idxJ;
  ProjReg.addr2 ← ProjReg.wsBase + ProjReg.tmp2;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← ProjReg.acc;
  Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
  ⟪Cslib.WordRAM.Signed.subtract (r := 23)⟫;
  Cslib.WordRAM.Signed.left ← Cslib.WordRAM.Signed.result;
  Cslib.WordRAM.Signed.right ← ProjReg.prevDet;
  ⟪Cslib.WordRAM.Signed.divide (r := 23)⟫;
  ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
  ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
  ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
  *ProjReg.addr1 ← Cslib.WordRAM.Signed.result;
  ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]

/-- Update row `idxI` during Bareiss elimination of column `idxK`. -/
private def bareissRowBody : Cslib.WordRAM.Code .standard 32 := ram[
  if ProjReg.idxI = ProjReg.pivRow then [ ProjReg.pivRow ← ProjReg.pivRow ]
  else [
    ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
    ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
    ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
    ProjReg.rowIC ← *ProjReg.addr1;
    ProjReg.idxJ ← #0;
    while ProjReg.idxJ < ProjReg.stride do [ ⟪bareissCellBody⟫ ] ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Eliminate column `idxK` of the `m × (m + 1)` augmented Gram table. -/
private def bareissColBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.pivRow ← ProjReg.rows;
  ProjReg.idxI ← #0;
  while ProjReg.idxI < ProjReg.rows do [ ⟪findPivotBody⟫ ];
  if ProjReg.pivRow < ProjReg.rows then [
    ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
    *ProjReg.addr1 ← ProjReg.pivRow;
    ProjReg.addr2 ← ProjReg.rowUsedBase + ProjReg.pivRow;
    *ProjReg.addr2 ← ProjReg.one;
    ProjReg.tmp1 ← ProjReg.pivRow * ProjReg.stride;
    ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
    ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
    ProjReg.pivVal ← *ProjReg.addr1;
    ProjReg.idxI ← #0;
    while ProjReg.idxI < ProjReg.rows do [ ⟪bareissRowBody⟫ ];
    ProjReg.prevDet ← ProjReg.pivVal ]
  else [
    ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
    *ProjReg.addr1 ← ProjReg.rows ];
  ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]

/-- Complete fraction-free Bareiss–Jordan elimination across columns `0 .. rows - 1`. -/
private def bareissElimCode : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.idxK ← #0;
  while ProjReg.idxK < ProjReg.rows do [ ⟪bareissColBody⟫ ] ]

/-- Subtract `A[col, j] * y_num[col]` for one pivot column `col = idxI`. -/
private def extractInnerBody : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxI;
  ProjReg.pivRow ← *ProjReg.addr1;
  if ProjReg.pivRow < ProjReg.rows then [
    ProjReg.tmp1 ← ProjReg.idxI * ProjReg.cols;
    ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
    ProjReg.addr1 ← ProjReg.matBase + ProjReg.tmp1;
    Cslib.WordRAM.Signed.left ← *ProjReg.addr1;
    ProjReg.tmp2 ← ProjReg.pivRow * ProjReg.stride;
    ProjReg.tmp2 ← ProjReg.tmp2 + ProjReg.rows;
    ProjReg.addr2 ← ProjReg.wsBase + ProjReg.tmp2;
    Cslib.WordRAM.Signed.right ← *ProjReg.addr2;
    ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
    Cslib.WordRAM.Signed.left ← ProjReg.acc;
    Cslib.WordRAM.Signed.right ← Cslib.WordRAM.Signed.result;
    ⟪Cslib.WordRAM.Signed.subtract (r := 23)⟫;
    ProjReg.acc ← Cslib.WordRAM.Signed.result ]
  else [ ProjReg.acc ← ProjReg.acc ];
  ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]

/-- Compute `p_num[j] = prevDet * c[j] - ∑_{col} A[col, j] * y_num[col]` into `outBase + j`. -/
private def extractColBody : Cslib.WordRAM.Code .standard 32 := ram[
  Cslib.WordRAM.Signed.left ← ProjReg.prevDet;
  ProjReg.addr1 ← ProjReg.objBase + ProjReg.idxJ;
  Cslib.WordRAM.Signed.right ← *ProjReg.addr1;
  ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
  ProjReg.acc ← Cslib.WordRAM.Signed.result;
  ProjReg.idxI ← #0;
  while ProjReg.idxI < ProjReg.rows do [ ⟪extractInnerBody⟫ ];
  ProjReg.addr1 ← ProjReg.outBase + ProjReg.idxJ;
  *ProjReg.addr1 ← ProjReg.acc;
  ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]

/-- Emit `p_num[0 .. cols - 1]` and `p_den` (`= prevDet`) to `outBase`. -/
private def extractProjCode : Cslib.WordRAM.Code .standard 32 := ram[
  ProjReg.idxJ ← #0;
  while ProjReg.idxJ < ProjReg.cols do [ ⟪extractColBody⟫ ];
  ProjReg.addr1 ← ProjReg.outBase + ProjReg.cols;
  *ProjReg.addr1 ← ProjReg.prevDet ]

end BareissCode

/-- Structured `Basis.standard` WordRAM routine (`¬ReadsWidth`, `IsRandFree`, zero GCD calls)
computing Tardos's (1986) unweighted minor-scaled orthogonal projection `(p_num, p_den)` of `c`
onto `ker(A)` via fraction-free Sylvester–Bareiss elimination of the normal Gram system
`[A * Aᵀ | A *ᵥ c]`. -/
def bareissKernelProjectCode : Cslib.WordRAM.Code .standard 32 :=
  .seq BareissCode.initWorkspaceCode
    (.seq BareissCode.buildGramCode
      (.seq BareissCode.bareissElimCode BareissCode.extractProjCode))

/-- `bareissKernelProjectCode` never queries the ambient word width `w`. -/
theorem bareissKernelProjectCode_not_readsWidth :
    ¬bareissKernelProjectCode.ReadsWidth := by
  decide

/-- `bareissKernelProjectCode` is purely deterministic (`IsRandFree`). -/
theorem bareissKernelProjectCode_isRandFree :
    bareissKernelProjectCode.IsRandFree := by
  decide

end WordRAMCode

/-! ### Algebraic Gram–Bareiss Bridge and Polynomial Word-Width Envelope -/

private def matGet (inst : ProjectionInstance) (i k : ℕ) : ℤ :=
  inst.matEntries.getD (i * inst.cols + k) 0

private def objGet (inst : ProjectionInstance) (k : ℕ) : ℤ :=
  inst.objEntries.getD k 0

private def gramRhsSum (inst : ProjectionInstance) (i len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, matGet inst i k * objGet inst k

private def gramMatSum (inst : ProjectionInstance) (i j len : ℕ) : ℤ :=
  ∑ k ∈ Finset.range len, matGet inst i k * matGet inst j k

private def augGramTable (inst : ProjectionInstance) : Cslib.LinearAlgebra.IntTable :=
  Cslib.RowTable.tabulate inst.rows (inst.rows + 1) fun i j =>
    if j < inst.rows then gramMatSum inst i j inst.cols
    else gramRhsSum inst i inst.cols

private theorem augGramTable_wellFormed (inst : ProjectionInstance) :
    (augGramTable inst).WellFormed :=
  Cslib.RowTable.wellFormed_tabulate _ _ _

private theorem augGramTable_dims (inst : ProjectionInstance) :
    (augGramTable inst).numRows = inst.rows ∧ (augGramTable inst).numCols = inst.rows + 1 :=
  ⟨rfl, rfl⟩

private theorem augGramTable_entry (inst : ProjectionInstance) {i j : ℕ}
    (hi : i < inst.rows) (hj : j < inst.rows + 1) :
    (augGramTable inst).entry i j =
      if j < inst.rows then gramMatSum inst i j inst.cols
      else gramRhsSum inst i inst.cols :=
  Cslib.RowTable.entry_tabulate_of_lt _ hi hj

private def pivOfCol (st : Cslib.LinearAlgebra.BareissState) (m col : ℕ) : ℕ :=
  match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) with
  | some (p, _) => p
  | none => m

private def gramBareissFinal (inst : ProjectionInstance) : Cslib.LinearAlgebra.BareissState :=
  Cslib.LinearAlgebra.bareissElimCols (augGramTable inst) inst.rows

private def gramYNum (inst : ProjectionInstance) (col : ℕ) : ℤ :=
  let st := gramBareissFinal inst
  let p := pivOfCol st inst.rows col
  if p < inst.rows then st.table.entry p inst.rows else 0

private def projExtractSum (inst : ProjectionInstance) (j len : ℕ) : ℤ :=
  (gramBareissFinal inst).pivotDet * objGet inst j -
    ∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col

private def projNumVec (inst : ProjectionInstance) (j : Fin inst.cols) : ℤ :=
  projExtractSum inst j.val inst.rows

private def projDenVal (inst : ProjectionInstance) : ℤ :=
  (gramBareissFinal inst).pivotDet

private theorem clearDenoms_intCast_eq (T : Cslib.LinearAlgebra.IntTable)
    (hT : T.WellFormed) :
    Cslib.LinearAlgebra.clearDenoms
        ⟨T.numRows, T.numCols, T.rows.map (List.map (Int.cast : ℤ → ℚ))⟩ = T := by
  let M : Cslib.LinearAlgebra.RatTable :=
    ⟨T.numRows, T.numCols, T.rows.map (List.map (Int.cast : ℤ → ℚ))⟩
  have hnorm : ∀ (i : ℕ) (hi : i < T.numRows),
      Cslib.LinearAlgebra.normalizedRatRow M i = (T.rows[i]'(hT.left ▸ hi)).map
        (Int.cast : ℤ → ℚ) := fun i hi => by
    have hi_len : i < T.rows.length := hT.left ▸ hi
    have hrow_len : (T.rows[i]'hi_len).length = T.numCols := hT.right _ (List.getElem_mem hi_len)
    refine List.ext_getElem (by simp [Cslib.LinearAlgebra.normalizedRatRow, M, hrow_len])
      fun j hj1 hj2 => ?_
    simp only [Cslib.LinearAlgebra.normalizedRatRow, List.getElem_map, List.getElem_range,
      Cslib.RowTable.entry, M, List.getD_eq_getElem?_getD]
    have hj_cols : j < T.numCols := by simpa [Cslib.LinearAlgebra.normalizedRatRow, M] using hj1
    have hj_rlen : j < (T.rows[i]'hi_len).length := hrow_len ▸ hj_cols
    simp [hi_len, hj_rlen]
  have hden1 : ∀ r : List ℤ,
      Cslib.LinearAlgebra.rowDenomProd (r.map (Int.cast : ℤ → ℚ)) = 1 := fun r => by
    unfold Cslib.LinearAlgebra.rowDenomProd
    induction r with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.map_cons, List.foldl_cons]
      simpa using ih
  have hclear : ∀ r : List ℤ,
      Cslib.LinearAlgebra.clearRow (r.map (Int.cast : ℤ → ℚ)) = r := fun r => by
    simp [Cslib.LinearAlgebra.clearRow, hden1 r, Function.comp_def]
  cases T with
  | mk nr nc rows =>
    dsimp only [Cslib.LinearAlgebra.clearDenoms, M] at hnorm ⊢
    congr 1
    refine List.ext_getElem (by simp [hT.left]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi_nr : i < nr := by simpa using hi1
    rw [hnorm i hi_nr, hclear]

/-- Rational normal-equation system `(A * Aᵀ) y = A c` paired with `augGramTable inst`. -/
private def gramRatSys (inst : ProjectionInstance) : Cslib.LinearAlgebra.LinearSystemInput :=
  let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
  let G : Matrix (Fin inst.rows) (Fin inst.rows) ℚ := AQ * AQᵀ
  let GTable : Cslib.LinearAlgebra.RatTable :=
    Cslib.RowTable.tabulate inst.rows inst.rows fun i j =>
      if h : i < inst.rows ∧ j < inst.rows then G ⟨i, h.left⟩ ⟨j, h.right⟩ else 0
  let rhsList : List ℚ :=
    (List.range inst.rows).map fun i => (gramRhsSum inst i inst.cols : ℚ)
  ⟨GTable, rhsList⟩

/-- Clearing denominators on the rational Gram normal system recovers `augGramTable inst`, and
the system is always consistent over `ℚ` via `ker A ⊔ range Aᵀ = ⊤`. -/
private theorem clearDenoms_gramRatSys_and_consistent (inst : ProjectionInstance) :
    let sys := gramRatSys inst
    let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
    let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
    sys.matrix.toMatrix = AQ * AQᵀ ∧
      (fun i : Fin inst.rows => sys.rhs.getD i.val 0) = AQ *ᵥ cQ ∧
      Cslib.LinearAlgebra.clearDenoms (Cslib.LinearAlgebra.augmentRatTable sys.matrix sys.rhs) =
        augGramTable inst ∧
      ∃ y : Fin inst.rows → ℚ, sys.matrix.toMatrix *ᵥ y =
        fun i : Fin inst.rows => sys.rhs.getD i.val 0 := by
  intro sys AQ cQ
  have hGTable_mat : sys.matrix.toMatrix = AQ * AQᵀ := by
    ext (i : Fin inst.rows) (j : Fin inst.rows)
    change sys.matrix.entry i.val j.val = (AQ * AQᵀ) i j
    dsimp only [sys, gramRatSys]
    rw [Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt, dite_eq_left ⟨i.isLt, j.isLt⟩]
  have hrhs_vec : (fun i : Fin inst.rows => sys.rhs.getD i.val 0) = AQ *ᵥ cQ := by
    ext i
    dsimp only [sys, gramRatSys]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    simp only [Option.map_some, Option.getD_some, mulVec, dotProduct, AQ, cQ,
      ProjectionInstance.toMatrix, ProjectionInstance.objVec, gramRhsSum, matGet, objGet,
      of_apply, map_apply, Int.cast_sum, Int.cast_mul]
    rw [← Fin.sum_univ_eq_sum_range]
  have haug_rat_eq : Cslib.LinearAlgebra.augmentRatTable sys.matrix sys.rhs =
      ⟨(augGramTable inst).numRows, (augGramTable inst).numCols,
        (augGramTable inst).rows.map (List.map (Int.cast : ℤ → ℚ))⟩ := by
    have hwf := augGramTable_wellFormed inst
    refine Cslib.RowTable.ext rfl rfl ?_
    dsimp only [Cslib.LinearAlgebra.augmentRatTable, sys, gramRatSys]
    refine List.ext_getElem (by simp [hwf.left, augGramTable_dims]) fun i hi1 hi2 => ?_
    have hi : i < inst.rows := by simpa using hi1
    have hi_rows : i < (augGramTable inst).rows.length :=
      hwf.left ▸ ((augGramTable_dims inst).left.symm ▸ hi)
    have hrow_len : ((augGramTable inst).rows[i]'hi_rows).length = inst.rows + 1 := by
      simpa [augGramTable_dims] using hwf.right _ (List.getElem_mem hi_rows)
    simp only [List.getElem_map, List.getElem_range]
    refine List.ext_getElem (by simp [Cslib.LinearAlgebra.normalizedRatRow, hrow_len])
      fun j hj1 hj2 => ?_
    have hj : j < inst.rows + 1 := by simpa [Cslib.LinearAlgebra.normalizedRatRow] using hj1
    have hget_rhs : ((augGramTable inst).rows[i]'hi_rows)[j]'(hrow_len ▸ hj) =
        (augGramTable inst).entry i j := by
      simp [Cslib.RowTable.entry, List.getD_eq_getElem?_getD, hi_rows, hrow_len ▸ hj]
    rw [List.getElem_map, hget_rhs, augGramTable_entry inst hi hj]
    by_cases hj_lt : j < inst.rows
    · rw [List.getElem_append_left (by simpa [Cslib.LinearAlgebra.normalizedRatRow] using hj_lt)]
      simp only [Cslib.LinearAlgebra.normalizedRatRow, List.getElem_map, List.getElem_range,
        Cslib.RowTable.entry_tabulate_of_lt _ hi hj_lt,
        dite_eq_left (⟨hi, hj_lt⟩ : i < inst.rows ∧ j < inst.rows),
        ite_eq_left hj_lt, Matrix.mul_apply, transpose_apply,
        ProjectionInstance.toMatrix, gramMatSum, matGet, of_apply, map_apply, Int.cast_sum,
        Int.cast_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    · have hj_eq : j = inst.rows := by omega
      subst hj_eq
      rw [List.getElem_append_right (by simp [Cslib.LinearAlgebra.normalizedRatRow])]
      simp [Cslib.LinearAlgebra.normalizedRatRow, List.getD_eq_getElem?_getD,
        List.getElem?_range hi]
  have hclear : Cslib.LinearAlgebra.clearDenoms
      (Cslib.LinearAlgebra.augmentRatTable sys.matrix sys.rhs) = augGramTable inst := by
    rw [haug_rat_eq]
    exact clearDenoms_intCast_eq (augGramTable inst) (augGramTable_wellFormed inst)
  refine ⟨hGTable_mat, hrhs_vec, hclear, ?_⟩
  rw [hGTable_mat, hrhs_vec]
  have htop : LinearMap.ker AQ.mulVecLin ⊔ LinearMap.range AQᵀ.mulVecLin = ⊤ := by
    rw [← dotOrthogonal_ker_mulVecLin AQ]
    exact sup_dotOrthogonal_eq_top (LinearMap.ker AQ.mulVecLin)
  have hmem : cQ ∈ (⊤ : Submodule ℚ (Fin inst.cols → ℚ)) := Submodule.mem_top
  rw [← htop, Submodule.mem_sup] at hmem
  obtain ⟨p₀, hp₀_ker, _, ⟨y₀, hy₀⟩, hsum⟩ := hmem
  refine ⟨y₀, ?_⟩
  have hAp₀ : AQ *ᵥ p₀ = 0 := by simpa using hp₀_ker
  have hcQ_eq : cQ = p₀ + AQᵀ *ᵥ y₀ := by
    rw [← hsum, ← hy₀]
    rfl
  rw [hcQ_eq, mulVec_add, hAp₀, zero_add]
  exact (mulVec_mulVec y₀ AQ AQᵀ).symm

/-- Over `ℚ`, the normal system `(A * Aᵀ) *ᵥ y = A *ᵥ c` is unconditionally consistent for every
matrix `A` (including rank-deficient `A`), and `projNumVec` / `projDenVal` yield the exact
orthogonal projection of `c` onto `ker(A)`. -/
private theorem gramBareiss_projection_correct (inst : ProjectionInstance) :
    projDenVal inst ≠ 0 ∧
      let p : Fin inst.cols → ℚ := fun j => (projNumVec inst j : ℚ) / (projDenVal inst : ℚ)
      let AQ : Matrix (Fin inst.rows) (Fin inst.cols) ℚ := inst.toMatrix.map (Int.cast : ℤ → ℚ)
      let cQ : Fin inst.cols → ℚ := fun j => (inst.objVec j : ℚ)
      AQ *ᵥ p = 0 ∧ cQ - p ∈ LinearMap.range AQᵀ.mulVecLin := by
  set st := gramBareissFinal inst
  have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  refine ⟨hinv.pivotDet_ne_zero, ?_⟩
  intro p AQ cQ
  set sys := gramRatSys inst
  obtain ⟨hGTable_mat, hrhs_vec, hclear_aug, hex_gram⟩ :=
    clearDenoms_gramRatSys_and_consistent inst
  obtain ⟨hsol_ok, hsol_none⟩ := Cslib.LinearAlgebra.ratSolve_spec sys
  cases hsol : (Cslib.LinearAlgebra.ratSolve sys).solution with
  | none => exact False.elim ((hsol_none.mp hsol) hex_gram)
  | some xList =>
    obtain ⟨-, hx_mulVec⟩ := hsol_ok xList hsol
    let ySol : Fin inst.rows → ℚ := fun col => xList.getD col.val 0
    have hx_eq : (AQ * AQᵀ) *ᵥ ySol = AQ *ᵥ cQ := by
      change sys.matrix.toMatrix *ᵥ ySol = fun i : Fin inst.rows => sys.rhs.getD i.val 0
        at hx_mulVec
      rwa [hGTable_mat, hrhs_vec] at hx_mulVec
    have hxList_eq : xList = (List.range inst.rows).map fun col =>
        match (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col) with
        | some (p, _) => Rat.divInt (st.table.entry p inst.rows) st.pivotDet
        | none => 0 := by
      have hG_cols : sys.matrix.numCols = inst.rows := rfl
      have hG_rows : sys.matrix.numRows = inst.rows := rfl
      dsimp only [Cslib.LinearAlgebra.ratSolve] at hsol
      rw [hG_cols, hG_rows, hclear_aug,
        show Cslib.LinearAlgebra.bareissElimCols (augGramTable inst) inst.rows = st from rfl]
        at hsol
      by_cases hcons : ((List.range inst.rows).all fun r =>
          st.pivotRows.contains r || decide (st.table.entry r inst.rows = 0)) = true
      · rw [ite_eq_left hcons] at hsol
        exact (Option.some.inj hsol).symm
      · rw [ite_eq_right hcons] at hsol
        cases hsol
    have hySol_val : ∀ col : Fin inst.rows,
        ySol col = (gramYNum inst col.val : ℚ) / (st.pivotDet : ℚ) := fun col => by
      dsimp only [ySol]
      rw [hxList_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range col.isLt, Option.map_some, Option.getD_some]
      cases hfind : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == col.val) with
      | none =>
        have hpiv_eq : pivOfCol st inst.rows col.val = inst.rows := by
          dsimp only [pivOfCol]
          rw [hfind]
        have hgy : gramYNum inst col.val = 0 := by
          dsimp only [gramYNum]
          rw [hpiv_eq, ite_eq_right (lt_irrefl _)]
        simp [hgy]
      | some pc =>
        obtain ⟨piv, cFound⟩ := pc
        have hpiv_lt : piv < inst.rows :=
          hinv.row_lt piv (List.of_mem_zip (List.mem_of_find?_eq_some hfind)).left
        have hpiv_eq : pivOfCol st inst.rows col.val = piv := by
          dsimp only [pivOfCol]
          rw [hfind]
        have hgy : gramYNum inst col.val = st.table.entry piv inst.rows := by
          dsimp only [gramYNum]
          rw [hpiv_eq, ite_eq_left hpiv_lt]
        dsimp only
        rw [hgy, Rat.divInt_eq_div]
    have hp_eq : p = cQ - AQᵀ *ᵥ ySol := by
      have hdenQ_ne : (st.pivotDet : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hinv.pivotDet_ne_zero
      ext j
      simp only [p, projNumVec, projExtractSum, projDenVal, Pi.sub_apply, mulVec, dotProduct,
        transpose_apply, AQ, cQ, ProjectionInstance.toMatrix, ProjectionInstance.objVec, matGet,
        objGet, of_apply, map_apply, hySol_val,
        show gramBareissFinal inst = st from rfl]
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      rw [sub_div, mul_div_cancel_left₀ _ hdenQ_ne, div_eq_mul_inv,
        mul_comm _ (st.pivotDet : ℚ)⁻¹, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun col _ => ?_
      ring
    refine ⟨?_, ⟨ySol, by rw [mulVecLin_apply, hp_eq, sub_sub_cancel]⟩⟩
    rw [hp_eq, mulVec_sub, mulVec_mulVec, hx_eq]
    exact sub_self (AQ *ᵥ cQ)

/-! ### Polynomial Signed Word-Width Bounds -/

private def gramBound (d L : ℕ) : ℕ :=
  (d + 1) * 2 ^ (2 * max L 1)

private def minorBound (m d L : ℕ) : ℕ :=
  Cslib.LinearAlgebra.stageEntryBound m (m + 1) (gramBound d L)

private def arithEnvelope (m d L : ℕ) : ℕ :=
  2 * minorBound m d L ^ 2

private theorem bareissGramWidth_ge_32 (d L : ℕ) : 32 ≤ bareissGramWidth d L := by
  unfold bareissGramWidth
  have h1 : 8 ≤ 4 * (d + 2) := by omega
  have h2 : 4 ≤ 2 * max L 1 + Nat.clog 2 (d + 3) + 2 := by
    have := le_max_right L 1
    omega
  exact (show 32 = 8 * 4 from rfl) ▸ Nat.mul_le_mul h1 h2

private theorem minorBound_pos (m d L : ℕ) : 1 ≤ minorBound m d L :=
  Cslib.LinearAlgebra.one_le_stageEntryBound m (m + 1) (gramBound d L)

private theorem gramBound_le_minorBound (m d L : ℕ) : gramBound d L ≤ minorBound m d L := by
  unfold minorBound Cslib.LinearAlgebra.stageEntryBound
  have hmin : min m (m + 1) = m := Nat.min_eq_left (Nat.le_succ m)
  rw [hmin]
  calc gramBound d L ≤ (gramBound d L + 1) ^ 1 := by simp
    _ ≤ (gramBound d L + 1) ^ (m + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos m)
    _ ≤ (m + 1).factorial * (gramBound d L + 1) ^ (m + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

private theorem two_pow_le_gramBound (d L : ℕ) : 2 ^ L ≤ gramBound d L := by
  unfold gramBound
  calc 2 ^ L ≤ 2 ^ (2 * max L 1) :=
        Nat.pow_le_pow_right (by decide) (by have := le_max_left L 1; omega)
    _ ≤ (d + 1) * 2 ^ (2 * max L 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem two_pow_mul_le_gramBound (d L : ℕ) : 2 ^ L * 2 ^ L ≤ gramBound d L := by
  unfold gramBound
  calc 2 ^ L * 2 ^ L ≤ 2 ^ (2 * max L 1) := by
        rw [← Nat.pow_add, ← two_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (le_max_left L 1))
    _ ≤ (d + 1) * 2 ^ (2 * max L 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem minorBound_mul_le_arithEnvelope (m d L : ℕ) :
    minorBound m d L * minorBound m d L ≤ arithEnvelope m d L := by
  unfold arithEnvelope
  rw [← sq]
  exact Nat.le_mul_of_pos_left _ (by decide)

private theorem minorBound_le_arithEnvelope (m d L : ℕ) :
    minorBound m d L ≤ arithEnvelope m d L := by
  calc minorBound m d L = minorBound m d L * 1 := (Nat.mul_one _).symm
    _ ≤ minorBound m d L * minorBound m d L := Nat.mul_le_mul_left _ (minorBound_pos m d L)
    _ ≤ arithEnvelope m d L := minorBound_mul_le_arithEnvelope m d L

private theorem gramBound_le_arithEnvelope (m d L : ℕ) :
    gramBound d L ≤ arithEnvelope m d L :=
  (gramBound_le_minorBound m d L).trans (minorBound_le_arithEnvelope m d L)

private theorem two_pow_le_minorBound (m d L : ℕ) : 2 ^ L ≤ minorBound m d L :=
  (two_pow_le_gramBound d L).trans (gramBound_le_minorBound m d L)

private theorem arithEnvelope_fits {m n L w : ℕ}
    (hw : bareissGramWidth (m + n) L ≤ w) :
    Cslib.GenericRAM.Signed.Fits (w - 2) (arithEnvelope m (m + n) L : ℤ) := by
  set d := m + n
  set L' := max L 1
  set c := Nat.clog 2 (d + 3)
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 d L).trans hw
  have hL'1 : 1 ≤ L' := le_max_right L 1
  have hclog : d + 3 ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (d + 3)
  have hm_le_d2 : m + 1 ≤ d + 2 := by omega
  have hm_le_pow : m + 1 ≤ 2 ^ c := (by omega : m + 1 ≤ d + 3).trans hclog
  have hfact : (m + 1).factorial ≤ 2 ^ (c * (d + 2)) := by
    calc (m + 1).factorial ≤ (m + 1) ^ (m + 1) := Nat.factorial_le_pow (m + 1)
      _ ≤ (2 ^ c) ^ (m + 1) := Nat.pow_le_pow_left hm_le_pow (m + 1)
      _ ≤ (2 ^ c) ^ (d + 2) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos c) hm_le_d2
      _ = 2 ^ (c * (d + 2)) := (Nat.pow_mul 2 c (d + 2)).symm
  have hgb_le : gramBound d L + 1 ≤ 2 ^ (2 * L' + c) := by
    have h1 : gramBound d L + 1 ≤ (d + 3) * 2 ^ (2 * L') := by
      unfold gramBound
      have hp : 1 ≤ 2 ^ (2 * L') := Nat.two_pow_pos _
      calc (d + 1) * 2 ^ (2 * L') + 1 ≤ (d + 1) * 2 ^ (2 * L') + 2 * 2 ^ (2 * L') := by omega
        _ = (d + 3) * 2 ^ (2 * L') := by ring
    calc gramBound d L + 1 ≤ (d + 3) * 2 ^ (2 * L') := h1
      _ ≤ 2 ^ c * 2 ^ (2 * L') := Nat.mul_le_mul_right _ hclog
      _ = 2 ^ (2 * L' + c) := by rw [← Nat.pow_add, Nat.add_comm]
  have hpow_gb : (gramBound d L + 1) ^ (m + 1) ≤ 2 ^ ((2 * L' + c) * (d + 2)) := by
    calc (gramBound d L + 1) ^ (m + 1) ≤ (2 ^ (2 * L' + c)) ^ (m + 1) :=
          Nat.pow_le_pow_left hgb_le (m + 1)
      _ ≤ (2 ^ (2 * L' + c)) ^ (d + 2) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) hm_le_d2
      _ = 2 ^ ((2 * L' + c) * (d + 2)) := (Nat.pow_mul 2 _ (d + 2)).symm
  have hminor : minorBound m d L ≤ 2 ^ ((2 * L' + 2 * c) * (d + 2)) := by
    unfold minorBound Cslib.LinearAlgebra.stageEntryBound
    rw [Nat.min_eq_left (Nat.le_succ m)]
    calc (m + 1).factorial * (gramBound d L + 1) ^ (m + 1)
        ≤ 2 ^ (c * (d + 2)) * 2 ^ ((2 * L' + c) * (d + 2)) := Nat.mul_le_mul hfact hpow_gb
      _ = 2 ^ (c * (d + 2) + (2 * L' + c) * (d + 2)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((2 * L' + 2 * c) * (d + 2)) := by
          congr 1
          ring
  have henv : arithEnvelope m d L ≤ 2 ^ (4 * (d + 2) * L' + 4 * (d + 2) * c + 1) := by
    unfold arithEnvelope
    calc 2 * minorBound m d L ^ 2
        ≤ 2 ^ 1 * (2 ^ ((2 * L' + 2 * c) * (d + 2))) ^ 2 := by
          rw [pow_one]
          exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hminor 2)
      _ = 2 ^ (1 + ((2 * L' + 2 * c) * (d + 2)) * 2) := by
          rw [← Nat.pow_mul, ← Nat.pow_add]
      _ = 2 ^ (4 * (d + 2) * L' + 4 * (d + 2) * c + 1) := by
          congr 1
          ring
  have hexp_lt : 4 * (d + 2) * L' + 4 * (d + 2) * c + 1 < w - 3 := by
    have hbg : 4 * (d + 2) * (2 * L' + c + 2) ≤ w := hw
    set A1 := 4 * (d + 2) * L'
    set A2 := 4 * (d + 2) * c
    have hexp2 : 4 * (d + 2) * (2 * L' + c + 2) = 2 * A1 + A2 + 8 * (d + 2) := by
      dsimp only [A1, A2]
      ring
    have hA1_pos : 8 ≤ A1 := by
      dsimp only [A1]
      exact (show 8 = 8 * 1 from rfl) ▸ Nat.mul_le_mul (by omega) hL'1
    omega
  have hstrict : arithEnvelope m d L < 2 ^ (w - 3) :=
    lt_of_le_of_lt henv (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt)
  have hwsub : (w - 2) - 1 = w - 3 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have hpos : (0 : ℤ) ≤ (2 ^ ((w - 2) - 1) : ℤ) := by positivity
    have hann : (0 : ℤ) ≤ (arithEnvelope m d L : ℤ) := Nat.cast_nonneg _
    linarith
  · rw [hwsub]
    exact_mod_cast hstrict

private theorem matGet_natAbs_lt {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L) (i k : ℕ) :
    (matGet inst i k).natAbs < 2 ^ L := by
  unfold matGet
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i * inst.cols + k < inst.matEntries.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hMagA _ (List.getElem_mem hlt)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact Nat.two_pow_pos L

private theorem objGet_natAbs_lt {inst : ProjectionInstance} {L : ℕ}
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) (k : ℕ) :
    (objGet inst k).natAbs < 2 ^ L := by
  unfold objGet
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : k < inst.objEntries.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hMagC _ (List.getElem_mem hlt)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
    exact Nat.two_pow_pos L

private theorem sum_range_natAbs_le (t B : ℕ) (f : ℕ → ℤ)
    (hf : ∀ k < t, (f k).natAbs ≤ B) :
    (∑ k ∈ Finset.range t, f k).natAbs ≤ t * B := by
  induction t with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (ih fun k hk => hf k (Nat.lt_succ_of_lt hk)) (hf u (Nat.lt_succ_self u)))

private theorem gramPartial_natAbs_le {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    {len : ℕ} (hlen : len ≤ inst.cols) (i j : ℕ) :
    (gramRhsSum inst i len).natAbs ≤ gramBound (inst.rows + inst.cols) L ∧
      (gramMatSum inst i j len).natAbs ≤ gramBound (inst.rows + inst.cols) L := by
  have h2L : 2 ^ L * 2 ^ L ≤ 2 ^ (2 * max L 1) := by
    rw [← Nat.pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (le_max_left L 1))
  have hcap : len * 2 ^ (2 * max L 1) ≤ gramBound (inst.rows + inst.cols) L := by
    unfold gramBound
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨(sum_range_natAbs_le len _ _ fun k _ => ?_).trans hcap,
    (sum_range_natAbs_le len _ _ fun k _ => ?_).trans hcap⟩
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le (objGet_natAbs_lt hMagC k).le).trans h2L
  · rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le (matGet_natAbs_lt hMagA j k).le).trans h2L

private theorem augGramTable_abs_le {inst : ProjectionInstance} {L : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (i : Fin (augGramTable inst).numRows) (j : Fin (augGramTable inst).numCols) :
    |(augGramTable inst).toMatrix i j| ≤ (gramBound (inst.rows + inst.cols) L : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le, Cslib.RowTable.toMatrix_apply,
    augGramTable_entry inst i.isLt j.isLt]
  obtain ⟨hRhs, hMat⟩ := gramPartial_natAbs_le hMagA hMagC le_rfl i.val j.val
  split_ifs
  exacts [hMat, hRhs]

private theorem bareissStage_natAbs_le {inst : ProjectionInstance} {L col : ℕ}
    {st : Cslib.LinearAlgebra.BareissState}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    (∀ i < inst.rows, ∀ j < inst.rows + 1,
      (st.table.entry i j).natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L) ∧
      st.pivotDet.natAbs ≤ minorBound inst.rows (inst.rows + inst.cols) L := by
  obtain ⟨htbl, hdet⟩ :=
    Cslib.LinearAlgebra.bareissInv_entry_bound hinv (augGramTable_abs_le hMagA hMagC)
  refine ⟨fun i hi j hj => ?_, ?_⟩
  · have h := htbl ⟨i, hi⟩ ⟨j, hj⟩
    rw [← Int.natCast_natAbs] at h
    exact Int.ofNat_le.mp h
  · rw [← Int.natCast_natAbs] at hdet
    exact Int.ofNat_le.mp hdet

private theorem projExtractPartial_natAbs_le {inst : ProjectionInstance} {L len : ℕ}
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hlen : len ≤ inst.rows) (j : ℕ) :
    (projExtractSum inst j len).natAbs ≤
      arithEnvelope inst.rows (inst.rows + inst.cols) L := by
  set M := minorBound inst.rows (inst.rows + inst.cols) L
  have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  obtain ⟨htbl, hdet⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hy_le : ∀ col, (gramYNum inst col).natAbs ≤ M := fun col => by
    dsimp only [gramYNum]
    split_ifs with hp
    · exact htbl _ hp inst.rows (Nat.lt_succ_self _)
    · simp
  have h2L_le_gb : 2 ^ L ≤ gramBound (inst.rows + inst.cols) L :=
    two_pow_le_gramBound (inst.rows + inst.cols) L
  have hm1_2L_le_2M : (inst.rows + 1) * 2 ^ L ≤ 2 * M := by
    unfold M minorBound Cslib.LinearAlgebra.stageEntryBound
    rw [Nat.min_eq_left (Nat.le_succ inst.rows)]
    have hpow : gramBound (inst.rows + inst.cols) L ≤
        (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1) := by
      calc gramBound (inst.rows + inst.cols) L
          ≤ (gramBound (inst.rows + inst.cols) L + 1) ^ 1 := by simp
        _ ≤ (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _)
    have hfact_ge : inst.rows + 1 ≤ 2 * (inst.rows + 1).factorial := by
      rcases inst.rows with _ | r
      · decide
      · change r + 2 ≤ 2 * (r + 2).factorial
        have hle : r + 2 ≤ (r + 2).factorial := Nat.self_le_factorial (r + 2)
        omega
    calc (inst.rows + 1) * 2 ^ L
        ≤ (2 * (inst.rows + 1).factorial) *
            (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1) :=
          Nat.mul_le_mul hfact_ge (h2L_le_gb.trans hpow)
      _ = 2 * ((inst.rows + 1).factorial *
            (gramBound (inst.rows + inst.cols) L + 1) ^ (inst.rows + 1)) := by ring
  have hsum_le : (∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col).natAbs ≤
      len * (2 ^ L * M) :=
    sum_range_natAbs_le len (2 ^ L * M) _ fun col _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (matGet_natAbs_lt hMagA col j).le (hy_le col)
  unfold projExtractSum arithEnvelope
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul]
  have hhead : (gramBareissFinal inst).pivotDet.natAbs * (objGet inst j).natAbs ≤ 2 ^ L * M := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (objGet_natAbs_lt hMagC j).le hdet
  calc (gramBareissFinal inst).pivotDet.natAbs * (objGet inst j).natAbs +
        (∑ col ∈ Finset.range len, matGet inst col j * gramYNum inst col).natAbs
      ≤ 2 ^ L * M + inst.rows * (2 ^ L * M) :=
        Nat.add_le_add hhead (hsum_le.trans (Nat.mul_le_mul_right _ hlen))
    _ = ((inst.rows + 1) * 2 ^ L) * M := by ring
    _ ≤ (2 * M) * M := Nat.mul_le_mul_right M hm1_2L_le_2M
    _ = 2 * M ^ 2 := by ring

/-! ### Checked `Cslib.WordRAM` Execution Proof for `bareissKernelProjectCode` -/

section WordRAMProof

open Cslib.WordRAM Cslib.WordRAM.Signed

variable {inst : ProjectionInstance} {x : Data 32}

private theorem execWithin_zero_reg (w : ℕ) (r : Fin 32) (y : Data 32) :
    ExecWithin (B := .standard) w (ram[ r ← #0 ]) y (y.set r 0) 1 :=
  (Exec.const (B := .standard) (Cslib.WordRAM.fits_zero w)).within

private theorem encode_eq_zero_iff {z : ℤ} : encode z = 0 ↔ z = 0 :=
  ⟨fun h => encode_injective h, fun h => h ▸ rfl⟩

private theorem zero_lt_encode_iff {z : ℤ} : 0 < encode z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, encode_eq_zero_iff]

/-- Persistent scalar and pointer registers `9 .. 19` invariant across Phases 0–3. -/
private structure BaseRegs (inst : ProjectionInstance) (x y : Data 32) : Prop where
  rows : y.regs ProjReg.rows = inst.rows
  cols : y.regs ProjReg.cols = inst.cols
  matBase : y.regs ProjReg.matBase = x.regs ProjReg.matBase
  objBase : y.regs ProjReg.objBase = x.regs ProjReg.objBase
  wsBase : y.regs ProjReg.wsBase = x.regs ProjReg.wsBase
  pivColBase : y.regs ProjReg.pivColBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1)
  rowUsedBase : y.regs ProjReg.rowUsedBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows
  outBase : y.regs ProjReg.outBase =
    x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
  stride : y.regs ProjReg.stride = inst.rows + 1
  one : y.regs ProjReg.one = 1
  zero : y.regs ProjReg.zero = 0

private abbrev PreservesBaseRegs (c : Code .standard 32) : Prop :=
  c.Preserves ProjReg.rows ∧ c.Preserves ProjReg.cols ∧
    c.Preserves ProjReg.matBase ∧ c.Preserves ProjReg.objBase ∧
    c.Preserves ProjReg.wsBase ∧ c.Preserves ProjReg.pivColBase ∧
    c.Preserves ProjReg.rowUsedBase ∧ c.Preserves ProjReg.outBase ∧
    c.Preserves ProjReg.stride ∧ c.Preserves ProjReg.one ∧
    c.Preserves ProjReg.zero

private theorem BaseRegs.of_execWithin {w T : ℕ} {c : Code .standard 32}
    {inst : ProjectionInstance} {x y z : Data 32}
    (hb : BaseRegs inst x y) (he : ExecWithin w c y z T) (hp : PreservesBaseRegs c) :
    BaseRegs inst x z := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hp
  exact
    { rows := (he.regs_eq p1).trans hb.rows
      cols := (he.regs_eq p2).trans hb.cols
      matBase := (he.regs_eq p3).trans hb.matBase
      objBase := (he.regs_eq p4).trans hb.objBase
      wsBase := (he.regs_eq p5).trans hb.wsBase
      pivColBase := (he.regs_eq p6).trans hb.pivColBase
      rowUsedBase := (he.regs_eq p7).trans hb.rowUsedBase
      outBase := (he.regs_eq p8).trans hb.outBase
      stride := (he.regs_eq p9).trans hb.stride
      one := (he.regs_eq p10).trans hb.one
      zero := (he.regs_eq p11).trans hb.zero }

private theorem modifies_workspace_write {inst : ProjectionInstance} {x : Data 32}
    {m : ℕ → ℕ} (hm : Modifies (workspaceFootprint inst x) x.mem m)
    {a : ℕ} (ha_lo : x.regs ProjReg.wsBase ≤ a)
    (ha_hi : a < x.regs ProjReg.wsBase + workspaceLen inst) (v : ℕ) :
    Modifies (workspaceFootprint inst x) x.mem (Function.update m a v) := by
  intro b hb
  have hba : b ≠ a := fun h => by
    subst h
    exact hb (Block.mem_footprint.mpr ⟨ha_lo, ha_hi⟩)
  rw [Function.update_of_ne hba]
  exact hm b hb

private theorem read_mat_of_modifies {w : ℕ} {inst : ProjectionInstance} {x y : Data 32}
    (hLayout : ValidProjectionInput w inst x)
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem)
    {i k : ℕ} (hi : i < inst.rows) (hk : k < inst.cols) :
    y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) = encode (matGet inst i k) := by
  have hlt : i * inst.cols + k < inst.rows * inst.cols := by
    calc i * inst.cols + k < i * inst.cols + inst.cols := Nat.add_lt_add_left hk _
      _ = (i + 1) * inst.cols := (Nat.succ_mul i inst.cols).symm
      _ ≤ inst.rows * inst.cols := Nat.mul_le_mul_right _ hi
  obtain ⟨-, -, -, -, -, hDisjMat, -, hMemMat, -⟩ := hLayout
  have hin_mat : x.regs ProjReg.matBase + (i * inst.cols + k) ∈
      (Block.mk (x.regs ProjReg.matBase) (inst.rows * inst.cols)).footprint :=
    Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩
  have hnot_ws : x.regs ProjReg.matBase + (i * inst.cols + k) ∉ workspaceFootprint inst x :=
    Finset.disjoint_left.mp hDisjMat hin_mat
  rw [hm _ hnot_ws, hMemMat _ hlt]
  rfl

private theorem read_obj_of_modifies {w : ℕ} {inst : ProjectionInstance} {x y : Data 32}
    (hLayout : ValidProjectionInput w inst x)
    (hm : Modifies (workspaceFootprint inst x) x.mem y.mem)
    {k : ℕ} (hk : k < inst.cols) :
    y.mem (x.regs ProjReg.objBase + k) = encode (objGet inst k) := by
  obtain ⟨-, -, -, -, -, -, hDisjObj, -, hMemObj⟩ := hLayout
  have hin_obj : x.regs ProjReg.objBase + k ∈
      (Block.mk (x.regs ProjReg.objBase) inst.cols).footprint :=
    Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
  have hnot_ws : x.regs ProjReg.objBase + k ∉ workspaceFootprint inst x :=
    Finset.disjoint_left.mp hDisjObj hin_obj
  rw [hm _ hnot_ws, hMemObj _ hk]
  rfl

private theorem tbl_offset_lt {m i j : ℕ} (hi : i < m) (hj : j < m + 1) :
    i * (m + 1) + j < m * (m + 1) := by
  calc i * (m + 1) + j < i * (m + 1) + (m + 1) := Nat.add_lt_add_left hj _
    _ = (i + 1) * (m + 1) := (Nat.succ_mul i (m + 1)).symm
    _ ≤ m * (m + 1) := Nat.mul_le_mul_right _ hi

private def seqAppend : Code .standard 32 → Code .standard 32 → Code .standard 32
  | .seq c₁ c₂, rest => .seq c₁ (seqAppend c₂ rest)
  | c₁, rest => .seq c₁ rest

private theorem execWithin_seqAppend {w t₁ t₂ : ℕ} {c₁ c₂ : Code .standard 32}
    {x y z : Data 32} (h₁ : ExecWithin w c₁ x y t₁) (h₂ : ExecWithin w c₂ y z t₂) :
    ExecWithin w (seqAppend c₁ c₂) x z (t₁ + t₂) := by
  induction c₁ generalizing x y t₁ with
  | seq a b _ ihb =>
    obtain ⟨_, _, _, ha, hb, ht⟩ := ExecWithin.seq_iff.mp h₁
    exact (ha.seq (ihb hb h₂)).mono (by omega)
  | _ => exact h₁.seq h₂

/-- Row-major offset bound `i * cols + k < rows * cols`. -/
private theorem mat_offset_lt {rows cols i k : ℕ} (hi : i < rows) (hk : k < cols) :
    i * cols + k < rows * cols :=
  calc i * cols + k < i * cols + cols := Nat.add_lt_add_left hk _
    _ = (i + 1) * cols := (Nat.succ_mul i cols).symm
    _ ≤ rows * cols := Nat.mul_le_mul_right _ hi

/-- Strict row-major monotonicity `u * stride + v < i * stride` for `u < i` and `v < stride`. -/
private theorem tbl_row_lt {stride u i v : ℕ} (hu : u < i) (hv : v < stride) :
    u * stride + v < i * stride :=
  calc u * stride + v < u * stride + stride := Nat.add_lt_add_left hv _
    _ = (u + 1) * stride := (Nat.succ_mul u stride).symm
    _ ≤ i * stride := Nat.mul_le_mul_right _ hu

/-- Word-width fit bundle for table-cell address `wsBase + (r * (m + 1) + c)`. -/
private theorem fits_tbl_entry {w : ℕ} (hLayout : ValidProjectionInput w inst x)
    {r c : ℕ} (hr : r < inst.rows) (hc : c < inst.rows + 1) :
    Fits w (r * (inst.rows + 1)) ∧ Fits w (r * (inst.rows + 1) + c) ∧
      Fits w (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + c)) := by
  have hFitWs := hLayout.2.2.2.2.1
  have hoff := tbl_offset_lt hr hc
  exact ⟨hFitWs.of_le (by dsimp only [workspaceLen]; omega),
    hFitWs.of_le (by dsimp only [workspaceLen]; omega),
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)⟩

/-- Incrementing `idxK` by `one` takes 1 instruction and preserves memory. -/
private theorem exec_inc_idxK_one {w col : ℕ} {z : Data 32}
    (hz_k : z.regs ProjReg.idxK = col) (hz_one : z.regs ProjReg.one = 1)
    (hfit : Fits w (col + 1)) :
    ∃ z', ExecWithin w (ram[ ProjReg.idxK ← ProjReg.idxK + ProjReg.one ]) z z' 1 ∧
      z'.regs ProjReg.idxK = col + 1 ∧ z'.mem = z.mem := by
  wram_exec [hz_k, hz_one]
  wram_simp

/-- Signed width fit bundle for the final Bareiss state `gramBareissFinal inst` and all matrix,
objective, and extraction products. -/
private theorem gramBareissFinal_signedFits {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L) :
    let stFinal := gramBareissFinal inst
    (w - 2) + 2 = w ∧
    Cslib.GenericRAM.Signed.Fits (w - 2) stFinal.pivotDet ∧
    (∀ p < inst.rows, Cslib.GenericRAM.Signed.Fits (w - 2) (stFinal.table.entry p inst.rows)) ∧
    (∀ r j, Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst r j)) ∧
    (∀ j, Cslib.GenericRAM.Signed.Fits (w - 2) (objGet inst j)) ∧
    (∀ j, Cslib.GenericRAM.Signed.Fits (w - 2) (stFinal.pivotDet * objGet inst j)) ∧
    (∀ col j p, p < inst.rows →
      Cslib.GenericRAM.Signed.Fits (w - 2)
        (matGet inst col j * stFinal.table.entry p inst.rows)) := by
  intro stFinal
  have hw_eq : (w - 2) + 2 = w := by
    have := (bareissGramWidth_ge_32 (inst.rows + inst.cols) L).trans hw
    omega
  have hEnv := arithEnvelope_fits hw
  have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
    (colLimit := inst.rows) (Nat.le_succ inst.rows)
  obtain ⟨htbl_bd, hdet_bd⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hM_le_env := minorBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  have h2L_le_M := two_pow_le_minorBound inst.rows (inst.rows + inst.cols) L
  have hM2_le_env := minorBound_mul_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  refine ⟨hw_eq, hEnv.of_natAbs_le (hdet_bd.trans hM_le_env),
    fun p hp => hEnv.of_natAbs_le ((htbl_bd p hp inst.rows (Nat.lt_succ_self _)).trans hM_le_env),
    fun r j => hEnv.of_natAbs_le (((matGet_natAbs_lt hMagA r j).le.trans h2L_le_M).trans hM_le_env),
    fun j => hEnv.of_natAbs_le (((objGet_natAbs_lt hMagC j).le.trans h2L_le_M).trans hM_le_env),
    fun j => hEnv.of_natAbs_le (by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul hdet_bd
        ((objGet_natAbs_lt hMagC j).le.trans h2L_le_M)).trans hM2_le_env),
    fun col j p hp => hEnv.of_natAbs_le (by
      rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul ((matGet_natAbs_lt hMagA col j).le.trans h2L_le_M)
        (htbl_bd p hp inst.rows (Nat.lt_succ_self _))).trans hM2_le_env)⟩

/-- Phase 0: Initialize workspace pointers, `pivColBase[0..m-1] ← m`, and
`rowUsedBase[0..m-1] ← 0`. -/
private theorem exec_initWorkspaceCode {w : ℕ} (hw32 : 32 ≤ w)
    (inst : ProjectionInstance) (x : Data 32) (hLayout : ValidProjectionInput w inst x) :
    ∃ y, ExecWithin w BareissCode.initWorkspaceCode x y (7 * inst.rows + 11) ∧
      BaseRegs inst x y ∧
      y.regs ProjReg.prevDet = encode 1 ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + i) = inst.rows) ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) := by
  have ⟨hRows, hCols, _, _, hFitWs, _, _, _, _⟩ := hLayout
  have hFit2 : Fits w 2 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hw32)
  have hSetup : ∃ s, ExecWithin w BareissCode.initWorkspaceSetup x s 9 ∧
      BaseRegs inst x s ∧ s.regs ProjReg.prevDet = encode 1 ∧
      s.regs ProjReg.idxI = 0 ∧ s.mem = x.mem := by
    have hws_expand : workspaceLen inst =
        inst.rows * (inst.rows + 1) + inst.rows + inst.rows + (inst.cols + 1) := by
      dsimp only [workspaceLen]; ring
    have hFitWs' : Fits w (x.regs ProjReg.wsBase +
        (inst.rows * (inst.rows + 1) + inst.rows + inst.rows + (inst.cols + 1))) :=
      hws_expand ▸ hFitWs
    wram_exec [BareissCode.initWorkspaceSetup, hRows]
    refine ⟨?_, ?_, ?_, rfl⟩
    · refine ⟨by wram_simp [hRows], by wram_simp [hCols], by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, ?_,
        by wram_simp, by wram_simp, by wram_simp⟩
      wram_simp
      omega
    · wram_simp
      decide
    · wram_simp
  obtain ⟨s, hs_exec, hs_base, hs_det, hs_i, hs_mem⟩ := hSetup
  let P (idx : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧
    y.regs ProjReg.prevDet = encode 1 ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ k < idx,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + k) = inst.rows) ∧
    (∀ k < idx,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + k) = 0)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxI) (limit := ProjReg.rows)
    (body := BareissCode.initWorkspaceBody) (N := inst.rows) (T := 5) (x := s) P
    (fun y hy => hy.left.rows)
    (fun y ⟨hy_base, hy_det, hy_mod, hy_piv, hy_used⟩ hlt => by
      have hws_lt1 : inst.rows * (inst.rows + 1) + y.regs ProjReg.idxI < workspaceLen inst := by
        dsimp only [workspaceLen]; omega
      have hws_lt2 : inst.rows * (inst.rows + 1) + inst.rows + y.regs ProjReg.idxI <
          workspaceLen inst := by
        dsimp only [workspaceLen]; omega
      have hfit1 : Fits w (y.regs ProjReg.pivColBase + y.regs ProjReg.idxI) :=
        hy_base.pivColBase.symm ▸ hFitWs.of_le (by omega)
      have hfit2 : Fits w (y.regs ProjReg.rowUsedBase + y.regs ProjReg.idxI) :=
        hy_base.rowUsedBase.symm ▸ hFitWs.of_le (by omega)
      have hfit3 : Fits w (y.regs ProjReg.idxI + 1) :=
        hFitWs.of_le (by dsimp only [workspaceLen]; omega)
      have hStep : ∃ z, ExecWithin w BareissCode.initWorkspaceBody y z 5 ∧
          z.regs ProjReg.idxI = y.regs ProjReg.idxI + 1 ∧
          z.mem = Function.update
            (Function.update y.mem (y.regs ProjReg.pivColBase + y.regs ProjReg.idxI) inst.rows)
            (y.regs ProjReg.rowUsedBase + y.regs ProjReg.idxI) 0 := by
        wram_exec [BareissCode.initWorkspaceBody, hy_base.rows, hy_base.zero, hy_base.one]
        wram_simp
      obtain ⟨z, hz_exec, hz_i, hz_mem⟩ := hStep
      refine ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide),
        (hz_exec.regs_eq (by decide)).trans hy_det, ?_, ?_, ?_⟩, hz_i⟩
      · rw [hz_mem, hy_base.pivColBase, hy_base.rowUsedBase]
        refine modifies_workspace_write (modifies_workspace_write hy_mod (by omega) (by omega) _)
          (by omega) (by omega) _
      · intro k hk
        rw [hz_mem, hy_base.pivColBase, hy_base.rowUsedBase, Function.update_of_ne (by omega)]
        by_cases hki : k = y.regs ProjReg.idxI
        · exact hki ▸ Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]
          exact hy_piv k (by omega)
      · intro k hk
        rw [hz_mem, hy_base.pivColBase, hy_base.rowUsedBase]
        by_cases hki : k = y.regs ProjReg.idxI
        · exact hki ▸ Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hy_used k (by omega))
    (by omega)
    (hs_i.symm ▸ ⟨hs_base, hs_det, hs_mem.symm ▸ Modifies.refl _ x.mem,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_det, hy_mod, hy_piv, hy_used⟩, -⟩ := hLoop
  exact ⟨y, (hs_exec.seq hy_exec).mono (by rw [hs_i]; omega),
    hy_base, hy_det, hy_mod, hy_piv, hy_used⟩

/-- Inner loop of Phase 1A: computes `gramRhsSum inst i cols` in `ProjReg.acc`. -/
private theorem exec_gramRhsLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase : BaseRegs inst x y₀)
    (hmod : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    {i : ℕ} (hi : i < inst.rows)
    (hI : y₀.regs ProjReg.idxI = i) (hK : y₀.regs ProjReg.idxK = 0)
    (hAcc : y₀.regs ProjReg.acc = encode 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxK ProjReg.cols) BareissCode.gramRhsInnerBody)
        y₀ y (41 * inst.cols + 2) ∧
      BaseRegs inst x y ∧
      y.mem = y₀.mem ∧
      y.regs ProjReg.idxI = i ∧
      y.regs ProjReg.acc = encode (gramRhsSum inst i inst.cols) := by
  have hw_eq : (w - 2) + 2 = w := by
    have := (bareissGramWidth_ge_32 (inst.rows + inst.cols) L).trans hw
    omega
  have hEnv := arithEnvelope_fits hw
  have hFitMat := hLayout.2.2.1
  have hFitObj := hLayout.2.2.2.1
  let P (k : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.mem = y₀.mem ∧ y.regs ProjReg.idxI = i ∧
    y.regs ProjReg.acc = encode (gramRhsSum inst i k)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxK) (limit := ProjReg.cols)
    (body := BareissCode.gramRhsInnerBody) (N := inst.cols) (T := 39) (x := y₀) P
    (fun y hy => hy.left.cols)
    (fun y ⟨hy_base, hy_mem, hy_i, hy_acc⟩ hk => by
      set k := y.regs ProjReg.idxK
      have hoff_lt : i * inst.cols + k < inst.rows * inst.cols := mat_offset_lt hi hk
      have hfit_mul : Fits w (i * inst.cols) := hFitMat.of_le (by omega)
      have hfit_off : Fits w (i * inst.cols + k) := hFitMat.of_le (by omega)
      have hfit_a1 : Fits w (x.regs ProjReg.matBase + (i * inst.cols + k)) :=
        hFitMat.of_le (by omega)
      have hfit_a2 : Fits w (x.regs ProjReg.objBase + k) := hFitObj.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hFitObj.of_le (by omega)
      have hReadA : y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) =
          encode (matGet inst i k) :=
        hy_mem ▸ read_mat_of_modifies hLayout hmod hi hk
      have hReadC : y.mem (x.regs ProjReg.objBase + k) = encode (objGet inst k) :=
        hy_mem ▸ read_obj_of_modifies hLayout hmod hk
      have h2L_gb := two_pow_mul_le_gramBound (inst.rows + inst.cols) L
      have hgb_env := gramBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
      have hfA : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k) :=
        hEnv.of_natAbs_le ((matGet_natAbs_lt hMagA i k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfC : Cslib.GenericRAM.Signed.Fits (w - 2) (objGet inst k) :=
        hEnv.of_natAbs_le ((objGet_natAbs_lt hMagC k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfProd : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k * objGet inst k) := by
        refine hEnv.of_natAbs_le ?_
        rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le
          (objGet_natAbs_lt hMagC k).le).trans (h2L_gb.trans hgb_env)
      have hfAcc : Cslib.GenericRAM.Signed.Fits (w - 2) (gramRhsSum inst i k) :=
        hEnv.of_natAbs_le (((gramPartial_natAbs_le hMagA hMagC hk.le i 0).left).trans hgb_env)
      have hBody : ∃ z, ExecWithin ((w - 2) + 2) BareissCode.gramRhsInnerBody y z 39 ∧
          z.mem = y.mem ∧ z.regs ProjReg.idxK = k + 1 ∧
          z.regs ProjReg.acc = encode (gramRhsSum inst i (k + 1)) := by
        unfold BareissCode.gramRhsInnerBody
        refine WP.exists_execWithin ?_
        wram_exec [hy_i, hy_base.cols, hy_base.matBase, hy_base.objBase, hy_base.one,
          hw_eq, hReadA, hReadC, k]
        wram_call (Signed.exec_multiply (r := 23) hfA hfC hfProd _
          (by wram_simp [hReadA, k]) (by wram_simp [hReadC, k])) with
          z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
        have hz₁_acc : z₁.regs ProjReg.acc = encode (gramRhsSum inst i k) :=
          (hz₁_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [hy_acc])
        have hz₁_k : z₁.regs ProjReg.idxK = k :=
          (hz₁_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [k])
        have hz₁_one : z₁.regs ProjReg.one = 1 :=
          (hz₁_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hy_base.one])
        wram_exec [hz₁_acc, hz₁_res]
        wram_call (Signed.exec_add (r := 23) hfAcc hfProd _) with
          z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
        have hz₂_k : z₂.regs ProjReg.idxK = k :=
          (hz₂_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [hz₁_k])
        have hz₂_one : z₂.regs ProjReg.one = 1 :=
          (hz₂_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hz₁_one])
        wram_exec [hz₂_res, hz₂_k, hz₂_one, hw_eq]
        wram_simp [gramRhsSum, Finset.sum_range_succ, GenericRAM.Signed.Arithmetic.eval,
          hz₂_mem, hz₁_mem, k]
      rw [hw_eq] at hBody
      obtain ⟨z, hz_exec, hz_mem, hz_k, hz_acc⟩ := hBody
      exact ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide),
        hz_mem.trans hy_mem, (hz_exec.regs_eq (by decide)).trans hy_i, hz_acc⟩, hz_k⟩)
    (by omega)
    (hK.symm ▸ ⟨hbase, rfl, hI, hAcc⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mem, hy_i, hy_acc⟩, -⟩ := hLoop
  exact ⟨y, hy_exec.mono (by rw [hK]; omega), hy_base, hy_mem, hy_i, hy_acc⟩

/-- Inner loop of Phase 1B: computes `gramMatSum inst i j cols` in `ProjReg.acc`. -/
private theorem exec_gramMatLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase : BaseRegs inst x y₀)
    (hmod : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    {i j : ℕ} (hi : i < inst.rows) (hj : j < inst.rows)
    (hI : y₀.regs ProjReg.idxI = i) (hJ : y₀.regs ProjReg.idxJ = j)
    (hK : y₀.regs ProjReg.idxK = 0) (hAcc : y₀.regs ProjReg.acc = encode 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxK ProjReg.cols) BareissCode.gramMatInnerBody)
        y₀ y (43 * inst.cols + 2) ∧
      BaseRegs inst x y ∧
      y.mem = y₀.mem ∧
      y.regs ProjReg.idxI = i ∧
      y.regs ProjReg.idxJ = j ∧
      y.regs ProjReg.acc = encode (gramMatSum inst i j inst.cols) := by
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 _ L).trans hw
  have hw_eq : (w - 2) + 2 = w := by omega
  have hEnv := arithEnvelope_fits hw
  have ⟨_, _, hFitMat, hFitObj, _, _, _, _, _⟩ := hLayout
  let P (k : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.mem = y₀.mem ∧ y.regs ProjReg.idxI = i ∧ y.regs ProjReg.idxJ = j ∧
    y.regs ProjReg.acc = encode (gramMatSum inst i j k)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxK) (limit := ProjReg.cols)
    (body := BareissCode.gramMatInnerBody) (N := inst.cols) (T := 41) (x := y₀) P
    (fun y hy => hy.left.cols)
    (fun y ⟨hy_base, hy_mem, hy_i, hy_j, hy_acc⟩ hk => by
      set k := y.regs ProjReg.idxK
      have hoff_i : i * inst.cols + k < inst.rows * inst.cols := mat_offset_lt hi hk
      have hoff_j : j * inst.cols + k < inst.rows * inst.cols := mat_offset_lt hj hk
      have hfit_muli : Fits w (i * inst.cols) := hFitMat.of_le (by omega)
      have hfit_offi : Fits w (i * inst.cols + k) := hFitMat.of_le (by omega)
      have hfit_a1 : Fits w (x.regs ProjReg.matBase + (i * inst.cols + k)) :=
        hFitMat.of_le (by omega)
      have hfit_mulj : Fits w (j * inst.cols) := hFitMat.of_le (by omega)
      have hfit_offj : Fits w (j * inst.cols + k) := hFitMat.of_le (by omega)
      have hfit_a2 : Fits w (x.regs ProjReg.matBase + (j * inst.cols + k)) :=
        hFitMat.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hFitObj.of_le (by omega)
      have hReadAi : y.mem (x.regs ProjReg.matBase + (i * inst.cols + k)) =
          encode (matGet inst i k) :=
        hy_mem ▸ read_mat_of_modifies hLayout hmod hi hk
      have hReadAj : y.mem (x.regs ProjReg.matBase + (j * inst.cols + k)) =
          encode (matGet inst j k) :=
        hy_mem ▸ read_mat_of_modifies hLayout hmod hj hk
      have h2L_gb := two_pow_mul_le_gramBound (inst.rows + inst.cols) L
      have hgb_env := gramBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
      have hfAi : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k) :=
        hEnv.of_natAbs_le ((matGet_natAbs_lt hMagA i k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfAj : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst j k) :=
        hEnv.of_natAbs_le ((matGet_natAbs_lt hMagA j k).le.trans
          ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L)).trans (h2L_gb.trans hgb_env)))
      have hfProd : Cslib.GenericRAM.Signed.Fits (w - 2) (matGet inst i k * matGet inst j k) := by
        refine hEnv.of_natAbs_le ?_
        rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul (matGet_natAbs_lt hMagA i k).le
          (matGet_natAbs_lt hMagA j k).le).trans (h2L_gb.trans hgb_env)
      have hfAcc : Cslib.GenericRAM.Signed.Fits (w - 2) (gramMatSum inst i j k) :=
        hEnv.of_natAbs_le (((gramPartial_natAbs_le hMagA hMagC hk.le i j).right).trans hgb_env)
      have hBody : ∃ z, ExecWithin ((w - 2) + 2) BareissCode.gramMatInnerBody y z 41 ∧
          z.mem = y.mem ∧ z.regs ProjReg.idxK = k + 1 ∧
          z.regs ProjReg.acc = encode (gramMatSum inst i j (k + 1)) := by
        unfold BareissCode.gramMatInnerBody
        refine WP.exists_execWithin ?_
        wram_exec [hy_i, hy_j, hy_base.cols, hy_base.matBase, hy_base.one,
          hw_eq, hReadAi, hReadAj, k]
        wram_call (Signed.exec_multiply (r := 23) hfAi hfAj hfProd _
          (by wram_simp [hReadAi, k]) (by wram_simp [hReadAj, k])) with
          z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
        have hz₁_acc : z₁.regs ProjReg.acc = encode (gramMatSum inst i j k) :=
          (hz₁_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [hy_acc])
        have hz₁_k : z₁.regs ProjReg.idxK = k :=
          (hz₁_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [k])
        have hz₁_one : z₁.regs ProjReg.one = 1 :=
          (hz₁_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hy_base.one])
        wram_exec [hz₁_acc, hz₁_res]
        wram_call (Signed.exec_add (r := 23) hfAcc hfProd _) with
          z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
        have hz₂_k : z₂.regs ProjReg.idxK = k :=
          (hz₂_regs ProjReg.idxK (Or.inr (by decide))).trans (by wram_simp [hz₁_k])
        have hz₂_one : z₂.regs ProjReg.one = 1 :=
          (hz₂_regs ProjReg.one (Or.inr (by decide))).trans (by wram_simp [hz₁_one])
        wram_exec [hz₂_res, hz₂_k, hz₂_one, hw_eq]
        wram_simp [gramMatSum, Finset.sum_range_succ, GenericRAM.Signed.Arithmetic.eval,
          hz₂_mem, hz₁_mem, k]
      rw [hw_eq] at hBody
      obtain ⟨z, hz_exec, hz_mem, hz_k, hz_acc⟩ := hBody
      exact ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide),
        hz_mem.trans hy_mem, (hz_exec.regs_eq (by decide)).trans hy_i,
        (hz_exec.regs_eq (by decide)).trans hy_j, hz_acc⟩, hz_k⟩)
    (by omega)
    (hK.symm ▸ ⟨hbase, rfl, hI, hJ, hAcc⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mem, hy_i, hy_j, hy_acc⟩, -⟩ := hLoop
  exact ⟨y, hy_exec.mono (by rw [hK]; omega), hy_base, hy_mem, hy_i, hy_j, hy_acc⟩

/-- Column loop inside Phase 1 (`gramMatColBody`): fills row `i` entries `T[i, 0..m-1]` with
`(A * Aᵀ)_{i, j}` while preserving earlier rows, `T[i, m]`, `pivColBase`, and `rowUsedBase`. -/
private theorem exec_gramMatColLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    {i : ℕ} (hi : i < inst.rows)
    (hI₀ : y₀.regs ProjReg.idxI = i) (hJ₀ : y₀.regs ProjReg.idxJ = 0)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hprev₀ : ∀ u < i, ∀ v < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry u v))
    (him₀ : y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
      encode ((augGramTable inst).entry i inst.rows))
    (hpiv₀ : ∀ u < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows)
    (hused₀ : ∀ u < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxJ ProjReg.rows) BareissCode.gramMatColBody)
        y₀ y (inst.rows * (43 * inst.cols + 12) + 2) ∧
      BaseRegs inst x y ∧ y.regs ProjReg.idxI = i ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ u < i, ∀ v < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
          encode ((augGramTable inst).entry u v)) ∧
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
        encode ((augGramTable inst).entry i inst.rows) ∧
      (∀ v < inst.rows,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + v)) =
          encode ((augGramTable inst).entry i v)) ∧
      (∀ u < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows) ∧
      (∀ u < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0) := by
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hfit_istr : Fits w (i * (inst.rows + 1)) :=
    hFitWs.of_le (by
      have := tbl_offset_lt hi (Nat.lt_succ_self inst.rows)
      dsimp only [workspaceLen]
      omega)
  let PCol (colIdx : ℕ) (z : Data 32) : Prop :=
    BaseRegs inst x z ∧ z.regs ProjReg.idxI = i ∧
    Modifies (workspaceFootprint inst x) x.mem z.mem ∧
    (∀ u < i, ∀ v < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry u v)) ∧
    z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows)) =
      encode ((augGramTable inst).entry i inst.rows) ∧
    (∀ v < colIdx,
      z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry i v)) ∧
    (∀ u < inst.rows,
      z.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows) ∧
    (∀ u < inst.rows,
      z.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0)
  have hMid := ExecWithin.loop_count (w := w) (index := ProjReg.idxJ) (limit := ProjReg.rows)
    (body := BareissCode.gramMatColBody) (N := inst.rows) (T := 43 * inst.cols + 10)
    (x := y₀) PCol (fun z hz => hz.left.rows)
    (fun z ⟨hz_base, hz_i, hz_mod, hz_prev, hz_im, hz_row, hz_piv, hz_used⟩ hj => by
      set j := z.regs ProjReg.idxJ
      let z1 := (z.set ProjReg.acc 0).set ProjReg.idxK 0
      have hz1_exec : ExecWithin (B := .standard) w
          (ram[ ProjReg.acc ← #0; ProjReg.idxK ← #0 ]) z z1 2 :=
        ((Exec.const (B := .standard) hFit0).within).seq
          ((Exec.const (B := .standard) hFit0).within)
      have hz1_base : BaseRegs inst x z1 := hz_base.of_execWithin hz1_exec (by decide)
      obtain ⟨z2, hz2_exec, hz2_base, hz2_mem, hz2_i, hz2_j, hz2_acc⟩ :=
        exec_gramMatLoop hw hMagA hMagC hLayout hz1_base (hz_mod : Modifies _ _ z1.mem)
          hi hj hz_i rfl rfl rfl
      have hoff_ij : i * (inst.rows + 1) + j < inst.rows * (inst.rows + 1) :=
        tbl_offset_lt hi (Nat.lt_succ_of_lt hj)
      have hws_lt_ij : i * (inst.rows + 1) + j < workspaceLen inst := by
        dsimp only [workspaceLen]; omega
      have hfit_ij : Fits w (i * (inst.rows + 1) + j) := hFitWs.of_le (by omega)
      have hfit_aij : Fits w (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) :=
        hFitWs.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
      have hTail : ∃ z3, ExecWithin w (ram[
          ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
          ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxJ;
          ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
          *ProjReg.addr1 ← ProjReg.acc;
          ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]) z2 z3 5 ∧
          z3.regs ProjReg.idxI = i ∧ z3.regs ProjReg.idxJ = j + 1 ∧
          z3.mem = Function.update z.mem
            (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j))
            (encode (gramMatSum inst i j inst.cols)) := by
        wram_exec [hz2_i, hz2_j, hz2_base.stride, hz2_base.wsBase, hz2_base.one, hz2_acc]
        wram_simp [hz2_i, hz2_mem, z1, j]
      obtain ⟨z3, hz3_exec, hz3_i, hz3_j, hz3_mem⟩ := hTail
      have hColExec : ExecWithin w BareissCode.gramMatColBody z z3 (43 * inst.cols + 10) := by
        unfold BareissCode.gramMatColBody
        exact (execWithin_seqAppend hz1_exec (hz2_exec.seq hz3_exec)).mono (by omega)
      refine ⟨z3, hColExec, ⟨hz_base.of_execWithin hColExec (by decide), hz3_i, ?_,
        ?_, ?_, ?_, ?_, ?_⟩, hz3_j⟩
      · rw [hz3_mem]
        exact modifies_workspace_write hz_mod (by omega) (by omega) _
      · intro u hu v hv
        have := tbl_row_lt hu hv
        rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_prev u hu v hv
      · rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_im
      · intro v hv
        rw [hz3_mem]
        by_cases hvj : v = j
        · subst hvj
          rw [Function.update_self, augGramTable_entry inst hi (Nat.lt_succ_of_lt hj),
            ite_eq_left hj]
        · rw [Function.update_of_ne (by omega)]
          exact hz_row v (by omega)
      · intro u hu
        rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_piv u hu
      · intro u hu
        rw [hz3_mem, Function.update_of_ne (by omega)]
        exact hz_used u hu)
    (by omega)
    (hJ₀.symm ▸ ⟨hbase₀, hI₀, hmod₀, hprev₀, him₀,
      fun _ h => absurd h (Nat.not_lt_zero _), hpiv₀, hused₀⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_i, hy_mod, hy_prev, hy_im, hy_row, hy_piv, hy_used⟩, -⟩ := hMid
  exact ⟨y, hy_exec.mono (by rw [hJ₀, Nat.sub_zero]), hy_base, hy_i, hy_mod,
    hy_prev, hy_im, hy_row, hy_piv, hy_used⟩

/-- Phase 1: Build the `m × (m + 1)` augmented Gram table `augGramTable inst` at `wsBase`,
preserving `pivColBase` and `rowUsedBase`. -/
private theorem exec_buildGramCode {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs ProjReg.prevDet = encode 1)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hpiv₀ : ∀ i < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + i) = inst.rows)
    (hused₀ : ∀ i < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) :
    ∃ y, ExecWithin w BareissCode.buildGramCode y₀ y
        (43 * inst.rows ^ 2 * inst.cols + 41 * inst.rows * inst.cols +
          12 * inst.rows ^ 2 + 14 * inst.rows + 3) ∧
      BaseRegs inst x y ∧
      y.regs ProjReg.prevDet = encode 1 ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode ((augGramTable inst).entry i j)) ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + i) = inst.rows) ∧
      (∀ i < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) := by
  have ⟨_, _, _, _, hFitWs, _, _, _, _⟩ := hLayout
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hInitI := execWithin_zero_reg w ProjReg.idxI y₀
  set s₀ := y₀.set ProjReg.idxI 0
  let PRow (rowIdx : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧
    y.regs ProjReg.prevDet = encode 1 ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ u < rowIdx, ∀ v < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + v)) =
        encode ((augGramTable inst).entry u v)) ∧
    (∀ u < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + u) = inst.rows) ∧
    (∀ u < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + u) = 0)
  let rowBodyBudget := 43 * inst.rows * inst.cols + 41 * inst.cols + 12 * inst.rows + 12
  have hOuter := ExecWithin.loop_count (w := w) (index := ProjReg.idxI) (limit := ProjReg.rows)
    (body := BareissCode.gramRowBody) (N := inst.rows) (T := rowBodyBudget) (x := s₀) PRow
    (fun y hy => hy.left.rows)
    (fun y ⟨hy_base, hy_det, hy_mod, hy_tbl, hy_piv, hy_used⟩ hi => by
      set i := y.regs ProjReg.idxI
      let y1 := (y.set ProjReg.acc 0).set ProjReg.idxK 0
      have hy1_exec : ExecWithin (B := .standard) w
          (ram[ ProjReg.acc ← #0; ProjReg.idxK ← #0 ]) y y1 2 :=
        ((Exec.const (B := .standard) hFit0).within).seq
          ((Exec.const (B := .standard) hFit0).within)
      obtain ⟨y2, hy2_exec, hy2_base, hy2_mem, hy2_i, hy2_acc⟩ :=
        exec_gramRhsLoop hw hMagA hMagC hLayout (hy_base.of_execWithin hy1_exec (by decide))
          (hy_mod : Modifies _ _ y1.mem) hi rfl rfl rfl
      have hoff_im := tbl_offset_lt hi (Nat.lt_succ_self inst.rows)
      obtain ⟨hfit_istr, hfit_im, hfit_aim⟩ := fits_tbl_entry hLayout hi (Nat.lt_succ_self _)
      have hStoreRhs : ∃ y3, ExecWithin w (ram[
          ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
          ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.rows;
          ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
          *ProjReg.addr1 ← ProjReg.acc;
          ProjReg.idxJ ← #0 ]) y2 y3 5 ∧
          y3.regs ProjReg.idxI = i ∧ y3.regs ProjReg.idxJ = 0 ∧
          y3.mem = Function.update y.mem
            (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + inst.rows))
            (encode (gramRhsSum inst i inst.cols)) := by
        wram_exec [hy2_i, hy2_base.stride, hy2_base.rows, hy2_base.wsBase, hy2_acc]
        wram_simp [hy2_i, hy2_mem, y1]
      obtain ⟨y3, hy3_exec, hy3_i, hy3_j, hy3_mem⟩ := hStoreRhs
      obtain ⟨y4, hy4_exec, hy4_base, hy4_i, hy4_mod, hy4_prev, hy4_im, hy4_row,
        hy4_piv, hy4_used⟩ :=
        exec_gramMatColLoop hw hMagA hMagC hLayout (hy2_base.of_execWithin hy3_exec (by decide))
          hi hy3_i hy3_j
          (hy3_mem.symm ▸ modifies_workspace_write hy_mod (by omega)
            (by dsimp only [workspaceLen]; omega) _)
          (fun u hu v hv => by
            have := tbl_row_lt hu hv
            rw [hy3_mem, Function.update_of_ne (by omega)]
            exact hy_tbl u hu v hv)
          (by
            rw [hy3_mem, Function.update_self, augGramTable_entry inst hi (Nat.lt_succ_self _),
              ite_eq_right (lt_irrefl _)])
          (fun u hu => by
            rw [hy3_mem, Function.update_of_ne (by omega)]
            exact hy_piv u hu)
          (fun u hu => by
            rw [hy3_mem, Function.update_of_ne (by omega)]
            exact hy_used u hu)
      have hfit_i1 : Fits w (i + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
      have hIncI : ∃ y5, ExecWithin w (ram[ ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]) y4 y5 1 ∧
          y5.regs ProjReg.idxI = i + 1 ∧ y5.mem = y4.mem := by
        wram_exec [hy4_i, hy4_base.one]
        wram_simp
      obtain ⟨y5, hy5_exec, hy5_i, hy5_mem⟩ := hIncI
      have hRowExec : ExecWithin w BareissCode.gramRowBody y y5 rowBodyBudget :=
        (execWithin_seqAppend hy1_exec
          (hy2_exec.seq (execWithin_seqAppend hy3_exec (hy4_exec.seq hy5_exec)))).mono
          (by dsimp only [rowBodyBudget]; ring_nf; omega)
      refine ⟨y5, hRowExec, ⟨hy_base.of_execWithin hRowExec (by decide),
        (hRowExec.regs_eq (by decide)).trans hy_det, hy5_mem ▸ hy4_mod, ?_,
        hy5_mem ▸ hy4_piv, hy5_mem ▸ hy4_used⟩, hy5_i⟩
      intro u hu v hv
      rw [hy5_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hy4_prev u hlt v hv
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
        · exact hy4_row v hvlt
        · exact hy4_im)
    (by change 0 ≤ inst.rows; omega)
    (⟨hbase₀.of_execWithin hInitI (by decide), (hInitI.regs_eq (by decide)).trans hdet₀,
      hmod₀, fun _ h => absurd h (Nat.not_lt_zero _), hpiv₀, hused₀⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_det, hy_mod, hy_tbl, hy_piv, hy_used⟩, -⟩ := hOuter
  refine ⟨y, (hInitI.seq hy_exec).mono ?_, hy_base, hy_det, hy_mod, hy_tbl, hy_piv, hy_used⟩
  change 1 + ((inst.rows - 0) * (rowBodyBudget + 2) + 2) ≤ _
  dsimp only [rowBodyBudget]
  rw [Nat.sub_zero]
  ring_nf
  omega

/-- Single-row step of `findPivotBody`: tests if `idxI` is an unused nonzero pivot in `col`. -/
private theorem exec_findPivotBody {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col : ℕ} (hcol : col < inst.rows)
    {y₀ y : Data 32} (hy_base : BaseRegs inst x y) (hy_mem : y.mem = y₀.mem)
    (hy_k : y.regs ProjReg.idxK = col) (hr : y.regs ProjReg.idxI < inst.rows)
    (htbl : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + col)) =
        encode (st.table.entry r col))
    (hused : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0) :
    ∃ z, ExecWithin w BareissCode.findPivotBody y z 13 ∧
      z.mem = y.mem ∧ z.regs ProjReg.idxI = y.regs ProjReg.idxI + 1 ∧
      z.regs ProjReg.pivRow =
        if y.regs ProjReg.pivRow = inst.rows then
          if y.regs ProjReg.idxI ∉ st.pivotRows ∧
              st.table.entry (y.regs ProjReg.idxI) col ≠ 0 then
            y.regs ProjReg.idxI
          else inst.rows
        else y.regs ProjReg.pivRow := by
  have hFitWs := hLayout.2.2.2.2.1
  have hoff := tbl_offset_lt hr (Nat.lt_succ_of_lt hcol)
  have hfit_r1 : Fits w (y.regs ProjReg.idxI + 1) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_used : Fits w
      (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + y.regs ProjReg.idxI) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_rstr : Fits w (y.regs ProjReg.idxI * (inst.rows + 1)) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_rc : Fits w (y.regs ProjReg.idxI * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_arc : Fits w (x.regs ProjReg.wsBase + (y.regs ProjReg.idxI * (inst.rows + 1) + col)) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  by_cases hpiv_eq : y.regs ProjReg.pivRow = inst.rows
  · by_cases hrmem : y.regs ProjReg.idxI ∈ st.pivotRows
    · have hused1 : y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) +
          inst.rows + y.regs ProjReg.idxI) = 1 := by
        rw [hused _ hr, ite_eq_left hrmem]
      wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
        hy_base.zero, hy_base.one, hy_mem, hused1]
      wram_simp [hpiv_eq, hrmem]
      simp
    · have hused0 : y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) +
          inst.rows + y.regs ProjReg.idxI) = 0 := by
        rw [hused _ hr, ite_eq_right hrmem]
      by_cases hnz : st.table.entry (y.regs ProjReg.idxI) col = 0
      · have htbl0 : y₀.mem (x.regs ProjReg.wsBase +
            (y.regs ProjReg.idxI * (inst.rows + 1) + col)) = 0 := by
          rw [htbl _ hr, hnz]
          rfl
        wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
          hy_base.wsBase, hy_base.stride, hy_base.zero, hy_base.one, hy_k, hy_mem, hused0, htbl0]
        wram_simp [hpiv_eq, hnz]
        simp
      · have htbl_pos : 0 < y₀.mem (x.regs ProjReg.wsBase +
            (y.regs ProjReg.idxI * (inst.rows + 1) + col)) := by
          rw [htbl _ hr]
          exact zero_lt_encode_iff.mpr hnz
        wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.rowUsedBase,
          hy_base.wsBase, hy_base.stride, hy_base.zero, hy_base.one, hy_k, hy_mem,
          hused0, htbl_pos]
        wram_simp [hpiv_eq, hrmem, hnz]
        simp [hnz]
  · wram_exec [BareissCode.findPivotBody, hpiv_eq, hy_base.rows, hy_base.one]
    wram_simp [hpiv_eq]

/-- Scan loop inside Phase 2 (`findPivotBody`): leaves `pivRow` equal to `p` if
`findPivotRow st col = some p`, and `inst.rows` if `findPivotRow st col = none`. -/
private theorem exec_findPivotLoop {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col : ℕ} (hcol : col < inst.rows)
    (hdims : st.table.numRows = inst.rows)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (htbl : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + (r * (inst.rows + 1) + col)) =
        encode (st.table.entry r col))
    (hused : ∀ r < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0)
    (hK0 : y₀.regs ProjReg.idxK = col)
    (hPiv0 : y₀.regs ProjReg.pivRow = inst.rows)
    (hI0 : y₀.regs ProjReg.idxI = 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.findPivotBody)
        y₀ y (15 * inst.rows + 2) ∧
      BaseRegs inst x y ∧
      y.mem = y₀.mem ∧
      y.regs ProjReg.idxK = col ∧
      y.regs ProjReg.prevDet = y₀.regs ProjReg.prevDet ∧
      y.regs ProjReg.pivRow =
        match Cslib.LinearAlgebra.findPivotRow st col with
        | some p => p
        | none => inst.rows := by
  let pred (r : ℕ) : Bool := !st.pivotRows.contains r && decide (st.table.entry r col ≠ 0)
  let P (r : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.mem = y₀.mem ∧ y.regs ProjReg.idxK = col ∧
    y.regs ProjReg.prevDet = y₀.regs ProjReg.prevDet ∧
    y.regs ProjReg.pivRow = match (List.range r).find? pred with
      | some p => p
      | none => inst.rows
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxI) (limit := ProjReg.rows)
    (body := BareissCode.findPivotBody) (N := inst.rows) (T := 13) (x := y₀) P
    (fun y hy => hy.left.rows)
    (fun y ⟨hy_base, hy_mem, hy_k, hy_det, hy_piv⟩ hr => by
      obtain ⟨z, hz_exec, hz_mem, hz_i, hz_piv⟩ :=
        exec_findPivotBody hLayout hcol hy_base hy_mem hy_k hr htbl hused
      refine ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide), hz_mem.trans hy_mem,
        (hz_exec.regs_eq (by decide)).trans hy_k,
        (hz_exec.regs_eq (by decide)).trans hy_det, ?_⟩, hz_i⟩
      rw [hz_piv, List.range_succ, List.find?_append]
      cases hfind : (List.range (y.regs ProjReg.idxI)).find? pred with
      | none =>
        rw [hfind] at hy_piv
        dsimp only at hy_piv
        rw [ite_eq_left hy_piv]
        dsimp only [List.find?, pred]
        by_cases hqual : y.regs ProjReg.idxI ∉ st.pivotRows ∧
            st.table.entry (y.regs ProjReg.idxI) col ≠ 0
        · obtain ⟨h1, h2⟩ := hqual
          have hb : (!st.pivotRows.contains (y.regs ProjReg.idxI) &&
              decide (st.table.entry (y.regs ProjReg.idxI) col ≠ 0)) = true := by
            simp [h1, h2]
          rw [hb, ite_eq_left ⟨h1, h2⟩]
          rfl
        · have hb : (!st.pivotRows.contains (y.regs ProjReg.idxI) &&
              decide (st.table.entry (y.regs ProjReg.idxI) col ≠ 0)) = false := by
            simpa [not_and_or] using hqual
          rw [hb, ite_eq_right hqual]
          rfl
      | some pFound =>
        rw [hfind] at hy_piv
        dsimp only at hy_piv
        have hp_lt : pFound < inst.rows :=
          (List.mem_range.mp (List.mem_of_find?_eq_some hfind)).trans hr
        have hpiv_ne : y.regs ProjReg.pivRow ≠ inst.rows := by omega
        rw [ite_eq_right hpiv_ne]
        exact hy_piv)
    (by omega)
    (hI0.symm ▸ ⟨hbase₀, rfl, hK0, rfl, hPiv0⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mem, hy_k, hy_det, hy_piv⟩, -⟩ := hLoop
  refine ⟨y, hy_exec.mono (by rw [hI0]; omega), hy_base, hy_mem, hy_k, hy_det, ?_⟩
  unfold Cslib.LinearAlgebra.findPivotRow
  rw [hdims]
  exact hy_piv

/-- Single-cell Sylvester–Bareiss update (`bareissCellBody`): computes
`(T[p, col] * T[i, j] - T[i, col] * T[p, j]) / prevDet` and writes it to `T[i, j]`. -/
private theorem exec_bareissCellBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p i j : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows) (hj : j < inst.rows + 1)
    {y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_pr : y.regs ProjReg.pivRow = p)
    (hy_pv : y.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hy_ric : y.regs ProjReg.rowIC = encode (st.table.entry i col))
    (hy_det : y.regs ProjReg.prevDet = encode st.pivotDet)
    (hy_i : y.regs ProjReg.idxI = i) (hy_j : y.regs ProjReg.idxJ = j)
    (hReadIJ : y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
      encode (st.table.entry i j))
    (hReadPJ : y.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
      encode (st.table.entry p j)) :
    ∃ z, ExecWithin w BareissCode.bareissCellBody y z 85 ∧
      z.regs ProjReg.idxJ = j + 1 ∧
      z.mem = Function.update y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j))
        (encode ((st.table.entry p col * st.table.entry i j -
          st.table.entry i col * st.table.entry p j) / st.pivotDet)) := by
  have hw_eq : (w - 2) + 2 = w := by
    have := (bareissGramWidth_ge_32 (inst.rows + inst.cols) L).trans hw
    omega
  have hEnv := arithEnvelope_fits hw
  obtain ⟨htbl_bd, hdet_bd⟩ := bareissStage_natAbs_le hinv hMagA hMagC
  have hFitWs := hLayout.2.2.2.2.1
  set M := minorBound inst.rows (inst.rows + inst.cols) L
  have hM_le_env := minorBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  have hM2_le_env := minorBound_mul_le_arithEnvelope inst.rows (inst.rows + inst.cols) L
  obtain ⟨hfit_istr, hfit_ij, hfit_aij⟩ := fits_tbl_entry hLayout hi hj
  obtain ⟨hfit_pstr, hfit_pj, hfit_apj⟩ := fits_tbl_entry hLayout hp hj
  have hfit_j1 : Fits w (j + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hprod1_le : (st.table.entry p col * st.table.entry i j).natAbs ≤ M * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (htbl_bd p hp col (Nat.lt_succ_of_lt hcol)) (htbl_bd i hi j hj)
  have hprod2_le : (st.table.entry i col * st.table.entry p j).natAbs ≤ M * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (htbl_bd i hi col (Nat.lt_succ_of_lt hcol)) (htbl_bd p hp j hj)
  have hfPV := hEnv.of_natAbs_le ((htbl_bd p hp col (Nat.lt_succ_of_lt hcol)).trans hM_le_env)
  have hfIJ := hEnv.of_natAbs_le ((htbl_bd i hi j hj).trans hM_le_env)
  have hfRIC := hEnv.of_natAbs_le ((htbl_bd i hi col (Nat.lt_succ_of_lt hcol)).trans hM_le_env)
  have hfPJ := hEnv.of_natAbs_le ((htbl_bd p hp j hj).trans hM_le_env)
  have hfDet := hEnv.of_natAbs_le (hdet_bd.trans hM_le_env)
  have hfProd1 := hEnv.of_natAbs_le (hprod1_le.trans hM2_le_env)
  have hfProd2 := hEnv.of_natAbs_le (hprod2_le.trans hM2_le_env)
  have hfDiff : Cslib.GenericRAM.Signed.Fits (w - 2)
      (st.table.entry p col * st.table.entry i j - st.table.entry i col * st.table.entry p j) := by
    refine hEnv.of_natAbs_le ((Int.natAbs_sub_le _ _).trans ?_)
    dsimp only [arithEnvelope]
    rw [sq]
    linarith
  rw [← hw_eq]
  unfold BareissCode.bareissCellBody
  refine WP.exists_execWithin ?_
  wram_exec [hy_pv, hy_i, hy_j, hy_base.stride, hy_base.wsBase, hw_eq, hReadIJ]
  wram_call (Signed.exec_multiply (r := 23) hfPV hfIJ hfProd1 _) with
    z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
  have hz₁_ric : z₁.regs ProjReg.rowIC = encode (st.table.entry i col) :=
    (hz₁_regs ProjReg.rowIC (Or.inr (by decide))).trans (by wram_simp [hy_ric])
  have hz₁_pr : z₁.regs ProjReg.pivRow = p :=
    (hz₁_regs ProjReg.pivRow (Or.inr (by decide))).trans (by wram_simp [hy_pr])
  have hz₁_str : z₁.regs ProjReg.stride = inst.rows + 1 :=
    (hz₁_regs ProjReg.stride (Or.inr (by decide))).trans (by wram_simp [hy_base.stride])
  have hz₁_j : z₁.regs ProjReg.idxJ = j :=
    (hz₁_regs ProjReg.idxJ (Or.inr (by decide))).trans (by wram_simp [hy_j])
  have hz₁_ws : z₁.regs ProjReg.wsBase = x.regs ProjReg.wsBase :=
    (hz₁_regs ProjReg.wsBase (Or.inr (by decide))).trans (by wram_simp [hy_base.wsBase])
  wram_exec [hz₁_res, hz₁_ric, hz₁_pr, hz₁_str, hz₁_j, hz₁_ws, hw_eq, hz₁_mem, hReadPJ]
  wram_call (Signed.exec_multiply (r := 23) hfRIC hfPJ hfProd2 _) with
    z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
  have hz₂_acc : z₂.regs ProjReg.acc = encode (st.table.entry p col * st.table.entry i j) :=
    (hz₂_regs ProjReg.acc (Or.inr (by decide))).trans
      (by wram_simp [GenericRAM.Signed.Arithmetic.eval])
  wram_exec [hz₂_acc, hz₂_res]
  wram_call (Signed.exec_subtract (r := 23) hfProd1 hfProd2 _) with
    z₃ ⟨hz₃_res, hz₃_mem, hz₃_regs⟩
  have hz₃_det : z₃.regs ProjReg.prevDet = encode st.pivotDet :=
    (hz₃_regs ProjReg.prevDet (Or.inr (by decide))).trans
      (by wram_simp [hz₂_regs ProjReg.prevDet (Or.inr (by decide)),
        hz₁_regs ProjReg.prevDet (Or.inr (by decide)), hy_det])
  wram_exec [hz₃_res, hz₃_det]
  wram_call (Signed.exec_divide (r := 23) hfDiff hfDet _) with
    z₄ ⟨hz₄_res, hz₄_mem, hz₄_regs⟩
  have hkeep : ∀ r : Fin 32, 9 ≤ r.val → r.val < 27 → z₄.regs r = y.regs r := fun r hr1 hr2 => by
    have hne (k : Fin 32) (hk : k.val < 9 ∨ 27 ≤ k.val) (d : Data 32) (v : ℕ) :
        (d.set k v).regs r = d.regs r := by
      rw [Data.set_regs, Function.update_of_ne (fun h => by subst h; omega)]
    rw [hz₄_regs r (Or.inr hr1)]
    simp only [hz₃_regs r (Or.inr hr1), hz₂_regs r (Or.inr hr1), hz₁_regs r (Or.inr hr1),
      hne ProjReg.acc (Or.inr (by decide)), hne ProjReg.addr1 (Or.inr (by decide)),
      hne ProjReg.addr2 (Or.inr (by decide)), hne ProjReg.tmp1 (Or.inr (by decide)),
      hne ProjReg.tmp2 (Or.inr (by decide)),
      hne Cslib.WordRAM.Signed.left (Or.inl (by decide)),
      hne Cslib.WordRAM.Signed.right (Or.inl (by decide))]
  have hz₄_i : z₄.regs ProjReg.idxI = i := (hkeep _ (by decide) (by decide)).trans hy_i
  have hz₄_j : z₄.regs ProjReg.idxJ = j := (hkeep _ (by decide) (by decide)).trans hy_j
  have hz₄_str : z₄.regs ProjReg.stride = inst.rows + 1 :=
    (hkeep _ (by decide) (by decide)).trans hy_base.stride
  have hz₄_ws : z₄.regs ProjReg.wsBase = x.regs ProjReg.wsBase :=
    (hkeep _ (by decide) (by decide)).trans hy_base.wsBase
  have hz₄_one : z₄.regs ProjReg.one = 1 := (hkeep _ (by decide) (by decide)).trans hy_base.one
  wram_exec [hz₄_res, hz₄_i, hz₄_j, hz₄_str, hz₄_ws, hz₄_one, hw_eq]
  wram_simp [GenericRAM.Signed.Arithmetic.eval, hz₄_mem, hz₃_mem, hz₂_mem, hz₁_mem]

/-- Inner column loop inside Phase 2 (`bareissCellBody`): updates row `i ≠ p` across all
`j < inst.rows + 1` via exact fraction-free Sylvester–Bareiss division. -/
private theorem exec_bareissCellLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p i : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows) (hi : i < inst.rows) (hip : i ≠ p)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (hRowP : ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
        encode (st.table.entry p j))
    (hRowI : ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode (st.table.entry i j))
    (hPivRow : y₀.regs ProjReg.pivRow = p)
    (hPivVal : y₀.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hRowIC : y₀.regs ProjReg.rowIC = encode (st.table.entry i col))
    (hPrevDet : y₀.regs ProjReg.prevDet = encode st.pivotDet)
    (hK : y₀.regs ProjReg.idxK = col)
    (hI : y₀.regs ProjReg.idxI = i)
    (hJ : y₀.regs ProjReg.idxJ = 0) :
    ∃ y, ExecWithin w (.loop (.lt ProjReg.idxJ ProjReg.stride) BareissCode.bareissCellBody)
        y₀ y (87 * (inst.rows + 1) + 2) ∧
      BaseRegs inst x y ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      y.regs ProjReg.pivRow = p ∧
      y.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
      y.regs ProjReg.prevDet = encode st.pivotDet ∧
      y.regs ProjReg.idxK = col ∧
      y.regs ProjReg.idxI = i ∧
      (∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode ((st.table.entry p col * st.table.entry i j -
            st.table.entry i col * st.table.entry p j) / st.pivotDet)) ∧
      (∀ a, ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤ a ∧
          a < x.regs ProjReg.wsBase + i * (inst.rows + 1) + (inst.rows + 1)) →
        y.mem a = y₀.mem a) := by
  let newVal (j : ℕ) : ℤ :=
    (st.table.entry p col * st.table.entry i j -
      st.table.entry i col * st.table.entry p j) / st.pivotDet
  let P (q : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    y.regs ProjReg.pivRow = p ∧
    y.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
    y.regs ProjReg.rowIC = encode (st.table.entry i col) ∧
    y.regs ProjReg.prevDet = encode st.pivotDet ∧
    y.regs ProjReg.idxK = col ∧
    y.regs ProjReg.idxI = i ∧
    (∀ j < q, y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (newVal j)) ∧
    (∀ a, ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤ a ∧
        a < x.regs ProjReg.wsBase + i * (inst.rows + 1) + q) →
      y.mem a = y₀.mem a)
  have hLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxJ) (limit := ProjReg.stride)
    (body := BareissCode.bareissCellBody) (N := inst.rows + 1) (T := 85) (x := y₀) P
    (fun y hy => hy.left.stride)
    (fun y ⟨hy_base, hy_mod, hy_pr, hy_pv, hy_ric, hy_det, hy_k, hy_i, hy_done, hy_frame⟩ hj => by
      set j := y.regs ProjReg.idxJ
      have hoff_i := tbl_offset_lt hi hj
      have hReadIJ : y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode (st.table.entry i j) := by
        rw [hy_frame _ (by omega), hRowI j hj]
      have hReadPJ : y.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
          encode (st.table.entry p j) := by
        have hdisj_ip : ¬(x.regs ProjReg.wsBase + i * (inst.rows + 1) ≤
            x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j) ∧
            x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j) <
              x.regs ProjReg.wsBase + i * (inst.rows + 1) + j) := by
          rcases lt_or_gt_of_ne hip with hlt_ip | hgt_ip
          · have := tbl_row_lt hlt_ip hj
            omega
          · have := tbl_row_lt hgt_ip hj
            omega
        rw [hy_frame _ hdisj_ip, hRowP j hj]
      obtain ⟨z, hz_exec, hz_j, hz_mem⟩ :=
        exec_bareissCellBody hw hMagA hMagC hLayout hinv hcol hp hi hj hy_base hy_pr hy_pv
          hy_ric hy_det hy_i rfl hReadIJ hReadPJ
      have hz_addr_eq : x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j) =
          (x.regs ProjReg.wsBase + i * (inst.rows + 1)) + j := by ring
      obtain ⟨hdone', hframe'⟩ := prefix_write_step
        (d := x.regs ProjReg.wsBase + i * (inst.rows + 1)) (j := j)
        (e := fun v => encode (newVal v))
        (fun v hv => by simpa only [Nat.add_assoc] using hy_done v hv)
        hy_frame (by simpa only [hz_addr_eq] using hz_mem)
      refine ⟨z, hz_exec, ⟨hy_base.of_execWithin hz_exec (by decide), ?_,
        (hz_exec.regs_eq (by decide)).trans hy_pr,
        (hz_exec.regs_eq (by decide)).trans hy_pv,
        (hz_exec.regs_eq (by decide)).trans hy_ric,
        (hz_exec.regs_eq (by decide)).trans hy_det,
        (hz_exec.regs_eq (by decide)).trans hy_k,
        (hz_exec.regs_eq (by decide)).trans hy_i,
        fun v hv => by simpa only [Nat.add_assoc] using hdone' v hv,
        hframe'⟩, hz_j⟩
      rw [hz_mem]
      exact modifies_workspace_write hy_mod (by omega) (by dsimp only [workspaceLen]; omega) _)
    (by omega)
    (hJ.symm ▸ ⟨hbase₀, hmod₀, hPivRow, hPivVal, hRowIC, hPrevDet, hK, hI,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
  obtain ⟨y, hy_exec, ⟨hy_base, hy_mod, hy_pr, hy_pv, -, hy_det, hy_k, hy_i, hy_done,
    hy_frame⟩, -⟩ := hLoop
  exact ⟨y, hy_exec.mono (by rw [hJ]; omega), hy_base, hy_mod, hy_pr, hy_pv, hy_det,
    hy_k, hy_i, hy_done, hy_frame⟩

private theorem bareissStep_entry_eq {inst : ProjectionInstance}
    {st : Cslib.LinearAlgebra.BareissState} {col p r j : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    (hr : r < inst.rows) (hj : j < inst.rows + 1) :
    (Cslib.LinearAlgebra.bareissStep st col).table.entry r j =
      if r = p then st.table.entry p j
      else (st.table.entry p col * st.table.entry r j -
        st.table.entry r col * st.table.entry p j) / st.pivotDet := by
  dsimp only [Cslib.LinearAlgebra.bareissStep]
  rw [hfind, hinv.dims.left, hinv.dims.right,
    (augGramTable_dims inst).left, (augGramTable_dims inst).right]
  dsimp only
  exact Cslib.RowTable.entry_tabulate_of_lt _ hr hj

/-- Single-row step of `bareissRowBody`: leaves pivot row `p` untouched and updates every other row
via `exec_bareissCellLoop`. -/
private theorem exec_bareissRowBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    {y₃ z : Data 32} (hz_base : BaseRegs inst x z)
    (hz_mod : Modifies (workspaceFootprint inst x) x.mem z.mem)
    (hz_pr : z.regs ProjReg.pivRow = p)
    (hz_pv : z.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hz_det : z.regs ProjReg.prevDet = encode st.pivotDet)
    (hz_k : z.regs ProjReg.idxK = col)
    (hi : z.regs ProjReg.idxI < inst.rows)
    (hz_done : ∀ u < z.regs ProjReg.idxI, ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
        encode ((Cslib.LinearAlgebra.bareissStep st col).table.entry u j))
    (hz_todo : ∀ u, z.regs ProjReg.idxI ≤ u → u < inst.rows → ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
        encode (st.table.entry u j))
    (hz_high : ∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) →
      z.mem a = y₃.mem a) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ z', ExecWithin w BareissCode.bareissRowBody z z' (87 * (inst.rows + 1) + 10) ∧
      BaseRegs inst x z' ∧
      Modifies (workspaceFootprint inst x) x.mem z'.mem ∧
      z'.regs ProjReg.pivRow = p ∧
      z'.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
      z'.regs ProjReg.prevDet = encode st.pivotDet ∧
      z'.regs ProjReg.idxK = col ∧
      (∀ u < z.regs ProjReg.idxI + 1, ∀ j < inst.rows + 1,
        z'.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
          encode (st'.table.entry u j)) ∧
      (∀ u, z.regs ProjReg.idxI + 1 ≤ u → u < inst.rows → ∀ j < inst.rows + 1,
        z'.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) =
          encode (st.table.entry u j)) ∧
      (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → z'.mem a = y₃.mem a) ∧
      z'.regs ProjReg.idxI = z.regs ProjReg.idxI + 1 := by
  intro st'
  have hFitWs := hLayout.2.2.2.2.1
  set i := z.regs ProjReg.idxI
  have hst'_entry {r j} (hr : r < inst.rows) (hj : j < inst.rows + 1) :=
    bareissStep_entry_eq hinv hfind hr hj
  have hfit_i1 : Fits w (i + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  by_cases hip : i = p
  · have hSmall : ∃ z', ExecWithin w BareissCode.bareissRowBody z z' 4 ∧
        z'.regs ProjReg.pivRow = p ∧ z'.regs ProjReg.idxI = i + 1 ∧ z'.mem = z.mem := by
      wram_exec [BareissCode.bareissRowBody, hz_pr, hip, hz_base.one, i, hfit_i1]
      wram_simp [hz_pr, hip, i]
    obtain ⟨z', hz', hz'_pr, hz'_i, hz'_mem⟩ := hSmall
    have hz'_exec := hz'.mono (by omega : 4 ≤ 87 * (inst.rows + 1) + 10)
    refine ⟨z', hz'_exec, hz_base.of_execWithin hz'_exec (by decide), hz'_mem ▸ hz_mod, hz'_pr,
      (hz'_exec.regs_eq (by decide)).trans hz_pv, (hz'_exec.regs_eq (by decide)).trans hz_det,
      (hz'_exec.regs_eq (by decide)).trans hz_k, ?_, ?_,
      fun a ha => (congrFun hz'_mem a).trans (hz_high a ha), hz'_i⟩
    · intro u hu j hj
      rw [hz'_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · exact hz_done u hlt j hj
      · rw [hst'_entry hi hj, ite_eq_left hip, hip]
        exact hz_todo p (hip ▸ le_rfl) hp j hj
    · intro u hu1 hu2 j hj
      rw [hz'_mem]
      exact hz_todo u (by omega) hu2 j hj
  · have hNotEq : ¬Cond.Holds (.eq ProjReg.idxI ProjReg.pivRow) z := by
      simp only [Cond.holds_eq, hz_pr]
      exact hip
    obtain ⟨hfit_istr, hfit_icol, hfit_aicol⟩ := fits_tbl_entry hLayout hi (Nat.lt_succ_of_lt hcol)
    have hReadIC : z.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + col)) =
        encode (st.table.entry i col) := hz_todo i le_rfl hi col (Nat.lt_succ_of_lt hcol)
    have hLoadIC : ∃ z1, ExecWithin w (ram[
        ProjReg.tmp1 ← ProjReg.idxI * ProjReg.stride;
        ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
        ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
        ProjReg.rowIC ← *ProjReg.addr1;
        ProjReg.idxJ ← #0 ]) z z1 5 ∧
        z1.regs ProjReg.rowIC = encode (st.table.entry i col) ∧
        z1.regs ProjReg.idxJ = 0 ∧ z1.mem = z.mem := by
      wram_exec [hz_base.stride, hz_k, hz_base.wsBase, hReadIC, i,
        hfit_istr, hfit_icol, hfit_aicol]
      wram_simp [i]
    obtain ⟨z1, hz1_exec, hz1_ric, hz1_j, hz1_mem⟩ := hLoadIC
    have hz1_rowP : ∀ j < inst.rows + 1,
        z1.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + j)) =
          encode (st.table.entry p j) := fun j hj => by
      rw [hz1_mem]
      rcases lt_or_gt_of_ne hip with hgt | hlt
      · exact hz_todo p hgt.le hp j hj
      · rw [hz_done p hlt j hj, hst'_entry hp hj, ite_eq_left rfl]
    obtain ⟨z2, hz2_exec, hz2_base, hz2_mod, hz2_pr, hz2_pv, hz2_det, hz2_k,
      hz2_i, hz2_row, hz2_frame⟩ :=
      exec_bareissCellLoop hw hMagA hMagC hLayout hinv hcol hp hi hip
        (hz_base.of_execWithin hz1_exec (by decide)) (hz1_mem ▸ hz_mod) hz1_rowP
        (fun j hj => hz1_mem.symm ▸ hz_todo i le_rfl hi j hj)
        ((hz1_exec.regs_eq (by decide)).trans hz_pr) ((hz1_exec.regs_eq (by decide)).trans hz_pv)
        hz1_ric ((hz1_exec.regs_eq (by decide)).trans hz_det)
        ((hz1_exec.regs_eq (by decide)).trans hz_k) (hz1_exec.regs_eq (by decide)) hz1_j
    have hIncI : ∃ z3, ExecWithin w (ram[ ProjReg.idxI ← ProjReg.idxI + ProjReg.one ]) z2 z3 1 ∧
        z3.regs ProjReg.idxI = i + 1 ∧ z3.mem = z2.mem := by
      wram_exec [hz2_i, hz2_base.one]
      wram_simp
    obtain ⟨z3, hz3_exec, hz3_i, hz3_mem⟩ := hIncI
    have hRowExec : ExecWithin w BareissCode.bareissRowBody z z3 (87 * (inst.rows + 1) + 10) :=
      ((ExecWithin.branch_neg hNotEq (execWithin_seqAppend hz1_exec hz2_exec)).seq
        hz3_exec).mono (by omega)
    refine ⟨z3, hRowExec, hz_base.of_execWithin hRowExec (by decide), hz3_mem ▸ hz2_mod,
      (hz3_exec.regs_eq (by decide)).trans hz2_pr, (hz3_exec.regs_eq (by decide)).trans hz2_pv,
      (hz3_exec.regs_eq (by decide)).trans hz2_det, (hz3_exec.regs_eq (by decide)).trans hz2_k,
      ?_, ?_, ?_, hz3_i⟩
    · intro u hu j hj
      rw [hz3_mem]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · have := tbl_row_lt hlt hj
        rw [hz2_frame _ (by omega), hz1_mem]
        exact hz_done u hlt j hj
      · rw [hz2_row j hj, hst'_entry hi hj, ite_eq_right hip]
    · intro u hu1 hu2 j hj
      have : (i + 1) * (inst.rows + 1) ≤ u * (inst.rows + 1) := Nat.mul_le_mul_right _ hu1
      rw [Nat.succ_mul] at this
      rw [hz3_mem, hz2_frame _ (by omega), hz1_mem]
      exact hz_todo u (by omega) hu2 j hj
    · intro a ha
      have : (i + 1) * (inst.rows + 1) ≤ inst.rows * (inst.rows + 1) := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this
      rw [hz3_mem, hz2_frame a (by omega), hz1_mem]
      exact hz_high a ha

/-- Row loop over `bareissRowBody`: applies one fraction-free Bareiss pivot step to all rows. -/
private theorem exec_bareissRowLoop {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows) (hp : p < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    {y₃ : Data 32} (hy₃_base : BaseRegs inst x y₃)
    (hy₃_mod : Modifies (workspaceFootprint inst x) x.mem y₃.mem)
    (hy₃_pr : y₃.regs ProjReg.pivRow = p)
    (hy₃_pv : y₃.regs ProjReg.pivVal = encode (st.table.entry p col))
    (hy₃_det : y₃.regs ProjReg.prevDet = encode st.pivotDet)
    (hy₃_k : y₃.regs ProjReg.idxK = col) (hy₃_i : y₃.regs ProjReg.idxI = 0)
    (hy₃_tbl : ∀ u < inst.rows, ∀ j < inst.rows + 1,
      y₃.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st.table.entry u j)) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ y₄, ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.bareissRowBody)
        y₃ y₄ (inst.rows * (87 * (inst.rows + 1) + 12) + 2) ∧
      BaseRegs inst x y₄ ∧ Modifies (workspaceFootprint inst x) x.mem y₄.mem ∧
      y₄.regs ProjReg.pivVal = encode (st.table.entry p col) ∧ y₄.regs ProjReg.idxK = col ∧
      (∀ u < inst.rows, ∀ j < inst.rows + 1,
        y₄.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st'.table.entry u j)) ∧
      (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → y₄.mem a = y₃.mem a) := by
  intro st'
  let PRow (rowLim : ℕ) (z : Data 32) : Prop :=
    BaseRegs inst x z ∧ Modifies (workspaceFootprint inst x) x.mem z.mem ∧
    z.regs ProjReg.pivRow = p ∧ z.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
    z.regs ProjReg.prevDet = encode st.pivotDet ∧ z.regs ProjReg.idxK = col ∧
    (∀ u < rowLim, ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st'.table.entry u j)) ∧
    (∀ u, rowLim ≤ u → u < inst.rows → ∀ j < inst.rows + 1,
      z.mem (x.regs ProjReg.wsBase + (u * (inst.rows + 1) + j)) = encode (st.table.entry u j)) ∧
    (∀ a, a ≥ x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) → z.mem a = y₃.mem a)
  have hRowLoop := ExecWithin.loop_count (w := w) (index := ProjReg.idxI)
    (limit := ProjReg.rows) (body := BareissCode.bareissRowBody)
    (N := inst.rows) (T := 87 * (inst.rows + 1) + 10) (x := y₃) PRow (fun z hz => hz.left.rows)
    (fun z ⟨hz_base, hz_mod, hz_pr, hz_pv, hz_det, hz_k, hz_done, hz_todo, hz_high⟩ hi => by
      obtain ⟨z', hz'_exec, h1, h2, h3, h4, h5, h6, h7, h8, h9, hi'⟩ :=
        exec_bareissRowBody hw hMagA hMagC hLayout hinv hcol hp hfind hz_base hz_mod hz_pr hz_pv
          hz_det hz_k hi hz_done hz_todo hz_high
      exact ⟨z', hz'_exec, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hi'⟩)
    (by omega)
    (hy₃_i.symm ▸ ⟨hy₃_base, hy₃_mod, hy₃_pr, hy₃_pv, hy₃_det, hy₃_k,
      fun _ h => absurd h (Nat.not_lt_zero _), fun u _ hu j hj => hy₃_tbl u hu j hj,
      fun _ _ => rfl⟩)
  obtain ⟨y₄, hy₄_exec, ⟨hy₄_base, hy₄_mod, -, hy₄_pv, -, hy₄_k, hy₄_done, -, hy₄_high⟩, -⟩ :=
    hRowLoop
  exact ⟨y₄, hy₄_exec.mono (by rw [hy₃_i, Nat.sub_zero]), hy₄_base, hy₄_mod,
    hy₄_pv, hy₄_k, hy₄_done, hy₄_high⟩

/-- Column-step helper when `findPivotRow st col = none`. -/
private theorem exec_bareissColBody_none {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = none)
    {y y2 : Data 32} (hy_base : BaseRegs inst x y)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_tbl : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st.table.entry i j))
    (hy_used : ∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0)
    (hy_piv : ∀ c < col,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        pivOfCol st inst.rows c)
    (hy2_exec : ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.findPivotBody)
      ((y.set ProjReg.pivRow inst.rows).set ProjReg.idxI 0) y2 (15 * inst.rows + 2))
    (hy2_base : BaseRegs inst x y2) (hy2_mem : y2.mem = y.mem)
    (hy2_k : y2.regs ProjReg.idxK = col) (hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet)
    (hy2_piv : y2.regs ProjReg.pivRow = inst.rows) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ y4, ExecWithin w BareissCode.bareissColBody y y4
        (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) ∧
      BaseRegs inst x y4 ∧
      y4.regs ProjReg.prevDet = encode st'.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y4.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y4.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st'.table.entry i j)) ∧
      (∀ r < inst.rows,
        y4.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
          if r ∈ st'.pivotRows then 1 else 0) ∧
      (∀ c < col + 1,
        y4.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
          pivOfCol st' inst.rows c) ∧
      y4.regs ProjReg.idxK = col + 1 := by
  intro st'
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hfit_col1 : Fits w (col + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_pivc : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hNotLt : ¬Cond.Holds (.lt ProjReg.pivRow ProjReg.rows) y2 := by
    simp [Cond.holds_lt, hy2_piv, hy2_base.rows]
  have hElse : ∃ y3, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
      *ProjReg.addr1 ← ProjReg.rows ]) y2 y3 2 ∧
      y3.regs ProjReg.idxK = col ∧
      y3.mem = Function.update y.mem
        (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) inst.rows := by
    wram_exec [hy2_base.pivColBase, hy2_k, hy2_base.rows]
    wram_simp [hy2_k, hy2_mem]
  obtain ⟨y3, hy3_exec, hy3_k, hy3_mem⟩ := hElse
  obtain ⟨y4, hy4_exec, hy4_k, hy4_mem⟩ :=
    exec_inc_idxK_one hy3_k (hy2_base.of_execWithin hy3_exec (by decide)).one hfit_col1
  have hColExec : ExecWithin w BareissCode.bareissColBody y y4
      (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) :=
    ((hy_base.rows ▸ Exec.copy (B := .standard)).within.seq
      ((Exec.const (B := .standard) hFit0).within.seq
        (hy2_exec.seq ((ExecWithin.branch_neg hNotLt hy3_exec).seq hy4_exec)))).mono (by omega)
  have hst_eq : st' = st := by simp [st', Cslib.LinearAlgebra.bareissStep, hfind]
  refine ⟨y4, hColExec, hy_base.of_execWithin hColExec (by decide), ?_, ?_, ?_, ?_, ?_, hy4_k⟩
  · rw [hst_eq]
    exact (hy4_exec.regs_eq (by decide)).trans ((hy3_exec.regs_eq (by decide)).trans hy2_det')
  · rw [hy4_mem, hy3_mem]
    exact modifies_workspace_write hy_mod (by omega) (by dsimp only [workspaceLen]; omega) _
  · intro i hi j hj
    have hoff := tbl_offset_lt hi hj
    rw [hst_eq, hy4_mem, hy3_mem, Function.update_of_ne (by omega)]
    exact hy_tbl i hi j hj
  · intro r hr
    rw [hst_eq, hy4_mem, hy3_mem, Function.update_of_ne (by omega)]
    exact hy_used r hr
  · intro c hc
    rw [hst_eq, hy4_mem, hy3_mem]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
    · rw [Function.update_of_ne (by omega)]
      exact hy_piv c hlt
    · subst heq
      rw [Function.update_self]
      dsimp only [pivOfCol]
      have hnot_in : c ∉ st.pivotCols := fun hmem => Nat.lt_irrefl c (hinv.col_lt c hmem)
      rw [List.find?_eq_none.mpr fun ⟨_, q⟩ hq => by
        simpa using fun h : q = c => hnot_in (h ▸ (List.of_mem_zip hq).right)]

/-- Pivot-registration head sequence for `exec_bareissColBody_some`: records `pivCol[col] := p`,
marks `rowUsed[p] := 1`, loads `pivVal := table[p][col]`, and zeroes `idxI`. -/
private theorem exec_bareissColHead_some {w : ℕ}
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hcol : col < inst.rows) (hp : p < inst.rows)
    {y y2 : Data 32}
    (hy_tbl : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st.table.entry i j))
    (hy2_base : BaseRegs inst x y2) (hy2_mem : y2.mem = y.mem)
    (hy2_k : y2.regs ProjReg.idxK = col) (hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet)
    (hy2_piv : y2.regs ProjReg.pivRow = p) :
    ∃ y3, ExecWithin w (ram[
        ProjReg.addr1 ← ProjReg.pivColBase + ProjReg.idxK;
        *ProjReg.addr1 ← ProjReg.pivRow;
        ProjReg.addr2 ← ProjReg.rowUsedBase + ProjReg.pivRow;
        *ProjReg.addr2 ← ProjReg.one;
        ProjReg.tmp1 ← ProjReg.pivRow * ProjReg.stride;
        ProjReg.tmp1 ← ProjReg.tmp1 + ProjReg.idxK;
        ProjReg.addr1 ← ProjReg.wsBase + ProjReg.tmp1;
        ProjReg.pivVal ← *ProjReg.addr1;
        ProjReg.idxI ← #0 ]) y2 y3 9 ∧
      y3.regs ProjReg.pivRow = p ∧ y3.regs ProjReg.pivVal = encode (st.table.entry p col) ∧
      y3.regs ProjReg.prevDet = encode st.pivotDet ∧ y3.regs ProjReg.idxK = col ∧
      y3.regs ProjReg.idxI = 0 ∧
      y3.mem = Function.update
        (Function.update y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) p)
        (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + p) 1 := by
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hfit_pivc : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_usedp : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + p) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  obtain ⟨hfit_pstr, hfit_pcol, hfit_apcol⟩ := fits_tbl_entry hLayout hp (Nat.lt_succ_of_lt hcol)
  have hoff_p := tbl_offset_lt hp (Nat.lt_succ_of_lt hcol)
  have hReadP : Function.update
      (Function.update y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) p)
      (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + p) 1
      (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + col)) =
      encode (st.table.entry p col) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hy_tbl p hp col (Nat.lt_succ_of_lt hcol)
  wram_exec [hy2_base.pivColBase, hy2_base.rowUsedBase, hy2_base.wsBase,
    hy2_base.stride, hy2_base.one, hy2_piv, hy2_k, hy2_mem,
    hfit_pivc, hfit_usedp, hfit_pstr, hfit_pcol, hfit_apcol, hFit0, hReadP]
  wram_simp [hy2_piv, hy2_det', hy2_k, hy2_mem, hReadP, hy_tbl p hp col (Nat.lt_succ_of_lt hcol)]

/-- Column-step helper when `findPivotRow st col = some p`. -/
private theorem exec_bareissColBody_some {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {st : Cslib.LinearAlgebra.BareissState} {col p : ℕ}
    (hinv : Cslib.LinearAlgebra.BareissInv (augGramTable inst) col st)
    (hcol : col < inst.rows)
    (hfind : Cslib.LinearAlgebra.findPivotRow st col = some p)
    {y y2 : Data 32} (hy_base : BaseRegs inst x y)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_tbl : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st.table.entry i j))
    (hy_used : ∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ st.pivotRows then 1 else 0)
    (hy_piv : ∀ c < col,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        pivOfCol st inst.rows c)
    (hy2_exec : ExecWithin w (.loop (.lt ProjReg.idxI ProjReg.rows) BareissCode.findPivotBody)
      ((y.set ProjReg.pivRow inst.rows).set ProjReg.idxI 0) y2 (15 * inst.rows + 2))
    (hy2_base : BaseRegs inst x y2) (hy2_mem : y2.mem = y.mem)
    (hy2_k : y2.regs ProjReg.idxK = col) (hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet)
    (hy2_piv : y2.regs ProjReg.pivRow = p) :
    let st' := Cslib.LinearAlgebra.bareissStep st col
    ∃ y6, ExecWithin w BareissCode.bareissColBody y y6
        (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) ∧
      BaseRegs inst x y6 ∧
      y6.regs ProjReg.prevDet = encode st'.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y6.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y6.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) = encode (st'.table.entry i j)) ∧
      (∀ r < inst.rows,
        y6.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
          if r ∈ st'.pivotRows then 1 else 0) ∧
      (∀ c < col + 1,
        y6.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
          pivOfCol st' inst.rows c) ∧
      y6.regs ProjReg.idxK = col + 1 := by
  intro st'
  have hFitWs := hLayout.2.2.2.2.1
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hp : p < inst.rows := by
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    rw [hinv.dims.left, (augGramTable_dims inst).left] at hmem
    exact hmem
  have hLt : Cond.Holds (.lt ProjReg.pivRow ProjReg.rows) y2 := by
    simp [Cond.holds_lt, hy2_piv, hy2_base.rows, hp]
  have hfit_col1 : Fits w (col + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  obtain ⟨y3, hy3_exec, hy3_pr, hy3_pv, hy3_det, hy3_k, hy3_i, hy3_mem⟩ :=
    exec_bareissColHead_some hLayout hcol hp hy_tbl hy2_base hy2_mem hy2_k hy2_det' hy2_piv
  have hy3_mod : Modifies (workspaceFootprint inst x) x.mem y3.mem := by
    rw [hy3_mem]
    exact modifies_workspace_write
      (modifies_workspace_write hy_mod (by omega) (by dsimp only [workspaceLen]; omega) _)
      (by omega) (by dsimp only [workspaceLen]; omega) _
  obtain ⟨y4, hy4_exec, hy4_base, hy4_mod, hy4_pv, hy4_k, hy4_done, hy4_high⟩ :=
    exec_bareissRowLoop hw hMagA hMagC hLayout hinv hcol hp hfind
      (hy2_base.of_execWithin hy3_exec (by decide)) hy3_mod hy3_pr hy3_pv hy3_det hy3_k hy3_i
      fun u hu j hj => by
        have hoff := tbl_offset_lt hu hj
        rw [hy3_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hy_tbl u hu j hj
  have hSetDet : ExecWithin (B := .standard) w (ram[ ProjReg.prevDet ← ProjReg.pivVal ])
      y4 (y4.set ProjReg.prevDet (y4.regs ProjReg.pivVal)) 1 := (Exec.copy (B := .standard)).within
  set y5 := y4.set ProjReg.prevDet (y4.regs ProjReg.pivVal)
  obtain ⟨y6, hy6_exec, hy6_k, hy6_mem⟩ :=
    exec_inc_idxK_one ((hSetDet.regs_eq (by decide)).trans hy4_k)
      (hy4_base.of_execWithin hSetDet (by decide)).one hfit_col1
  have hColExec : ExecWithin w BareissCode.bareissColBody y y6
      (87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18) := by
    refine ((hy_base.rows ▸ Exec.copy (B := .standard)).within.seq
      ((Exec.const (B := .standard) hFit0).within.seq
        (hy2_exec.seq ((ExecWithin.branch_pos hLt
          (execWithin_seqAppend hy3_exec (hy4_exec.seq hSetDet))).seq hy6_exec)))).mono ?_
    ring_nf
    omega
  have hst'_step : st'.pivotDet = st.table.entry p col ∧
      st'.pivotRows = st.pivotRows ++ [p] ∧ st'.pivotCols = st.pivotCols ++ [col] := by
    simp [st', Cslib.LinearAlgebra.bareissStep, hfind]
  refine ⟨y6, hColExec, hy_base.of_execWithin hColExec (by decide), ?_, hy6_mem ▸ hy4_mod,
    fun u hu j hj => hy6_mem ▸ hy4_done u hu j hj, ?_, ?_, hy6_k⟩
  · rw [hst'_step.1]
    exact (hy6_exec.regs_eq (by decide)).trans (by simp [y5, hy4_pv])
  · intro r hr
    rw [hst'_step.2.1, hy6_mem, show y5.mem = y4.mem from rfl, hy4_high _ (by omega), hy3_mem]
    by_cases hrp : r = p
    · subst hrp
      simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy_used r hr]
      simp [hrp]
  · intro c hc
    rw [hy6_mem, show y5.mem = y4.mem from rfl, hy4_high _ (by omega), hy3_mem,
      Function.update_of_ne (by omega)]
    dsimp only [pivOfCol]
    rw [hst'_step.2.1, hst'_step.2.2, List.zip_append hinv.len_eq, List.zip_cons_cons,
      List.zip_nil_right, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · rw [Function.update_of_ne (by omega), hy_piv c hlt]
      dsimp only [pivOfCol]
      cases (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == c) with
      | none =>
        have hne : (col == c) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hlt)
        simp [hne]
      | some _ => rfl
    · rw [Function.update_self]
      have hnot_in : c ∉ st.pivotCols := fun hmem => Nat.lt_irrefl c (hinv.col_lt c hmem)
      have hnone : (st.pivotRows.zip st.pivotCols).find? (fun pc => pc.snd == c) = none :=
        List.find?_eq_none.mpr fun ⟨_, q⟩ hq => by
          simpa using fun h : q = c => hnot_in (h ▸ (List.of_mem_zip hq).right)
      rw [hnone]
      simp

/-- Phase 2: Complete fraction-free Bareiss–Jordan elimination across columns `0 .. rows - 1`. -/
private theorem exec_bareissElimCode {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs ProjReg.prevDet = encode 1)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((augGramTable inst).entry i j))
    (hused₀ : ∀ i < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + i) = 0) :
    let stFinal := gramBareissFinal inst
    ∃ y, ExecWithin w BareissCode.bareissElimCode y₀ y
        (87 * inst.rows ^ 3 + 114 * inst.rows ^ 2 + 20 * inst.rows + 3) ∧
      BaseRegs inst x y ∧
      y.regs ProjReg.prevDet = encode stFinal.pivotDet ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ i < inst.rows, ∀ j < inst.rows + 1,
        y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
          encode (stFinal.table.entry i j)) ∧
      (∀ col < inst.rows,
        y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
          pivOfCol stFinal inst.rows col) := by
  intro stFinal
  have hFit0 : Fits w 0 := Cslib.WordRAM.fits_zero w
  have hInitK := execWithin_zero_reg w ProjReg.idxK y₀
  set s₀ := y₀.set ProjReg.idxK 0
  let stAt (col : ℕ) : Cslib.LinearAlgebra.BareissState :=
    (List.range col).foldl Cslib.LinearAlgebra.bareissStep
      (Cslib.LinearAlgebra.bareissInit (augGramTable inst))
  let PCol (col : ℕ) (y : Data 32) : Prop :=
    col ≤ inst.rows ∧ BaseRegs inst x y ∧
    y.regs ProjReg.prevDet = encode (stAt col).pivotDet ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ i < inst.rows, ∀ j < inst.rows + 1,
      y.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((stAt col).table.entry i j)) ∧
    (∀ r < inst.rows,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + inst.rows + r) =
        if r ∈ (stAt col).pivotRows then 1 else 0) ∧
    (∀ c < col,
      y.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + c) =
        pivOfCol (stAt col) inst.rows c)
  let colBudget := 87 * inst.rows * (inst.rows + 1) + 27 * inst.rows + 18
  have hOuter := ExecWithin.loop_count (w := w) (index := ProjReg.idxK) (limit := ProjReg.rows)
    (body := BareissCode.bareissColBody) (N := inst.rows) (T := colBudget) (x := s₀) PCol
    (fun y hy => hy.right.left.rows)
    (fun y ⟨_, hy_base, hy_det, hy_mod, hy_tbl, hy_used, hy_piv⟩ hcol => by
      set col := y.regs ProjReg.idxK
      set st := stAt col
      have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
        (colLimit := col) (hcol.le.trans (Nat.le_succ _))
      have hst_succ : stAt (col + 1) = Cslib.LinearAlgebra.bareissStep st col := by
        simp [stAt, st, List.range_succ]
      let y1 := (y.set ProjReg.pivRow inst.rows).set ProjReg.idxI 0
      have hy1_exec : ExecWithin (B := .standard) w
          (ram[ ProjReg.pivRow ← ProjReg.rows; ProjReg.idxI ← #0 ]) y y1 2 :=
        ((hy_base.rows ▸ Exec.copy (B := .standard)).within).seq
          ((Exec.const (B := .standard) hFit0).within)
      obtain ⟨y2, hy2_exec, hy2_base, hy2_mem, hy2_k, hy2_det, hy2_piv⟩ :=
        exec_findPivotLoop hLayout hcol hinv.dims.left (hy_base.of_execWithin hy1_exec (by decide))
          (fun r hr => hy_tbl r hr col (Nat.lt_succ_of_lt hcol)) hy_used rfl rfl rfl
      have hy2_det' : y2.regs ProjReg.prevDet = encode st.pivotDet :=
        hy2_det.trans ((hy1_exec.regs_eq (by decide)).trans hy_det)
      cases hfind : Cslib.LinearAlgebra.findPivotRow st col with
      | none =>
        change y2.regs ProjReg.pivRow = match Cslib.LinearAlgebra.findPivotRow st col with
          | some p => p | none => inst.rows at hy2_piv
        rw [hfind] at hy2_piv
        obtain ⟨y4, hColExec, h1, h2, h3, h4, h5, h6, hk'⟩ :=
          exec_bareissColBody_none hLayout hinv hcol hfind hy_base hy_mod hy_tbl hy_used hy_piv
            hy2_exec hy2_base hy2_mem hy2_k hy2_det' hy2_piv
        exact ⟨y4, hColExec, ⟨hcol, h1, hst_succ ▸ h2, h3, hst_succ ▸ h4, hst_succ ▸ h5,
          hst_succ ▸ h6⟩, hk'⟩
      | some p =>
        change y2.regs ProjReg.pivRow = match Cslib.LinearAlgebra.findPivotRow st col with
          | some p => p | none => inst.rows at hy2_piv
        rw [hfind] at hy2_piv
        obtain ⟨y6, hColExec, h1, h2, h3, h4, h5, h6, hk'⟩ :=
          exec_bareissColBody_some hw hMagA hMagC hLayout hinv hcol hfind hy_base hy_mod hy_tbl
            hy_used hy_piv hy2_exec hy2_base hy2_mem hy2_k hy2_det' hy2_piv
        exact ⟨y6, hColExec, ⟨hcol, h1, hst_succ ▸ h2, h3, hst_succ ▸ h4, hst_succ ▸ h5,
          hst_succ ▸ h6⟩, hk'⟩)
    (by change 0 ≤ inst.rows; omega)
    (by
      change PCol 0 s₀
      exact ⟨Nat.zero_le _, hbase₀.of_execWithin hInitK (by decide),
        (hInitK.regs_eq (by decide)).trans hdet₀, hmod₀, htbl₀,
        fun r hr => by simpa [s₀, stAt, Cslib.LinearAlgebra.bareissInit] using hused₀ r hr,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  obtain ⟨y, hy_exec, ⟨_, hy_base, hy_det, hy_mod, hy_tbl, -, hy_piv⟩, -⟩ := hOuter
  have hstFinal_eq : stAt inst.rows = stFinal := rfl
  rw [hstFinal_eq] at hy_det hy_tbl hy_piv
  refine ⟨y, (hInitK.seq hy_exec).mono ?_, hy_base, hy_det, hy_mod, hy_tbl, hy_piv⟩
  change 1 + ((inst.rows - 0) * (colBudget + 2) + 2) ≤ _
  rw [Nat.sub_zero]
  dsimp only [colBudget]
  ring_nf
  omega

/-- Single-column step of `extractInnerBody`: subtracts `A[col, j] * y_num[col]` from `acc`
whenever `col` is a pivot column. -/
private theorem exec_extractInnerBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ y z : Data 32} (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_low : ∀ a, a < x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows →
      y.mem a = y₀.mem a)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((gramBareissFinal inst).table.entry i j))
    (hpiv₀ : ∀ col < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
        pivOfCol (gramBareissFinal inst) inst.rows col)
    {j col : ℕ} (hj : j < inst.cols) (hcol : col < inst.rows)
    (hz_base : BaseRegs inst x z) (hz_mem : z.mem = y.mem)
    (hz_i : z.regs ProjReg.idxI = col) (hz_j : z.regs ProjReg.idxJ = j)
    (hz_acc : z.regs ProjReg.acc = encode (projExtractSum inst j col)) :
    ∃ z', ExecWithin w BareissCode.extractInnerBody z z' 46 ∧
      z'.mem = z.mem ∧ z'.regs ProjReg.idxI = col + 1 ∧
      z'.regs ProjReg.acc = encode (projExtractSum inst j (col + 1)) := by
  obtain ⟨hw_eq, -, hfY_all, hfA_all, -, -, hfAY_all⟩ := gramBareissFinal_signedFits hw hMagA hMagC
  set stFinal := gramBareissFinal inst
  have hFitMat := hLayout.2.2.1
  have hFitWs := hLayout.2.2.2.2.1
  have hfit_col1 : Fits w (col + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hfit_pivc : Fits w (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) :=
    hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hReadPiv : z.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
      pivOfCol stFinal inst.rows col := by
    rw [hz_mem, hy_low _ (by omega), hpiv₀ col hcol]
  set p := pivOfCol stFinal inst.rows col
  by_cases hp : p < inst.rows
  · have hoff_mat : col * inst.cols + j < inst.rows * inst.cols := mat_offset_lt hcol hj
    have hfit_cmul : Fits w (col * inst.cols) := hFitMat.of_le (by omega)
    have hfit_coff : Fits w (col * inst.cols + j) := hFitMat.of_le (by omega)
    have hfit_acj : Fits w (x.regs ProjReg.matBase + (col * inst.cols + j)) :=
      hFitMat.of_le (by omega)
    obtain ⟨hfit_pstr, hfit_pm, hfit_apm⟩ := fits_tbl_entry hLayout hp (Nat.lt_succ_self _)
    have hReadA : z.mem (x.regs ProjReg.matBase + (col * inst.cols + j)) =
        encode (matGet inst col j) :=
      hz_mem ▸ read_mat_of_modifies hLayout hy_mod hcol hj
    have hReadY : z.mem (x.regs ProjReg.wsBase + (p * (inst.rows + 1) + inst.rows)) =
        encode (stFinal.table.entry p inst.rows) := by
      have hoff_p := tbl_offset_lt hp (Nat.lt_succ_self _)
      rw [hz_mem, hy_low _ (by omega), htbl₀ p hp inst.rows (Nat.lt_succ_self _)]
    have hfAcc : Cslib.GenericRAM.Signed.Fits (w - 2) (projExtractSum inst j col) :=
      (arithEnvelope_fits hw).of_natAbs_le (projExtractPartial_natAbs_le hMagA hMagC hcol.le j)
    rw [← hw_eq]
    unfold BareissCode.extractInnerBody
    refine WP.exists_execWithin ?_
    wram_exec [hz_base.pivColBase, hz_base.rows, hz_base.cols, hz_base.matBase,
      hz_base.stride, hz_base.wsBase, hz_i, hz_j, hw_eq, p, hReadPiv, hp, hReadA, hReadY]
    wram_call (Signed.exec_multiply (r := 23) (hfA_all col j) (hfY_all p hp)
      (hfAY_all col j p hp) _
      (by wram_simp [hReadA]) (by wram_simp [hReadY, hReadPiv, p])) with
      z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
    have hz₁_acc : z₁.regs ProjReg.acc = encode (projExtractSum inst j col) :=
      (hz₁_regs ProjReg.acc (Or.inr (by decide))).trans (by wram_simp [hz_acc])
    wram_exec [hz₁_acc, hz₁_res]
    wram_call (Signed.exec_subtract (r := 23) hfAcc (hfAY_all col j p hp) _) with
      z₂ ⟨hz₂_res, hz₂_mem, hz₂_regs⟩
    have hz₂_i : z₂.regs ProjReg.idxI = col :=
      (hz₂_regs ProjReg.idxI (Or.inr (by decide))).trans
        (by wram_simp [hz₁_regs ProjReg.idxI (Or.inr (by decide)), hz_i])
    have hz₂_one : z₂.regs ProjReg.one = 1 :=
      (hz₂_regs ProjReg.one (Or.inr (by decide))).trans
        (by wram_simp [hz₁_regs ProjReg.one (Or.inr (by decide)), hz_base.one])
    wram_exec [hz₂_res, hz₂_i, hz₂_one, hw_eq]
    have hnext : projExtractSum inst j col - matGet inst col j * stFinal.table.entry p inst.rows =
        projExtractSum inst j (col + 1) := by
      unfold projExtractSum gramYNum
      rw [Finset.sum_range_succ]
      dsimp only
      rw [show pivOfCol (gramBareissFinal inst) inst.rows col = p from rfl, ite_eq_left hp]
      ring
    wram_simp [GenericRAM.Signed.Arithmetic.eval, hnext, hz₂_mem, hz₁_mem]
  · have hSmall : ∃ z', ExecWithin w BareissCode.extractInnerBody z z' 7 ∧
        z'.mem = z.mem ∧ z'.regs ProjReg.idxI = col + 1 ∧
        z'.regs ProjReg.acc = z.regs ProjReg.acc := by
      wram_exec [BareissCode.extractInnerBody, hz_base.pivColBase, hz_base.rows, hz_base.one,
        hz_i, hReadPiv, hp]
      wram_simp
    obtain ⟨z', hz'_exec, hz'_mem, hz'_i, hz'_acc⟩ := hSmall
    have hnext0 : projExtractSum inst j (col + 1) = projExtractSum inst j col := by
      unfold projExtractSum gramYNum
      rw [Finset.sum_range_succ]
      dsimp only
      rw [show pivOfCol (gramBareissFinal inst) inst.rows col = p from rfl,
        ite_eq_right hp, mul_zero, add_zero]
    exact ⟨z', hz'_exec.mono (by omega), hz'_mem, hz'_i, hz'_acc.trans (hnext0.symm ▸ hz_acc)⟩

/-- Single output-coordinate step (`extractColBody`): writes `p_num[j]` to `outBase + j`. -/
private theorem exec_extractColBody {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ y : Data 32} (hy_base : BaseRegs inst x y)
    (hy_det : y.regs ProjReg.prevDet = encode (gramBareissFinal inst).pivotDet)
    (hy_mod : Modifies (workspaceFootprint inst x) x.mem y.mem)
    (hy_low : ∀ a, a < x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows →
      y.mem a = y₀.mem a)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((gramBareissFinal inst).table.entry i j))
    (hpiv₀ : ∀ col < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
        pivOfCol (gramBareissFinal inst) inst.rows col)
    (hj : y.regs ProjReg.idxJ < inst.cols) :
    let outBaseAddr := x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
    ∃ y₃, ExecWithin w BareissCode.extractColBody y y₃ (48 * inst.rows + 24) ∧
      y₃.regs ProjReg.idxJ = y.regs ProjReg.idxJ + 1 ∧
      y₃.mem = Function.update y.mem (outBaseAddr + y.regs ProjReg.idxJ)
        (encode (projExtractSum inst (y.regs ProjReg.idxJ) inst.rows)) := by
  intro outBaseAddr
  obtain ⟨hw_eq, hfDet, -, -, hfC_all, hfDetC_all, -⟩ := gramBareissFinal_signedFits hw hMagA hMagC
  have hFitObj := hLayout.2.2.2.1
  have hFitWs := hLayout.2.2.2.2.1
  set j := y.regs ProjReg.idxJ
  have hfit_objj : Fits w (x.regs ProjReg.objBase + j) := hFitObj.of_le (by omega)
  have hReadCj : y.mem (x.regs ProjReg.objBase + j) = encode (objGet inst j) :=
    read_obj_of_modifies hLayout hy_mod hj
  have hHead : ∃ y1, ExecWithin ((w - 2) + 2) (ram[
      Cslib.WordRAM.Signed.left ← ProjReg.prevDet;
      ProjReg.addr1 ← ProjReg.objBase + ProjReg.idxJ;
      Cslib.WordRAM.Signed.right ← *ProjReg.addr1;
      ⟪Cslib.WordRAM.Signed.multiply (r := 23)⟫;
      ProjReg.acc ← Cslib.WordRAM.Signed.result;
      ProjReg.idxI ← #0 ]) y y1 19 ∧
      y1.regs ProjReg.acc = encode (projExtractSum inst j 0) ∧
      y1.regs ProjReg.idxI = 0 ∧ y1.regs ProjReg.idxJ = j ∧ y1.mem = y.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hy_det, hy_base.objBase, hw_eq, hReadCj, j]
    wram_call (Signed.exec_multiply (r := 23) hfDet (hfC_all j) (hfDetC_all j) _
      (by wram_simp) (by wram_simp [hReadCj, j])) with
      z₁ ⟨hz₁_res, hz₁_mem, hz₁_regs⟩
    have hz₁_j : z₁.regs ProjReg.idxJ = j :=
      (hz₁_regs ProjReg.idxJ (Or.inr (by decide))).trans (by wram_simp [j])
    wram_exec [hz₁_res, hz₁_j]
    wram_simp [projExtractSum, Finset.sum_range_zero, sub_zero,
      GenericRAM.Signed.Arithmetic.eval, hz₁_mem, hz₁_j, j]
  rw [hw_eq] at hHead
  obtain ⟨y1, hy1_exec, hy1_acc, hy1_i, hy1_j, hy1_mem⟩ := hHead
  let PIn (colLim : ℕ) (z : Data 32) : Prop :=
    BaseRegs inst x z ∧ z.mem = y.mem ∧ z.regs ProjReg.idxJ = j ∧
    z.regs ProjReg.acc = encode (projExtractSum inst j colLim)
  have hInner := ExecWithin.loop_count (w := w) (index := ProjReg.idxI)
    (limit := ProjReg.rows) (body := BareissCode.extractInnerBody)
    (N := inst.rows) (T := 46) (x := y1) PIn (fun z hz => hz.left.rows)
    (fun z ⟨hz_base, hz_mem, hz_j, hz_acc⟩ hcol => by
      obtain ⟨z', hz'_exec, hz'_mem, hz'_i, hz'_acc⟩ :=
        exec_extractInnerBody hw hMagA hMagC hLayout hy_mod hy_low htbl₀ hpiv₀ hj hcol
          hz_base hz_mem rfl hz_j hz_acc
      exact ⟨z', hz'_exec, ⟨hz_base.of_execWithin hz'_exec (by decide), hz'_mem.trans hz_mem,
        (hz'_exec.regs_eq (by decide)).trans hz_j, hz'_acc⟩, hz'_i⟩)
    (by omega)
    (hy1_i.symm ▸ ⟨hy_base.of_execWithin hy1_exec (by decide), hy1_mem, hy1_j, hy1_acc⟩)
  obtain ⟨y2, hy2_exec, ⟨hy2_base, hy2_mem, hy2_j, hy2_acc⟩, -⟩ := hInner
  have hfit_outj : Fits w (outBaseAddr + j) :=
    hFitWs.of_le (by dsimp only [outBaseAddr, workspaceLen]; omega)
  have hfit_j1 : Fits w (j + 1) := hFitWs.of_le (by dsimp only [workspaceLen]; omega)
  have hStoreOut : ∃ y3, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.outBase + ProjReg.idxJ;
      *ProjReg.addr1 ← ProjReg.acc;
      ProjReg.idxJ ← ProjReg.idxJ + ProjReg.one ]) y2 y3 3 ∧
      y3.regs ProjReg.idxJ = j + 1 ∧
      y3.mem = Function.update y.mem (outBaseAddr + j)
        (encode (projExtractSum inst j inst.rows)) := by
    wram_exec [hy2_base.outBase, hy2_j, hy2_acc, hy2_base.one]
    wram_simp [hy2_mem, outBaseAddr]
  obtain ⟨y3, hy3_exec, hy3_j, hy3_mem⟩ := hStoreOut
  refine ⟨y3, (execWithin_seqAppend hy1_exec (hy2_exec.seq hy3_exec)).mono ?_, hy3_j, hy3_mem⟩
  rw [hy1_i, Nat.sub_zero]
  ring_nf
  omega

/-- Phase 3: Extract `p_num[0 .. cols - 1]` and `p_den` (`= pivotDet`) into `outBase`. -/
private theorem exec_extractProjCode {w L : ℕ}
    (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (hLayout : ValidProjectionInput w inst x)
    {y₀ : Data 32} (hbase₀ : BaseRegs inst x y₀)
    (hdet₀ : y₀.regs ProjReg.prevDet = encode (gramBareissFinal inst).pivotDet)
    (hmod₀ : Modifies (workspaceFootprint inst x) x.mem y₀.mem)
    (htbl₀ : ∀ i < inst.rows, ∀ j < inst.rows + 1,
      y₀.mem (x.regs ProjReg.wsBase + (i * (inst.rows + 1) + j)) =
        encode ((gramBareissFinal inst).table.entry i j))
    (hpiv₀ : ∀ col < inst.rows,
      y₀.mem (x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + col) =
        pivOfCol (gramBareissFinal inst) inst.rows col) :
    ∃ y, ExecWithin w BareissCode.extractProjCode y₀ y
        (48 * inst.rows * inst.cols + 26 * inst.cols + 5) ∧
      BaseRegs inst x y ∧
      Modifies (workspaceFootprint inst x) x.mem y.mem ∧
      (∀ j : Fin inst.cols,
        y.mem (y.regs ProjReg.outBase + j.val) = encode (projNumVec inst j)) ∧
      y.mem (y.regs ProjReg.outBase + inst.cols) = encode (projDenVal inst) := by
  set stFinal := gramBareissFinal inst
  have hFitWs := hLayout.2.2.2.2.1
  have hInitJ := execWithin_zero_reg w ProjReg.idxJ y₀
  set s₀ := y₀.set ProjReg.idxJ 0
  let outBaseAddr := x.regs ProjReg.wsBase + inst.rows * (inst.rows + 1) + 2 * inst.rows
  let PJ (jLim : ℕ) (y : Data 32) : Prop :=
    BaseRegs inst x y ∧ y.regs ProjReg.prevDet = encode stFinal.pivotDet ∧
    Modifies (workspaceFootprint inst x) x.mem y.mem ∧
    (∀ u < jLim, y.mem (outBaseAddr + u) = encode (projExtractSum inst u inst.rows)) ∧
    (∀ a, a < outBaseAddr → y.mem a = y₀.mem a)
  let colBudget := 48 * inst.rows + 24
  have hOuter := ExecWithin.loop_count (w := w) (index := ProjReg.idxJ) (limit := ProjReg.cols)
    (body := BareissCode.extractColBody) (N := inst.cols) (T := colBudget) (x := s₀) PJ
    (fun y hy => hy.left.cols)
    (fun y ⟨hy_base, hy_det, hy_mod, hy_out, hy_low⟩ hj => by
      obtain ⟨y3, hColExec, hy3_j, hy3_mem⟩ :=
        exec_extractColBody hw hMagA hMagC hLayout hy_base hy_det hy_mod hy_low htbl₀ hpiv₀ hj
      refine ⟨y3, hColExec, ⟨hy_base.of_execWithin hColExec (by decide),
        (hColExec.regs_eq (by decide)).trans hy_det, ?_, ?_, ?_⟩, hy3_j⟩
      · rw [hy3_mem]
        exact modifies_workspace_write hy_mod (by omega)
          (by dsimp only [workspaceLen]; omega) _
      · intro u hu
        rw [hy3_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          exact hy_out u hlt
        · exact Function.update_self _ _ _
      · intro a ha
        rw [hy3_mem, Function.update_of_ne (by omega)]
        exact hy_low a ha)
    (by change 0 ≤ inst.cols; omega)
    (⟨hbase₀.of_execWithin hInitJ (by decide), (hInitJ.regs_eq (by decide)).trans hdet₀,
      hmod₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
  obtain ⟨y1, hy1_exec, ⟨hy1_base, hy1_det, hy1_mod, hy1_out, -⟩, -⟩ := hOuter
  have hfit_outn : Fits w (outBaseAddr + inst.cols) :=
    hFitWs.of_le (by dsimp only [outBaseAddr, workspaceLen]; omega)
  have hStoreDen : ∃ y, ExecWithin w (ram[
      ProjReg.addr1 ← ProjReg.outBase + ProjReg.cols;
      *ProjReg.addr1 ← ProjReg.prevDet ]) y1 y 2 ∧
      y.mem = Function.update y1.mem (outBaseAddr + inst.cols) (encode stFinal.pivotDet) := by
    wram_exec [hy1_base.outBase, hy1_base.cols, hy1_det]
    wram_simp [outBaseAddr]
  obtain ⟨y, hy_den_exec, hy_mem⟩ := hStoreDen
  have hy_base : BaseRegs inst x y := hy1_base.of_execWithin hy_den_exec (by decide)
  have hTotal : ExecWithin w BareissCode.extractProjCode y₀ y
      (48 * inst.rows * inst.cols + 26 * inst.cols + 5) := by
    unfold BareissCode.extractProjCode
    refine (hInitJ.seq (hy1_exec.seq hy_den_exec)).mono ?_
    change 1 + (((inst.cols - 0) * (colBudget + 2) + 2) + 2) ≤ _
    rw [Nat.sub_zero]
    dsimp only [colBudget]
    ring_nf
    omega
  refine ⟨y, hTotal, hy_base, ?_, ?_, ?_⟩
  · rw [hy_mem]
    exact modifies_workspace_write hy1_mod (by dsimp only [outBaseAddr]; omega)
      (by dsimp only [outBaseAddr, workspaceLen]; omega) _
  · intro j
    rw [hy_base.outBase, hy_mem, Function.update_of_ne (by dsimp only [outBaseAddr]; omega)]
    exact hy1_out j.val j.isLt
  · rw [hy_base.outBase, hy_mem]
    exact Function.update_self _ _ _

/-- **Checked `Cslib.WordRAM` execution of unweighted Gram–Bareiss kernel projection:**
for any `m × n` integer projection instance `inst` with entries of *both* `A` (`matEntries`) and
`c` (`objEntries`) bounded in magnitude by `2 ^ L`, and any super-logarithmic word width
`w ≥ bareissGramWidth (m + n) L = Θ((m + n) · (L + log(m + n)))` (sizing single machine words to
hold `m × m` Gram–Bareiss minors), `bareissKernelProjectCode` terminates within
`184 * (m + n + 1) ^ 3` `Basis.standard` instructions (strictly independent of `L` and `w`, with
zero GCD loops), preserves caller registers and sets `ProjReg.outBase` (`ProjectionRegs`), writes
the exact minor-scaled unweighted orthogonal projection `(p_num, p_den)` onto `ker(A)` with
`Signed.Fits (w - 2)` fit certificates (`EncodesKernelProjection`), and modifies memory only inside
`workspaceFootprint inst x`. -/
theorem bareissKernelProjectCode_execWithin (inst : ProjectionInstance)
    (L w : ℕ) (hw : bareissGramWidth (inst.rows + inst.cols) L ≤ w)
    (hMagA : ∀ z ∈ inst.matEntries, z.natAbs < 2 ^ L)
    (hMagC : ∀ z ∈ inst.objEntries, z.natAbs < 2 ^ L)
    (x : Cslib.WordRAM.Data 32)
    (hLayout : ValidProjectionInput w inst x) :
    ∃ y, Cslib.WordRAM.ExecWithin w bareissKernelProjectCode x y
        (184 * (inst.rows + inst.cols + 1) ^ 3) ∧
      ProjectionRegs inst x y ∧
      EncodesKernelProjection w y inst ∧
      Cslib.WordRAM.Modifies (workspaceFootprint inst x) x.mem y.mem := by
  have hw32 : 32 ≤ w := (bareissGramWidth_ge_32 _ L).trans hw
  obtain ⟨y0, hy0_exec, hy0_base, hy0_det, hy0_mod, hy0_piv, hy0_used⟩ :=
    exec_initWorkspaceCode hw32 inst x hLayout
  obtain ⟨y1, hy1_exec, hy1_base, hy1_det, hy1_mod, hy1_tbl, -, hy1_used⟩ :=
    exec_buildGramCode hw hMagA hMagC hLayout hy0_base hy0_det hy0_mod hy0_piv hy0_used
  obtain ⟨y2, hy2_exec, hy2_base, hy2_det, hy2_mod, hy2_tbl, hy2_piv⟩ :=
    exec_bareissElimCode hw hMagA hMagC hLayout hy1_base hy1_det hy1_mod hy1_tbl hy1_used
  obtain ⟨y, hy3_exec, hy_base, hy_mod, hy_out_num, hy_out_den⟩ :=
    exec_extractProjCode hw hMagA hMagC hLayout hy2_base hy2_det hy2_mod hy2_tbl hy2_piv
  have hAll : ExecWithin w bareissKernelProjectCode x y
      (184 * (inst.rows + inst.cols + 1) ^ 3) := by
    unfold bareissKernelProjectCode
    refine (hy0_exec.seq (hy1_exec.seq (hy2_exec.seq hy3_exec))).mono ?_
    set m := inst.rows
    set n := inst.cols
    calc (7 * m + 11) + ((43 * m ^ 2 * n + 41 * m * n + 12 * m ^ 2 + 14 * m + 3) +
            ((87 * m ^ 3 + 114 * m ^ 2 + 20 * m + 3) + (48 * m * n + 26 * n + 5)))
        = 87 * m ^ 3 + 43 * (m ^ 2 * n) + 126 * m ^ 2 + 89 * (m * n) +
            41 * m + 26 * n + 22 := by ring
      _ ≤ 184 * m ^ 3 + 552 * (m ^ 2 * n) + 552 * (m * n ^ 2) + 184 * n ^ 3 +
            552 * m ^ 2 + 1104 * (m * n) + 552 * n ^ 2 + 552 * m + 552 * n + 184 := by
          omega
      _ = 184 * (m + n + 1) ^ 3 := by ring
  have hRegs : ProjectionRegs inst x y :=
    ⟨hy_base.rows, hy_base.cols, hy_base.matBase, hy_base.objBase, hy_base.wsBase, hy_base.outBase⟩
  have hFitOut : Fits w (y.regs ProjReg.outBase + (inst.cols + 1)) := by
    have hFitWs : Fits w (x.regs ProjReg.wsBase + workspaceLen inst) :=
      hLayout.right.right.right.right.left
    rw [hy_base.outBase]
    exact hFitWs.of_le (by unfold workspaceLen; omega)
  have hEnv := arithEnvelope_fits hw
  have hFitNum : ∀ j : Fin inst.cols,
      Cslib.GenericRAM.Signed.Fits (w - 2) (projNumVec inst j) := fun j =>
    hEnv.of_natAbs_le (projExtractPartial_natAbs_le hMagA hMagC le_rfl j.val)
  have hFitDen : Cslib.GenericRAM.Signed.Fits (w - 2) (projDenVal inst) := by
    have hinv := Cslib.LinearAlgebra.bareissElimCols_inv (augGramTable_wellFormed inst)
      (colLimit := inst.rows) (Nat.le_succ inst.rows)
    have hdet_bd := (bareissStage_natAbs_le hinv hMagA hMagC).right
    exact hEnv.of_natAbs_le
      (hdet_bd.trans (minorBound_le_arithEnvelope inst.rows (inst.rows + inst.cols) L))
  obtain ⟨hden_ne, hAp, hcp⟩ := gramBareiss_projection_correct inst
  exact ⟨y, hAll, hRegs,
    ⟨hFitOut, projNumVec inst, projDenVal inst, hden_ne, hFitNum, hFitDen,
      hy_out_num, hy_out_den, hAp, hcp⟩,
    hy_mod⟩

end WordRAMProof

end Cslib.Algorithms.WordRAM.LinearProgramming
