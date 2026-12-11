/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.RectangularMM
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.SplitDigits
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure signed-integer model for rectangular butterfly matrix multiplication

Pure integer and combinatorial model underlying the Word-RAM rectangular matrix multiplication
butterfly. This module connects the tensor-rank block sizing (`Cslib.Tensor.rectMMBlockSize`,
`Cslib.Tensor.rectLevelFor`) with the shared Schönhage flat-digit tables (`Schonhage.DenseRect`,
`Schonhage.BandDigits`, `Schonhage.QueryDigits`, `Schonhage.MaskTable`) and the
least-significant-first Kronecker butterfly (`Schonhage.CoordinateTransform.lsbStages`).

No machine model or instruction-counting semantics appear here; the Word-RAM implementation and
execution certificates live in the stacked follow-up layer.

## Main definitions

* `rectButterflyTime`: explicit instruction envelope for `10 * k` Kronecker butterfly stages.
* `SplitAcc`, `SplitDelta`, `SplitSpec`, `split7`, `split10`: unified iterative digit-splitting
  accumulator shared by radix-7 packing and radix-10 unpacking.
* `matOfFin`: zero-padded total `ℕ → ℕ → ℤ` view of a finite `Fin n → Fin d → ℤ` matrix.

## Main results

* `rectButterflyTime_le_n_sq_log_sq`: explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` instruction envelope
  at `level = rectLevelFor n`.
* `phiStep_formula`, `psiStep_formula`, `chiStep_formula`: exact unrolled integer slice formulas
  matching `DenseRect.phiCoeff`, `DenseRect.psiCoeff`, and `DenseRect.chiCoeff`.
* `SplitAcc.loop_shift`, `SplitAcc.decode_succ`, `decode_split7_eq_parts`, `pack_decode_split10`,
  `decode_split10_pack`: unified digit-splitting invariants agreeing with `BandDigits.parts` and
  `QueryDigits.pack`.
* `lsbStages_eq_radixTransform`: agreement between `CoordinateTransform.lsbStages` and
  `DenseRect.radixTransform`.
* `pureButterfly_eq_matmul`: exact signed-integer rectangular matrix multiplication identity for
  `CoordinateTransform.lsbStages` derived from `DenseRect.decodeBandC_single_eq_mul`.

## References

* Original integer-model bridge between [A. Schönhage, *Partial and total matrix
  multiplication*][Schonhage1981] and the shared `Schonhage.DenseRect` / `CoordinateTransform`
  infrastructure ([AlmanWilliams2026, Section 2]).
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

open Finset Cslib.Tensor
open Cslib.Algorithms.MatrixMultiplication
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population population_zero population_succ population_le
   prefixCount prefixCount_zero prefixCount_succ prefixCount_le prefixCount_full
   exists_of_lt_prefixCount)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStage lsbStages lsbStage_at_triple lsbStages_spec lsbStages_full lsbStages_natAbs_le)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
  (phiCoeff psiCoeff chiCoeff radixTransform encodeBandA encodeBandB decodeBandC)

/-! ### Instruction-count envelope -/

/-- Exact instruction allowance for `10 * k` radix-`7→10` and `10→10` Kronecker stages. -/
@[expose] def rectButterflyTime (n k : ℕ) : ℕ :=
  1840 * (10 * k + 1) * 10 ^ (10 * k) + 64 * n ^ 2 + 256

/-- At `L = 10 * k`, `Schonhage.bandSize (10 * k) k` coincides with `rectMMBlockSize k`. -/
theorem bandSize_ten_mul (k : ℕ) : bandSize (10 * k) k = rectMMBlockSize k := by
  simp only [bandSize, K0, DenseRect.N0_ten_mul, rectMMBlockSize]
  rfl

/-- Explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` instruction bound for `rectButterflyTime` at
`level = rectLevelFor n`. -/
theorem rectButterflyTime_le_n_sq_log_sq {n : ℕ} (hn : 1 ≤ n) :
    rectButterflyTime n (rectLevelFor n) ≤ 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
  unfold rectButterflyTime
  by_cases hn1 : n = 1
  · subst hn1
    rw [rectLevelFor_eq_zero_of_le_one le_rfl]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    set k := rectLevelFor n
    have hk_le : k ≤ Nat.log 2 n + 1 := (rectLevelFor_le_log n).trans (by omega)
    have hM_le : rectMMBlockSize k ≤ 2 * 10 ^ 5 * n := rectMMBlockSize_rectLevelFor_le hn2
    have hMsq : (rectMMBlockSize k) ^ 2 ≤ (2 * 10 ^ 5 * n) ^ 2 := Nat.pow_le_pow_left hM_le 2
    have h1 : 10 * k + 1 ≤ 11 * (Nat.log 2 n + 1) := by omega
    have h2 : 40 * k + 4 ≤ 44 * (Nat.log 2 n + 1) := by omega
    have hmain : 1840 * (10 * k + 1) * 10 ^ (10 * k) ≤
        1840 * (11 * (Nat.log 2 n + 1)) * ((44 * (Nat.log 2 n + 1)) * (2 * 10 ^ 5 * n) ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 1840 h1)
        ((ten_pow_le_rectMMBlockSize_sq k).trans (Nat.mul_le_mul h2 hMsq))
    have hlow : 64 * n ^ 2 + 256 ≤ 320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
      have hnsq : 1 ≤ n ^ 2 := by nlinarith
      have hlsq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
      have := Nat.le_mul_of_pos_right (320 * n ^ 2) hlsq
      omega
    have hcoef : 1840 * 11 * 44 * (2 * 10 ^ 5) ^ 2 + 320 ≤ 4 * 10 ^ 16 := by decide
    have hbig :
        1840 * (11 * (Nat.log 2 n + 1)) * ((44 * (Nat.log 2 n + 1)) * (2 * 10 ^ 5 * n) ^ 2) +
          320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 ≤
        4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
      calc 1840 * (11 * (Nat.log 2 n + 1)) * ((44 * (Nat.log 2 n + 1)) * (2 * 10 ^ 5 * n) ^ 2) +
            320 * n ^ 2 * (Nat.log 2 n + 1) ^ 2
          = (1840 * 11 * 44 * (2 * 10 ^ 5) ^ 2 + 320) * (n ^ 2 * (Nat.log 2 n + 1) ^ 2) := by
              ring
        _ ≤ (4 * 10 ^ 16) * (n ^ 2 * (Nat.log 2 n + 1) ^ 2) := Nat.mul_le_mul_right _ hcoef
        _ = 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by ring
    omega

/-! ### Unrolled butterfly slice formulas and row-`ℓ₁` norms for `DenseRect` tables -/

/-- Exact unrolled left `7 → 10` slice formula for `DenseRect.phiCoeff`. -/
theorem phiStep_formula (v : ℕ → ℤ) (t : Fin 10) :
    ∑ d ∈ range 7, phiCoeff t.val d * v d =
      match t.val with
      | 0 => v 0 + v 3
      | 1 => v 0 + v 4
      | 2 => v 0
      | 3 => v 1 + v 5
      | 4 => v 1 + v 6
      | 5 => v 1
      | 6 => v 2 - v 3 - v 5
      | 7 => v 2 - v 4 - v 6
      | 8 => v 2
      | _ => -(v 0 + v 1 + v 2) := by
  fin_cases t <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp [phiCoeff, DigitCodes.coefficients, DigitCodes.termAt, DigitCodes.leftAt,
      Schonhage.phi, Schonhage.xForm, Schonhage.pHat, Schonhage.pForm] <;>
    ring

/-- Exact unrolled right `7 → 10` slice formula for `DenseRect.psiCoeff`. -/
theorem psiStep_formula (v : ℕ → ℤ) (t : Fin 10) :
    ∑ d ∈ range 7, psiCoeff t.val d * v d =
      match t.val with
      | 0 => v 0 + v 3
      | 1 => v 1 + v 4
      | 2 => v 2 - v 3 - v 4
      | 3 => v 0 + v 5
      | 4 => v 1 + v 6
      | 5 => v 2 - v 5 - v 6
      | 6 => v 0
      | 7 => v 1
      | 8 => v 2
      | _ => v 0 + v 1 + v 2 := by
  fin_cases t <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp [psiCoeff, DigitCodes.coefficients, DigitCodes.termAt, DigitCodes.rightAt,
      Schonhage.psi, Schonhage.yForm, Schonhage.qHat, Schonhage.qForm] <;>
    ring

/-- Exact unrolled output `10 → 10` slice formula for `DenseRect.chiCoeff`: rows `0..8` pass
through unchanged and row `9` sums all ten inputs with `+1` weights. -/
theorem chiStep_formula (v : ℕ → ℤ) (w : Fin 10) :
    ∑ t ∈ range 10, chiCoeff w.val t * v t =
      if w.val < 9 then v w.val
      else
        ((((((((v 0 + v 1) + v 2) + v 3) + v 4) + v 5) + v 6) + v 7) + v 8) + v 9 := by
  fin_cases w <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp [chiCoeff, DigitCodes.termAt, DigitCodes.outputAt,
      Schonhage.chi, Schonhage.zForm, Schonhage.z0Form]

/-- Each row of `phiCoeff` has `ℓ₁` norm at most `3`. -/
theorem phiCoeff_rowL1 (t : ℕ) (ht : t < 10) :
    ∑ d ∈ range 7, (phiCoeff t d).natAbs ≤ 3 := by
  interval_cases t <;> decide

/-- Each row of `psiCoeff` has `ℓ₁` norm at most `3`. -/
theorem psiCoeff_rowL1 (t : ℕ) (ht : t < 10) :
    ∑ d ∈ range 7, (psiCoeff t d).natAbs ≤ 3 := by
  interval_cases t <;> decide

/-- Each row of `chiCoeff` has `ℓ₁` norm at most `10`. -/
theorem chiCoeff_rowL1 (w : ℕ) (hw : w < 10) :
    ∑ t ∈ range 10, (chiCoeff w t).natAbs ≤ 10 := by
  interval_cases w <;> decide

/-! ### Unified iterative radix-digit splitter (radix 7 and radix 10) -/

/-- State of an iterative least-significant-first digit-splitting loop.
For radix-7 packing, `(a, powA)` holds `(outer, 3 ^ outerCount)` and `(b, powB)` holds
`(inner, 4 ^ wt)`. For radix-10 unpacking, `(a, powA)` and `(b, powB)` hold `(row, 3 ^ outerCount)`
and `(col, 3 ^ outerCount)`. -/
structure SplitAcc where
  /-- Inner-digit Hamming weight accumulated so far. -/
  wt : ℕ
  /-- Binary inner-level mask accumulated so far. -/
  mask : ℕ
  /-- Current power of `2` for the next mask bit. -/
  bitPow : ℕ
  /-- First compressed coordinate (`outer` for radix 7, `row` for radix 10). -/
  a : ℕ
  /-- Current radix power for `a`. -/
  powA : ℕ
  /-- Second compressed coordinate (`inner` for radix 7, `col` for radix 10). -/
  b : ℕ
  /-- Current radix power for `b`. -/
  powB : ℕ
  deriving DecidableEq, Repr

/-- Per-digit update parameters for one step of `SplitAcc`. -/
structure SplitDelta where
  /-- Increment to `wt` (`0` or `1`). -/
  dwt : ℕ
  /-- Bit added to `mask` (`0` or `1`). -/
  dmask : ℕ
  /-- Digit emitted into `a`. -/
  da : ℕ
  /-- Scale factor applied to `powA`. -/
  mulA : ℕ
  /-- Digit emitted into `b`. -/
  db : ℕ
  /-- Scale factor applied to `powB`. -/
  mulB : ℕ
  deriving DecidableEq, Repr

/-- Configuration for a radix digit-splitting loop. -/
structure SplitSpec where
  /-- Input digit base (`7` or `10`). -/
  base : ℕ
  /-- Per-digit update rule. -/
  delta : ℕ → SplitDelta

/-- Initial accumulator state. -/
@[expose] def SplitAcc.init : SplitAcc := ⟨0, 0, 1, 0, 1, 0, 1⟩

/-- Advance `SplitAcc` by a single digit delta. -/
@[expose] def SplitAcc.apply (st : SplitAcc) (δ : SplitDelta) : SplitAcc :=
  { wt := st.wt + δ.dwt
    mask := st.mask + δ.dmask * st.bitPow
    bitPow := st.bitPow * 2
    a := st.a + δ.da * st.powA
    powA := st.powA * δ.mulA
    b := st.b + δ.db * st.powB
    powB := st.powB * δ.mulB }

/-- Combine a prefix accumulator `st` with a suffix decoding `d`. -/
@[expose] def SplitAcc.combine (st d : SplitAcc) : SplitAcc :=
  { wt := st.wt + d.wt
    mask := st.mask + st.bitPow * d.mask
    bitPow := st.bitPow * d.bitPow
    a := st.a + st.powA * d.a
    powA := st.powA * d.powA
    b := st.b + st.powB * d.b
    powB := st.powB * d.powB }

/-- Iterate `r` steps of least-significant-first digit splitting according to `spec`. -/
@[expose] def SplitAcc.loop (spec : SplitSpec) : ℕ → ℕ → SplitAcc → SplitAcc
  | 0, _, st => st
  | r + 1, tmp, st =>
      SplitAcc.loop spec r (tmp / spec.base) (st.apply (spec.delta (tmp % spec.base)))

/-- Decode `L` digits of `idx` according to `spec` from `SplitAcc.init`. -/
@[expose] def SplitAcc.decode (spec : SplitSpec) (L idx : ℕ) : SplitAcc :=
  SplitAcc.loop spec L idx SplitAcc.init

/-- Shifting property: `SplitAcc.loop` from any starting state equals `combine` with `decode`. -/
theorem SplitAcc.loop_shift (spec : SplitSpec) (r tmp : ℕ) (st : SplitAcc) :
    SplitAcc.loop spec r tmp st = st.combine (SplitAcc.decode spec r tmp) := by
  induction r generalizing tmp st with
  | zero =>
    simp [SplitAcc.loop, SplitAcc.decode, SplitAcc.combine, SplitAcc.init]
  | succ r ih =>
    simp only [SplitAcc.loop, SplitAcc.decode]
    rw [ih (tmp / spec.base) (st.apply (spec.delta (tmp % spec.base))),
      ih (tmp / spec.base) (SplitAcc.init.apply (spec.delta (tmp % spec.base)))]
    simp only [SplitAcc.combine, SplitAcc.apply, SplitAcc.init, SplitAcc.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- One-step recursive recurrence for `SplitAcc.decode` stripping the least significant digit. -/
theorem SplitAcc.decode_succ (spec : SplitSpec) (L idx : ℕ) :
    SplitAcc.decode spec (L + 1) idx =
      (SplitAcc.init.apply (spec.delta (idx % spec.base))).combine
        (SplitAcc.decode spec L (idx / spec.base)) := by
  change SplitAcc.loop spec L (idx / spec.base)
    (SplitAcc.init.apply (spec.delta (idx % spec.base))) = _
  exact SplitAcc.loop_shift spec L (idx / spec.base) _

/-- Radix-7 digit-splitting specification matching `BandDigits.parts`. -/
@[expose] def split7 : SplitSpec where
  base := 7
  delta dig :=
    if dig < 3 then ⟨0, 0, dig, 3, 0, 1⟩
    else ⟨1, 1, 0, 1, dig - 3, 4⟩

/-- Radix-10 digit-splitting specification inverting `QueryDigits.pack`. -/
@[expose] def split10 : SplitSpec where
  base := 10
  delta dig :=
    if dig < 9 then ⟨0, 0, dig / 3, 3, dig % 3, 3⟩
    else ⟨1, 1, 0, 1, 0, 1⟩

private theorem decode_split7_succ (L idx : ℕ) :
    SplitAcc.decode split7 (L + 1) idx =
      let d := SplitAcc.decode split7 L (idx / 7)
      if idx % 7 < 3 then
        ⟨d.wt, 2 * d.mask, 2 * d.bitPow, idx % 7 + 3 * d.a, 3 * d.powA, d.b, d.powB⟩
      else
        ⟨1 + d.wt, 1 + 2 * d.mask, 2 * d.bitPow, d.a, d.powA,
          (idx % 7 - 3) + 4 * d.b, 4 * d.powB⟩ := by
  rw [SplitAcc.decode_succ]
  change (SplitAcc.init.apply (split7.delta (idx % 7))).combine
    (SplitAcc.decode split7 L (idx / 7)) = _
  dsimp only [split7]
  split_ifs <;>
    simp only [SplitAcc.apply, SplitAcc.combine, SplitAcc.init,
      Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one]

private theorem decode_split10_succ (L idx : ℕ) :
    SplitAcc.decode split10 (L + 1) idx =
      let d := SplitAcc.decode split10 L (idx / 10)
      if idx % 10 < 9 then
        ⟨d.wt, 2 * d.mask, 2 * d.bitPow,
          idx % 10 / 3 + 3 * d.a, 3 * d.powA, idx % 10 % 3 + 3 * d.b, 3 * d.powB⟩
      else
        ⟨1 + d.wt, 1 + 2 * d.mask, 2 * d.bitPow, d.a, d.powA, d.b, d.powB⟩ := by
  rw [SplitAcc.decode_succ]
  change (SplitAcc.init.apply (split10.delta (idx % 10))).combine
    (SplitAcc.decode split10 L (idx / 10)) = _
  dsimp only [split10]
  split_ifs <;>
    simp only [SplitAcc.apply, SplitAcc.combine, SplitAcc.init,
      Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.mul_one]

/-- The iterative radix-7 splitter agrees identically with `BandDigits.parts` and tracks exact
Hamming weight and radix-power invariants. -/
theorem decode_split7_eq_parts (L idx : ℕ) :
    let d := SplitAcc.decode split7 L idx
    let p := BandDigits.parts L idx
    d.mask = p.mask ∧ d.a = p.outer ∧ d.b = p.inner ∧
    d.wt = population L d.mask ∧ d.mask < 2 ^ L ∧ d.bitPow = 2 ^ L ∧
    d.powA = 3 ^ (L - d.wt) ∧ d.a < d.powA ∧ d.powB = 4 ^ d.wt ∧ d.b < d.powB := by
  induction L generalizing idx with
  | zero =>
    simp [SplitAcc.decode, SplitAcc.loop, SplitAcc.init, BandDigits.parts, population_zero]
  | succ L ih =>
    have h := ih (idx / 7)
    simp only at h ⊢
    rw [decode_split7_succ, BandDigits.parts]
    dsimp only
    set d := SplitAcc.decode split7 L (idx / 7)
    have hwt_le : d.wt ≤ L := h.2.2.2.1 ▸ population_le L d.mask
    have h7 : idx % 7 < 7 := Nat.mod_lt _ (by decide)
    by_cases hlt : idx % 7 < 3
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, by omega, h.2.2.1, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2⟩
      · simp only [population_succ, show 2 * d.mask % 2 = 0 by omega,
          show 2 * d.mask / 2 = d.mask by omega, Nat.zero_add, h.2.2.2.1]
      · rw [pow_succ]; omega
      · rw [h.2.2.2.2.2.1, pow_succ]; ring
      · rw [h.2.2.2.2.2.2.1, show L + 1 - d.wt = L - d.wt + 1 by omega, pow_succ]; ring
      · have := h.2.2.2.2.2.2.2.1; omega
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, h.2.1, by omega, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · simp only [population_succ, show (1 + 2 * d.mask) % 2 = 1 by omega,
          show (1 + 2 * d.mask) / 2 = d.mask by omega, h.2.2.2.1]
      · rw [pow_succ]; omega
      · rw [h.2.2.2.2.2.1, pow_succ]; ring
      · rw [h.2.2.2.2.2.2.1, show L + 1 - (1 + d.wt) = L - d.wt by omega]
      · rw [h.2.2.2.2.2.2.2.2.1, show 1 + d.wt = d.wt + 1 by omega, pow_succ]; ring
      · have := h.2.2.2.2.2.2.2.2.2; omega

/-- Exact invariants of the iterative radix-10 splitter `SplitAcc.decode split10`. -/
theorem decode_split10_props (L idx : ℕ) :
    let d := SplitAcc.decode split10 L idx
    d.wt = population L d.mask ∧ d.mask < 2 ^ L ∧ d.bitPow = 2 ^ L ∧
    d.powA = 3 ^ (L - d.wt) ∧ d.powB = d.powA ∧ d.a < d.powA ∧ d.b < d.powA := by
  induction L generalizing idx with
  | zero =>
    simp [SplitAcc.decode, SplitAcc.loop, SplitAcc.init, population_zero]
  | succ L ih =>
    have h := ih (idx / 10)
    simp only at h ⊢
    rw [decode_split10_succ]
    dsimp only
    set d := SplitAcc.decode split10 L (idx / 10)
    have hwt_le : d.wt ≤ L := h.1 ▸ population_le L d.mask
    by_cases hlt : idx % 10 < 9
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, by rw [h.2.2.2.2.1], ?_, ?_⟩
      · simp only [population_succ, show 2 * d.mask % 2 = 0 by omega,
          show 2 * d.mask / 2 = d.mask by omega, Nat.zero_add, h.1]
      · rw [pow_succ]; omega
      · rw [h.2.2.1, pow_succ]; ring
      · rw [h.2.2.2.1, show L + 1 - d.wt = L - d.wt + 1 by omega, pow_succ]; ring
      · have := h.2.2.2.2.2.1; omega
      · have := h.2.2.2.2.2.2; omega
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
      · simp only [population_succ, show (1 + 2 * d.mask) % 2 = 1 by omega,
          show (1 + 2 * d.mask) / 2 = d.mask by omega, h.1]
      · rw [pow_succ]; omega
      · rw [h.2.2.1, pow_succ]; ring
      · rw [h.2.2.2.1, show L + 1 - (1 + d.wt) = L - d.wt by omega]

/-- `QueryDigits.pack` is a left inverse to `SplitAcc.decode split10` on `idx < 10 ^ L`. -/
theorem pack_decode_split10 (L idx : ℕ) (hidx : idx < 10 ^ L) :
    let d := SplitAcc.decode split10 L idx
    QueryDigits.pack L d.mask d.a d.b = idx := by
  induction L generalizing idx with
  | zero =>
    simp only [pow_zero] at hidx
    simp [QueryDigits.pack]; omega
  | succ L ih =>
    have hdiv : idx / 10 < 10 ^ L := by rw [pow_succ] at hidx; omega
    have hrec := ih (idx / 10) hdiv
    simp only at hrec ⊢
    rw [decode_split10_succ]
    dsimp only
    set d := SplitAcc.decode split10 L (idx / 10)
    by_cases hlt : idx % 10 < 9
    · simp only [hlt, ↓reduceIte, QueryDigits.pack,
        show 2 * d.mask % 2 = 0 by omega, show 2 * d.mask / 2 = d.mask by omega,
        show (idx % 10 / 3 + 3 * d.a) % 3 = idx % 10 / 3 by omega,
        show (idx % 10 / 3 + 3 * d.a) / 3 = d.a by omega,
        show (idx % 10 % 3 + 3 * d.b) % 3 = idx % 10 % 3 by omega,
        show (idx % 10 % 3 + 3 * d.b) / 3 = d.b by omega, hrec]
      omega
    · have h9 : idx % 10 = 9 := by omega
      simp only [hlt, ↓reduceIte, QueryDigits.pack,
        show (1 + 2 * d.mask) % 2 = 1 by omega, Nat.one_ne_zero,
        show (1 + 2 * d.mask) / 2 = d.mask by omega, hrec]
      omega

/-- `SplitAcc.decode split10` recovers `(population L m, m, i0, j0)` from `QueryDigits.pack`. -/
theorem decode_split10_pack (L m i0 j0 : ℕ)
    (hm : m < 2 ^ L) (hi0 : i0 < 3 ^ (L - population L m)) (hj0 : j0 < 3 ^ (L - population L m)) :
    let d := SplitAcc.decode split10 L (QueryDigits.pack L m i0 j0)
    d.wt = population L m ∧ d.mask = m ∧ d.a = i0 ∧ d.b = j0 := by
  induction L generalizing m i0 j0 with
  | zero =>
    simp only [pow_zero, population_zero, Nat.sub_zero] at hm hi0 hj0
    simp only [SplitAcc.decode, SplitAcc.loop, SplitAcc.init, population_zero]
    exact ⟨trivial, by omega, by omega, by omega⟩
  | succ L ih =>
    have hmdiv : m / 2 < 2 ^ L := by rw [pow_succ] at hm; omega
    have hpop_le : population L (m / 2) ≤ L := population_le L (m / 2)
    rw [QueryDigits.pack, decode_split10_succ]
    dsimp only
    by_cases hmod : m % 2 = 0
    · have hpop : population (L + 1) m = population L (m / 2) := by
        simp only [population_succ, hmod, Nat.zero_add]
      have hi0' : i0 / 3 < 3 ^ (L - population L (m / 2)) := by
        rw [hpop, show L + 1 - population L (m / 2) = L - population L (m / 2) + 1 by omega,
          pow_succ] at hi0
        omega
      have hj0' : j0 / 3 < 3 ^ (L - population L (m / 2)) := by
        rw [hpop, show L + 1 - population L (m / 2) = L - population L (m / 2) + 1 by omega,
          pow_succ] at hj0
        omega
      have hrec := ih (m / 2) (i0 / 3) (j0 / 3) hmdiv hi0' hj0'
      simp only at hrec
      have hdig : 3 * (i0 % 3) + j0 % 3 < 9 := by omega
      simp only [hmod, ↓reduceIte,
        show (3 * (i0 % 3) + j0 % 3 + 10 * QueryDigits.pack L (m / 2) (i0 / 3) (j0 / 3)) % 10 =
          3 * (i0 % 3) + j0 % 3 by omega,
        show (3 * (i0 % 3) + j0 % 3 + 10 * QueryDigits.pack L (m / 2) (i0 / 3) (j0 / 3)) / 10 =
          QueryDigits.pack L (m / 2) (i0 / 3) (j0 / 3) by omega,
        hdig, hpop]
      exact ⟨hrec.1, by omega, by omega, by omega⟩
    · have hm1 : m % 2 = 1 := by omega
      have hpop : population (L + 1) m = 1 + population L (m / 2) := by
        simp only [population_succ, hm1]
      have hi0' : i0 < 3 ^ (L - population L (m / 2)) := by
        rwa [hpop, show L + 1 - (1 + population L (m / 2)) = L - population L (m / 2) by omega]
          at hi0
      have hj0' : j0 < 3 ^ (L - population L (m / 2)) := by
        rwa [hpop, show L + 1 - (1 + population L (m / 2)) = L - population L (m / 2) by omega]
          at hj0
      have hrec := ih (m / 2) i0 j0 hmdiv hi0' hj0'
      simp only at hrec
      simp only [hmod, ↓reduceIte,
        show (9 + 10 * QueryDigits.pack L (m / 2) i0 j0) % 10 = 9 by omega,
        show (9 + 10 * QueryDigits.pack L (m / 2) i0 j0) / 10 =
          QueryDigits.pack L (m / 2) i0 j0 by omega,
        show ¬ (9 < 9) by omega, hpop]
      exact ⟨by omega, by omega, hrec.2.2.1, hrec.2.2.2⟩

/-! ### Packing bridge and exact integer matrix-product identity -/

/-- Zero-padded total `ℕ → ℕ → ℤ` view of a finite `n × d` matrix. -/
@[expose] def matOfFin {n d : ℕ} (M : Fin n → Fin d → ℤ) (i q : ℕ) : ℤ :=
  if hi : i < n then if hq : q < d then M ⟨i, hi⟩ ⟨q, hq⟩ else 0 else 0

/-- Packed entry bound: `BandDigits.bandValue` of a bounded matrix has `natAbs ≤ M0`. -/
theorem bandValue_matOfFin_natAbs_le {n d : ℕ} (k M0 : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (hM : ∀ i q, (M i q).natAbs ≤ M0) (idx : ℕ) :
    (BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx).natAbs ≤ M0 := by
  unfold BandDigits.bandValue matOfFin
  dsimp only
  split_ifs <;> first | exact hM _ _ | simp

/-- Re-expressing `BandDigits.bandValue` directly in terms of `SplitAcc.decode split7` and
`prefixCount`, matching the Word-RAM packing lookup loop. -/
theorem bandValue_eq_of_decode_split7 {n d : ℕ} (k : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (idx : ℕ) :
    let dec := SplitAcc.decode split7 (10 * k) idx
    let s := Nat.sqrt ((10 * k).choose k)
    let c := prefixCount (10 * k) k dec.mask
    BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx =
      if dec.wt = k ∧ c < s * s then
        let pos := (if useMod then c % s else c / s) * 3 ^ (9 * k) + dec.a
        if hpos : pos < n then
          if hq : dec.b < d then M ⟨pos, hpos⟩ ⟨dec.b, hq⟩ else 0
        else 0
      else 0 := by
  have hd := decode_split7_eq_parts (10 * k) idx
  simp only at hd
  obtain ⟨hmask, ha, hb, hwt, hmlt, _⟩ := hd
  intro dec s c
  have hK0 : K0 (10 * k) k = s := rfl
  have hN0 : N0 (10 * k) k = 3 ^ (9 * k) := DenseRect.N0_ten_mul k
  unfold BandDigits.bandValue
  dsimp only
  rw [← hmask, ← ha, ← hb, hN0]
  by_cases hcond : dec.wt = k ∧ c < s * s
  · have hlu : MaskTable.lookup (10 * k) k dec.mask = c + 1 := by
      rw [MaskTable.lookup,
        ite_eq_left ⟨hmlt, hwt.symm.trans hcond.1, by simpa only [hK0] using hcond.2⟩]
    rw [hlu, ite_eq_right (Nat.succ_ne_zero c), ite_eq_left hcond, Nat.add_sub_cancel,
      Nat.zero_mul, Nat.zero_add, hK0]
    dsimp only [matOfFin]
    split_ifs <;> rfl
  · have hlu : MaskTable.lookup (10 * k) k dec.mask = 0 := by
      rw [MaskTable.lookup, ite_eq_right (fun ⟨_, hp, hlt⟩ => hcond ⟨hwt.trans hp, hlt⟩)]
    rw [hlu, ite_eq_left rfl, ite_eq_right hcond]

/-- Agreement between `CoordinateTransform.lsbStages` and `DenseRect.radixTransform` on a
single flat array of length `inR ^ L`. -/
theorem lsbStages_eq_radixTransform {inR outR L : ℕ} (hin : 0 < inR) (hout : 0 < outR)
    (c : ℕ → ℕ → ℤ) (a : ℕ → ℤ) {idx : ℕ} (hidx : idx < outR ^ L) :
    (radixTransform inR outR c L ((List.range (inR ^ L)).map a))[idx]? =
      some (lsbStages inR outR c L a idx) := by
  let τ : Fin L → Fin outR := finFunctionFinEquiv.symm ⟨idx, hidx⟩
  have hτ : (finFunctionFinEquiv τ).val = idx := by simp [τ]
  have hlen : ((List.range (inR ^ L)).map a).length = inR ^ L * 1 := by simp
  have hrad := DenseRect.getElem?_radixTransform_batched hin c _ hlen 0 Nat.zero_lt_one τ
  simp only [Nat.one_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, hτ] at hrad
  rw [hrad, lsbStages_full inR outR hin hout c L a idx hidx]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range, ← (finFunctionFinEquiv (m := inR) (n := L)).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  have hu_lt : (finFunctionFinEquiv u).val < inR ^ L := (finFunctionFinEquiv u).isLt
  have hget : ((List.range (inR ^ L)).map a).getD (finFunctionFinEquiv u).val 0 =
      a (finFunctionFinEquiv u).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu_lt]
    rfl
  rw [hget, mul_comm]
  congr 1
  refine prod_congr rfl fun r _ => ?_
  have hτr : idx / outR ^ r.val % outR = (τ r).val := rfl
  have hur : (finFunctionFinEquiv u).val / inR ^ r.val % inR = (u r).val := by
    have := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) r)
    simpa [finFunctionFinEquiv] using this
  rw [hτr, hur]

/-- **Exact pure signed-integer butterfly matrix multiplication**: running `10 * k` stages of
`lsbStages` with `phiCoeff`, `psiCoeff`, and `chiCoeff` on the `BandDigits.bandValue`-packed
`X` and `Y` arrays recovers `(X * Y) I J` at every valid Hamming-shell output index `idxC`. -/
theorem pureButterfly_eq_matmul {n d k : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hn : n ≤ rectMMBlockSize k) (hd : d ≤ 4 ^ k)
    (idxC : ℕ) (hidxC : idxC < 10 ^ (10 * k))
    (hwtC : (SplitAcc.decode split10 (10 * k) idxC).wt = k)
    (hc : prefixCount (10 * k) k (SplitAcc.decode split10 (10 * k) idxC).mask <
      Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k))
    (hi : (prefixCount (10 * k) k (SplitAcc.decode split10 (10 * k) idxC).mask /
        Nat.sqrt ((10 * k).choose k)) * 3 ^ (9 * k) +
      (SplitAcc.decode split10 (10 * k) idxC).a < n)
    (hj : (prefixCount (10 * k) k (SplitAcc.decode split10 (10 * k) idxC).mask %
        Nat.sqrt ((10 * k).choose k)) * 3 ^ (9 * k) +
      (SplitAcc.decode split10 (10 * k) idxC).b < n) :
    let L := 10 * k
    let s := Nat.sqrt ((10 * k).choose k)
    let p := 3 ^ (9 * k)
    let decC := SplitAcc.decode split10 L idxC
    let c := prefixCount L k decC.mask
    let leftOut := lsbStages 7 10 phiCoeff L (BandDigits.bandValue L k n 0 false (matOfFin X))
    let rightOut :=
      lsbStages 7 10 psiCoeff L (BandDigits.bandValue L k n 0 true (matOfFin fun j q => Y q j))
    lsbStages 10 10 chiCoeff L (fun t => leftOut t * rightOut t) idxC =
      ∑ q : Fin d, X ⟨(c / s) * p + decC.a, hi⟩ q * Y q ⟨(c % s) * p + decC.b, hj⟩ := by
  intro L s p decC c leftOut rightOut
  have hmL : k ≤ L := by dsimp only [L]; omega
  have hN : n ≤ bandSize L k := by rwa [bandSize_ten_mul]
  let X' : Matrix (Fin n) (Fin (D k)) ℤ := Matrix.of fun i q => matOfFin X i.val q.val
  let Y' : Matrix (Fin (D k)) (Fin n) ℤ :=
    Matrix.of fun q j => matOfFin (fun j q => Y q j) j.val q.val
  let I : Fin n := ⟨(c / s) * p + decC.a, hi⟩
  let J : Fin n := ⟨(c % s) * p + decC.b, hj⟩
  have hdecP := decode_split10_props L idxC
  simp only at hdecP
  have hpop : population L decC.mask = k := hdecP.1.symm.trans hwtC
  have hsub9 : 9 * k = L - decC.wt := by dsimp only [L, decC]; omega
  have ha_lt : decC.a < p := by
    rw [show p = 3 ^ (L - decC.wt) by dsimp only [p]; rw [hsub9], ← hdecP.2.2.2.1]
    exact hdecP.2.2.2.2.2.1
  have hb_lt : decC.b < p := by
    rw [show p = 3 ^ (L - decC.wt) by dsimp only [p]; rw [hsub9], ← hdecP.2.2.2.1]
    exact hdecP.2.2.2.2.2.2
  have hK0 : K0 L k = s := rfl
  have hN0 : N0 L k = p := DenseRect.N0_ten_mul k
  have hlu_eq : MaskTable.lookup L k decC.mask = c + 1 := by
    rw [MaskTable.lookup, ite_eq_left ⟨hdecP.2.1, hpop, by simpa only [hK0] using hc⟩]
  obtain ⟨gh, hgh⟩ :=
    MaskTable.exists_selectedMask_of_lookup (by omega : MaskTable.lookup L k decC.mask ≠ 0)
  have hbp := MaskTable.lookup_blockPair gh
  rw [hgh, hlu_eq, Nat.add_sub_cancel] at hbp
  change c / s = gh.1.val ∧ c % s = gh.2.val at hbp
  have hblkI : blockOf (MaskTable.layout hmL) I.val = gh.1 := Fin.ext <| by
    have hdiv : I.val / p = c / s := Nat.mul_add_div_of_lt (c / s) ha_lt
    simp only [blockOf, hN0, hdiv, hbp.1, Nat.mod_eq_of_lt gh.1.isLt]
  have hblkJ : blockOf (MaskTable.layout hmL) J.val = gh.2 := Fin.ext <| by
    have hdiv : J.val / p = c % s := Nat.mul_add_div_of_lt (c % s) hb_lt
    simp only [blockOf, hN0, hdiv, hbp.2, Nat.mod_eq_of_lt gh.2.isLt]
  have hmodI : I.val % N0 L k = decC.a := by
    rw [hN0]; exact (Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt ha_lt)
  have hmodJ : J.val % N0 L k = decC.b := by
    rw [hN0]; exact (Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt hb_lt)
  have hpack_eq : QueryDigits.pack L
      (MaskTable.selectedMask (blockOf (MaskTable.layout hmL) I.val,
        blockOf (MaskTable.layout hmL) J.val)).val
      (I.val % N0 L k) (J.val % N0 L k) = idxC := by
    rw [hblkI, hblkJ, hgh, hmodI, hmodJ]
    exact pack_decode_split10 L idxC hidxC
  have hmain := DenseRect.decodeBandC_single_eq_mul hmL hN X' Y'
    (matOfFin X) (matOfFin fun j q => Y q j) (fun _ _ => rfl) (fun _ _ => rfl) I J
  dsimp only at hmain
  rw [hpack_eq] at hmain
  let flatA := (List.range (7 ^ L)).map (BandDigits.bandValue L k n 0 false (matOfFin X))
  let flatB :=
    (List.range (7 ^ L)).map (BandDigits.bandValue L k n 0 true (matOfFin fun j q => Y q j))
  have hzip : List.zipWith (· * ·) (encodeBandA L flatA) (encodeBandB L flatB) =
      (List.range (10 ^ L)).map (fun t => leftOut t * rightOut t) := by
    have hlenA : (encodeBandA L flatA).length = 10 ^ L := by
      simpa [encodeBandA, radixTransform] using DenseRect.length_iterate_radixStep (bOut := 10)
        (L := L) (T := 1) (by decide : 0 < 7) phiCoeff flatA (by simp [flatA]) le_rfl
    have hlenB : (encodeBandB L flatB).length = 10 ^ L := by
      simpa [encodeBandB, radixTransform] using DenseRect.length_iterate_radixStep (bOut := 10)
        (L := L) (T := 1) (by decide : 0 < 7) psiCoeff flatB (by simp [flatB]) le_rfl
    refine List.ext_getElem (by simp [hlenA, hlenB]) fun t ht1 ht2 => ?_
    have ht : t < 10 ^ L := by simpa using ht2
    have hgA : (encodeBandA L flatA)[t]'(by omega) = leftOut t :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans
        (lsbStages_eq_radixTransform (by decide : 0 < 7) (by decide : 0 < 10) phiCoeff _ ht))
    have hgB : (encodeBandB L flatB)[t]'(by omega) = rightOut t :=
      Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans
        (lsbStages_eq_radixTransform (by decide : 0 < 7) (by decide : 0 < 10) psiCoeff _ ht))
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, hgA, hgB]
  change (decodeBandC L (List.zipWith (· * ·) (encodeBandA L flatA) (encodeBandB L flatB)))[idxC]? =
    some ((X' * Y') I J) at hmain
  rw [hzip, decodeBandC, lsbStages_eq_radixTransform (by decide : 0 < 10) (by decide : 0 < 10)
    chiCoeff (fun t => leftOut t * rightOut t) hidxC] at hmain
  have hmul : (X' * Y') I J = ∑ q : Fin d, X I q * Y q J := by
    simp only [Matrix.mul_apply, X', Y', Matrix.of_apply, matOfFin, I.isLt, J.isLt, ↓reduceDIte]
    refine (Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (Fin.castLE hd))) ?_).symm.trans ?_
    · intro q _ hnot
      have hge : ¬ q.val < d := fun hlt =>
        hnot (Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hge]
    · rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hd h)]
      exact sum_congr rfl fun q _ => by simp [q.isLt]
  exact (Option.some.inj hmain).trans hmul

/-! ### Checked non-vacuity witness (`k = 1`, `n = 2`, `d = 2`) -/

private example :
    2 ≤ rectMMBlockSize 1 ∧ 2 ≤ 4 ^ 1 ∧
    rectButterflyTime 2 (rectLevelFor 2) ≤ 4 * 10 ^ 16 * 2 ^ 2 * (Nat.log 2 2 + 1) ^ 2 := by
  refine ⟨?_, by decide, rectButterflyTime_le_n_sq_log_sq (by decide)⟩
  rw [rectMMBlockSize]
  have hs : 1 ≤ Nat.sqrt ((10 * 1).choose 1) := Nat.sqrt_pos.mpr (by decide)
  have h3 : 2 ≤ 3 ^ (9 * 1) := by norm_num
  nlinarith

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
