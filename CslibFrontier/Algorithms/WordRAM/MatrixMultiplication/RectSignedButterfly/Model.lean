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
* `phiCoeff_rowL1`, `psiCoeff_rowL1`, `chiCoeff_rowL1`: row-`ℓ₁` bounds for `phiCoeff`, `psiCoeff`,
  and `chiCoeff`.
* `decode_split7_eq_parts`, `decode_split10_props`, `pack_decode_split10`, `decode_split10_pack`:
  unified digit-splitting invariants agreeing with `BandDigits.parts` and forming a two-sided
  inverse with `QueryDigits.pack`.
* `bandValue_matOfFin_natAbs_le`, `bandValue_eq_of_decode_split7`: packing magnitude and lookup
  bridges for `BandDigits.bandValue`.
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
  (population population_zero population_succ population_le prefixCount)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStages lsbStages_spec lsbStages_full)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
  (phiCoeff psiCoeff chiCoeff radixTransform encodeBandA encodeBandB decodeBandC)

/-! ### Instruction-count envelope -/

/-- Exact instruction allowance for `10 * k` radix-`7→10` and `10→10` Kronecker stages. -/
@[expose] def rectButterflyTime (n k : ℕ) : ℕ :=
  1840 * (10 * k + 1) * 10 ^ (10 * k) + 64 * n ^ 2 + 256

private theorem bandSize_ten_mul (k : ℕ) : bandSize (10 * k) k = rectMMBlockSize k := by
  simp only [bandSize, K0, DenseRect.N0_ten_mul, rectMMBlockSize]
  rfl

/-- Explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` instruction bound for `rectButterflyTime` at
`level = rectLevelFor n`. -/
theorem rectButterflyTime_le_n_sq_log_sq {n : ℕ} (hn : 1 ≤ n) :
    rectButterflyTime n (rectLevelFor n) ≤ 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
  unfold rectButterflyTime
  set k := rectLevelFor n
  have hk_le : k ≤ Nat.log 2 n + 1 := (rectLevelFor_le_log n).trans (by omega)
  have hM_le : rectMMBlockSize k ≤ 2 * 10 ^ 5 * n := rectMMBlockSize_rectLevelFor_le hn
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
theorem phiCoeff_rowL1 (t : ℕ) :
    ∑ d ∈ range 7, (phiCoeff t d).natAbs ≤ 3 := by
  have h : ∀ r < 10, ∑ d ∈ range 7, (phiCoeff r d).natAbs ≤ 3 := fun r hr => by
    interval_cases r <;> decide
  simpa only [phiCoeff, Nat.mod_mod] using h (t % 10) (Nat.mod_lt t (by decide))

/-- Each row of `psiCoeff` has `ℓ₁` norm at most `3`. -/
theorem psiCoeff_rowL1 (t : ℕ) :
    ∑ d ∈ range 7, (psiCoeff t d).natAbs ≤ 3 := by
  have h : ∀ r < 10, ∑ d ∈ range 7, (psiCoeff r d).natAbs ≤ 3 := fun r hr => by
    interval_cases r <;> decide
  simpa only [psiCoeff, Nat.mod_mod] using h (t % 10) (Nat.mod_lt t (by decide))

/-- Each row of `chiCoeff` has `ℓ₁` norm at most `10`. -/
theorem chiCoeff_rowL1 (w : ℕ) :
    ∑ t ∈ range 10, (chiCoeff w t).natAbs ≤ 10 := by
  have h : ∀ r < 10, ∑ t ∈ range 10, (chiCoeff r t).natAbs ≤ 10 := fun r hr => by
    interval_cases r <;> decide
  simpa only [chiCoeff, Nat.mod_mod] using h (w % 10) (Nat.mod_lt w (by decide))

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

private def SplitAcc.combine (st d : SplitAcc) : SplitAcc :=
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

private theorem SplitAcc.loop_shift (spec : SplitSpec) (r tmp : ℕ) (st : SplitAcc) :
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

private theorem SplitAcc.decode_succ (spec : SplitSpec) (L idx : ℕ) :
    SplitAcc.decode spec (L + 1) idx =
      (SplitAcc.init.apply (spec.delta (idx % spec.base))).combine
        (SplitAcc.decode spec L (idx / spec.base)) := by
  change SplitAcc.loop spec L (idx / spec.base)
    (SplitAcc.init.apply (spec.delta (idx % spec.base))) = _
  exact SplitAcc.loop_shift spec L (idx / spec.base) _

private theorem SplitAcc.decode_mod_pow (spec : SplitSpec) (L idx : ℕ) :
    SplitAcc.decode spec L (idx % spec.base ^ L) = SplitAcc.decode spec L idx := by
  induction L generalizing idx with
  | zero =>
    simp [SplitAcc.decode, SplitAcc.loop]
  | succ L ih =>
    by_cases hb : spec.base = 0
    · simp [hb]
    · have hmod : idx % spec.base ^ (L + 1) % spec.base = idx % spec.base :=
        Nat.mod_mod_of_dvd idx (dvd_pow_self spec.base (Nat.succ_ne_zero L))
      have hdiv : idx % spec.base ^ (L + 1) / spec.base = (idx / spec.base) % spec.base ^ L := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [SplitAcc.decode_succ, SplitAcc.decode_succ, hmod, hdiv, ih]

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
    obtain ⟨hmask, ha, hb, hwt, hmlt, hbit, hpowA, ha_lt, hpowB, hb_lt⟩ := ih (idx / 7)
    dsimp only
    rw [decode_split7_succ, BandDigits.parts]
    dsimp only
    set d := SplitAcc.decode split7 L (idx / 7)
    have hwt_le : d.wt ≤ L := hwt ▸ population_le L d.mask
    have h7 : idx % 7 < 7 := Nat.mod_lt _ (by decide)
    by_cases hlt : idx % 7 < 3
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, by omega, hb, ?_, ?_, ?_, ?_, by omega, hpowB, hb_lt⟩
      · simp only [population_succ, show 2 * d.mask % 2 = 0 by omega,
          show 2 * d.mask / 2 = d.mask by omega, Nat.zero_add, hwt]
      · rw [pow_succ]
        omega
      · rw [hbit, pow_succ]
        ring
      · rw [hpowA, show L + 1 - d.wt = L - d.wt + 1 by omega, pow_succ]
        ring
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, ha, by omega, ?_, ?_, ?_, ?_, ha_lt, ?_, by omega⟩
      · simp only [population_succ, show (1 + 2 * d.mask) % 2 = 1 by omega,
          show (1 + 2 * d.mask) / 2 = d.mask by omega, hwt]
      · rw [pow_succ]
        omega
      · rw [hbit, pow_succ]
        ring
      · rw [hpowA, show L + 1 - (1 + d.wt) = L - d.wt by omega]
      · rw [hpowB, show 1 + d.wt = d.wt + 1 by omega, pow_succ]
        ring

/-- Exact invariants of the iterative radix-10 splitter `SplitAcc.decode split10`. -/
theorem decode_split10_props (L idx : ℕ) :
    let d := SplitAcc.decode split10 L idx
    d.wt = population L d.mask ∧ d.mask < 2 ^ L ∧ d.bitPow = 2 ^ L ∧
    d.powA = 3 ^ (L - d.wt) ∧ d.powB = d.powA ∧ d.a < d.powA ∧ d.b < d.powA := by
  induction L generalizing idx with
  | zero =>
    simp [SplitAcc.decode, SplitAcc.loop, SplitAcc.init, population_zero]
  | succ L ih =>
    obtain ⟨hwt, hmlt, hbit, hpowA, hpowB, ha_lt, hb_lt⟩ := ih (idx / 10)
    dsimp only
    rw [decode_split10_succ]
    dsimp only
    set d := SplitAcc.decode split10 L (idx / 10)
    have hwt_le : d.wt ≤ L := hwt ▸ population_le L d.mask
    by_cases hlt : idx % 10 < 9
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, by rw [hpowB], by omega, by omega⟩
      · simp only [population_succ, show 2 * d.mask % 2 = 0 by omega,
          show 2 * d.mask / 2 = d.mask by omega, Nat.zero_add, hwt]
      · rw [pow_succ]
        omega
      · rw [hbit, pow_succ]
        ring
      · rw [hpowA, show L + 1 - d.wt = L - d.wt + 1 by omega, pow_succ]
        ring
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, hpowB, ha_lt, hb_lt⟩
      · simp only [population_succ, show (1 + 2 * d.mask) % 2 = 1 by omega,
          show (1 + 2 * d.mask) / 2 = d.mask by omega, hwt]
      · rw [pow_succ]
        omega
      · rw [hbit, pow_succ]
        ring
      · rw [hpowA, show L + 1 - (1 + d.wt) = L - d.wt by omega]

/-- `QueryDigits.pack` is a left inverse to `SplitAcc.decode split10` modulo `10 ^ L`. -/
theorem pack_decode_split10 (L idx : ℕ) :
    let d := SplitAcc.decode split10 L idx
    QueryDigits.pack L d.mask d.a d.b = idx % 10 ^ L := by
  induction L generalizing idx with
  | zero =>
    simp [QueryDigits.pack, Nat.mod_one]
  | succ L ih =>
    have hrec := ih (idx / 10)
    simp only at hrec ⊢
    rw [decode_split10_succ]
    dsimp only
    set d := SplitAcc.decode split10 L (idx / 10)
    have hmod : idx % 10 ^ (L + 1) = idx % 10 + 10 * ((idx / 10) % 10 ^ L) := by
      rw [pow_succ', Nat.mod_mul]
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
    have hmdiv : m / 2 < 2 ^ L := by
      rw [pow_succ] at hm
      omega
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
      obtain ⟨hwt, hmask, ha, hb⟩ := ih (m / 2) (i0 / 3) (j0 / 3) hmdiv hi0' hj0'
      have hdig : 3 * (i0 % 3) + j0 % 3 < 9 := by omega
      simp only [hmod, ↓reduceIte,
        show (3 * (i0 % 3) + j0 % 3 + 10 * QueryDigits.pack L (m / 2) (i0 / 3) (j0 / 3)) % 10 =
          3 * (i0 % 3) + j0 % 3 by omega,
        show (3 * (i0 % 3) + j0 % 3 + 10 * QueryDigits.pack L (m / 2) (i0 / 3) (j0 / 3)) / 10 =
          QueryDigits.pack L (m / 2) (i0 / 3) (j0 / 3) by omega,
        hdig, hpop]
      exact ⟨hwt, by omega, by omega, by omega⟩
    · have hm1 : m % 2 = 1 := by omega
      have hpop : population (L + 1) m = 1 + population L (m / 2) := by
        simp only [population_succ, hm1]
      have hi0' : i0 < 3 ^ (L - population L (m / 2)) := by
        rwa [hpop, show L + 1 - (1 + population L (m / 2)) = L - population L (m / 2) by omega]
          at hi0
      have hj0' : j0 < 3 ^ (L - population L (m / 2)) := by
        rwa [hpop, show L + 1 - (1 + population L (m / 2)) = L - population L (m / 2) by omega]
          at hj0
      obtain ⟨hwt, hmask, ha, hb⟩ := ih (m / 2) i0 j0 hmdiv hi0' hj0'
      simp only [hmod, ↓reduceIte,
        show (9 + 10 * QueryDigits.pack L (m / 2) i0 j0) % 10 = 9 by omega,
        show (9 + 10 * QueryDigits.pack L (m / 2) i0 j0) / 10 =
          QueryDigits.pack L (m / 2) i0 j0 by omega,
        show ¬ (9 < 9) by omega, hpop]
      exact ⟨by omega, by omega, ha, hb⟩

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

private theorem lsbStages_eq_radixTransform {inR outR L : ℕ} (hin : 0 < inR)
    (c : ℕ → ℕ → ℤ) (a : ℕ → ℤ) {idx : ℕ} (hidx : idx < outR ^ L) :
    (radixTransform inR outR c L ((List.range (inR ^ L)).map a))[idx]? =
      some (lsbStages inR outR c L a idx) := by
  let τ : Fin L → Fin outR := finFunctionFinEquiv.symm ⟨idx, hidx⟩
  have hτ : (finFunctionFinEquiv τ).val = idx := by simp [τ]
  have hlen : ((List.range (inR ^ L)).map a).length = inR ^ L * 1 := by simp
  have hrad := DenseRect.getElem?_radixTransform_batched hin c _ hlen 0 Nat.zero_lt_one τ
  simp only [Nat.one_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, hτ] at hrad
  rw [hrad, lsbStages_full inR outR c L a idx hidx]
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

private theorem radixTransform_eq_map_lsbStages {inR outR L : ℕ} (hin : 0 < inR)
    (c : ℕ → ℕ → ℤ) (a : ℕ → ℤ) :
    radixTransform inR outR c L ((List.range (inR ^ L)).map a) =
      (List.range (outR ^ L)).map (lsbStages inR outR c L a) := by
  have hlen : (radixTransform inR outR c L ((List.range (inR ^ L)).map a)).length = outR ^ L := by
    simpa [radixTransform] using DenseRect.length_iterate_radixStep (bOut := outR)
      (L := L) (T := 1) hin c _ (by simp) le_rfl
  refine List.ext_getElem (by simp [hlen]) fun t ht1 ht2 => ?_
  have ht : t < outR ^ L := by simpa using ht2
  simpa using Option.some.inj ((List.getElem?_eq_getElem ht1).symm.trans
    (lsbStages_eq_radixTransform hin c a ht))

private theorem lsbStages_mod_pow {inR outR L : ℕ} (hout : 0 < outR) (c : ℕ → ℕ → ℤ)
    {a : ℕ → ℤ} (ha : ∀ t, a (t % inR ^ L) = a t) (idx : ℕ) :
    lsbStages inR outR c L a (idx % outR ^ L) = lsbStages inR outR c L a idx := by
  have hlt : idx % outR ^ L < outR ^ L := Nat.mod_lt _ (Nat.pow_pos hout)
  have hdecomp : (idx / outR ^ L) * outR ^ L + idx % outR ^ L = idx := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod idx (outR ^ L)
  rw [lsbStages_full inR outR c L a _ hlt]
  conv_rhs => rw [← hdecomp]
  rw [lsbStages_spec inR outR c L a (idx / outR ^ L) (idx % outR ^ L) hlt]
  refine sum_congr rfl fun u hu => ?_
  have hu_lt : u < inR ^ L := mem_range.mp hu
  rw [← ha ((idx / outR ^ L) * inR ^ L + u), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu_lt]

private theorem bandValue_eq_min {n d : ℕ} (k : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (idx : ℕ) :
    BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx =
      BandDigits.bandValue (10 * k) k (min n (rectMMBlockSize k)) 0 useMod (matOfFin M) idx := by
  unfold BandDigits.bandValue
  dsimp only
  by_cases hq : MaskTable.lookup (10 * k) k (BandDigits.parts (10 * k) idx).mask = 0
  · simp only [hq, ↓reduceIte]
  · simp only [hq, ↓reduceIte]
    have hb := MaskTable.lookup_block_lt hq useMod
    obtain ⟨hmask, ha, _, hwt, _, _, hpowA, ha_lt, _, _⟩ := decode_split7_eq_parts (10 * k) idx
    have hpop : population (10 * k) (BandDigits.parts (10 * k) idx).mask = k :=
      ((MaskTable.lookup_ne_zero_iff (10 * k) k _).mp hq).2.1
    have hout : (BandDigits.parts (10 * k) idx).outer < N0 (10 * k) k := by
      rw [← ha, DenseRect.N0_ten_mul]
      have hwtk : (SplitAcc.decode split7 (10 * k) idx).wt = k := by
        rw [hwt, hmask, hpop]
      simpa only [hpowA, hwtk, show 10 * k - k = 9 * k by omega] using ha_lt
    have hr_lt : (0 * K0 (10 * k) k +
        (if useMod then (MaskTable.lookup (10 * k) k (BandDigits.parts (10 * k) idx).mask - 1) %
            K0 (10 * k) k
          else (MaskTable.lookup (10 * k) k (BandDigits.parts (10 * k) idx).mask - 1) /
            K0 (10 * k) k)) * N0 (10 * k) k +
        (BandDigits.parts (10 * k) idx).outer < rectMMBlockSize k := by
      rw [← bandSize_ten_mul, bandSize, Nat.zero_mul, Nat.zero_add]
      have := Nat.mul_le_mul_right (N0 (10 * k) k) (Nat.succ_le_of_lt hb)
      nlinarith
    have hiff : ∀ r < rectMMBlockSize k, (r < n) ↔ (r < min n (rectMMBlockSize k)) := fun r hr => by
      omega
    simp only [hiff _ hr_lt]

private theorem bandValue_mod_pow {n d : ℕ} (k : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (idx : ℕ) :
    BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) (idx % 7 ^ (10 * k)) =
      BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx := by
  rw [bandValue_eq_of_decode_split7, bandValue_eq_of_decode_split7]
  dsimp only
  rw [show SplitAcc.decode split7 (10 * k) (idx % 7 ^ (10 * k)) =
      SplitAcc.decode split7 (10 * k) idx from SplitAcc.decode_mod_pow split7 (10 * k) idx]

/-- **Exact pure signed-integer butterfly matrix multiplication**: running `10 * k` stages of
`lsbStages` with `phiCoeff`, `psiCoeff`, and `chiCoeff` on the `BandDigits.bandValue`-packed
`X` and `Y` arrays recovers `(X * Y) I J` at every valid Hamming-shell output index `idxC`. -/
theorem pureButterfly_eq_matmul {n d k : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) (hd : d ≤ 4 ^ k) (idxC : ℕ)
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
  have hmL : k ≤ L := by omega
  let N := min n (rectMMBlockSize k)
  have hN : N ≤ bandSize L k := (bandSize_ten_mul k).symm ▸ min_le_right n (rectMMBlockSize k)
  obtain ⟨hwt_eq, hmlt, _, hpowA, _, ha_lt', hb_lt'⟩ := decode_split10_props L idxC
  have hpop : population L decC.mask = k := hwt_eq.symm.trans hwtC
  have hpow9 : decC.powA = p := by
    rw [hpowA, show decC.wt = k from hwtC, show L - k = 9 * k by omega]
  have ha_lt : decC.a < p := hpow9 ▸ ha_lt'
  have hb_lt : decC.b < p := hpow9 ▸ hb_lt'
  have hs_pos : 0 < s := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hc)
  have hblk_lt {q r : ℕ} (hq : q < s) (hr : r < p) : q * p + r < rectMMBlockSize k := by
    have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hq)
    change q * p + r < s * p
    nlinarith
  let I : Fin N :=
    ⟨(c / s) * p + decC.a, lt_min hi (hblk_lt ((Nat.div_lt_iff_lt_mul hs_pos).mpr hc) ha_lt)⟩
  let J : Fin N := ⟨(c % s) * p + decC.b, lt_min hj (hblk_lt (Nat.mod_lt c hs_pos) hb_lt)⟩
  have hN0 : N0 L k = p := DenseRect.N0_ten_mul k
  have hlu_eq : MaskTable.lookup L k decC.mask = c + 1 := by
    rw [MaskTable.lookup, ite_eq_left ⟨hmlt, hpop, hc⟩]
  obtain ⟨gh, hgh⟩ :=
    MaskTable.exists_selectedMask_of_lookup (by omega : MaskTable.lookup L k decC.mask ≠ 0)
  have hbp := MaskTable.lookup_blockPair gh
  rw [hgh, hlu_eq, Nat.add_sub_cancel] at hbp
  change c / s = gh.1.val ∧ c % s = gh.2.val at hbp
  have hblk {q r : ℕ} (hr : r < p) (b : Fin (K0 L k)) (hb : q = b.val) :
      blockOf (MaskTable.layout hmL) (q * p + r) = b := Fin.ext <| by
    subst hb
    simp only [blockOf, hN0, Nat.mul_add_div_of_lt _ hr, Nat.mod_eq_of_lt b.isLt]
  have hpack_eq : QueryDigits.pack L
      (MaskTable.selectedMask (blockOf (MaskTable.layout hmL) I.val,
        blockOf (MaskTable.layout hmL) J.val)).val
      (I.val % N0 L k) (J.val % N0 L k) = idxC % 10 ^ L := by
    dsimp only [I, J]
    rw [hblk ha_lt gh.1 hbp.1, hblk hb_lt gh.2 hbp.2, hgh, hN0,
      (Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt ha_lt),
      (Nat.mul_add_mod_self_right ..).trans (Nat.mod_eq_of_lt hb_lt)]
    exact pack_decode_split10 L idxC
  let X' : Matrix (Fin N) (Fin (D k)) ℤ := Matrix.of fun i q => matOfFin X i.val q.val
  let Y' : Matrix (Fin (D k)) (Fin N) ℤ :=
    Matrix.of fun q j => matOfFin (fun j q => Y q j) j.val q.val
  have hmain := DenseRect.decodeBandC_single_eq_mul hmL hN X' Y'
    (matOfFin X) (matOfFin fun j q => Y q j) (fun _ _ => rfl) (fun _ _ => rfl) I J
  dsimp only at hmain
  rw [hpack_eq,
    List.map_congr_left (fun a _ => (bandValue_eq_min k false X a).symm),
    List.map_congr_left (fun a _ => (bandValue_eq_min k true (fun j q => Y q j) a).symm),
    encodeBandA, encodeBandB,
    radixTransform_eq_map_lsbStages (by decide : 0 < 7),
    radixTransform_eq_map_lsbStages (by decide : 0 < 7),
    show List.zipWith (· * ·) ((List.range (10 ^ L)).map leftOut)
        ((List.range (10 ^ L)).map rightOut) =
      (List.range (10 ^ L)).map (fun t => leftOut t * rightOut t) from
      List.ext_getElem (by simp) (by simp),
    decodeBandC,
    lsbStages_eq_radixTransform (by decide : 0 < 10) chiCoeff _ (Nat.mod_lt _ (by positivity)),
    lsbStages_mod_pow (by decide : 0 < 10) chiCoeff (fun t => by
      dsimp only [leftOut, rightOut]
      rw [lsbStages_mod_pow (by decide : 0 < 10) phiCoeff (bandValue_mod_pow k false X),
        lsbStages_mod_pow (by decide : 0 < 10) psiCoeff
          (bandValue_mod_pow k true (fun j q => Y q j))]) idxC] at hmain
  refine (Option.some.inj hmain).trans ?_
  have hi' : (c / s) * p + decC.a < n := hi
  have hj' : (c % s) * p + decC.b < n := hj
  simp only [Matrix.mul_apply, X', Y', Matrix.of_apply, matOfFin, I, J, hi', hj', ↓reduceDIte]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hd))) fun q _ hnot =>
    by simp [show ¬ q.val < d from fun hlt =>
      hnot (Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]).symm.trans ?_
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective hd h)]
  exact sum_congr rfl fun q _ => by simp [q.isLt]

/-! ### Checked non-vacuity witness (`k = 1`, `n = 2`, `d = 2`, `idxC = 49`) -/

private example (X : Fin 2 → Fin 2 → ℤ) (Y : Fin 2 → Fin 2 → ℤ) :
    let L := 10 * 1
    let leftOut := lsbStages 7 10 phiCoeff L (BandDigits.bandValue L 1 2 0 false (matOfFin X))
    let rightOut :=
      lsbStages 7 10 psiCoeff L (BandDigits.bandValue L 1 2 0 true (matOfFin fun j q => Y q j))
    lsbStages 10 10 chiCoeff L (fun t => leftOut t * rightOut t) 49 =
      ∑ q : Fin 2, X ⟨1, by decide⟩ q * Y q ⟨1, by decide⟩ ∧
    rectButterflyTime 2 (rectLevelFor 2) ≤ 4 * 10 ^ 16 * 2 ^ 2 * (Nat.log 2 2 + 1) ^ 2 := by
  have hdec : SplitAcc.decode split10 (10 * 1) 49 = ⟨1, 1, 1024, 1, 19683, 1, 19683⟩ := by decide
  have hpc : prefixCount (10 * 1) 1 1 = 0 := by decide
  have hsq : Nat.sqrt ((10 * 1).choose 1) = 3 := by
    have hge : 3 ≤ Nat.sqrt ((10 * 1).choose 1) := Nat.le_sqrt.mpr (by decide)
    have hlt : Nat.sqrt ((10 * 1).choose 1) < 4 := Nat.sqrt_lt'.mpr (by decide)
    omega
  have hwt : (SplitAcc.decode split10 (10 * 1) 49).wt = 1 := by rw [hdec]
  have hc : prefixCount (10 * 1) 1 (SplitAcc.decode split10 (10 * 1) 49).mask <
      Nat.sqrt ((10 * 1).choose 1) * Nat.sqrt ((10 * 1).choose 1) := by
    rw [hdec, hpc, hsq]
    decide
  have hi : (prefixCount (10 * 1) 1 (SplitAcc.decode split10 (10 * 1) 49).mask /
      Nat.sqrt ((10 * 1).choose 1)) * 3 ^ (9 * 1) +
      (SplitAcc.decode split10 (10 * 1) 49).a < 2 := by
    rw [hdec, hpc, hsq]
    decide
  have hj : (prefixCount (10 * 1) 1 (SplitAcc.decode split10 (10 * 1) 49).mask %
      Nat.sqrt ((10 * 1).choose 1)) * 3 ^ (9 * 1) +
      (SplitAcc.decode split10 (10 * 1) 49).b < 2 := by
    rw [hdec, hpc, hsq]
    decide
  refine ⟨?_, rectButterflyTime_le_n_sq_log_sq (by decide)⟩
  have h := pureButterfly_eq_matmul (k := 1) X Y (by decide) 49 hwt hc hi hj
  have hI : (⟨(prefixCount (10 * 1) 1 (SplitAcc.decode split10 (10 * 1) 49).mask /
      Nat.sqrt ((10 * 1).choose 1)) * 3 ^ (9 * 1) +
      (SplitAcc.decode split10 (10 * 1) 49).a, hi⟩ : Fin 2) = ⟨1, by decide⟩ := by
    ext
    dsimp only
    rw [hdec, hpc, hsq]
    decide
  have hJ : (⟨(prefixCount (10 * 1) 1 (SplitAcc.decode split10 (10 * 1) 49).mask %
      Nat.sqrt ((10 * 1).choose 1)) * 3 ^ (9 * 1) +
      (SplitAcc.decode split10 (10 * 1) 49).b, hj⟩ : Fin 2) = ⟨1, by decide⟩ := by
    ext
    dsimp only
    rw [hdec, hpc, hsq]
    decide
  dsimp only at h ⊢
  rw [hI, hJ] at h
  exact h

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
