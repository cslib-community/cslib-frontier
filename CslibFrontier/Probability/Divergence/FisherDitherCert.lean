/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.FisherBrown
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpNegSqTable
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.FisherMixture
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.GetD

/-!
# A kernel-checked Fisher information for a declared dither on a Gaussian floor

A dither with levels `D t = kₜ h` on a grid of step `h` and integer weights `aₜ` (probabilities
`aₜ / ∑ a`) is added to a Gaussian floor of variance `v`. Brown's identity
(`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le_sub`) bounds the Fisher information
of the noise density by `1 / v - M / v²` for any lower bound `M` on the integral of the MMSE density
`R` over a set. This file certifies such an `M` with exact natural-number arithmetic that the
kernel evaluates (`Cslib.Probability.DitherFisherCert.check`), and so a rational `J_cert` with
`J (f) ≤ J_cert` (`Cslib.Probability.DitherFisherCert.fisherInformation_le`).

**The cell bound.** On a cell `[i h, (i + 1) h]` every level `kₜ h` lies outside the open cell,
so `φₜ` lies between its values at distances `far = max |i - kₜ|, |i + 1 - kₜ|` and
`near = min …` grid steps, that is, between `c exp (-y far²)` and `c exp (-y near²)` with
`c = 1 / √(2π v)` and `y = h² / (2 v)`. Fixed-point tables of `exp (-y j²)`
(`Real.expNegSqLowerOk`, `Real.expNegSqUpperOk`) give natural numbers `Lₜ` and `Uₜ` below and above
`2 ^ p` times these, and `Cslib.Probability.le_ditherResidual` turns them into
`R ≥ c h² (A Q - B²) / (W 2 ^ p F)` on the cell, with `A = ∑ aₜ Lₜ`, `B = ∑ aₜ Lₜ kₜ`,
`Q = ∑ aₜ Lₜ kₜ²`, `F = ∑ aₜ Uₜ` and `W = ∑ a`. Each cell costs one pass over the levels. The
check sums `⌊(A Q - B²) 2 ^ q / F⌋` over consecutive cells and compares
`1 / v - c_lo h³ S / (W 2 ^ (p + q) v²)` with `J_cert`, for a rational `c_lo ≤ 1 / √(2π v)`
(through `π < 3.1416`).

The trace bound `√(N a² J_cert) / 2` for `N` samples follows from the Fisher-information bound of
`Probability/Divergence/FisherHellinger`
(`Cslib.Probability.DitherFisherCert.abs_measureReal_withDensity_prod_sub_le`).

The method is ours. The cell bounds and the use of Brown's identity are explained in issue #10769.

## Main definitions

* `Cslib.Probability.DitherFisherCert`: the certificate data.
* `Cslib.Probability.DitherFisherCert.check`: the kernel-evaluable check.
* `Cslib.Probability.DitherFisherCert.weight`, `Cslib.Probability.DitherFisherCert.offset`: the
  dither law it describes.

## Main results

* `Cslib.Probability.DitherFisherCert.fisherInformation_le`: `J (f) ≤ J_cert`.
* `Cslib.Probability.DitherFisherCert.abs_measureReal_withDensity_prod_sub_le`: every test on
  `N` dithered samples whose means differ by at most `|a|` has advantage at most
  `√(N a² J_cert) / 2`.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-- **Certificate data** for the Fisher information of a dither on a Gaussian floor. -/
structure DitherFisherCert where
  /-- The variance `v > 0` of the Gaussian floor. -/
  v : ℚ
  /-- The grid step `h > 0`. -/
  h : ℚ
  /-- The dither levels as pairs `(k, a)`: level `k h` with integer weight `a`. -/
  levels : List (ℕ × ℕ)
  /-- The fixed-point scale `p` of the tables (entries are about `2 ^ p exp (-y j²)`). -/
  scale : ℕ
  /-- The number of Taylor terms in the enclosure of `exp (-y)`. -/
  terms : ℕ
  /-- A lower bound on `2 ^ p exp (-y)`. -/
  rLow : ℕ
  /-- An upper bound on `2 ^ p exp (-y)`. -/
  rHigh : ℕ
  /-- Lower bounds on `2 ^ p exp (-y j²)`, `j = 0, 1, …`. -/
  lowTable : List ℕ
  /-- Upper bounds on `2 ^ p exp (-y j²)`, `j = 0, 1, …`. -/
  highTable : List ℕ
  /-- The precision `q` of the per-cell quotients. -/
  precision : ℕ
  /-- The first cell `[start h, (start + 1) h]`. -/
  start : ℕ
  /-- The number of cells. -/
  cells : ℕ
  /-- A lower bound `c_lo ≥ 0` on the Gaussian peak `1 / √(2π v)`. -/
  peak : ℚ
  /-- The certified bound on the Fisher information. -/
  bound : ℚ

namespace DitherFisherCert

variable (C : DitherFisherCert)

/-- The exponent step `y = h² / (2 v)`: the Gaussian at `j` grid steps from its mean is
`exp (-y j²)` times its peak. -/
@[expose] def y : ℚ := C.h ^ 2 / (2 * C.v)

/-- The number of grid steps from level `k` to the far end of cell `i`. -/
@[expose] def far (i k : ℕ) : ℕ := if k ≤ i then i + 1 - k else k - i

/-- The number of grid steps from level `k` to the near end of cell `i`. -/
@[expose] def near (i k : ℕ) : ℕ := if k ≤ i then i - k else k - i - 1

/-- The lower table at the far end. -/
@[expose] def low (i k : ℕ) : ℕ := C.lowTable.getD (far i k) 0

/-- The upper table at the near end (or at its last entry, which is smaller). -/
@[expose] def high (i k : ℕ) : ℕ := C.highTable.getD (min (near i k) (C.highTable.length - 1)) 0

/-- The sums `(∑ a L, ∑ a L k, ∑ a L k², ∑ a U)` of cell `i` over a list of levels, in one
pass. -/
@[expose] def sums (i : ℕ) : List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | (k, a) :: l =>
    match sums i l with
    | (A, B, Q, F) =>
      (A + a * C.low i k, B + a * C.low i k * k, Q + a * C.low i k * k * k, F + a * C.high i k)

/-- The certified value of cell `i`: `⌊(A Q - B²) 2 ^ q / F⌋`. -/
@[expose] def cellValue (i : ℕ) : ℕ :=
  match C.sums i C.levels with
  | (A, B, Q, F) => (A * Q - B * B) * 2 ^ C.precision / F

/-- The sum of the cell values of `n` cells from cell `i`. -/
@[expose] def total : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n + 1 => C.cellValue i + total (i + 1) n

/-- The total weight `W = ∑ a`. -/
@[expose] def weightSum : ℕ := (C.levels.map Prod.snd).sum

/-- **The check.** The data are positive, both tables pass their checks, `c_lo ≤ 1 / √(2π v)`
through `π < 3.1416`, and `1 / v - c_lo h³ S / (W 2 ^ (p + q) v²) ≤ J_cert` for the cell total
`S`. -/
@[expose] def check : Bool :=
  decide (0 < C.v) && decide (0 < C.h) && decide (0 < C.weightSum) &&
    decide (C.highTable ≠ []) &&
    Real.expNegSqLowerOk C.scale C.terms C.rLow C.y C.lowTable &&
    Real.expNegSqUpperOk C.scale C.terms C.rHigh C.y C.highTable &&
    decide (0 ≤ C.peak) && decide (C.peak ^ 2 * 2 * (31416 / 10000) * C.v ≤ 1) &&
    decide (1 / C.v - C.peak * C.h ^ 3 * C.total C.start C.cells /
      (C.weightSum * 2 ^ (C.scale + C.precision) * C.v ^ 2) ≤ C.bound)

/-- The weight `aₜ / W` of level `t`. -/
noncomputable def weight (t : Fin C.levels.length) : ℝ := (C.levels[t].2 : ℝ) / C.weightSum

/-- The offset `kₜ h` of level `t`. -/
noncomputable def offset (t : Fin C.levels.length) : ℝ := (C.levels[t].1 : ℝ) * C.h

/-! ### Bookkeeping -/

/-- A sum over the positions of a list is the sum of the mapped list. -/
private theorem sum_fin_eq_sum_map {α M : Type*} [AddCommMonoid M] (f : α → M) :
    ∀ l : List α, ∑ t : Fin l.length, f l[t] = (l.map f).sum
  | [] => by simp
  | a :: l => by
    change ∑ t : Fin (l.length + 1), f (a :: l)[t] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_eq_sum_map f l]
    simp

/-- `sums` computes the four list sums. -/
private theorem sums_eq (i : ℕ) : ∀ l : List (ℕ × ℕ), C.sums i l =
    ((l.map fun e => e.2 * C.low i e.1).sum, (l.map fun e => e.2 * C.low i e.1 * e.1).sum,
      (l.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum, (l.map fun e => e.2 * C.high i e.1).sum)
  | [] => rfl
  | (k, a) :: l => by
    simp only [sums, sums_eq i l, List.map_cons, List.sum_cons]
    ext <;> simp only <;> ring

/-- `total` is the sum of the cell values. -/
private theorem total_eq : ∀ i n, C.total i n = ∑ j ∈ Finset.range n, C.cellValue (i + j)
  | _, 0 => rfl
  | i, n + 1 => by
    rw [total, total_eq (i + 1) n, Finset.sum_range_succ', add_zero, add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j])

/-! ### The Gaussian on a cell -/

/-- On cell `i`, the Gaussian of mean `k h` lies between its values at `far i k` and `near i k`
grid steps. -/
private theorem gaussianPDFReal_mem_cell {v : ℝ≥0} (hv : 0 < (v : ℝ)) {h : ℝ} (hh : 0 < h)
    {i k : ℕ} {x : ℝ} (hx : x ∈ Icc (i * h) ((i + 1) * h)) :
    (√(2 * π * v))⁻¹ * exp (-(h ^ 2 / (2 * v) * (far i k : ℝ) ^ 2)) ≤
        gaussianPDFReal (k * h) v x ∧
      gaussianPDFReal (k * h) v x ≤
        (√(2 * π * v))⁻¹ * exp (-(h ^ 2 / (2 * v) * (near i k : ℝ) ^ 2)) := by
  obtain ⟨hx1, hx2⟩ := hx
  have key : ((near i k : ℝ) * h) ^ 2 ≤ (x - k * h) ^ 2 ∧
      (x - k * h) ^ 2 ≤ ((far i k : ℝ) * h) ^ 2 := by
    unfold far near
    split_ifs with hk
    · have hk' : (k : ℝ) ≤ i := by exact_mod_cast hk
      push_cast [Nat.cast_sub hk, Nat.cast_sub (show k ≤ i + 1 by omega)]
      have h1 : 0 ≤ ((i : ℝ) - k) * h := mul_nonneg (by linarith) hh.le
      have h2 : ((i : ℝ) - k) * h ≤ x - k * h := by nlinarith
      have h3 : x - k * h ≤ ((i : ℝ) + 1 - k) * h := by nlinarith
      exact ⟨pow_le_pow_left₀ h1 h2 2, pow_le_pow_left₀ (h1.trans h2) h3 2⟩
    · have hk' : (i : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : i + 1 ≤ k)
      push_cast [Nat.cast_sub (show i ≤ k by omega), Nat.cast_sub (show 1 ≤ k - i by omega)]
      have h1 : 0 ≤ ((k : ℝ) - i - 1) * h := mul_nonneg (by linarith) hh.le
      have h2 : ((k : ℝ) - i - 1) * h ≤ k * h - x := by nlinarith
      have h3 : k * h - x ≤ ((k : ℝ) - i) * h := by nlinarith
      have e : (x - k * h) ^ 2 = (k * h - x) ^ 2 := by ring
      rw [e]
      exact ⟨pow_le_pow_left₀ h1 h2 2, pow_le_pow_left₀ (h1.trans h2) h3 2⟩
  have h2v : (0 : ℝ) < 2 * v := by positivity
  have e : gaussianPDFReal (k * h) v x = (√(2 * π * v))⁻¹ * exp (-(x - k * h) ^ 2 / (2 * v)) := by
    rw [gaussianPDFReal]
  have hc : (0 : ℝ) ≤ (√(2 * π * v))⁻¹ := by positivity
  rw [e, neg_div]
  constructor
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hc
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [key.2]) h2v.le
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hc
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [key.1]) h2v.le

/-! ### From the check to real bounds -/

variable {C}

/-- The facts the check establishes. -/
private theorem check_spec (hC : C.check = true) :
    0 < C.v ∧ 0 < C.h ∧ 0 < C.weightSum ∧ C.highTable ≠ [] ∧
      Real.expNegSqLowerOk C.scale C.terms C.rLow C.y C.lowTable = true ∧
      Real.expNegSqUpperOk C.scale C.terms C.rHigh C.y C.highTable = true ∧
      0 ≤ C.peak ∧ C.peak ^ 2 * 2 * (31416 / 10000) * C.v ≤ 1 ∧
      1 / C.v - C.peak * C.h ^ 3 * C.total C.start C.cells /
        (C.weightSum * 2 ^ (C.scale + C.precision) * C.v ^ 2) ≤ C.bound := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hC
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- A list sum of natural numbers, cast to `ℝ`, is the sum over the positions of the list. -/
private theorem cast_sum_map (g : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) :
    (((l.map g).sum : ℕ) : ℝ) = ∑ t : Fin l.length, (g l[t] : ℝ) := by
  rw [sum_fin_eq_sum_map (fun e => (g e : ℝ)), Nat.cast_list_sum, List.map_map]
  rfl

/-- The weights are nonnegative. -/
private theorem weight_nonneg (t : Fin C.levels.length) : 0 ≤ C.weight t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The weights sum to `1`. -/
private theorem sum_weight (hW : 0 < C.weightSum) : ∑ t, C.weight t = 1 := by
  simp only [weight, ← Finset.sum_div]
  rw [← cast_sum_map Prod.snd, ← weightSum, div_self (by exact_mod_cast hW.ne')]

/-- `y = h² / (2 v)` in `ℝ`. -/
private theorem y_cast : ((C.y : ℚ) : ℝ) = (C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) := by
  simp [y]

/-- The lower table at the far end bounds `2 ^ p exp (-y far²)` from below. -/
private theorem low_le (hC : C.check = true) (i k : ℕ) :
    (C.low i k : ℝ) ≤
      2 ^ C.scale * exp (-((C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) * (far i k : ℝ) ^ 2)) := by
  rw [← y_cast]
  exact getD_le_of_expNegSqLowerOk (check_spec hC).2.2.2.2.1 _

/-- The upper table at the near end bounds `2 ^ p exp (-y near²)` from above. -/
private theorem le_high (hC : C.check = true) (i k : ℕ) :
    2 ^ C.scale * exp (-((C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) * (near i k : ℝ) ^ 2)) ≤
      (C.high i k : ℝ) := by
  obtain ⟨hv, -, -, hne, -, hup, -⟩ := check_spec hC
  have hlen : 0 < C.highTable.length := List.length_pos_iff.2 hne
  have hj : min (near i k) (C.highTable.length - 1) < C.highTable.length := by omega
  have hy : (0 : ℝ) ≤ (C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) := by
    have : (0 : ℝ) < C.v := by exact_mod_cast hv
    positivity
  refine le_trans ?_ (y_cast (C := C) ▸ le_getD_of_expNegSqUpperOk hup hj)
  gcongr
  exact_mod_cast min_le_left _ _

/-! ### The bound on one cell -/

/-- A sum over the levels of a cast natural number times a constant is the cast list sum times
the constant. -/
private theorem cast_sum_map_mul (g : ℕ × ℕ → ℕ) (f : Fin C.levels.length → ℝ) (K : ℝ)
    (hf : ∀ t, f t = (g C.levels[t] : ℝ) * K) :
    ∑ t, f t = (((C.levels.map g).sum : ℕ) : ℝ) * K := by
  rw [cast_sum_map, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => hf t

/-- The cell value is at most `(A Q - B²) 2 ^ q / F`. The check subtracts in `ℕ`, which is exact
because `B² ≤ A Q` (Cauchy–Schwarz). -/
private theorem cellValue_le_div (i : ℕ) :
    (C.cellValue i : ℝ) ≤
      ((((C.levels.map fun e => e.2 * C.low i e.1).sum : ℕ) : ℝ) *
          ((C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum : ℕ) -
        (((C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum : ℕ) : ℝ) ^ 2) *
        2 ^ C.precision / ((C.levels.map fun e => e.2 * C.high i e.1).sum : ℕ) := by
  set A := (C.levels.map fun e => e.2 * C.low i e.1).sum
  set B := (C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum
  set Q := (C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum
  set F := (C.levels.map fun e => e.2 * C.high i e.1).sum
  have hCS : (B : ℝ) ^ 2 ≤ A * Q := by
    rw [cast_sum_map, cast_sum_map, cast_sum_map]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t _ => Nat.cast_nonneg _)
      (fun t _ => Nat.cast_nonneg _) fun t _ => le_of_eq ?_
    push_cast
    ring
  have hCSn : B * B ≤ A * Q := by
    have : ((B * B : ℕ) : ℝ) ≤ ((A * Q : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have e : C.cellValue i = (A * Q - B * B) * 2 ^ C.precision / F := by
    simp only [cellValue, sums_eq]; rfl
  rw [e]
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  push_cast [Nat.cast_sub hCSn]
  ring


/-- **One cell.** On `[i h, (i + 1) h]`, the MMSE density is at least
`h² ⌊(A Q - B²) 2 ^ q / F⌋ / (W 2 ^ p 2 ^ q)` times the Gaussian peak. -/
private theorem cellValue_le (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) (i : ℕ) {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) * C.h) ((i + 1) * C.h)) :
    (√(2 * π * v))⁻¹ * (C.h : ℝ) ^ 2 * C.cellValue i /
        (C.weightSum * 2 ^ C.scale * 2 ^ C.precision) ≤
      ditherResidual C.weight C.offset v x := by
  obtain ⟨hv0, hh0, hW, -⟩ := check_spec hC
  have hvr : (0 : ℝ) < v := by rw [hv]; exact_mod_cast hv0
  have hv' : v ≠ 0 := by intro h; simp [h] at hvr
  have hh : (0 : ℝ) < C.h := by exact_mod_cast hh0
  have hWr : (0 : ℝ) < C.weightSum := by exact_mod_cast hW
  set c := (√(2 * π * v))⁻¹ with hc_def
  have hc : 0 < c := by positivity
  set P : ℝ := 2 ^ C.scale
  have hP : 0 < P := by positivity
  set m : Fin C.levels.length → ℝ := fun t => C.low i C.levels[t].1 / P
  set u : Fin C.levels.length → ℝ := fun t => C.high i C.levels[t].1 / P
  have hcell (t : Fin C.levels.length) := gaussianPDFReal_mem_cell (k := C.levels[t].1) hvr hh hx
  have hlo (t : Fin C.levels.length) : c * m t ≤ gaussianPDFReal (C.offset t) v x := by
    refine le_trans ?_ (hcell t).1
    gcongr
    rw [div_le_iff₀' hP, hv]
    exact low_le hC i _
  have hhi (t : Fin C.levels.length) : gaussianPDFReal (C.offset t) v x ≤ c * u t := by
    refine (hcell t).2.trans ?_
    gcongr
    rw [le_div_iff₀' hP, hv]
    exact le_high hC i _
  have hR := le_ditherResidual weight_nonneg (sum_weight hW) hv' hc
    (fun t => div_nonneg (Nat.cast_nonneg _) hP.le) hlo hhi
  set A := (C.levels.map fun e => e.2 * C.low i e.1).sum
  set B := (C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum
  set Q := (C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum
  set F := (C.levels.map fun e => e.2 * C.high i e.1).sum
  have hWP : (0 : ℝ) < C.weightSum * P := by positivity
  have hA : ∑ t, C.weight t * m t = (A : ℝ) * (1 / (C.weightSum * P)) :=
    cast_sum_map_mul _ _ _ fun t => by simp only [weight, m]; push_cast; field_simp
  have hB : ∑ t, C.weight t * m t * C.offset t = (B : ℝ) * (C.h / (C.weightSum * P)) :=
    cast_sum_map_mul _ _ _ fun t => by simp only [weight, m, offset]; push_cast; field_simp
  have hQ : ∑ t, C.weight t * m t * C.offset t ^ 2 =
      (Q : ℝ) * (C.h ^ 2 / (C.weightSum * P)) :=
    cast_sum_map_mul _ _ _ fun t => by simp only [weight, m, offset]; push_cast; field_simp
  have hF : ∑ t, C.weight t * u t = (F : ℝ) * (1 / (C.weightSum * P)) :=
    cast_sum_map_mul _ _ _ fun t => by simp only [weight, u]; push_cast; field_simp
  have hU : 0 < ∑ t, C.weight t * u t := by
    have h1 := sum_gaussianPDFReal_pos (D := C.offset) weight_nonneg (sum_weight hW) hv' x
    have h2 : ∑ t, C.weight t * gaussianPDFReal (C.offset t) v x ≤ c * ∑ t, C.weight t * u t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => by nlinarith [weight_nonneg t, hhi t]
    exact pos_of_mul_pos_right (h1.trans_le h2) hc.le
  have hFpos : (0 : ℝ) < F := by
    rw [hF] at hU
    exact pos_of_mul_pos_left hU (by positivity)
  have hV := cellValue_le_div (C := C) i
  rw [hA, hB, hQ, hF] at hR
  refine le_trans ?_ hR
  have hq : (0 : ℝ) < 2 ^ C.precision := by positivity
  calc c * (C.h : ℝ) ^ 2 * C.cellValue i / (C.weightSum * P * 2 ^ C.precision)
      ≤ c * (C.h : ℝ) ^ 2 * (((A : ℝ) * Q - B ^ 2) * 2 ^ C.precision / F) /
          (C.weightSum * P * 2 ^ C.precision) := by gcongr
    _ = _ := by field_simp

/-! ### The integral and the Fisher information -/

/-- **All cells.** The integral of the MMSE density over the cells is at least
`h³ S / (W 2 ^ p 2 ^ q)` times the Gaussian peak, with `S` the cell total. -/
private theorem le_setIntegral (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) :
    (√(2 * π * v))⁻¹ * (C.h : ℝ) ^ 3 * C.total C.start C.cells /
        (C.weightSum * 2 ^ C.scale * 2 ^ C.precision) ≤
      ∫ x in Ioc ((C.start : ℝ) * C.h) (((C.start + C.cells : ℕ) : ℝ) * C.h),
        ditherResidual C.weight C.offset v x := by
  obtain ⟨hv0, hh0, hW, -⟩ := check_spec hC
  have hvr : (0 : ℝ) < v := by rw [hv]; exact_mod_cast hv0
  have hv' : v ≠ 0 := by intro h; simp [h] at hvr
  have hh : (0 : ℝ) < C.h := by exact_mod_cast hh0
  have hint := (integrable_ditherResidual (D := C.offset) weight_nonneg hv')
  set a : ℕ → ℝ := fun j => ((C.start + j : ℕ) : ℝ) * C.h
  rw [← intervalIntegral.integral_of_le (by gcongr; omega)]
  have e0 : (C.start : ℝ) * C.h = a 0 := by simp [a]
  rw [e0, ← intervalIntegral.sum_integral_adjacent_intervals fun j _ => hint.intervalIntegrable,
    total_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hab : a j ≤ a (j + 1) := by simp only [a]; gcongr; omega
  have hstep : a (j + 1) - a j = C.h := by simp only [a]; push_cast; ring
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on hab intervalIntegrable_const
    hint.intervalIntegrable fun x hx => cellValue_le hC hv (C.start + j) ?_)
  · rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
    ring
  · simpa [a, add_mul, add_assoc] using hx

/-- **The certified Fisher information.** If the check passes, the noise density
`f = ∑ t, (aₜ / W) φ(· - kₜ h)` of the dither on a Gaussian floor of variance `v = C.v` has
`J (f) ≤ C.bound`. -/
theorem fisherInformation_le (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) :
    fisherInformation (fun x => ∑ t, C.weight t * gaussianPDFReal (C.offset t) v x) ≤
      C.bound := by
  obtain ⟨hv0, hh0, hW, -, -, -, hp0, hp, hb⟩ := check_spec hC
  have hvr : (0 : ℝ) < v := by rw [hv]; exact_mod_cast hv0
  have hv' : v ≠ 0 := by intro h; simp [h] at hvr
  have hh : (0 : ℝ) < C.h := by exact_mod_cast hh0
  refine (fisherInformation_sum_gaussianPDFReal_le_sub weight_nonneg (sum_weight hW) hv'
    (le_setIntegral hC hv)).trans ?_
  have hpeak : (C.peak : ℝ) ≤ (√(2 * π * v))⁻¹ := by
    have hp0' : (0 : ℝ) ≤ C.peak := by exact_mod_cast hp0
    have hp' : (C.peak : ℝ) ^ 2 * 2 * (31416 / 10000) * C.v ≤ 1 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hp
      push_cast at h
      exact h
    have hpi : π < 31416 / 10000 := by have := pi_lt_d4; norm_num at this ⊢; linarith
    have hs : 0 < √(2 * π * v) := by positivity
    rw [inv_eq_one_div, le_div_iff₀ hs]
    have hsq : ((C.peak : ℝ) * √(2 * π * v)) ^ 2 ≤ 1 := by
      rw [mul_pow, sq_sqrt (by positivity), hv]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (C.peak : ℝ)) (hv ▸ hvr.le))
        (sub_nonneg.2 hpi.le)]
    exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 hsq
  have hb' : (1 : ℝ) / C.v - C.peak * C.h ^ 3 * C.total C.start C.cells /
      (C.weightSum * 2 ^ (C.scale + C.precision) * C.v ^ 2) ≤ C.bound := by exact_mod_cast hb
  rw [← hv] at hb'
  refine le_trans ?_ hb'
  rw [one_div, pow_add]
  have hS : (0 : ℝ) ≤ (C.h : ℝ) ^ 3 * C.total C.start C.cells /
      (C.weightSum * 2 ^ C.scale * 2 ^ C.precision) := by positivity
  have := mul_le_mul_of_nonneg_right hpeak hS
  have hv2 : (0 : ℝ) < (v : ℝ) ^ 2 := by positivity
  rw [sub_le_sub_iff_left]
  calc (C.peak : ℝ) * C.h ^ 3 * C.total C.start C.cells /
        (C.weightSum * (2 ^ C.scale * 2 ^ C.precision) * v ^ 2)
      = C.peak * ((C.h : ℝ) ^ 3 * C.total C.start C.cells /
          (C.weightSum * 2 ^ C.scale * 2 ^ C.precision)) / v ^ 2 := by ring
    _ ≤ (√(2 * π * v))⁻¹ * ((C.h : ℝ) ^ 3 * C.total C.start C.cells /
          (C.weightSum * 2 ^ C.scale * 2 ^ C.precision)) / v ^ 2 := by gcongr
    _ = _ := by ring

/-- **The trace bound.** If the check passes, then for `N` samples `xᵢ = mᵢ + D + zᵢ`, with the
dither level drawn independently for each sample with probabilities `aₜ / W` and a Gaussian floor
of variance `v = C.v`, all independent, and means differing by at most `|a|` per sample, every
measurable test has advantage at most `√(N a² J_cert) / 2`. -/
theorem abs_measureReal_withDensity_prod_sub_le (hC : C.check = true) {v : ℝ≥0}
    (hv : (v : ℝ) = C.v) {N : ℕ} {m₀ m₁ : Fin N → ℝ} {a : ℝ}
    (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ a ^ 2) {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t, C.weight t * gaussianPDFReal (C.offset t) v (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t, C.weight t * gaussianPDFReal (C.offset t) v (x i - m₁ i))).real A| ≤
      √(N * a ^ 2 * C.bound) / 2 := by
  obtain ⟨hv0, -, hW, -⟩ := check_spec hC
  have hvr : (0 : ℝ) < v := by rw [hv]; exact_mod_cast hv0
  have hv' : v ≠ 0 := by intro h; simp [h] at hvr
  set g := fun x => ∑ t, C.weight t * gaussianPDFReal (C.offset t) v x
  have hg0 : 0 ≤ g := fun x => Finset.sum_nonneg fun t _ =>
    mul_nonneg (weight_nonneg t) (gaussianPDFReal_nonneg _ _ _)
  have hgi : Integrable g :=
    integrable_finsetSum _ fun t _ => (integrable_gaussianPDFReal _ _).const_mul _
  have hg1 : ∫ x, g x = 1 := by
    simp only [g, integral_finsetSum _ fun t _ => (integrable_gaussianPDFReal _ v).const_mul _,
      integral_const_mul, integral_gaussianPDFReal_eq_one _ hv', mul_one]
    exact sum_weight hW
  have hac (a b : ℝ) : AbsolutelyContinuousOnInterval (fun x => √(g x)) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (ContDiff.contDiffOn (ContDiff.sqrt (by fun_prop)
      fun x => (sum_gaussianPDFReal_pos weight_nonneg (sum_weight hW) hv' x).ne'))
  have hJi : Integrable fun x => deriv (fun y => √(g y)) x ^ 2 :=
    integrable_deriv_sqrt_sum_sq (fun t => weight_nonneg t)
      (fun _ x => gaussianPDFReal_nonneg _ _ x)
      (fun _ => (contDiff_gaussianPDFReal (n := 1) _ _).differentiable one_ne_zero)
      fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq _ hv'
  refine (Cslib.Probability.abs_measureReal_withDensity_prod_sub_le (f := fun _ => g) (fun _ => hg0)
    (fun _ => hgi) (fun _ => hg1) (fun _ => hac) (fun _ => hJi) m₀ m₁ hA).trans ?_
  have hJ := fisherInformation_le hC hv
  have hJ0 := fisherInformation_nonneg g
  gcongr
  calc ∑ i, fisherInformation g * (m₀ i - m₁ i) ^ 2 ≤ ∑ _i : Fin N, (C.bound : ℝ) * a ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul hJ (hs i) (sq_nonneg _) (hJ0.trans hJ)
    _ = N * a ^ 2 * C.bound := by simp; ring

end DitherFisherCert

end Cslib.Probability
