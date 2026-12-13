/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.GaussianWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.FixedPointExp
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Logic.Function.Iterate
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Polynomial-time fixed-point cosine, arccos-sqrt, and 1-D Gaussian tree angles

Original deterministic multi-tape Turing machine polynomial-time
(`Turing.MultiTapeTM.ComputableInPolyTime`) fixed-point evaluators for the trigonometric and
interval-mass primitives supporting 1-D Grover–Rudolph Gaussian state preparation for Regev's
quantum worst-case to average-case lattice reduction ([Regev2009], tracking issue `#1213`):

1. `Cslib.GaussianTreeAngles.fixedCos`: fixed-point approximation to `2 ^ prec * cos(x)` for
   `x = angleNum / 2 ^ prec ∈ [0, 8]` (covering `[0, π / 2]` and `[0, 2π]`), computed by the
   alternating Taylor series on `[0, 1]` followed by three double-angle steps
   `cos(2 y) = 2 cos²(y) - 1`, with certified error at most `2 ^ (-prec)`.
2. `Cslib.GaussianTreeAngles.fixedArccosSqrt`: `prec`-bit dyadic angle `m ≤ 2 ^ prec` approximating
   `arccos(√(num / den))` on `[0, π / 2]` via binary search comparing `cos²(m' π / 2^(prec + 2))`
   against `num / den` (avoiding square-root evaluation), with certified amplitude error at most
   `2 ^ (-prec)` for both `cos` and `sin`.
3. `Cslib.GaussianTreeAngles.gaussianIntervalMass`,
   `Cslib.GaussianTreeAngles.gaussianIntervalAngle`, and
   `Cslib.GaussianTreeAngles.gaussianTreeAngle`: clipped hybrid exact-sum / composite-midpoint
   evaluator for centered 1-D discrete Gaussian dyadic interval masses
   `∑_{z ∈ [a, b)} exp(-π z² / s²)` (reusing `Cslib.GaussianWeight.{gaussianClipRadius,
   evalGaussWeight}`) and their Grover–Rudolph branching angles, running in polynomial time even
   when `s` is exponential in the security parameter.

## Main definitions

* `Cslib.GaussianTreeAngles.fixedCos`: `prec`-bit fixed-point cosine on `[0, 8]`.
* `Cslib.GaussianTreeAngles.dyadicHalfPiAngle`: real angle `m * π / 2 ^ (prec + 1) ∈ [0, π / 2]`.
* `Cslib.GaussianTreeAngles.fixedArccosSqrt`: binary-search dyadic `arccos(√(num / den))`.
* `Cslib.GaussianTreeAngles.exactGaussianIntervalMass`: exact integer-interval Gaussian mass.
* `Cslib.GaussianTreeAngles.gaussianIntervalMass`: clipped hybrid exact/midpoint mass evaluator.
* `Cslib.GaussianTreeAngles.gaussianIntervalAngle`: branching angle for `[a, mid) ∪ [mid, b)`.
* `Cslib.GaussianTreeAngles.GaussianTreeInput`, `Cslib.GaussianTreeAngles.gaussianTreeAngle`:
  framed input structure and polynomial-time dyadic tree branching angle evaluator.

## Main results

* `Cslib.GaussianTreeAngles.abs_fixedCos_div_sub_cos_le`,
  `Cslib.GaussianTreeAngles.computableInPolyTime_fixedCos`: error and polynomial-time certificates
  for `fixedCos`.
* `Cslib.GaussianTreeAngles.fixedArccosSqrt_spec`,
  `Cslib.GaussianTreeAngles.computableInPolyTime_fixedArccosSqrt`: amplitude accuracy and
  polynomial-time certificates for `fixedArccosSqrt`.
* `Cslib.GaussianTreeAngles.abs_gaussianIntervalMass_div_sub_le`: sharp interval-mass approximation
  error bound via unimodal total variation.
* `Cslib.GaussianTreeAngles.gaussianIntervalAngle_spec_of_error`,
  `Cslib.GaussianTreeAngles.gaussianTreeAngle_spec`,
  `Cslib.GaussianTreeAngles.computableInPolyTime_gaussianTreeAngle`: amplitude accuracy and
  polynomial-time certificates for `gaussianIntervalAngle` and `gaussianTreeAngle`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.GaussianTreeAngles

open Turing.MultiTapeTM ComputableInPolyTime Cslib.FixedPointExp Cslib.GaussianWeight

attribute [local fun_prop] binary_div' binary_min'

/-! ### 1. Fixed-point cosine on `[0, 8]` -/

/-- Fixed-point parameters `(scale, xSq)` for the alternating Taylor loop of `cos` on `[0, 1]`. -/
private structure CosParam where
  /-- Fixed-point scale `2 ^ qBits`. -/
  scale : ℕ
  /-- Squared clamped numerator `(min yFp scale) ^ 2`. -/
  xSq : ℕ

/-- Binary encoding of `CosParam` in field order `(scale, xSq)`. -/
private enc_structure encCosParam : CosParam where
  scale : encNat, xSq : encNat

/-- State of the alternating `cos` Taylor loop: term index `idx`, nonnegative magnitude `term`, and
signed alternating accumulator `acc`. -/
private structure CosState where
  /-- Current series index `k`. -/
  idx : ℕ
  /-- Current nonnegative fixed-point term `⌊scale * y^(2k) / (2k)!⌋`. -/
  term : ℕ
  /-- Current signed alternating partial sum accumulator. -/
  acc : ℤ

/-- Binary encoding of `CosState` in field order `(idx, term, acc)`. -/
private enc_structure encCosState : CosState where
  idx : encNat, term : encNat, acc : encIntBin

private def cosStep (par : CosParam) (st : CosState) : CosState :=
  let acc' : ℤ := if st.idx % 2 = 0 then st.acc + (st.term : ℤ) else st.acc - (st.term : ℤ)
  let denom := (2 * st.idx + 1) * (2 * st.idx + 2) * par.scale * par.scale
  let term' := (st.term * par.xSq) / denom
  ⟨st.idx + 1, term', acc'⟩

/-- Fixed-point approximation to `2 ^ qBits * cos(yFp / 2 ^ qBits)` for `yFp ≤ 2 ^ qBits`. -/
private def cosSeriesUnit (qBits yFp : ℕ) : ℤ :=
  let S := 2 ^ qBits
  let yC := min yFp S
  ((cosStep ⟨S, yC * yC⟩)^[qBits + 2] ⟨0, S, 0⟩).acc

private theorem cosStep_idx (par : CosParam) (st : CosState) (i : ℕ) :
    ((cosStep par)^[i] st).idx = st.idx + i :=
  Function.Semiconj.iterate_right_add_one (g := CosState.idx) (f := cosStep par)
    (fun _ => rfl) i st

private theorem cosStep_bounds (S yC : ℕ) (hy : yC ≤ S) (i : ℕ) :
    let st := (cosStep ⟨S, yC * yC⟩)^[i] ⟨0, S, 0⟩
    st.term ≤ S ∧ st.acc.natAbs ≤ i * S := by
  induction i with
  | zero => simp
  | succ i ih =>
    set st := (cosStep ⟨S, yC * yC⟩)^[i] ⟨0, S, 0⟩ with hst_def
    have hidx : st.idx = i := by simpa [hst_def] using cosStep_idx ⟨S, yC * yC⟩ ⟨0, S, 0⟩ i
    have hySq : yC * yC ≤ S * S := Nat.mul_le_mul hy hy
    have hden : S * S ≤ (2 * i + 1) * (2 * i + 2) * S * S := by
      have h2 : 1 ≤ (2 * i + 1) * (2 * i + 2) := Nat.mul_pos (by omega) (by omega)
      calc
        S * S = 1 * (S * S) := (one_mul _).symm
        _ ≤ (2 * i + 1) * (2 * i + 2) * (S * S) := Nat.mul_le_mul_right _ h2
        _ = (2 * i + 1) * (2 * i + 2) * S * S := by ring
    have hterm_le : (st.term * (yC * yC)) / ((2 * i + 1) * (2 * i + 2) * S * S) ≤ st.term :=
      Nat.div_le_of_le_mul <| calc
        st.term * (yC * yC) ≤ st.term * (S * S) := Nat.mul_le_mul_left _ hySq
        _ ≤ st.term * ((2 * i + 1) * (2 * i + 2) * S * S) := Nat.mul_le_mul_left _ hden
        _ = (2 * i + 1) * (2 * i + 2) * S * S * st.term := Nat.mul_comm _ _
    rw [Function.iterate_succ_apply']
    dsimp only [cosStep] at ih ⊢
    rw [← hst_def, hidx]
    refine ⟨hterm_le.trans ih.1, ?_⟩
    have hadd : (st.acc + (st.term : ℤ)).natAbs ≤ st.acc.natAbs + st.term := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_add_le st.acc (st.term : ℤ)
    have hsub : (st.acc - (st.term : ℤ)).natAbs ≤ st.acc.natAbs + st.term := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le st.acc (st.term : ℤ)
    split_ifs <;> nlinarith [ih.1, ih.2]

private theorem cosStep_term_error (qBits yFp : ℕ) (hy : yFp ≤ 2 ^ qBits) (k : ℕ) :
    let S : ℕ := 2 ^ qBits
    let y : ℝ := (yFp : ℝ) / (S : ℝ)
    let term := ((cosStep ⟨S, yFp * yFp⟩)^[k] ⟨0, S, 0⟩).term
    (term : ℝ) ≤ (S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ∧
      (S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) - (term : ℝ) ≤ 2 := by
  set S : ℕ := 2 ^ qBits
  set y : ℝ := (yFp : ℝ) / (S : ℝ)
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast hy)
  induction k with
  | zero => simp [S]
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [cosStep]
    set st := (cosStep ⟨S, yFp * yFp⟩)^[k] ⟨0, S, 0⟩
    have hidx : st.idx = k := by simpa [st] using cosStep_idx ⟨S, yFp * yFp⟩ ⟨0, S, 0⟩ k
    rw [hidx]
    set term := st.term
    have hdiv := cast_div_bounds (term * (yFp * yFp)) ((2 * k + 1) * (2 * k + 2) * S * S)
    have hden_pos : (0 : ℝ) < ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) := by positivity
    have hterm_eq :
        ((term * (yFp * yFp) : ℕ) : ℝ) / (((2 * k + 1) * (2 * k + 2) * S * S : ℕ) : ℝ) =
          (term : ℝ) * y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) := by
      simp only [y]
      push_cast
      field_simp [hSpos.ne']
    rw [hterm_eq] at hdiv
    have hfac_step :
        (Nat.factorial (2 * (k + 1)) : ℝ) =
          ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) * (Nat.factorial (2 * k) : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpow_step :
        (S : ℝ) * y ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) =
          ((S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
            (y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) := by
      rw [hfac_step, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      field_simp [Nat.factorial_ne_zero (2 * k)]
    have hratio_le : y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have hySq : y ^ 2 ≤ 1 := by nlinarith
      have h2k : (2 : ℝ) ≤ (2 * k + 1 : ℝ) * (2 * k + 2 : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    rw [hpow_step]
    refine ⟨hdiv.1.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ih.1 (by positivity)), ?_⟩
    have herr_mul :
        ((S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) - (term : ℝ)) *
          (y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) ≤ 1 :=
      (mul_le_mul ih.2 hratio_le (by positivity) (by norm_num)).trans_eq (by norm_num)
    have hsplit :
        ((S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
            (y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) -
            (((term * (yFp * yFp)) / ((2 * k + 1) * (2 * k + 2) * S * S) : ℕ) : ℝ) =
          ((S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) - (term : ℝ)) *
            (y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) +
          ((term : ℝ) * y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) -
            (((term * (yFp * yFp)) / ((2 * k + 1) * (2 * k + 2) * S * S) : ℕ) : ℝ)) := by
      ring
    linarith [hdiv.2]

private theorem abs_intAltStep_sub_le {acc : ℤ} {term n : ℕ} {A t B e e' : ℝ}
    (hB : B = A + (-1) ^ n * t) (ih : |(acc : ℝ) - A| ≤ e) (ht : |(term : ℝ) - t| ≤ e') :
    |((if n % 2 = 0 then acc + (term : ℤ) else acc - (term : ℤ) : ℤ) : ℝ) - B| ≤ e + e' := by
  subst hB
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_left h, (Nat.even_iff.mpr h).neg_one_pow, Int.cast_add, Int.cast_natCast, one_mul,
      show (acc : ℝ) + term - (A + t) = (acc - A) + (term - t) by ring]
    exact (abs_add_le _ _).trans (add_le_add ih ht)
  · rw [ite_eq_right (by omega), (Nat.odd_iff.mpr h).neg_one_pow, Int.cast_sub, Int.cast_natCast,
      neg_one_mul, show (acc : ℝ) - term - (A + -t) = (acc - A) - (term - t) by ring]
    exact (abs_sub _ _).trans (add_le_add ih ht)

private theorem abs_cosSeriesUnit_div_sub_cos_le (qBits yFp : ℕ) (hy : yFp ≤ 2 ^ qBits) :
    |(cosSeriesUnit qBits yFp : ℝ) / (2 : ℝ) ^ qBits -
        Real.cos ((yFp : ℝ) / (2 : ℝ) ^ qBits)| ≤
      (2 * ((qBits : ℝ) + 2) + 1) / (2 : ℝ) ^ qBits := by
  set S : ℕ := 2 ^ qBits
  set y : ℝ := (yFp : ℝ) / (S : ℝ)
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ qBits := by dsimp only [S]; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast hy)
  have hgen : ∀ n : ℕ,
      |(((cosStep ⟨S, yFp * yFp⟩)^[n] ⟨0, S, 0⟩).acc : ℝ) -
          (S : ℝ) * ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := cosStep_term_error qBits yFp hy n
      set st := (cosStep ⟨S, yFp * yFp⟩)^[n] ⟨0, S, 0⟩
      have hidx : st.idx = n := by simpa [st] using cosStep_idx ⟨S, yFp * yFp⟩ ⟨0, S, 0⟩ n
      dsimp only at ht
      have ht_err :
          |(st.term : ℝ) - (S : ℝ) * (y ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))| ≤ 2 := by
        rw [← mul_div_assoc, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      dsimp only [cosStep]
      rw [hidx]
      exact (abs_intAltStep_sub_le (by ring) ih ht_err).trans_eq (by push_cast; ring)
  set N : ℕ := qBits + 2
  have hsum_err :
      |(cosSeriesUnit qBits yFp : ℝ) / (S : ℝ) -
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        2 * ((qBits : ℝ) + 2) / (S : ℝ) := by
    rw [show cosSeriesUnit qBits yFp = ((cosStep ⟨S, yFp * yFp⟩)^[N] ⟨0, S, 0⟩).acc by
      simp only [cosSeriesUnit, S, N, min_eq_left hy]]
    refine abs_div_sub_le_of_abs_sub_mul_le hSpos ((hgen N).trans_eq ?_)
    simp only [N, Nat.cast_add, Nat.cast_ofNat]
  have htail :
      |Real.cos y -
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        1 / (S : ℝ) := by
    have h1 := Real.abs_cos_sub_sum_range_le (r := y) (by rwa [abs_of_nonneg hy0]) N
    have hpow1 : |y| ^ (2 * N) ≤ 1 := by
      rw [abs_of_nonneg hy0]
      exact pow_le_one₀ hy0 hy1
    have hfac : 2 ^ qBits ≤ Nat.factorial (2 * N) := calc
      2 ^ qBits ≤ 2 ^ (2 * N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = Nat.factorial 1 * 2 ^ (2 * N - 1) := by simp
      _ ≤ Nat.factorial (1 + (2 * N - 1)) := Nat.factorial_mul_pow_le_factorial
      _ = Nat.factorial (2 * N) := congrArg Nat.factorial (by omega)
    have hfac' : (S : ℝ) ≤ (Nat.factorial (2 * N) : ℝ) := by exact_mod_cast hfac
    calc
      |Real.cos y -
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        |y| ^ (2 * N) / (Nat.factorial (2 * N) : ℝ) := h1
      _ ≤ 1 / (Nat.factorial (2 * N) : ℝ) := div_le_div_of_nonneg_right hpow1 (by positivity)
      _ ≤ 1 / (S : ℝ) := div_le_div_of_nonneg_left zero_le_one hSpos hfac'
  have hadd : |(cosSeriesUnit qBits yFp : ℝ) / (S : ℝ) - Real.cos y| ≤
      (2 * ((qBits : ℝ) + 2) + 1) / (S : ℝ) := by
    rw [add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add hsum_err (by rw [abs_sub_comm]; exact htail))
  simpa only [y, hS_cast] using hadd

@[local fun_prop]
private theorem computableInPolyTime_cosSeriesUnit :
    ComputableInPolyTime (fun p : ℕ × ℕ => cosSeriesUnit p.1 p.2)
      (encProd encUnary encNat) encIntBin := by
  have := binary_two_pow
  have hstep : ComputableInPolyTime (fun q : CosParam × CosState => cosStep q.1 q.2)
      (encProd encCosParam encCosState) encCosState := by
    have hidx := encCosState_idx_polyTime (snd encCosParam encCosState)
    have hcond : ComputableInPolyTime (fun q : CosParam × CosState => decide (q.2.idx % 2 = 0))
        (encProd encCosParam encCosState) encBool :=
      decide_eq' (binary_mod' hidx (const 2)) (const 0)
    have hacc : ComputableInPolyTime
        (fun q : CosParam × CosState =>
          if q.2.idx % 2 = 0 then q.2.acc + (q.2.term : ℤ) else q.2.acc - (q.2.term : ℤ))
        (encProd encCosParam encCosState) encIntBin :=
      ite_decide hcond (by polytime) (by polytime)
    have hterm : ComputableInPolyTime
        (fun q : CosParam × CosState =>
          q.2.term * q.1.xSq / ((2 * q.2.idx + 1) * (2 * q.2.idx + 2) * q.1.scale * q.1.scale))
        (encProd encCosParam encCosState) encNat := by
      have hf := fst encCosParam encCosState
      have hs := snd encCosParam encCosState
      polytime
    unfold cosStep
    exact encCosState_mk_polyTime (by polytime) hterm hacc
  have hiter := iterateWith (encIn := encProd encUnary encNat) (encPar := encCosParam)
    (encState := encCosState)
    (par := fun p : ℕ × ℕ =>
      (⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩ : CosParam))
    (count := fun p : ℕ × ℕ => p.1 + 2)
    (init := fun p : ℕ × ℕ => (⟨0, 2 ^ p.1, 0⟩ : CosState))
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p => 16 * (encProd encUnary encNat p).length + 40) (by growth_poly)
    (fun p i hi => by
      have hinv := cosStep_bounds (2 ^ p.1) (min p.2 (2 ^ p.1)) (min_le_right _ _) i
      have hidx : ((cosStep ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩)^[i]
          ⟨0, 2 ^ p.1, 0⟩).idx = i := by
        simpa using cosStep_idx ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩ ⟨0, 2 ^ p.1, 0⟩ i
      dsimp only at hinv
      have hacc_lt :
          ((cosStep ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩)^[i]
            ⟨0, 2 ^ p.1, 0⟩).acc.natAbs < 2 ^ (2 * p.1 + 3) := by
        have hi2 : i < 2 ^ (p.1 + 3) := lt_of_le_of_lt hi
          (lt_trans (by omega : p.1 + 2 < p.1 + 3) Nat.lt_two_pow_self)
        calc
          _ ≤ i * 2 ^ p.1 := hinv.2
          _ < 2 ^ (p.1 + 3) * 2 ^ p.1 := Nat.mul_lt_mul_of_pos_right hi2 (by positivity)
          _ = 2 ^ (2 * p.1 + 3) := by
            rw [← pow_add]
            congr 1
            omega
      have hl1 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi Nat.lt_two_pow_self)
      have hl2 :=
        length_encNat_le_of_lt_two_pow (hinv.1.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
      have hl3 : (encIntBin ((cosStep ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩)^[i]
          ⟨0, 2 ^ p.1, 0⟩).acc).length ≤ 2 * p.1 + 4 := by
        rw [length_encIntBin]
        have := Nat.size_le.mpr hacc_lt
        omega
      simp only [encCosState_apply, length_encProd, encUnary_apply, List.length_replicate,
        hidx] at hl1 hl2 hl3 ⊢
      omega)
  exact encCosState_acc_polyTime hiter

/-- Clamping a real value to `[a, b]` contracts its distance to any target `t ∈ [a, b]`. -/
private theorem abs_clamp_sub_le {a b x t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    |max a (min b x) - t| ≤ |x - t| := by
  rcases le_total x b with hxb | hbx
  · rw [min_eq_right hxb]
    rcases le_total a x with hax | hxa
    · rw [max_eq_right hax]
    · rw [max_eq_left hxa, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left hbx, max_eq_right (ha.trans hb),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Clamp a signed fixed-point integer to `[-S, S]`. -/
private def clampScale (S : ℕ) (z : ℤ) : ℤ :=
  if (S : ℤ) < z then (S : ℤ) else if z < -(S : ℤ) then -(S : ℤ) else z

private theorem natAbs_clampScale_le (S : ℕ) (z : ℤ) : (clampScale S z).natAbs ≤ S := by
  unfold clampScale
  split_ifs <;> omega

private theorem abs_clampScale_div_sub_le (S : ℕ) (hS : 0 < S) (z : ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |(clampScale S z : ℝ) / (S : ℝ) - t| ≤ |(z : ℝ) / (S : ℝ) - t| := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hclamp : (clampScale S z : ℝ) / (S : ℝ) = max (-1) (min 1 ((z : ℝ) / (S : ℝ))) := by
    unfold clampScale
    split_ifs with hhi hlo
    · have hz : 1 < (z : ℝ) / (S : ℝ) := (one_lt_div hSpos).mpr (by exact_mod_cast hhi)
      rw [Int.cast_natCast, div_self hSpos.ne', min_eq_left hz.le, max_eq_right (by norm_num)]
    · have hz : (z : ℝ) / (S : ℝ) < -1 := (div_lt_iff₀ hSpos).mpr (by cast_linarith only [hlo])
      rw [Int.cast_neg, Int.cast_natCast, neg_div, div_self hSpos.ne',
        min_eq_right (by linarith), max_eq_left hz.le]
    · have hz1 : (z : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast not_lt.mp hhi)
      have hz2 : -1 ≤ (z : ℝ) / (S : ℝ) :=
        (le_div_iff₀ hSpos).mpr (by cast_linarith only [not_lt.mp hlo])
      rw [min_eq_right hz1, max_eq_right hz2]
  rw [hclamp]
  exact abs_clamp_sub_le (abs_le.mp ht).1 (abs_le.mp ht).2

/-- Clamped fixed-point double-angle step approximating `S * cos(2 y) = S * (2 cos²(y) - 1)`. -/
private def doubleCosClamped (S : ℕ) (c : ℤ) : ℤ :=
  clampScale S ((((2 * c.natAbs * c.natAbs) / S : ℕ) : ℤ) - (S : ℤ))

private theorem abs_doubleCosClamped_div_sub_le (S : ℕ) (hS : 0 < S) (c : ℤ) (hc : c.natAbs ≤ S)
    {y ε : ℝ} (herr : |(c : ℝ) / (S : ℝ) - Real.cos y| ≤ ε) :
    |(doubleCosClamped S c : ℝ) / (S : ℝ) - Real.cos (2 * y)| ≤ 4 * ε + 1 / (S : ℝ) := by
  refine (abs_clampScale_div_sub_le S hS _ (Real.abs_cos_le_one (2 * y))).trans ?_
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans herr
  have hdiv := cast_div_bounds (2 * c.natAbs * c.natAbs) S
  have hcSq : ((c.natAbs : ℝ)) ^ 2 = (c : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have h1 :
      |(((((2 * c.natAbs * c.natAbs) / S : ℕ) : ℤ) - (S : ℤ) : ℤ) : ℝ) / (S : ℝ) -
          (2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1)| ≤ 1 / (S : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div, div_self hSpos.ne']
    have hnum_eq : ((2 * c.natAbs * c.natAbs : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) =
        2 * ((c : ℝ) / (S : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← sq, hcSq]
      field_simp [hSpos.ne']
    rw [show (((2 * c.natAbs * c.natAbs) / S : ℕ) : ℝ) / (S : ℝ) - 1 -
          (2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1) =
        ((((2 * c.natAbs * c.natAbs) / S : ℕ) : ℝ) -
          ((2 * c.natAbs * c.natAbs : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) by
      rw [sub_div, hnum_eq]; ring]
    rw [abs_div, abs_of_pos hSpos]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    rw [abs_le]
    constructor <;> linarith [hdiv.1, hdiv.2]
  have hc_abs : |(c : ℝ) / (S : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hSpos, div_le_one hSpos]
    have : |(c : ℝ)| = (c.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [this]
    exact_mod_cast hc
  have h2 : |2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1 - Real.cos (2 * y)| ≤ 4 * ε := by
    rw [Real.cos_two_mul,
      show 2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1 - (2 * Real.cos y ^ 2 - 1) =
        2 * ((c : ℝ) / (S : ℝ) - Real.cos y) * ((c : ℝ) / (S : ℝ) + Real.cos y) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum : |(c : ℝ) / (S : ℝ) + Real.cos y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one y])
    calc
      2 * |(c : ℝ) / (S : ℝ) - Real.cos y| * |(c : ℝ) / (S : ℝ) + Real.cos y| ≤
          2 * ε * 2 := by gcongr
      _ = 4 * ε := by ring
  exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Symmetric round-to-nearest downshift of a signed integer by `2 ^ g`. -/
private def roundDivTwoPow (z : ℤ) (g : ℕ) : ℤ :=
  let q := (z.natAbs + 2 ^ (g - 1)) / 2 ^ g
  if z < 0 then -(q : ℤ) else (q : ℤ)

private theorem abs_roundDivTwoPow_sub_le (z : ℤ) (g : ℕ) (hg : 1 ≤ g) :
    |(roundDivTwoPow z g : ℝ) - (z : ℝ) / (2 : ℝ) ^ g| ≤ 1 / 2 := by
  have h := abs_div_two_pow_round_sub_le z.natAbs g hg
  unfold roundDivTwoPow
  dsimp only
  split_ifs with hz
  · have habs : (z.natAbs : ℝ) = -(z : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz.le, Int.cast_neg]
    rw [habs] at h
    rw [Int.cast_neg, Int.cast_natCast]
    simpa only [show -((((z.natAbs + 2 ^ (g - 1)) / 2 ^ g : ℕ) : ℝ)) - (z : ℝ) / (2 : ℝ) ^ g =
      -((((z.natAbs + 2 ^ (g - 1)) / 2 ^ g : ℕ) : ℝ) - -(z : ℝ) / (2 : ℝ) ^ g) by ring,
      abs_neg] using h
  · have habs : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hz)]
    rw [habs] at h
    rw [Int.cast_natCast]
    exact h

private theorem natAbs_roundDivTwoPow_le (z : ℤ) (prec g : ℕ) (hg : 1 ≤ g)
    (hz : z.natAbs ≤ 2 ^ (prec + g)) :
    (roundDivTwoPow z g).natAbs ≤ 2 ^ prec := by
  unfold roundDivTwoPow
  dsimp only
  have hq : (z.natAbs + 2 ^ (g - 1)) / 2 ^ g ≤ 2 ^ prec := by
    have hlt : z.natAbs + 2 ^ (g - 1) < (2 ^ prec + 1) * 2 ^ g := by
      have hpow : 2 ^ (prec + g) = 2 ^ prec * 2 ^ g := pow_add 2 prec g
      have hhalf : 2 ^ (g - 1) < 2 ^ g := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.add_mul, one_mul]
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt)
  split_ifs
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hq
  · simpa only [Int.natAbs_natCast] using hq

/-- Guard bits for `fixedCos prec` ensuring series, double-angle, and downshift errors stay below
`2 ^ (-prec)`. -/
private def cosGuard (prec : ℕ) : ℕ := Nat.clog 2 (prec + 16) + 12

private theorem cosGuard_bound (prec : ℕ) :
    2 * (128 * (prec + cosGuard prec) + 341) ≤ 2 ^ cosGuard prec := by
  have hA : prec + 16 ≤ 2 ^ Nat.clog 2 (prec + 16) := Nat.le_pow_clog Nat.one_lt_two _
  have hc : Nat.clog 2 (prec + 16) ≤ 2 ^ Nat.clog 2 (prec + 16) :=
    (Nat.clog_le_self 2 (prec + 16)).trans hA
  unfold cosGuard
  generalize Nat.clog 2 (prec + 16) = c at hA hc ⊢
  rw [pow_add]
  generalize 2 ^ c = A at hA hc ⊢
  omega

/-- Fixed-point approximation to `2 ^ prec * cos(angleNum / 2 ^ prec)` for `angleNum ≤ 8 * 2 ^ prec`
(covering `[0, π / 2]`, `[0, π]`, and `[0, 2π]`), via Taylor evaluation on `[0, 1]` and three
double-angle steps. -/
def fixedCos (prec angleNum : ℕ) : ℤ :=
  let g := cosGuard prec
  let qBits := prec + g
  let S := 2 ^ qBits
  let yFp := min (angleNum * 2 ^ (g - 3)) S
  let c0 := clampScale S (cosSeriesUnit qBits yFp)
  let c1 := doubleCosClamped S c0
  let c2 := doubleCosClamped S c1
  let c3 := doubleCosClamped S c2
  roundDivTwoPow c3 g

/-- `fixedCos prec angleNum` stays within `[-2 ^ prec, 2 ^ prec]`. -/
theorem natAbs_fixedCos_le (prec angleNum : ℕ) : (fixedCos prec angleNum).natAbs ≤ 2 ^ prec := by
  unfold fixedCos doubleCosClamped
  exact natAbs_roundDivTwoPow_le _ prec (cosGuard prec)
    (by unfold cosGuard; omega) (natAbs_clampScale_le _ _)

/-- Fixed-point cosine error bound: for `angleNum ≤ 8 * 2 ^ prec` (i.e. `x ∈ [0, 8]`),
`fixedCos prec angleNum / 2 ^ prec` approximates `Real.cos (angleNum / 2 ^ prec)` within
`2 ^ (-prec)`. -/
theorem abs_fixedCos_div_sub_cos_le (prec angleNum : ℕ) (h : angleNum ≤ 8 * 2 ^ prec) :
    |(fixedCos prec angleNum : ℝ) / (2 : ℝ) ^ prec -
        Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)| ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by
  have hg12 : 12 ≤ cosGuard prec := Nat.le_add_left 12 _
  have hgb_nat : 2 * (128 * (prec + cosGuard prec) + 341) ≤ 2 ^ cosGuard prec :=
    cosGuard_bound prec
  unfold fixedCos
  generalize cosGuard prec = g at hg12 hgb_nat ⊢
  set qBits := prec + g
  set S : ℕ := 2 ^ qBits
  have hSpos : 0 < S := Nat.pow_pos (by omega)
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ qBits := by
    dsimp only [S]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hy_le : angleNum * 2 ^ (g - 3) ≤ S := by
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    calc
      angleNum * 2 ^ (g - 3) ≤ 8 * 2 ^ prec * 2 ^ (g - 3) := Nat.mul_le_mul_right _ h
      _ = 2 ^ 3 * 2 ^ prec * 2 ^ (g - 3) := by rw [h8]
      _ = 2 ^ (3 + prec + (g - 3)) := by rw [pow_add, pow_add]
      _ = S := by
        dsimp only [S, qBits]
        congr 1
        omega
  dsimp only
  rw [min_eq_left hy_le]
  set yFp := angleNum * 2 ^ (g - 3)
  set y : ℝ := (yFp : ℝ) / (S : ℝ)
  have h8y : 2 * (2 * (2 * y)) = (angleNum : ℝ) / (2 : ℝ) ^ prec := by
    have hq_split : qBits = prec + (g - 3) + 3 := by
      dsimp only [qBits]
      omega
    dsimp only [y, yFp]
    rw [hS_cast, hq_split, pow_add, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2p : (2 : ℝ) ^ prec ≠ 0 := by positivity
    have h2g3 : (2 : ℝ) ^ (g - 3) ≠ 0 := by positivity
    field_simp [h2p, h2g3]
  set c0 := clampScale S (cosSeriesUnit qBits yFp)
  set c1 := doubleCosClamped S c0
  set c2 := doubleCosClamped S c1
  set c3 := doubleCosClamped S c2
  have he0 : |(c0 : ℝ) / (S : ℝ) - Real.cos y| ≤ (2 * (qBits : ℝ) + 5) / (S : ℝ) := by
    have hraw := abs_cosSeriesUnit_div_sub_cos_le qBits yFp hy_le
    refine (abs_clampScale_div_sub_le S hSpos _ (Real.abs_cos_le_one y)).trans ?_
    simpa only [y, hS_cast, show 2 * ((qBits : ℝ) + 2) + 1 = 2 * (qBits : ℝ) + 5 by ring] using hraw
  have he1 := abs_doubleCosClamped_div_sub_le S hSpos c0 (natAbs_clampScale_le _ _) he0
  have he2 := abs_doubleCosClamped_div_sub_le S hSpos c1 (natAbs_clampScale_le _ _) he1
  have he3_raw : |(c3 : ℝ) / (S : ℝ) - Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)| ≤
      (128 * (qBits : ℝ) + 341) / (S : ℝ) := by
    rw [← h8y]
    exact (abs_doubleCosClamped_div_sub_le S hSpos c2 (natAbs_clampScale_le _ _) he2).trans_eq
      (by ring)
  have h2q : (2 : ℝ) ^ qBits = (2 : ℝ) ^ prec * (2 : ℝ) ^ g := pow_add 2 prec g
  have he3 : |(c3 : ℝ) / (2 : ℝ) ^ qBits - Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)| ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    rw [hS_cast] at he3_raw
    refine he3_raw.trans ?_
    rw [zpow_neg, zpow_natCast, h2q, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hgb : (2 : ℝ) * (128 * (qBits : ℝ) + 341) ≤ (2 : ℝ) ^ g := by exact_mod_cast hgb_nat
    have hmul := mul_le_mul_of_nonneg_left hgb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ prec)
    linarith only [hmul]
  have hshift :
      |(roundDivTwoPow c3 g : ℝ) / (2 : ℝ) ^ prec - (c3 : ℝ) / (2 : ℝ) ^ qBits| ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    have hround := abs_roundDivTwoPow_sub_le c3 g (by omega)
    rw [zpow_neg, zpow_natCast, h2q, ← div_div, div_right_comm (c3 : ℝ), ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ prec), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hround (by positivity)
  exact ((abs_sub_le _ _ _).trans (add_le_add hshift he3)).trans_eq (by ring)

@[local fun_prop]
private theorem computableInPolyTime_cosGuard :
    ComputableInPolyTime cosGuard encUnary encUnary := by
  have := binary_clog_two
  polytime [cosGuard]

@[local fun_prop]
private theorem computableInPolyTime_clampScale :
    ComputableInPolyTime (fun p : ℕ × ℤ => clampScale p.1 p.2)
      (encProd encNat encIntBin) encIntBin := by
  polytime [clampScale]

@[local fun_prop]
private theorem computableInPolyTime_doubleCosClamped :
    ComputableInPolyTime (fun p : ℕ × ℤ => doubleCosClamped p.1 p.2)
      (encProd encNat encIntBin) encIntBin := by
  polytime [doubleCosClamped]

@[local fun_prop]
private theorem computableInPolyTime_roundDivTwoPow :
    ComputableInPolyTime (fun p : ℤ × ℕ => roundDivTwoPow p.1 p.2)
      (encProd encIntBin encUnary) encIntBin := by
  have := binary_two_pow
  have hq : ComputableInPolyTime (fun p : ℤ × ℕ => (p.1.natAbs + 2 ^ (p.2 - 1)) / 2 ^ p.2)
      (encProd encIntBin encUnary) encNat := by polytime
  exact (intBin_signMagnitude' (intBin_isNeg.comp (fst encIntBin encUnary)) hq).of_enc_eq fun p =>
    congrArg encIntBin (by
      unfold roundDivTwoPow
      by_cases h : p.1 < 0 <;>
        simp only [Function.comp_apply, h, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true])

section FixedCosPolyTime
attribute [local irreducible] encUnary encNat encIntBin
  cosGuard cosSeriesUnit clampScale doubleCosClamped roundDivTwoPow

/-- `fixedCos` is computable in polynomial time in unary precision `prec` and binary `angleNum`. -/
@[fun_prop]
theorem computableInPolyTime_fixedCos :
    ComputableInPolyTime (fun p : ℕ × ℕ => fixedCos p.1 p.2)
      (encProd encUnary encNat) encIntBin := by
  have := binary_two_pow
  have hg : ComputableInPolyTime (fun p : ℕ × ℕ => cosGuard p.1)
      (encProd encUnary encNat) encUnary := by polytime
  have hqBits : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + cosGuard p.1)
      (encProd encUnary encNat) encUnary := by polytime
  have hS : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ (p.1 + cosGuard p.1))
      (encProd encUnary encNat) encNat := by polytime
  have hyFp : ComputableInPolyTime
      (fun p : ℕ × ℕ => min (p.2 * 2 ^ (cosGuard p.1 - 3)) (2 ^ (p.1 + cosGuard p.1)))
      (encProd encUnary encNat) encNat := by polytime
  have hc0 := computableInPolyTime_clampScale.comp
    (hS.prod (computableInPolyTime_cosSeriesUnit.comp (hqBits.prod hyFp)))
  have hc1 := computableInPolyTime_doubleCosClamped.comp (hS.prod hc0)
  have hc2 := computableInPolyTime_doubleCosClamped.comp (hS.prod hc1)
  have hc3 := computableInPolyTime_doubleCosClamped.comp (hS.prod hc2)
  unfold fixedCos
  dsimp only
  exact computableInPolyTime_roundDivTwoPow.comp (hc3.prod hg)

end FixedCosPolyTime

/-! ### 2. Fixed-point `arccos(√(num / den))` via binary search -/

/-- Dyadic multiple of `π / 2`: `m * π / 2 ^ (prec + 1) ∈ [0, π / 2]` for `m ≤ 2 ^ prec`. -/
@[expose] noncomputable def dyadicHalfPiAngle (prec m : ℕ) : ℝ :=
  (m : ℝ) * Real.pi / (2 : ℝ) ^ (prec + 1)

/-- For `m ≤ 2 ^ prec`, `dyadicHalfPiAngle prec m` lies in `[0, π / 2]`. -/
theorem dyadicHalfPiAngle_mem_Icc {prec m : ℕ} (hm : m ≤ 2 ^ prec) :
    0 ≤ dyadicHalfPiAngle prec m ∧ dyadicHalfPiAngle prec m ≤ Real.pi / 2 := by
  unfold dyadicHalfPiAngle
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, ← div_div, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_iff₀ (by positivity)]
  cast_nlinarith only [hm, Real.pi_pos]

/-- Nonnegative fixed-point approximation to `2 ^ qBits * cos(m * π / 2 ^ (gridBits + 1))`. -/
private def cosDyadicHalfPi (qBits gridBits m : ℕ) : ℕ :=
  let xNum := (m * piApprox (qBits + 2)) / 2 ^ (gridBits + 3)
  min (2 ^ qBits) (fixedCos qBits xNum).toNat

private theorem cosDyadicHalfPi_le (qBits gridBits m : ℕ) :
    cosDyadicHalfPi qBits gridBits m ≤ 2 ^ qBits :=
  Nat.min_le_left _ _

private theorem piApprox_le_four_mul (k : ℕ) (hk : 2 ≤ k) : piApprox k ≤ 4 * 2 ^ k := by
  have hpi := abs_piApprox_div_sub_pi_le k
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 4 := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact_mod_cast this
  have hreal : (piApprox k : ℝ) / (2 : ℝ) ^ k ≤ 4 := by
    linarith [(abs_le.mp hpi).2, Real.pi_lt_d2]
  exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hreal

private theorem abs_cosDyadicHalfPi_sq_sub_le (qBits gridBits m : ℕ) (hm : m ≤ 2 ^ gridBits) :
    |((cosDyadicHalfPi qBits gridBits m : ℝ) / (2 : ℝ) ^ qBits) ^ 2 -
        (Real.cos (dyadicHalfPiAngle gridBits m)) ^ 2| ≤ 6 / (2 : ℝ) ^ qBits := by
  set xNum := (m * piApprox (qBits + 2)) / 2 ^ (gridBits + 3)
  set φ := dyadicHalfPiAngle gridBits m
  have h2q : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
  have hpi := abs_piApprox_div_sub_pi_le (qBits + 2)
  have hpi_lt : piApprox (qBits + 2) ≤ 4 * 2 ^ (qBits + 2) := piApprox_le_four_mul _ (by omega)
  have hxNum_le : xNum ≤ 8 * 2 ^ qBits := by
    refine Nat.div_le_of_le_mul ?_
    calc
      m * piApprox (qBits + 2) ≤ 2 ^ gridBits * (4 * 2 ^ (qBits + 2)) :=
        Nat.mul_le_mul hm hpi_lt
      _ = 2 ^ (gridBits + 3) * (2 * 2 ^ qBits) := by
        rw [pow_add 2 qBits 2, pow_add 2 gridBits 3]
        ring
      _ ≤ 2 ^ (gridBits + 3) * (8 * 2 ^ qBits) := Nat.mul_le_mul_left _ (by omega)
  have hx_err : |(xNum : ℝ) / (2 : ℝ) ^ qBits - φ| ≤ (9 / 8 : ℝ) / (2 : ℝ) ^ qBits := by
    have hdiv := cast_div_bounds (m * piApprox (qBits + 2)) (2 ^ (gridBits + 3))
    set Q : ℝ := ((m * piApprox (qBits + 2) : ℕ) : ℝ) / ((2 ^ (gridBits + 3) : ℕ) : ℝ)
    have h1 : |(xNum : ℝ) / (2 : ℝ) ^ qBits - Q / (2 : ℝ) ^ qBits| ≤ 1 / (2 : ℝ) ^ qBits := by
      rw [← sub_div, abs_div, abs_of_pos h2q]
      refine div_le_div_of_nonneg_right ?_ h2q.le
      rw [abs_le]
      constructor <;> linarith [hdiv.1, hdiv.2]
    have hQ : Q / (2 : ℝ) ^ qBits =
        ((m : ℝ) / (2 : ℝ) ^ (gridBits + 1)) *
          ((piApprox (qBits + 2) : ℝ) / (2 : ℝ) ^ (qBits + 2)) := by
      dsimp only [Q]
      push_cast
      rw [pow_add 2 gridBits 3, pow_add 2 gridBits 1, pow_add 2 qBits 2]
      field_simp
    have h2 : |Q / (2 : ℝ) ^ qBits - φ| ≤ (1 / 8 : ℝ) / (2 : ℝ) ^ qBits := by
      rw [hQ, show φ = ((m : ℝ) / (2 : ℝ) ^ (gridBits + 1)) * Real.pi by
        dsimp only [φ, dyadicHalfPiAngle]
        ring, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have hm_div : (m : ℝ) / (2 : ℝ) ^ (gridBits + 1) ≤ 1 / 2 := by
        rw [pow_succ, ← div_div, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
      have hpi' : |(piApprox (qBits + 2) : ℝ) / (2 : ℝ) ^ (qBits + 2) - Real.pi| ≤
          (1 / 4 : ℝ) / (2 : ℝ) ^ qBits := by
        refine hpi.trans_eq ?_
        rw [zpow_neg, zpow_natCast, pow_add]
        field_simp
        norm_num
      exact (mul_le_mul hm_div hpi' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hcos_raw : |(fixedCos qBits xNum : ℝ) / (2 : ℝ) ^ qBits - Real.cos φ| ≤
      3 / (2 : ℝ) ^ qBits := by
    have hfc := abs_fixedCos_div_sub_cos_le qBits xNum hxNum_le
    rw [zpow_neg, zpow_natCast, ← one_div] at hfc
    have htri := (abs_sub_le _ (Real.cos ((xNum : ℝ) / (2 : ℝ) ^ qBits)) _).trans
      (add_le_add hfc ((Real.abs_cos_sub_cos_le _ _).trans hx_err))
    have hsum : (1 : ℝ) / (2 : ℝ) ^ qBits + (9 / 8 : ℝ) / (2 : ℝ) ^ qBits ≤
        3 / (2 : ℝ) ^ qBits := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) h2q.le
    linarith
  have hφ_mem := dyadicHalfPiAngle_mem_Icc hm
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ_mem.1], hφ_mem.2⟩
  set c := cosDyadicHalfPi qBits gridBits m
  have hc_clamp : (c : ℝ) / (2 : ℝ) ^ qBits =
      max 0 (min 1 ((fixedCos qBits xNum : ℝ) / (2 : ℝ) ^ qBits)) := by
    have htoNat : ((fixedCos qBits xNum).toNat : ℝ) = max 0 (fixedCos qBits xNum : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_toNat, Int.cast_max, Int.cast_zero, max_comm]
    dsimp only [c, cosDyadicHalfPi]
    rw [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat, htoNat, ← min_div_div_right h2q.le,
      div_self h2q.ne', ← max_div_div_right h2q.le, zero_div, min_max_distrib_left,
      min_eq_right zero_le_one]
  have hc_err : |(c : ℝ) / (2 : ℝ) ^ qBits - Real.cos φ| ≤ 3 / (2 : ℝ) ^ qBits := by
    rw [hc_clamp]
    exact (abs_clamp_sub_le hcos_nn (Real.cos_le_one φ)).trans hcos_raw
  have hc_le1 : (c : ℝ) / (2 : ℝ) ^ qBits ≤ 1 :=
    (div_le_one h2q).mpr (by exact_mod_cast cosDyadicHalfPi_le qBits gridBits m)
  rw [show ((c : ℝ) / (2 : ℝ) ^ qBits) ^ 2 - (Real.cos φ) ^ 2 =
      ((c : ℝ) / (2 : ℝ) ^ qBits - Real.cos φ) * ((c : ℝ) / (2 : ℝ) ^ qBits + Real.cos φ) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (by positivity) hcos_nn)]
  have hsum2 : (c : ℝ) / (2 : ℝ) ^ qBits + Real.cos φ ≤ 2 := by linarith [Real.cos_le_one φ]
  exact (mul_le_mul hc_err hsum2 (by positivity) (by positivity)).trans_eq (by ring)

/-- Parameters for the binary-search `arccos(√(num / den))` loop. -/
private structure ArccosParam where
  /-- Cosine evaluation precision `2 * prec + 9` (unary). -/
  qBits : ℕ
  /-- Grid exponent `prec + 1` (unary). -/
  gridBits : ℕ
  /-- Rational ratio numerator `num`. -/
  num : ℕ
  /-- Rational ratio denominator `den`. -/
  den : ℕ
  /-- Squared cosine scale `(2 ^ qBits) ^ 2`. -/
  scaleSq : ℕ

/-- Framing encoding of `ArccosParam` with unary precisions and binary ratio operands. -/
private enc_structure encArccosParam : ArccosParam where
  qBits : encUnary, gridBits : encUnary, num : encNat, den : encNat, scaleSq : encNat

/-- Binary search bracket `[lo, hi]` on `[0, 2 ^ gridBits]`. -/
private structure ArccosState where
  /-- Lower grid endpoint `lo`. -/
  lo : ℕ
  /-- Upper grid endpoint `hi`. -/
  hi : ℕ

/-- Binary encoding of `ArccosState`. -/
private enc_structure encArccosState : ArccosState where
  lo : encNat, hi : encNat

private def arccosStep (par : ArccosParam) (st : ArccosState) : ArccosState :=
  let mid := (st.lo + st.hi) / 2
  let c := cosDyadicHalfPi par.qBits par.gridBits mid
  if par.num * par.scaleSq ≤ c * c * par.den then ⟨mid, st.hi⟩ else ⟨st.lo, mid⟩

/-- Binary-search fixed-point evaluator for `arccos(√(num / den))` on `[0, π / 2]`.
Outputs `m ≤ 2 ^ prec` representing the dyadic angle `m * π / 2 ^ (prec + 1)`, without computing
any square root. -/
def fixedArccosSqrt (prec num den : ℕ) : ℕ :=
  let gridBits := prec + 1
  let qBits := 2 * prec + 9
  let S := 2 ^ qBits
  let st := (arccosStep ⟨qBits, gridBits, num, den, S * S⟩)^[gridBits] ⟨0, 2 ^ gridBits⟩
  (st.lo + 1) / 2

private theorem arccosStep_bracket (par : ArccosParam) (i : ℕ) (hi : i ≤ par.gridBits) :
    let st := (arccosStep par)^[i] ⟨0, 2 ^ par.gridBits⟩
    st.hi = st.lo + 2 ^ (par.gridBits - i) ∧ st.hi ≤ 2 ^ par.gridBits := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hdiff, hhi⟩ := ih (by omega)
    set st := (arccosStep par)^[i] ⟨0, 2 ^ par.gridBits⟩ with hst_def
    have hpow : 2 ^ (par.gridBits - i) = 2 * 2 ^ (par.gridBits - (i + 1)) := by
      conv_lhs => rw [show par.gridBits - i = (par.gridBits - (i + 1)) + 1 by omega]
      rw [pow_succ']
    have hmid : (st.lo + st.hi) / 2 = st.lo + 2 ^ (par.gridBits - (i + 1)) := by
      rw [hdiff, hpow]
      omega
    dsimp only
    rw [Function.iterate_succ_apply', ← hst_def]
    dsimp only [arccosStep]
    rw [hmid]
    split_ifs <;> dsimp only <;> omega

/-- `fixedArccosSqrt prec num den` stays in `[0, 2 ^ prec]`. -/
theorem fixedArccosSqrt_le (prec num den : ℕ) : fixedArccosSqrt prec num den ≤ 2 ^ prec := by
  unfold fixedArccosSqrt
  dsimp only
  set par : ArccosParam :=
    ⟨2 * prec + 9, prec + 1, num, den, 2 ^ (2 * prec + 9) * 2 ^ (2 * prec + 9)⟩
  have hbr := arccosStep_bracket par (prec + 1) le_rfl
  dsimp only at hbr
  have h2p : 2 ^ (prec + 1) = 2 * 2 ^ prec := pow_succ' 2 prec
  have hpar_g : par.gridBits = prec + 1 := rfl
  rw [hpar_g, Nat.sub_self, pow_zero] at hbr
  omega

private theorem arccosStep_invariant (prec num den : ℕ) (hden : 0 < den) (hle : num ≤ den)
    (i : ℕ) (hi : i ≤ prec + 1) :
    let par : ArccosParam :=
      ⟨2 * prec + 9, prec + 1, num, den, 2 ^ (2 * prec + 9) * 2 ^ (2 * prec + 9)⟩
    let st := (arccosStep par)^[i] ⟨0, 2 ^ (prec + 1)⟩
    (num : ℝ) / (den : ℝ) - 6 / (2 : ℝ) ^ (2 * prec + 9) ≤
        (Real.cos (dyadicHalfPiAngle (prec + 1) st.lo)) ^ 2 ∧
      (Real.cos (dyadicHalfPiAngle (prec + 1) st.hi)) ^ 2 ≤
        (num : ℝ) / (den : ℝ) + 6 / (2 : ℝ) ^ (2 * prec + 9) := by
  set gridBits := prec + 1
  set qBits := 2 * prec + 9
  set S := 2 ^ qBits
  set par : ArccosParam := ⟨qBits, gridBits, num, den, S * S⟩
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hη_nn : (0 : ℝ) ≤ 6 / (2 : ℝ) ^ qBits := by positivity
  have hp0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  have hp1 : (num : ℝ) / (den : ℝ) ≤ 1 := (div_le_one hden_pos).mpr (by exact_mod_cast hle)
  induction i with
  | zero =>
    dsimp only
    rw [Function.iterate_zero, id_eq]
    have h0 : dyadicHalfPiAngle gridBits 0 = 0 := by simp [dyadicHalfPiAngle]
    have h1 : dyadicHalfPiAngle gridBits (2 ^ gridBits) = Real.pi / 2 := by
      unfold dyadicHalfPiAngle
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) gridBits,
        mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ gridBits ≠ 0)]
    rw [h0, h1, Real.cos_zero, Real.cos_pi_div_two]
    constructor <;> linarith
  | succ i ih =>
    obtain ⟨hlo_ih, hhi_ih⟩ := ih (by omega)
    have hbr := arccosStep_bracket par i (by change i ≤ gridBits; omega)
    set st := (arccosStep par)^[i] ⟨0, 2 ^ gridBits⟩ with hst_def
    have hbr' : st.hi = st.lo + 2 ^ (gridBits - i) ∧ st.hi ≤ 2 ^ gridBits := hbr
    have hlo_le : st.lo ≤ st.hi := by rw [hbr'.1]; exact Nat.le_add_right _ _
    have hhi_le : st.hi ≤ 2 ^ gridBits := hbr'.2
    set mid := (st.lo + st.hi) / 2
    have hmid_le : mid ≤ 2 ^ gridBits := by dsimp only [mid]; omega
    have hcos_sq := abs_cosDyadicHalfPi_sq_sub_le qBits gridBits mid hmid_le
    set c := cosDyadicHalfPi qBits gridBits mid
    have hSpos : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
    dsimp only
    rw [Function.iterate_succ_apply', ← hst_def]
    dsimp only [arccosStep]
    split_ifs with hcmp
    · refine ⟨?_, hhi_ih⟩
      have hcmp_r : (num : ℝ) * ((2 : ℝ) ^ qBits) ^ 2 ≤ (c : ℝ) ^ 2 * (den : ℝ) := by
        have : ((num * (S * S) : ℕ) : ℝ) ≤ ((c * c * den : ℕ) : ℝ) := by exact_mod_cast hcmp
        simpa only [S, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq] using this
      have hp_le : (num : ℝ) / (den : ℝ) ≤ ((c : ℝ) / (2 : ℝ) ^ qBits) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hden_pos (pow_pos hSpos 2)]
        exact hcmp_r
      linarith [(abs_le.mp hcos_sq).2]
    · refine ⟨hlo_ih, ?_⟩
      have hlt_r : (c : ℝ) ^ 2 * (den : ℝ) < (num : ℝ) * ((2 : ℝ) ^ qBits) ^ 2 := by
        have : ((c * c * den : ℕ) : ℝ) < ((num * (S * S) : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_of_not_ge hcmp
        simpa only [S, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq] using this
      have hc_lt : ((c : ℝ) / (2 : ℝ) ^ qBits) ^ 2 < (num : ℝ) / (den : ℝ) := by
        rw [div_pow, div_lt_div_iff₀ (pow_pos hSpos 2) hden_pos]
        exact hlt_r
      linarith [(abs_le.mp hcos_sq).1]

private theorem abs_sub_le_sqrt_abs_sq_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha hb), sq_abs]
  have h1 : |a - b| ≤ a + b := by rw [abs_le]; constructor <;> linarith
  have h2 : (a - b) ^ 2 = |a - b| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (a - b)]

private theorem abs_cos_sin_of_neighbor {φ ψ p η step : ℝ}
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdist : |φ - ψ| ≤ step) (herr : |(Real.cos ψ) ^ 2 - p| ≤ η) :
    |Real.cos φ - Real.sqrt p| ≤ step + Real.sqrt η ∧
      |Real.sin φ - Real.sqrt (1 - p)| ≤ step + Real.sqrt η := by
  have hcos0 : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1⟩
  have hsin0 : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
  have hc : |Real.cos ψ - Real.sqrt p| ≤ Real.sqrt η := calc
    |Real.cos ψ - Real.sqrt p| ≤ Real.sqrt |(Real.cos ψ) ^ 2 - (Real.sqrt p) ^ 2| :=
      abs_sub_le_sqrt_abs_sq_sub_sq hcos0 (Real.sqrt_nonneg p)
    _ = Real.sqrt |(Real.cos ψ) ^ 2 - p| := by rw [Real.sq_sqrt hp0]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt herr
  have hsin_sq : (Real.sin ψ) ^ 2 - (1 - p) = -((Real.cos ψ) ^ 2 - p) := by
    linarith [Real.sin_sq_add_cos_sq ψ]
  have hs : |Real.sin ψ - Real.sqrt (1 - p)| ≤ Real.sqrt η := calc
    |Real.sin ψ - Real.sqrt (1 - p)| ≤
        Real.sqrt |(Real.sin ψ) ^ 2 - (Real.sqrt (1 - p)) ^ 2| :=
      abs_sub_le_sqrt_abs_sq_sub_sq hsin0 (Real.sqrt_nonneg _)
    _ = Real.sqrt |(Real.cos ψ) ^ 2 - p| := by rw [Real.sq_sqrt (by linarith), hsin_sq, abs_neg]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt herr
  refine ⟨?_, ?_⟩
  · exact (abs_sub_le _ (Real.cos ψ) _).trans
      (add_le_add ((Real.abs_cos_sub_cos_le φ ψ).trans hdist) hc)
  · exact (abs_sub_le _ (Real.sin ψ) _).trans
      (add_le_add ((Real.abs_sin_sub_sin_le φ ψ).trans hdist) hs)

/-- Amplitude accuracy certificate for `fixedArccosSqrt`: for `0 < den` and `num ≤ den`, the
dyadic angle `φ = dyadicHalfPiAngle prec (fixedArccosSqrt prec num den)` approximates both
`√(num / den)` via `cos φ` and `√(1 - num / den)` via `sin φ` within `2 ^ (-prec)`. -/
theorem fixedArccosSqrt_spec (prec num den : ℕ) (hden : 0 < den) (hle : num ≤ den) :
    let φ := dyadicHalfPiAngle prec (fixedArccosSqrt prec num den)
    let p : ℝ := (num : ℝ) / (den : ℝ)
    |Real.cos φ - Real.sqrt p| ≤ (2 : ℝ) ^ (-(prec : ℤ)) ∧
      |Real.sin φ - Real.sqrt (1 - p)| ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by
  set par : ArccosParam :=
    ⟨2 * prec + 9, prec + 1, num, den, 2 ^ (2 * prec + 9) * 2 ^ (2 * prec + 9)⟩
  set st := (arccosStep par)^[prec + 1] ⟨0, 2 ^ (prec + 1)⟩
  set p : ℝ := (num : ℝ) / (den : ℝ)
  set η : ℝ := 6 / (2 : ℝ) ^ (2 * prec + 9)
  set φ_lo := dyadicHalfPiAngle (prec + 1) st.lo
  set φ_hi := dyadicHalfPiAngle (prec + 1) st.hi
  set φ := dyadicHalfPiAngle prec ((st.lo + 1) / 2)
  have hbr : st.hi = st.lo + 1 ∧ st.hi ≤ 2 ^ (prec + 1) := by
    have h := arccosStep_bracket par (prec + 1) le_rfl
    change st.hi = st.lo + 2 ^ (prec + 1 - (prec + 1)) ∧ st.hi ≤ 2 ^ (prec + 1) at h
    rwa [Nat.sub_self, pow_zero] at h
  obtain ⟨hinv_lo, hinv_hi⟩ := arccosStep_invariant prec num den hden hle (prec + 1) le_rfl
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hden)).mpr (by exact_mod_cast hle)
  have hlo_mem := dyadicHalfPiAngle_mem_Icc (by omega : st.lo ≤ 2 ^ (prec + 1))
  have hhi_mem := dyadicHalfPiAngle_mem_Icc hbr.2
  have hstep : φ_hi - φ_lo = Real.pi / (2 : ℝ) ^ (prec + 2) := by
    dsimp only [φ_hi, φ_lo, dyadicHalfPiAngle]
    rw [hbr.1, Nat.cast_add, Nat.cast_one]
    ring
  have hstep0 : 0 ≤ φ_hi - φ_lo := hstep ▸ by positivity
  have hstep_le : φ_hi - φ_lo ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    rw [hstep, zpow_neg, zpow_natCast, pow_add, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : Real.pi ≤ 3.5 := Real.pi_lt_d2.le.trans (by norm_num)
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ prec by positivity, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  have hsqrtη_le : Real.sqrt η ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    dsimp only [η]
    rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm prec 2, pow_add,
      show (1 / 8 : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * prec))⁻¹ = (1 / 64 : ℝ) / (2 : ℝ) ^ (2 * prec) by
        ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * prec) by positivity,
      show (2 : ℝ) ^ (9 : ℕ) = 512 by norm_num]
  have hm_eq : φ = φ_lo ∨ φ = φ_hi := by
    have hrew : φ = dyadicHalfPiAngle (prec + 1) (2 * ((st.lo + 1) / 2)) := by
      dsimp only [φ, dyadicHalfPiAngle]
      rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      ring
    have h2m : 2 * ((st.lo + 1) / 2) = st.lo ∨ 2 * ((st.lo + 1) / 2) = st.hi := by omega
    rcases h2m with h | h
    · exact Or.inl (by rw [hrew, h])
    · exact Or.inr (by rw [hrew, h])
  have hdist : |φ - φ_lo| ≤ φ_hi - φ_lo ∧ |φ - φ_hi| ≤ φ_hi - φ_lo := by
    rcases hm_eq with h | h <;> rw [h]
    · exact ⟨by simpa only [sub_self, abs_zero] using hstep0,
        by rw [abs_sub_comm, abs_of_nonneg hstep0]⟩
    · exact ⟨by rw [abs_of_nonneg hstep0], by simpa only [sub_self, abs_zero] using hstep0⟩
  change |Real.cos φ - Real.sqrt p| ≤ (2 : ℝ) ^ (-(prec : ℤ)) ∧
    |Real.sin φ - Real.sqrt (1 - p)| ≤ (2 : ℝ) ^ (-(prec : ℤ))
  by_cases h1 : (Real.cos φ_lo) ^ 2 ≤ p
  · obtain ⟨hc, hs⟩ := abs_cos_sin_of_neighbor (η := η) hlo_mem.1 hlo_mem.2 hp0 hp1 hdist.1
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact ⟨by linarith, by linarith⟩
  · by_cases h2 : p ≤ (Real.cos φ_hi) ^ 2
    · obtain ⟨hc, hs⟩ := abs_cos_sin_of_neighbor (η := η) hhi_mem.1 hhi_mem.2 hp0 hp1 hdist.2
        (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact ⟨by linarith, by linarith⟩
    · have hcos_lo0 : 0 ≤ Real.cos φ_lo :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hlo_mem.1], hlo_mem.2⟩
      have hsin_hi0 : 0 ≤ Real.sin φ_hi :=
        Real.sin_nonneg_of_nonneg_of_le_pi hhi_mem.1 (by linarith [Real.pi_pos, hhi_mem.2])
      have hc_lo : Real.sqrt p ≤ Real.cos φ_lo := Real.sqrt_le_iff.mpr ⟨hcos_lo0, le_of_not_ge h1⟩
      have hc_hi : Real.cos φ_hi ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (le_of_not_ge h2)
      have hs_lo : Real.sin φ_lo ≤ Real.sqrt (1 - p) :=
        Real.le_sqrt_of_sq_le (by linarith [Real.sin_sq_add_cos_sq φ_lo, not_le.mp h1])
      have hs_hi : Real.sqrt (1 - p) ≤ Real.sin φ_hi :=
        Real.sqrt_le_iff.mpr ⟨hsin_hi0, by linarith [Real.sin_sq_add_cos_sq φ_hi, not_le.mp h2]⟩
      have hcos_span : Real.cos φ_lo - Real.cos φ_hi ≤ φ_hi - φ_lo :=
        (le_abs_self _).trans ((Real.abs_cos_sub_cos_le φ_lo φ_hi).trans_eq
          (by rw [abs_sub_comm, abs_of_nonneg hstep0]))
      have hsin_span : Real.sin φ_hi - Real.sin φ_lo ≤ φ_hi - φ_lo :=
        (le_abs_self _).trans ((Real.abs_sin_sub_sin_le φ_hi φ_lo).trans_eq (abs_of_nonneg hstep0))
      have hcos_mem : Real.cos φ_hi ≤ Real.cos φ ∧ Real.cos φ ≤ Real.cos φ_lo := by
        rcases hm_eq with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
      have hsin_mem : Real.sin φ_lo ≤ Real.sin φ ∧ Real.sin φ ≤ Real.sin φ_hi := by
        rcases hm_eq with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
      have hpow0 : (0 : ℝ) < (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

@[local fun_prop]
private theorem computableInPolyTime_cosDyadicHalfPi :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => cosDyadicHalfPi p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encNat) encNat := by
  have := binary_two_pow
  polytime [cosDyadicHalfPi]

/-- `fixedArccosSqrt` is computable in polynomial time in unary `prec` and binary `num, den`. -/
@[fun_prop]
theorem computableInPolyTime_fixedArccosSqrt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => fixedArccosSqrt p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encNat) encNat := by
  have := binary_two_pow
  let mkPar : (ℕ × ℕ) × ℕ → ArccosParam := fun p =>
    ⟨2 * p.1.1 + 9, p.1.1 + 1, p.1.2, p.2, 2 ^ (2 * p.1.1 + 9) * 2 ^ (2 * p.1.1 + 9)⟩
  have hstep : ComputableInPolyTime (fun q : ArccosParam × ArccosState => arccosStep q.1 q.2)
      (encProd encArccosParam encArccosState) encArccosState := by
    have hf := fst encArccosParam encArccosState
    have hs := snd encArccosParam encArccosState
    have hmid : ComputableInPolyTime (fun q : ArccosParam × ArccosState => (q.2.lo + q.2.hi) / 2)
        (encProd encArccosParam encArccosState) encNat := by polytime
    have hc : ComputableInPolyTime
        (fun q : ArccosParam × ArccosState =>
          cosDyadicHalfPi q.1.qBits q.1.gridBits ((q.2.lo + q.2.hi) / 2))
        (encProd encArccosParam encArccosState) encNat :=
      computableInPolyTime_cosDyadicHalfPi.comp
        (((encArccosParam_qBits_polyTime hf).prod (encArccosParam_gridBits_polyTime hf)).prod hmid)
    have hcond : ComputableInPolyTime
        (fun q : ArccosParam × ArccosState =>
          decide (q.1.num * q.1.scaleSq ≤
            cosDyadicHalfPi q.1.qBits q.1.gridBits ((q.2.lo + q.2.hi) / 2) *
            cosDyadicHalfPi q.1.qBits q.1.gridBits ((q.2.lo + q.2.hi) / 2) * q.1.den))
        (encProd encArccosParam encArccosState) encBool :=
      binary_le'
        (binary_mul' (encArccosParam_num_polyTime hf) (encArccosParam_scaleSq_polyTime hf))
        (binary_mul' (binary_mul' hc hc) (encArccosParam_den_polyTime hf))
    exact ite_decide hcond
      (encArccosState_mk_polyTime hmid (encArccosState_hi_polyTime hs))
      (encArccosState_mk_polyTime (encArccosState_lo_polyTime hs) hmid)
  have hiter := iterateWith
    (encIn := encProd (encProd encUnary encNat) encNat)
    (encPar := encArccosParam) (encState := encArccosState)
    (par := mkPar) (count := fun p : (ℕ × ℕ) × ℕ => p.1.1 + 1)
    (init := fun p : (ℕ × ℕ) × ℕ => (⟨0, 2 ^ (p.1.1 + 1)⟩ : ArccosState))
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p => 8 * (encProd (encProd encUnary encNat) encNat p).length + 20)
    (by growth_poly)
    (fun p i hi => by
      have hbr := arccosStep_bracket (mkPar p) i hi
      set st := (arccosStep (mkPar p))^[i] ⟨0, 2 ^ (p.1.1 + 1)⟩
      have hbr' : st.hi = st.lo + 2 ^ (p.1.1 + 1 - i) ∧ st.hi ≤ 2 ^ (p.1.1 + 1) := hbr
      have hlo_le : st.lo ≤ 2 ^ (p.1.1 + 1) := (Nat.le_add_right _ _).trans (hbr'.1 ▸ hbr'.2)
      have hlo_lt : st.lo < 2 ^ (p.1.1 + 2) :=
        lt_of_le_of_lt hlo_le (Nat.pow_lt_pow_succ one_lt_two)
      have hhi_lt : st.hi < 2 ^ (p.1.1 + 2) :=
        lt_of_le_of_lt hbr'.2 (Nat.pow_lt_pow_succ one_lt_two)
      have hl1 := length_encNat_le_of_lt_two_pow hlo_lt
      have hl2 := length_encNat_le_of_lt_two_pow hhi_lt
      simp only [encArccosState_apply, length_encProd, encUnary_apply, List.length_replicate]
        at hl1 hl2 ⊢
      omega)
  have hlo := encArccosState_lo_polyTime hiter
  unfold fixedArccosSqrt
  exact binary_div' (binary_add' hlo (const 1)) (const 2)

/-! ### 3. Unimodal midpoint quadrature and elementary 1-D Gaussian tail bounds -/

private theorem sum_range_le_sum_shifted {f : ℝ → ℝ} (hmono : Monotone f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {u v : ℕ → ℝ} {M S : ℕ} (huv : ∀ j, u j ≤ v (j + S)) :
    ∑ j ∈ Finset.range M, f (u j) ≤ ∑ j ∈ Finset.range M, f (v j) + (S : ℝ) := by
  by_cases hSM : S ≤ M
  · conv_lhs => rw [show M = (M - S) + S from (Nat.sub_add_cancel hSM).symm, Finset.sum_range_add]
    have hhead : ∑ j ∈ Finset.range (M - S), f (u j) ≤ ∑ j ∈ Finset.range M, f (v j) := calc
      ∑ j ∈ Finset.range (M - S), f (u j) ≤
          ∑ j ∈ Finset.range (M - S), f (v (j + S)) :=
        Finset.sum_le_sum fun j _ => hmono (huv j)
      _ = ∑ j ∈ Finset.range (M - S), f (v (S + j)) :=
        Finset.sum_congr rfl fun j _ => by rw [add_comm]
      _ ≤ ∑ j ∈ Finset.range S, f (v j) + ∑ j ∈ Finset.range (M - S), f (v (S + j)) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hf0 _)
      _ = ∑ j ∈ Finset.range (S + (M - S)), f (v j) := (Finset.sum_range_add _ S (M - S)).symm
      _ = ∑ j ∈ Finset.range M, f (v j) := by rw [Nat.add_sub_cancel' hSM]
    have htail : ∑ j ∈ Finset.range S, f (u (M - S + j)) ≤ (S : ℝ) := calc
      ∑ j ∈ Finset.range S, f (u (M - S + j)) ≤ ∑ _j ∈ Finset.range S, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hf1 _
      _ = (S : ℝ) := by simp
    linarith
  · have hMle : (M : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_of_not_ge hSM
    have h1 : ∑ j ∈ Finset.range M, f (u j) ≤ (M : ℝ) := calc
      ∑ j ∈ Finset.range M, f (u j) ≤ ∑ _j ∈ Finset.range M, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => hf1 _
      _ = (M : ℝ) := by simp
    have h2 : 0 ≤ ∑ j ∈ Finset.range M, f (v j) := Finset.sum_nonneg fun j _ => hf0 _
    linarith

private theorem abs_discrete_sub_midpoint_le_of_monotone {f : ℝ → ℝ}
    (hmono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (a : ℤ) (L N : ℕ) (hL : 0 < L) (hN : 0 < N) :
    |(N : ℝ) * (∑ k ∈ Finset.range L, f ((a : ℝ) + (k : ℝ))) -
        (L : ℝ) * (∑ i ∈ Finset.range N,
          f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)))| ≤
      (L : ℝ) + (N : ℝ) := by
  let p : ℕ → ℝ := fun j => (a : ℝ) + ((j / N : ℕ) : ℝ)
  let q : ℕ → ℝ := fun j =>
    (a : ℝ) + ((2 * (j / L) + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)
  have hsum_p : ∑ j ∈ Finset.range (L * N), f (p j) =
      (N : ℝ) * ∑ k ∈ Finset.range L, f ((a : ℝ) + (k : ℝ)) := by
    rw [mul_comm L N]
    simpa only [p, nsmul_eq_mul] using
      Finset.sum_range_mul_div (fun k => f ((a : ℝ) + (k : ℝ))) L N
  have hsum_q : ∑ j ∈ Finset.range (L * N), f (q j) =
      (L : ℝ) * ∑ i ∈ Finset.range N,
        f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)) := by
    simpa only [q, nsmul_eq_mul] using
      Finset.sum_range_mul_div (fun i =>
        f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ))) N L
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpq (j : ℕ) : p j ≤ q (j + (L + N)) := by
    dsimp only [p, q]
    have h1 : ((j / N : ℕ) : ℝ) ≤ (j : ℝ) / (N : ℝ) := Nat.cast_div_le
    have h2 := (cast_div_bounds (j + (L + N)) L).2
    have hden : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hden]
    have hmul : (j : ℝ) / (N : ℝ) ≤
        ((2 * ((j + (L + N)) / L : ℕ) + 1 : ℕ) : ℝ) * (L : ℝ) / (2 * (N : ℝ)) := by
      rw [div_le_div_iff₀ hNpos (by positivity)]
      push_cast at h2 ⊢
      have h2' : (j : ℝ) + (L : ℝ) + (N : ℝ) <
          (((j + (L + N)) / L : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) := by
        linarith [(div_lt_iff₀ hLpos).mp h2]
      nlinarith
    linarith
  have hqp (j : ℕ) : q j ≤ p (j + (L + N)) := by
    dsimp only [p, q]
    have h1 : ((j / L : ℕ) : ℝ) ≤ (j : ℝ) / (L : ℝ) := Nat.cast_div_le
    have h2 := (cast_div_bounds (j + (L + N)) N).2
    have hden : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hden]
    have hmul : ((2 * (j / L : ℕ) + 1 : ℕ) : ℝ) * (L : ℝ) / (2 * (N : ℝ)) ≤
        (((j + (L + N)) / N : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      push_cast at h2 ⊢
      have h1' : ((j / L : ℕ) : ℝ) * (L : ℝ) ≤ (j : ℝ) := (le_div_iff₀ hLpos).mp h1
      have h2' : (j : ℝ) + (L : ℝ) + (N : ℝ) <
          (((j + (L + N)) / N : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) := by
        linarith [(div_lt_iff₀ hNpos).mp h2]
      nlinarith
    linarith
  have hA := sum_range_le_sum_shifted hmono hf0 hf1 (M := L * N) hpq
  have hB := sum_range_le_sum_shifted hmono hf0 hf1 (M := L * N) hqp
  rw [Nat.cast_add] at hA hB
  rw [← hsum_p, ← hsum_q, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem abs_discrete_sub_midpoint_le_of_antitone {f : ℝ → ℝ}
    (hanti : Antitone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (a : ℤ) (L N : ℕ) (hL : 0 < L) (hN : 0 < N) :
    |(N : ℝ) * (∑ k ∈ Finset.range L, f ((a : ℝ) + (k : ℝ))) -
        (L : ℝ) * (∑ i ∈ Finset.range N,
          f ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)))| ≤
      (L : ℝ) + (N : ℝ) := by
  have h := abs_discrete_sub_midpoint_le_of_monotone (f := fun x => 1 - f x)
    (fun x y hxy => by linarith [hanti hxy])
    (fun x => by linarith [hf1 x]) (fun x => by linarith [hf0 x]) a L N hL hN
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, show ∀ x y : ℝ, (N : ℝ) * ((L : ℝ) - x) - (L : ℝ) * ((N : ℝ) - y) =
      -((N : ℝ) * x - (L : ℝ) * y) by intros; ring, abs_neg] using h

/-- Exact discrete Gaussian mass `∑_{z ∈ [a, b)} exp(-π z² / sSq)` on an integer interval. -/
@[expose] noncomputable def exactGaussianIntervalMass (sSq : ℝ) (a b : ℤ) : ℝ :=
  ∑ z ∈ Finset.Ico a b, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)

/-- `exactGaussianIntervalMass` is always nonnegative. -/
theorem exactGaussianIntervalMass_nonneg (sSq : ℝ) (a b : ℤ) :
    0 ≤ exactGaussianIntervalMass sSq a b :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- `exactGaussianIntervalMass` is strictly positive on every nonempty interval `a < b`. -/
theorem exactGaussianIntervalMass_pos (sSq : ℝ) {a b : ℤ} (hab : a < b) :
    0 < exactGaussianIntervalMass sSq a b :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩

/-- On a singleton interval `[a, a + 1)`, `exactGaussianIntervalMass` evaluates to the Gaussian
weight at `a`. -/
theorem exactGaussianIntervalMass_singleton (sSq : ℝ) (a : ℤ) :
    exactGaussianIntervalMass sSq a (a + 1) = Real.exp (-Real.pi * (a : ℝ) ^ 2 / sSq) := by
  unfold exactGaussianIntervalMass
  have hIco : Finset.Ico a (a + 1) = {a} := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hIco, Finset.sum_singleton]

/-- Additivity of `exactGaussianIntervalMass` across consecutive intervals `[a, mid) ∪ [mid, b)`. -/
theorem exactGaussianIntervalMass_add (sSq : ℝ) {a mid b : ℤ} (ham : a ≤ mid) (hmb : mid ≤ b) :
    exactGaussianIntervalMass sSq a mid + exactGaussianIntervalMass sSq mid b =
      exactGaussianIntervalMass sSq a b := by
  unfold exactGaussianIntervalMass
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a mid b),
    Finset.Ico_union_Ico_eq_Ico ham hmb]

private theorem exactGaussianIntervalMass_eq_range (sSq : ℝ) (a : ℤ) (L : ℕ) :
    exactGaussianIntervalMass sSq a (a + (L : ℤ)) =
      ∑ k ∈ Finset.range L, Real.exp (-Real.pi * ((a : ℝ) + (k : ℝ)) ^ 2 / sSq) := by
  unfold exactGaussianIntervalMass
  refine Finset.sum_nbij (fun z => (z - a).toNat) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_Ico] at hz
    rw [Finset.mem_range]
    omega
  · intro z₁ hz₁ z₂ hz₂ h
    rw [Finset.mem_coe, Finset.mem_Ico] at hz₁ hz₂
    dsimp only at h
    omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨a + (k : ℤ), ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_Ico]
    omega
  · intro z hz
    rw [Finset.mem_Ico] at hz
    have hcast : (z : ℝ) = (a : ℝ) + (((z - a).toNat : ℕ) : ℝ) := by
      have : z = a + ((z - a).toNat : ℤ) := by omega
      exact_mod_cast this
    rw [hcast]

/-- Unimodal composite-midpoint quadrature error bound for `exp(-π x² / sSq)` via the
monotone/antitone decomposition `g = g₁ + g₂ - 1` on `ℝ`. -/
private theorem abs_exactGaussianIntervalMass_sub_midpoint_le {sSq : ℝ} (hsSq : 0 < sSq)
    (a : ℤ) (L N : ℕ) (hN : 0 < N) :
    |exactGaussianIntervalMass sSq a (a + (L : ℤ)) -
        ((L : ℝ) / (N : ℝ)) *
          ∑ i ∈ Finset.range N,
            Real.exp (-Real.pi *
              ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)) ^ 2 / sSq)| ≤
      2 * ((L : ℝ) / (N : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [exactGaussianIntervalMass]
  let g : ℝ → ℝ := fun x => Real.exp (-Real.pi * x ^ 2 / sSq)
  let g₁ : ℝ → ℝ := fun x => if x ≤ 0 then g x else 1
  let g₂ : ℝ → ℝ := fun x => g₁ (-x)
  have hg_le1 (x : ℝ) : g x ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg x]) hsSq.le)
  have hg_decomp (x : ℝ) : g x = g₁ x + g₂ x - 1 := by
    dsimp only [g₁, g₂]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [ite_eq_left hlt.le, ite_eq_right (by linarith)]
      ring
    · simp [g]
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left (by linarith), show g (-x) = g x by
        simp only [g, neg_sq]]
      ring
  have hg₁_mono : Monotone g₁ := by
    intro x y hxy
    dsimp only [g₁]
    split_ifs with hx hy hy
    · have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith
      exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hsSq.le)
    · exact hg_le1 x
    · linarith
    · exact le_rfl
  have hg₁_nn (x : ℝ) : 0 ≤ g₁ x := by
    dsimp only [g₁]
    split_ifs <;> linarith [Real.exp_pos (-Real.pi * x ^ 2 / sSq)]
  have hg₁_le1 (x : ℝ) : g₁ x ≤ 1 := by
    dsimp only [g₁]
    split_ifs <;> linarith [hg_le1 x]
  have h1 := abs_discrete_sub_midpoint_le_of_monotone hg₁_mono hg₁_nn hg₁_le1 a L N hL hN
  have h2 := abs_discrete_sub_midpoint_le_of_antitone (fun _ _ hxy => hg₁_mono (neg_le_neg hxy))
    (fun x => hg₁_nn (-x)) (fun x => hg₁_le1 (-x)) a L N hL hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set D : ℝ := ∑ k ∈ Finset.range L, g ((a : ℝ) + (k : ℝ))
  set M : ℝ := ∑ i ∈ Finset.range N,
    g ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ))
  have hcomb : |(N : ℝ) * D - (L : ℝ) * M| ≤ 2 * ((L : ℝ) + (N : ℝ)) := by
    have heq : (N : ℝ) * D - (L : ℝ) * M =
        ((N : ℝ) * (∑ k ∈ Finset.range L, g₁ ((a : ℝ) + (k : ℝ))) -
          (L : ℝ) * (∑ i ∈ Finset.range N,
            g₁ ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)))) +
        ((N : ℝ) * (∑ k ∈ Finset.range L, g₂ ((a : ℝ) + (k : ℝ))) -
          (L : ℝ) * (∑ i ∈ Finset.range N,
            g₂ ((a : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * N : ℕ) : ℝ)))) := by
      dsimp only [D, M]
      simp_rw [hg_decomp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    exact heq ▸ (abs_add_le _ _).trans (by linarith)
  rw [exactGaussianIntervalMass_eq_range]
  change |D - ((L : ℝ) / (N : ℝ)) * M| ≤ 2 * ((L : ℝ) / (N : ℝ) + 1)
  rw [show D - ((L : ℝ) / (N : ℝ)) * M = ((N : ℝ) * D - (L : ℝ) * M) / (N : ℝ) by
      field_simp [hNpos.ne'],
    show 2 * ((L : ℝ) / (N : ℝ) + 1) = (2 * ((L : ℝ) + (N : ℝ))) / (N : ℝ) by
      field_simp [hNpos.ne'],
    abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right hcomb hNpos.le

private theorem sum_gaussianExp_one_side_tail_le {sSq : ℝ} (hsSq : 0 < sSq) {tail R : ℕ}
    (htail : 1 ≤ tail) (hR : (tail : ℝ) * Real.sqrt sSq < (R : ℝ))
    (T : Finset ℤ) (hT : ∀ z ∈ T, R ≤ z.natAbs) (hinj : Set.InjOn Int.natAbs (T : Set ℤ)) :
    ∑ z ∈ T, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
      (1 + Real.sqrt sSq) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := by
  set s := Real.sqrt sSq
  have hs : 0 < s := Real.sqrt_pos.mpr hsSq
  have hs_sq : s ^ 2 = sSq := Real.sq_sqrt hsSq.le
  set u : ℝ := 2 * Real.pi * (tail : ℝ) / s
  have hu : 0 < u := by
    have : (0 : ℝ) < (tail : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  set r : ℝ := Real.exp (-u)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hinv_geom : 1 / (1 - r) ≤ 1 + s := by
    have hr_le : r ≤ 1 / (1 + u) := by
      rw [show r = (Real.exp u)⁻¹ from Real.exp_neg u, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp u])
    have h1 : 1 / (1 - r) ≤ (1 + u) / u := by
      rw [div_le_div_iff₀ (sub_pos.mpr hr1) hu]
      have h1u : 1 - 1 / (1 + u) = u / (1 + u) := by
        field_simp
        ring
      have h1mr : u / (1 + u) ≤ 1 - r := by linarith
      linarith [(div_le_iff₀ (by positivity : 0 < 1 + u)).mp h1mr]
    have h2 : (1 + u) / u ≤ 1 + s := by
      rw [add_div, div_self hu.ne', show 1 / u = s / (2 * Real.pi * (tail : ℝ)) by
        dsimp only [u]
        field_simp]
      have hden : 1 ≤ 2 * Real.pi * (tail : ℝ) := by
        cast_nlinarith only [htail, Real.pi_gt_three]
      linarith [div_le_self hs.le hden]
    exact h1.trans h2
  have hterm_nat (m : ℕ) :
      Real.exp (-Real.pi * ((R + m : ℕ) : ℝ) ^ 2 / sSq) ≤
        Real.exp (-Real.pi * (tail : ℝ) ^ 2) * r ^ m := by
    have hrm : r ^ m = Real.exp (-(m : ℝ) * u) := by
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hrm, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : ((tail : ℝ) * s) ^ 2 + 2 * ((tail : ℝ) * s) * (m : ℝ) ≤ ((R + m : ℕ) : ℝ) ^ 2 := by
      cast_nlinarith [hR, show (0 : ℝ) ≤ (tail : ℝ) * s by positivity]
    dsimp only [u]
    rw [← hs_sq, div_le_iff₀ (pow_pos hs 2)]
    have hrew : (-Real.pi * (tail : ℝ) ^ 2 + -(m : ℝ) * (2 * Real.pi * (tail : ℝ) / s)) * s ^ 2 =
        -Real.pi * (((tail : ℝ) * s) ^ 2 + 2 * ((tail : ℝ) * s) * (m : ℝ)) := by
      field_simp [hs.ne']
      ring
    nlinarith [Real.pi_pos, hrew]
  let M : ℕ := (T.sup Int.natAbs) + 1
  let φ : ℤ → ℕ := fun z => z.natAbs - R
  have hφ_inj : Set.InjOn φ (T : Set ℤ) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := hT z₁ hz₁
    have h2 := hT z₂ hz₂
    exact hinj hz₁ hz₂ (by dsimp only [φ] at hEq; omega)
  have hsub : T.image φ ⊆ Finset.range M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
    rw [Finset.mem_range]
    have hle : z.natAbs ≤ T.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hz
    dsimp only [φ, M]
    omega
  have hEq_img : ∑ z ∈ T, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) =
      ∑ m ∈ T.image φ, Real.exp (-Real.pi * ((R + m : ℕ) : ℝ) ^ 2 / sSq) := by
    rw [Finset.sum_image hφ_inj]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hzR := hT z hz
    have hsq : ((R + φ z : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
      rw [show R + φ z = z.natAbs by dsimp only [φ]; omega,
        ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [hsq]
  have hgeom : ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (sub_pos.mpr hr1).le
  calc
    ∑ z ∈ T, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) =
        ∑ m ∈ T.image φ, Real.exp (-Real.pi * ((R + m : ℕ) : ℝ) ^ 2 / sSq) := hEq_img
    _ ≤ ∑ m ∈ Finset.range M, Real.exp (-Real.pi * ((R + m : ℕ) : ℝ) ^ 2 / sSq) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ ≤ ∑ m ∈ Finset.range M, Real.exp (-Real.pi * (tail : ℝ) ^ 2) * r ^ m :=
        Finset.sum_le_sum fun m _ => hterm_nat m
    _ = Real.exp (-Real.pi * (tail : ℝ) ^ 2) * ∑ m ∈ Finset.range M, r ^ m :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-Real.pi * (tail : ℝ) ^ 2) * (1 + s) :=
        mul_le_mul_of_nonneg_left (hgeom.trans hinv_geom) (Real.exp_pos _).le
    _ = (1 + s) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := mul_comm _ _

/-- Elementary two-sided finite-sum tail bound for `exp(-π z² / sSq)` outside `|z| < R`. -/
private theorem sum_gaussianExp_tail_le {sSq : ℝ} (hsSq : 0 < sSq) {tail R : ℕ}
    (htail : 1 ≤ tail) (hR : (tail : ℝ) * Real.sqrt sSq < (R : ℝ))
    (S : Finset ℤ) (hS : ∀ z ∈ S, (R : ℤ) ≤ |z|) :
    ∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
      2 * (1 + Real.sqrt sSq) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := by
  have hnat (z : ℤ) (hz : z ∈ S) : R ≤ z.natAbs := by
    have h := hS z hz
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hsplit : ∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) =
      (∑ z ∈ S.filter (fun z => 0 ≤ z), Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)) +
      (∑ z ∈ S.filter (fun z => ¬ (0 ≤ z)), Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun z => 0 ≤ z) _).symm
  have h1 := sum_gaussianExp_one_side_tail_le hsSq htail hR (S.filter (fun z => 0 ≤ z))
    (fun z hz => hnat z (Finset.mem_filter.mp hz).1)
    (fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      omega)
  have h2 := sum_gaussianExp_one_side_tail_le hsSq htail hR (S.filter (fun z => ¬ (0 ≤ z)))
    (fun z hz => hnat z (Finset.mem_filter.mp hz).1)
    (fun z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      omega)
  linarith

private theorem abs_ratio_sub_ratio_le {wL wR wLHat wRHat E : ℝ}
    (hW : 0 < wL + wR)
    (hwLHat : 0 ≤ wLHat) (hwRHat : 0 ≤ wRHat) (hWHat : 0 < wLHat + wRHat)
    (hL : |wLHat - wL| ≤ E) (hR : |wRHat - wR| ≤ E) :
    |wLHat / (wLHat + wRHat) - wL / (wL + wR)| ≤ E / (wL + wR) := by
  have hW0 : wL + wR ≠ 0 := hW.ne'
  have hWHat0 : wLHat + wRHat ≠ 0 := hWHat.ne'
  have hident : wLHat / (wLHat + wRHat) - wL / (wL + wR) =
      (wRHat / (wLHat + wRHat)) * ((wLHat - wL) / (wL + wR)) -
      (wLHat / (wLHat + wRHat)) * ((wRHat - wR) / (wL + wR)) := by
    field_simp [hW0, hWHat0]
    ring
  rw [hident]
  have hα0 : 0 ≤ wLHat / (wLHat + wRHat) := div_nonneg hwLHat hWHat.le
  have hβ0 : 0 ≤ wRHat / (wLHat + wRHat) := div_nonneg hwRHat hWHat.le
  have hsum1 : wRHat / (wLHat + wRHat) + wLHat / (wLHat + wRHat) = 1 := by
    rw [← add_div, add_comm, div_self hWHat0]
  calc
    |(wRHat / (wLHat + wRHat)) * ((wLHat - wL) / (wL + wR)) -
        (wLHat / (wLHat + wRHat)) * ((wRHat - wR) / (wL + wR))| ≤
      |(wRHat / (wLHat + wRHat)) * ((wLHat - wL) / (wL + wR))| +
      |(wLHat / (wLHat + wRHat)) * ((wRHat - wR) / (wL + wR))| := abs_sub _ _
    _ = (wRHat / (wLHat + wRHat)) * (|wLHat - wL| / (wL + wR)) +
        (wLHat / (wLHat + wRHat)) * (|wRHat - wR| / (wL + wR)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hα0, abs_div, abs_div, abs_of_pos hW]
    _ ≤ (wRHat / (wLHat + wRHat)) * (E / (wL + wR)) +
        (wLHat / (wLHat + wRHat)) * (E / (wL + wR)) := by gcongr
    _ = (wRHat / (wLHat + wRHat) + wLHat / (wLHat + wRHat)) * (E / (wL + wR)) := by ring
    _ = E / (wL + wR) := by rw [hsum1, one_mul]

/-! ### 4. Fixed-point 1-D Gaussian interval mass and Grover–Rudolph tree angles -/

/-- Left endpoint of `[a, b)` clipped to `[-R, R]`. -/
private def clippedLeft (sSq : ℚ) (tail : ℕ) (a : ℤ) : ℤ :=
  let R := gaussianClipRadius sSq tail
  if a ≤ -(R : ℤ) then -(R : ℤ) else a

/-- Right endpoint of `[a, b)` clipped to `[-R, R]`. -/
private def clippedRight (sSq : ℚ) (tail : ℕ) (b : ℤ) : ℤ :=
  let R := gaussianClipRadius sSq tail
  if b ≤ (R : ℤ) then b else (R : ℤ)

/-- Nonnegative integer length of the clipped interval `[a', b')`. -/
private def clippedLen (sSq : ℚ) (tail : ℕ) (a b : ℤ) : ℕ :=
  (clippedRight sSq tail b - clippedLeft sSq tail a).toNat

/-- Positive quadrature budget `max 1 quadPoints`. -/
private def effQuadPoints (quadPoints : ℕ) : ℕ :=
  if quadPoints = 0 then 1 else quadPoints

/-- Exact-integer-sum branch of `gaussianIntervalMass` at common scale `2 ^ prec * Nq`. -/
private def exactSumBranch (sSq : ℚ) (tail prec Nq L : ℕ) (a' : ℤ) : ℕ :=
  Nq * ((List.range Nq).map fun i =>
    if i < L then evalGaussWeight sSq tail prec ((a' + (i : ℤ) : ℤ) : ℚ) else 0).sum

/-- Composite-midpoint branch of `gaussianIntervalMass` at common scale `2 ^ prec * Nq`. -/
private def midpointSumBranch (sSq : ℚ) (tail prec Nq L : ℕ) (a' : ℤ) : ℕ :=
  L * ((List.range Nq).map fun i =>
    evalGaussWeight sSq tail prec
      ((a' : ℚ) + ((2 * i + 1 : ℕ) : ℚ) * (L : ℚ) / ((2 * Nq : ℕ) : ℚ))).sum

/-- Clipped hybrid exact-sum / composite-midpoint fixed-point evaluator for the centered 1-D
discrete Gaussian mass on `[a, b)`, returned at common scale `2 ^ prec * max 1 quadPoints`. -/
def gaussianIntervalMass (sSq : ℚ) (tail prec quadPoints : ℕ) (a b : ℤ) : ℕ :=
  let a' := clippedLeft sSq tail a
  let L := clippedLen sSq tail a b
  let Nq := effQuadPoints quadPoints
  if L = 0 then 0
  else if L ≤ Nq then exactSumBranch sSq tail prec Nq L a'
  else midpointSumBranch sSq tail prec Nq L a'

private theorem clippedLeft_eq_max (sSq : ℚ) (tail : ℕ) (a : ℤ) :
    clippedLeft sSq tail a = max a (-(gaussianClipRadius sSq tail : ℤ)) := by
  unfold clippedLeft
  dsimp only
  by_cases h : a ≤ -(gaussianClipRadius sSq tail : ℤ)
  · rw [ite_eq_left h, max_eq_right h]
  · rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]

private theorem clippedRight_eq_min (sSq : ℚ) (tail : ℕ) (b : ℤ) :
    clippedRight sSq tail b = min b (gaussianClipRadius sSq tail : ℤ) := by
  unfold clippedRight
  dsimp only
  by_cases h : b ≤ (gaussianClipRadius sSq tail : ℤ)
  · rw [ite_eq_left h, min_eq_left h]
  · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]

section IntervalBranchBounds

private theorem abs_sum_evalGaussWeight_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (hs1 : 1 ≤ Real.sqrt (sSq : ℝ)) (tail prec n : ℕ) (pts : ℕ → ℚ)
    (hpts : ∀ i < n, |(pts i : ℝ)| ≤ (gaussianClipRadius sSq tail : ℝ)) :
    |∑ i ∈ Finset.range n,
        ((evalGaussWeight sSq tail prec (pts i) : ℝ) / (2 : ℝ) ^ prec -
          Real.exp (-Real.pi * (pts i : ℝ) ^ 2 / (sSq : ℝ)))| ≤
      (n : ℝ) / (2 : ℝ) ^ prec := by
  have hR_bound : (gaussianClipRadius sSq tail : ℝ) ≤ ((tail : ℝ) + 3) * Real.sqrt (sSq : ℝ) := by
    linarith [gaussianClipRadius_le sSq hsSq tail]
  calc
    _ ≤ ∑ i ∈ Finset.range n,
          |(evalGaussWeight sSq tail prec (pts i) : ℝ) / (2 : ℝ) ^ prec -
            Real.exp (-Real.pi * (pts i : ℝ) ^ 2 / (sSq : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (2 : ℝ) ^ (-(prec : ℤ)) :=
      Finset.sum_le_sum fun i hi =>
        abs_evalGaussWeight_div_sub_le sSq hsSq tail prec (pts i)
          ((hpts i (Finset.mem_range.mp hi)).trans hR_bound)
    _ = (n : ℝ) / (2 : ℝ) ^ prec := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]

private theorem abs_exactSumBranch_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (hs1 : 1 ≤ Real.sqrt (sSq : ℝ)) (tail prec Nq L : ℕ) (hNq : 1 ≤ Nq) (hLle : L ≤ Nq)
    (a' : ℤ) (ha' : -(gaussianClipRadius sSq tail : ℤ) ≤ a')
    (hb' : a' + (L : ℤ) ≤ (gaussianClipRadius sSq tail : ℤ)) :
    |(exactSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a' (a' + (L : ℤ))| ≤
      (L : ℝ) / (2 : ℝ) ^ prec := by
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr hNq
  have hscale :
      (exactSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) =
        ∑ i ∈ Finset.range L,
          (evalGaussWeight sSq tail prec ((a' + (i : ℤ) : ℤ) : ℚ) : ℝ) / (2 : ℝ) ^ prec := by
    unfold exactSumBranch
    rw [List.sum_map_range_eq_sum_range]
    have hfilt : (Finset.range Nq).filter (· < L) = Finset.range L := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hfilt, Nat.cast_mul, Nat.cast_sum, mul_comm ((2 : ℝ) ^ prec),
      mul_div_mul_left _ _ hNq_pos.ne', Finset.sum_div]
  rw [hscale, exactGaussianIntervalMass_eq_range, ← Finset.sum_sub_distrib]
  have hpts : ∀ i < L, |((((a' + (i : ℤ) : ℤ) : ℚ) : ℝ))| ≤ (gaussianClipRadius sSq tail : ℝ) := by
    intro i hi
    rw [Rat.cast_intCast, Int.cast_add, Int.cast_natCast, abs_le]
    have h1 : -(gaussianClipRadius sSq tail : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'
    have h2 : (a' : ℝ) + (i : ℝ) ≤ (gaussianClipRadius sSq tail : ℝ) := by
      exact_mod_cast (show a' + (i : ℤ) ≤ (gaussianClipRadius sSq tail : ℤ) by omega)
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], h2⟩
  have hres := abs_sum_evalGaussWeight_div_sub_le sSq hsSq hs1 tail prec L
    (fun i => ((a' + (i : ℤ) : ℤ) : ℚ)) hpts
  convert hres using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcast : ((((a' + (i : ℤ) : ℤ) : ℚ) : ℝ)) = (a' : ℝ) + (i : ℝ) := by
    rw [Rat.cast_intCast, Int.cast_add, Int.cast_natCast]
  rw [hcast]

private theorem abs_midpointSumBranch_div_sub_le (sSq : ℚ) (hsSq : 0 < sSq)
    (hs1 : 1 ≤ Real.sqrt (sSq : ℝ)) (tail prec Nq L : ℕ) (hNq : 1 ≤ Nq)
    (a' : ℤ) (ha' : -(gaussianClipRadius sSq tail : ℤ) ≤ a')
    (hb' : a' + (L : ℤ) ≤ (gaussianClipRadius sSq tail : ℤ)) :
    |(midpointSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a' (a' + (L : ℤ))| ≤
      (L : ℝ) / (2 : ℝ) ^ prec + 2 * ((L : ℝ) / (Nq : ℝ) + 1) := by
  have hsSq_r : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSq
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr hNq
  let xq : ℕ → ℚ := fun i =>
    (a' : ℚ) + ((2 * i + 1 : ℕ) : ℚ) * (L : ℚ) / ((2 * Nq : ℕ) : ℚ)
  have hxq_cast (i : ℕ) : (xq i : ℝ) =
      (a' : ℝ) + ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * Nq : ℕ) : ℝ) := by
    dsimp only [xq]
    push_cast
    rfl
  have hscale :
      (midpointSumBranch sSq tail prec Nq L a' : ℝ) / ((2 : ℝ) ^ prec * (Nq : ℝ)) =
        ((L : ℝ) / (Nq : ℝ)) *
          ∑ i ∈ Finset.range Nq, (evalGaussWeight sSq tail prec (xq i) : ℝ) / (2 : ℝ) ^ prec := by
    unfold midpointSumBranch
    rw [List.sum_map_range_eq_sum_range, Nat.cast_mul, Nat.cast_sum, ← Finset.sum_div]
    ring
  have hpts : ∀ i < Nq, |(xq i : ℝ)| ≤ (gaussianClipRadius sSq tail : ℝ) := by
    intro i hi
    rw [hxq_cast i, abs_le]
    have h1 : -(gaussianClipRadius sSq tail : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha'
    have h2 : (a' : ℝ) + (L : ℝ) ≤ (gaussianClipRadius sSq tail : ℝ) := by exact_mod_cast hb'
    have hfrac_nn : 0 ≤ ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * Nq : ℕ) : ℝ) := by positivity
    have hfrac_le : ((2 * i + 1 : ℕ) : ℝ) * (L : ℝ) / ((2 * Nq : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hlt : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * Nq : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * i + 1 ≤ 2 * Nq by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    exact ⟨by linarith, by linarith⟩
  have hmid_err :
      |((L : ℝ) / (Nq : ℝ)) *
          ∑ i ∈ Finset.range Nq, (evalGaussWeight sSq tail prec (xq i) : ℝ) / (2 : ℝ) ^ prec -
        ((L : ℝ) / (Nq : ℝ)) *
          ∑ i ∈ Finset.range Nq, Real.exp (-Real.pi * (xq i : ℝ) ^ 2 / (sSq : ℝ))| ≤
        (L : ℝ) / (2 : ℝ) ^ prec := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left
      (abs_sum_evalGaussWeight_div_sub_le sSq hsSq hs1 tail prec Nq xq hpts)
      (by positivity)).trans_eq ?_
    field_simp [hNq_pos.ne']
  have hquad_err := abs_exactGaussianIntervalMass_sub_midpoint_le hsSq_r a' L Nq hNq
  rw [abs_sub_comm] at hquad_err
  rw [hscale]
  refine (abs_sub_le _ (((L : ℝ) / (Nq : ℝ)) *
    ∑ i ∈ Finset.range Nq, Real.exp (-Real.pi * (xq i : ℝ) ^ 2 / (sSq : ℝ))) _).trans ?_
  refine add_le_add hmid_err ?_
  simpa only [hxq_cast] using hquad_err

end IntervalBranchBounds

/-- Sharp interval-mass error bound for `gaussianIntervalMass`: tail error vanishes when
`[-R, R]` already contains `[a, b]`, and quadrature error vanishes when the clipped length
`L ≤ quadPoints`. -/
theorem abs_gaussianIntervalMass_div_sub_le
    (sSq : ℚ) (hsSq : 1 ≤ sSq)
    (tail prec quadPoints : ℕ) (htail : 1 ≤ tail) (hquad : 1 ≤ quadPoints)
    (a b : ℤ) :
    let R := gaussianClipRadius sSq tail
    let a' := max a (-(R : ℤ))
    let b' := min b (R : ℤ)
    let L := (b' - a').toNat
    let s := Real.sqrt (sSq : ℝ)
    |(gaussianIntervalMass sSq tail prec quadPoints a b : ℝ) /
          ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a b| ≤
      (if -(R : ℤ) ≤ a ∧ b ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ prec +
      (if L ≤ quadPoints then 0 else 2 * ((L : ℝ) / (quadPoints : ℝ) + 1)) := by
  have hsSq0 : 0 < sSq := lt_of_lt_of_le zero_lt_one hsSq
  have hs1 : 1 ≤ Real.sqrt (sSq : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hsSq)
  set R := gaussianClipRadius sSq tail
  set a' := max a (-(R : ℤ))
  set b' := min b (R : ℤ)
  set L := (b' - a').toNat
  set s := Real.sqrt (sSq : ℝ)
  have hR_gt : (tail : ℝ) * s < (R : ℝ) := by
    linarith [lt_gaussianClipRadius_sub_one sSq hsSq0 tail]
  have hsSq_r : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSq0
  have hclip_sub : Finset.Ico a' b' ⊆ Finset.Ico a b := by
    intro z hz
    rw [Finset.mem_Ico] at hz ⊢
    dsimp only [a', b'] at hz
    omega
  have htail_err :
      |exactGaussianIntervalMass (sSq : ℝ) a' b' - exactGaussianIntervalMass (sSq : ℝ) a b| ≤
        if -(R : ℤ) ≤ a ∧ b ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (tail : ℝ) ^ 2) := by
    split_ifs with hinside
    · rw [show a' = a from max_eq_left hinside.1, show b' = b from min_eq_left hinside.2,
        sub_self, abs_zero]
    · have hdiff : exactGaussianIntervalMass (sSq : ℝ) a b -
          exactGaussianIntervalMass (sSq : ℝ) a' b' =
          ∑ z ∈ Finset.Ico a b \ Finset.Ico a' b',
            Real.exp (-Real.pi * (z : ℝ) ^ 2 / (sSq : ℝ)) := by
        unfold exactGaussianIntervalMass
        linarith [Finset.sum_sdiff hclip_sub
          (f := fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / (sSq : ℝ)))]
      rw [abs_sub_comm, hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
      refine sum_gaussianExp_tail_le hsSq_r htail hR_gt (Finset.Ico a b \ Finset.Ico a' b') ?_
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hz
      dsimp only [a', b'] at hz
      rcases lt_or_ge z (-(R : ℤ)) with hlt | hge
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
  have hdef : gaussianIntervalMass sSq tail prec quadPoints a b =
      if L = 0 then 0
      else if L ≤ quadPoints then exactSumBranch sSq tail prec quadPoints L a'
      else midpointSumBranch sSq tail prec quadPoints L a' := by
    unfold gaussianIntervalMass clippedLen effQuadPoints
    rw [clippedLeft_eq_max, clippedRight_eq_min, ite_eq_right (by omega : quadPoints ≠ 0)]
  have hclip_err :
      |(gaussianIntervalMass sSq tail prec quadPoints a b : ℝ) /
            ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
          exactGaussianIntervalMass (sSq : ℝ) a' b'| ≤
        (L : ℝ) / (2 : ℝ) ^ prec +
        (if L ≤ quadPoints then 0 else 2 * ((L : ℝ) / (quadPoints : ℝ) + 1)) := by
    rw [hdef]
    by_cases hL0 : L = 0
    · have hba' : b' ≤ a' := by dsimp only [L] at hL0; omega
      have hempty : exactGaussianIntervalMass (sSq : ℝ) a' b' = 0 := by
        unfold exactGaussianIntervalMass
        rw [Finset.Ico_eq_empty (not_lt.mpr hba'), Finset.sum_empty]
      rw [ite_eq_left hL0, hempty, Nat.cast_zero, zero_div, sub_zero, abs_zero, hL0,
        ite_eq_left (Nat.zero_le _)]
      simp
    · rw [ite_eq_right hL0]
      have hb'_eq : b' = a' + (L : ℤ) := by dsimp only [L]; omega
      have ha'_ge : -(R : ℤ) ≤ a' := le_max_right _ _
      have hb'_le : a' + (L : ℤ) ≤ (R : ℤ) := by rw [← hb'_eq]; exact min_le_right _ _
      rw [hb'_eq]
      by_cases hLle : L ≤ quadPoints
      · rw [ite_eq_left hLle, ite_eq_left hLle, add_zero]
        exact abs_exactSumBranch_div_sub_le sSq hsSq0 hs1 tail prec quadPoints L hquad hLle a'
          ha'_ge hb'_le
      · rw [ite_eq_right hLle, ite_eq_right hLle]
        exact abs_midpointSumBranch_div_sub_le sSq hsSq0 hs1 tail prec quadPoints L hquad a'
          ha'_ge hb'_le
  exact ((abs_sub_le _ (exactGaussianIntervalMass (sSq : ℝ) a' b') _).trans
    (add_le_add hclip_err htail_err)).trans_eq (by ring)

/-- Fixed-point branching angle `m ≤ 2 ^ prec` for splitting an integer interval `[a, b)` at `mid`
under the centered 1-D discrete Gaussian `exp(-π z² / sSq)`. -/
@[expose] def gaussianIntervalAngle (sSq : ℚ) (tail prec quadPoints : ℕ) (a mid b : ℤ) : ℕ :=
  let wL := gaussianIntervalMass sSq tail prec quadPoints a mid
  let wR := gaussianIntervalMass sSq tail prec quadPoints mid b
  fixedArccosSqrt prec wL (wL + wR)

/-- Input specification for a 1-D Grover–Rudolph Gaussian state-preparation tree node. -/
structure GaussianTreeInput where
  /-- Rational squared Gaussian width `s² > 0` (binary). -/
  sSq : ℚ
  /-- Unary tail-cutoff multiplier `t ≥ 1`. -/
  tail : ℕ
  /-- Unary precision `prec` (bits of accuracy for `exp`, `cos`, and `arccos`). -/
  prec : ℕ
  /-- Unary composite-midpoint quadrature budget `quadPoints ≥ 1`. -/
  quadPoints : ℕ
  /-- Unary total binary-tree depth `k` representing `[-2^(k-1), 2^(k-1))`. -/
  depth : ℕ
  /-- Unary current tree level `j < depth`. -/
  level : ℕ
  /-- Binary prefix index `u < 2 ^ level` selecting the node at level `level`. -/
  prefixIdx : ℕ
  deriving DecidableEq, Repr

namespace GaussianTreeInput

/-- Framing encoding of `GaussianTreeInput`: binary `sSq` and `prefixIdx`; unary `tail`, `prec`,
`quadPoints`, `depth`, and `level`. -/
enc_structure enc : GaussianTreeInput where
  sSq : encRat, tail : encUnary, prec : encUnary, quadPoints : encUnary,
  depth : encUnary, level : encUnary, prefixIdx : encNat

end GaussianTreeInput

open scoped GaussianTreeInput

/-- Left endpoint `-2^(k-1) + u * 2^(k-j)` of the dyadic tree interval specified by `inp`. -/
@[expose] def dyadicLeft (inp : GaussianTreeInput) : ℤ :=
  -((2 ^ (inp.depth - 1) : ℕ) : ℤ) + (inp.prefixIdx : ℤ) * ((2 ^ (inp.depth - inp.level) : ℕ) : ℤ)

/-- Midpoint `a + 2^(k-j-1)` splitting the dyadic tree interval of `inp` into two halves. -/
@[expose] def dyadicMid (inp : GaussianTreeInput) : ℤ :=
  dyadicLeft inp + ((2 ^ (inp.depth - inp.level - 1) : ℕ) : ℤ)

/-- Right endpoint `a + 2^(k-j)` of the dyadic tree interval specified by `inp`. -/
@[expose] def dyadicRight (inp : GaussianTreeInput) : ℤ :=
  dyadicLeft inp + ((2 ^ (inp.depth - inp.level) : ℕ) : ℤ)

private theorem two_pow_sub_eq_two_mul {d l : ℕ} (h : l < d) :
    2 ^ (d - l) = 2 * 2 ^ (d - l - 1) := by
  conv_lhs => rw [show d - l = (d - l - 1) + 1 by omega]
  rw [pow_succ']

/-- Strict left-half ordering `dyadicLeft inp < dyadicMid inp` at any internal tree node. -/
theorem dyadicLeft_lt_dyadicMid {inp : GaussianTreeInput} (_h : inp.level < inp.depth) :
    dyadicLeft inp < dyadicMid inp := by
  unfold dyadicMid
  have hpos : (0 : ℤ) < ((2 ^ (inp.depth - inp.level - 1) : ℕ) : ℤ) := by positivity
  omega

/-- Strict right-half ordering `dyadicMid inp < dyadicRight inp` at any internal tree node. -/
theorem dyadicMid_lt_dyadicRight {inp : GaussianTreeInput} (h : inp.level < inp.depth) :
    dyadicMid inp < dyadicRight inp := by
  unfold dyadicMid dyadicRight
  have hpow := two_pow_sub_eq_two_mul h
  have hpos : 0 < 2 ^ (inp.depth - inp.level - 1) := by positivity
  omega

/-- The left child's left endpoint equals the parent's left endpoint. -/
theorem dyadicLeft_leftChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicLeft { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx } =
      dyadicLeft inp := by
  unfold dyadicLeft
  have hpow := two_pow_sub_eq_two_mul h
  push_cast [Nat.sub_add_eq, hpow]
  ring

/-- The left child's right endpoint equals the parent's midpoint. -/
theorem dyadicRight_leftChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicRight { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx } =
      dyadicMid inp := by
  unfold dyadicRight dyadicMid
  rw [dyadicLeft_leftChild inp h]
  congr 2

/-- The right child's left endpoint equals the parent's midpoint. -/
theorem dyadicLeft_rightChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicLeft { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx + 1 } =
      dyadicMid inp := by
  unfold dyadicMid dyadicLeft
  have hpow := two_pow_sub_eq_two_mul h
  push_cast [Nat.sub_add_eq, hpow]
  ring

/-- The right child's right endpoint equals the parent's right endpoint. -/
theorem dyadicRight_rightChild (inp : GaussianTreeInput) (h : inp.level < inp.depth) :
    dyadicRight { inp with level := inp.level + 1, prefixIdx := 2 * inp.prefixIdx + 1 } =
      dyadicRight inp := by
  unfold dyadicRight
  rw [dyadicLeft_rightChild inp h]
  unfold dyadicMid
  have hpow := two_pow_sub_eq_two_mul h
  push_cast [Nat.sub_add_eq, hpow]
  ring

/-- Fixed-point 1-D Grover–Rudolph branching angle `m ≤ 2 ^ inp.prec` at the dyadic tree node
`inp`, representing half-angle `φ = m * π / 2 ^ (inp.prec + 1) ∈ [0, π / 2]` for `R_y(2 φ)`. -/
@[expose] def gaussianTreeAngle (inp : GaussianTreeInput) : ℕ :=
  gaussianIntervalAngle inp.sSq inp.tail inp.prec inp.quadPoints
    (dyadicLeft inp) (dyadicMid inp) (dyadicRight inp)

/-- `gaussianTreeAngle inp` stays in `[0, 2 ^ inp.prec]`. -/
theorem gaussianTreeAngle_le (inp : GaussianTreeInput) :
    gaussianTreeAngle inp ≤ 2 ^ inp.prec :=
  fixedArccosSqrt_le inp.prec _ _

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have h := abs_sub_le_sqrt_abs_sq_sub_sq (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rwa [Real.sq_sqrt ha, Real.sq_sqrt hb] at h

/-- Generic amplitude accuracy theorem for `gaussianIntervalAngle` given any upper bound `E` on
both half-interval mass approximation errors. -/
theorem gaussianIntervalAngle_spec_of_error
    (sSq : ℚ) (tail prec quadPoints : ℕ) (hquad : 1 ≤ quadPoints)
    (a mid b : ℤ) (ham : a ≤ mid) (hmb : mid ≤ b) (hab : a < b) {E : ℝ}
    (hEL : |(gaussianIntervalMass sSq tail prec quadPoints a mid : ℝ) /
          ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) a mid| ≤ E)
    (hER : |(gaussianIntervalMass sSq tail prec quadPoints mid b : ℝ) /
          ((2 : ℝ) ^ prec * (quadPoints : ℝ)) -
        exactGaussianIntervalMass (sSq : ℝ) mid b| ≤ E) :
    let wL := exactGaussianIntervalMass (sSq : ℝ) a mid
    let wR := exactGaussianIntervalMass (sSq : ℝ) mid b
    let φ := dyadicHalfPiAngle prec (gaussianIntervalAngle sSq tail prec quadPoints a mid b)
    |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤
        (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) ∧
      |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤
        (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hEL
  set wL := exactGaussianIntervalMass (sSq : ℝ) a mid
  set wR := exactGaussianIntervalMass (sSq : ℝ) mid b
  set mL := gaussianIntervalMass sSq tail prec quadPoints a mid
  set mR := gaussianIntervalMass sSq tail prec quadPoints mid b
  set φ := dyadicHalfPiAngle prec (fixedArccosSqrt prec mL (mL + mR))
  change |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤
      (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) ∧
    |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤
      (2 : ℝ) ^ (-(prec : ℤ)) + Real.sqrt (2 * E / (wL + wR))
  have hwL_nn : 0 ≤ wL := exactGaussianIntervalMass_nonneg _ _ _
  have hwR_nn : 0 ≤ wR := exactGaussianIntervalMass_nonneg _ _ _
  have hW_pos : 0 < wL + wR := by
    rw [exactGaussianIntervalMass_add (sSq : ℝ) ham hmb]
    exact exactGaussianIntervalMass_pos (sSq : ℝ) hab
  have hpL0 : 0 ≤ wL / (wL + wR) := by positivity
  have hpR0 : 0 ≤ wR / (wL + wR) := by positivity
  have hpL1 : wL / (wL + wR) ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
  have hpR1 : wR / (wL + wR) ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
  have h1mp : 1 - wL / (wL + wR) = wR / (wL + wR) := by
    field_simp [hW_pos.ne']
    ring
  set S : ℝ := (2 : ℝ) ^ prec * (quadPoints : ℝ)
  have hS_pos : 0 < S := mul_pos (by positivity) (Nat.cast_pos.mpr hquad)
  by_cases hden : 0 < mL + mR
  · have harc := fixedArccosSqrt_spec prec mL (mL + mR) hden (Nat.le_add_right mL mR)
    set pHat : ℝ := (mL : ℝ) / ((mL + mR : ℕ) : ℝ)
    have h1mpHat : 1 - pHat = (mR : ℝ) / ((mL + mR : ℕ) : ℝ) := by
      dsimp only [pHat]
      rw [Nat.cast_add]
      have hne : (mL : ℝ) + (mR : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
      field_simp [hne]
      ring
    have hpHat_eq : pHat = ((mL : ℝ) / S) / ((mL : ℝ) / S + (mR : ℝ) / S) := by
      dsimp only [pHat]
      rw [← add_div, div_div_div_cancel_right₀ hS_pos.ne', Nat.cast_add]
    have hWHat_pos : 0 < (mL : ℝ) / S + (mR : ℝ) / S := by
      rw [← add_div]
      exact div_pos (by exact_mod_cast hden) hS_pos
    have hratio2 : |pHat - wL / (wL + wR)| ≤ 2 * E / (wL + wR) := by
      have hratio := abs_ratio_sub_ratio_le hW_pos
        (by positivity) (by positivity) hWHat_pos hEL hER
      rw [← hpHat_eq] at hratio
      exact hratio.trans (div_le_div_of_nonneg_right (by linarith) hW_pos.le)
    have h1mpHat0 : 0 ≤ 1 - pHat := by
      rw [h1mpHat]
      positivity
    have hsqrtL : |Real.sqrt pHat - Real.sqrt (wL / (wL + wR))| ≤
        Real.sqrt (2 * E / (wL + wR)) :=
      (abs_sqrt_sub_sqrt_le (by positivity) hpL0).trans (Real.sqrt_le_sqrt hratio2)
    have hsqrtR : |Real.sqrt (1 - pHat) - Real.sqrt (wR / (wL + wR))| ≤
        Real.sqrt (2 * E / (wL + wR)) := by
      rw [← h1mp]
      have h1mp0 : 0 ≤ 1 - wL / (wL + wR) := by
        rw [h1mp]
        exact hpR0
      refine (abs_sqrt_sub_sqrt_le h1mpHat0 h1mp0).trans ?_
      rw [show (1 - pHat) - (1 - wL / (wL + wR)) = -(pHat - wL / (wL + wR)) by ring, abs_neg]
      exact Real.sqrt_le_sqrt hratio2
    exact ⟨(abs_sub_le _ (Real.sqrt pHat) _).trans (add_le_add harc.1 hsqrtL),
      (abs_sub_le _ (Real.sqrt (1 - pHat)) _).trans (add_le_add harc.2 hsqrtR)⟩
  · have hmL0 : mL = 0 := by omega
    have hmR0 : mR = 0 := by omega
    rw [hmL0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hwL_nn] at hEL
    rw [hmR0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg hwR_nn] at hER
    have hsqrt1 : 1 ≤ Real.sqrt (2 * E / (wL + wR)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((one_le_div hW_pos).mpr (by linarith))
    have hφ_mem := dyadicHalfPiAngle_mem_Icc (fixedArccosSqrt_le prec mL (mL + mR))
    have hcos0 : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ_mem.1], hφ_mem.2⟩
    have hsin0 : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ_mem.1 (by linarith [Real.pi_pos, hφ_mem.2])
    have hcos_err : |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Real.cos_le_one φ, Real.sqrt_le_one.mpr hpL1,
        Real.sqrt_nonneg (wL / (wL + wR))]
    have hsin_err : |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Real.sin_le_one φ, Real.sqrt_le_one.mpr hpR1,
        Real.sqrt_nonneg (wR / (wL + wR))]
    have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Sharp amplitude accuracy certificate for `gaussianTreeAngle` at any valid dyadic tree node
(`level < depth`, `1 ≤ sSq`, `1 ≤ tail`, `1 ≤ quadPoints`). Tail error vanishes whenever
`[dyadicLeft inp, dyadicRight inp] ⊆ [-R, R]`, and quadrature error vanishes whenever the clipped
half-interval length `L = min (2 ^ (depth - level - 1)) (2 * R)` satisfies `L ≤ quadPoints`
(including bottom levels `depth - 1` and `depth - 2`). -/
theorem gaussianTreeAngle_spec (inp : GaussianTreeInput)
    (hsSq : 1 ≤ inp.sSq) (htail : 1 ≤ inp.tail) (hquad : 1 ≤ inp.quadPoints)
    (hlevel : inp.level < inp.depth) :
    let R := gaussianClipRadius inp.sSq inp.tail
    let s := Real.sqrt (inp.sSq : ℝ)
    let L := min (2 ^ (inp.depth - inp.level - 1)) (2 * R)
    let wL := exactGaussianIntervalMass (inp.sSq : ℝ) (dyadicLeft inp) (dyadicMid inp)
    let wR := exactGaussianIntervalMass (inp.sSq : ℝ) (dyadicMid inp) (dyadicRight inp)
    let φ := dyadicHalfPiAngle inp.prec (gaussianTreeAngle inp)
    let E :=
      (if -(R : ℤ) ≤ dyadicLeft inp ∧ dyadicRight inp ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ inp.prec +
      (if L ≤ inp.quadPoints then 0 else 2 * ((L : ℝ) / (inp.quadPoints : ℝ) + 1))
    |Real.cos φ - Real.sqrt (wL / (wL + wR))| ≤
        (2 : ℝ) ^ (-(inp.prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) ∧
      |Real.sin φ - Real.sqrt (wR / (wL + wR))| ≤
        (2 : ℝ) ^ (-(inp.prec : ℤ)) + Real.sqrt (2 * E / (wL + wR)) := by
  set R := gaussianClipRadius inp.sSq inp.tail
  set s := Real.sqrt (inp.sSq : ℝ)
  set H := 2 ^ (inp.depth - inp.level - 1)
  set L := min H (2 * R)
  set E :=
    (if -(R : ℤ) ≤ dyadicLeft inp ∧ dyadicRight inp ≤ (R : ℤ) then 0
      else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) +
    (L : ℝ) / (2 : ℝ) ^ inp.prec +
    (if L ≤ inp.quadPoints then 0 else 2 * ((L : ℝ) / (inp.quadPoints : ℝ) + 1))
  have ham := dyadicLeft_lt_dyadicMid hlevel
  have hmb := dyadicMid_lt_dyadicRight hlevel
  have hhalf (u v : ℤ) (hu : dyadicLeft inp ≤ u) (hv : v ≤ dyadicRight inp)
      (hdiff : v - u = (H : ℤ)) :
      |(gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints u v : ℝ) /
            ((2 : ℝ) ^ inp.prec * (inp.quadPoints : ℝ)) -
          exactGaussianIntervalMass (inp.sSq : ℝ) u v| ≤ E := by
    have hsharp := abs_gaussianIntervalMass_div_sub_le inp.sSq hsSq inp.tail inp.prec
      inp.quadPoints htail hquad u v
    dsimp only at hsharp
    refine hsharp.trans ?_
    set L' := (min v (R : ℤ) - max u (-(R : ℤ))).toNat
    have hL'le : L' ≤ L := le_min
      (Int.toNat_le.mpr (by
        have := min_le_left v (R : ℤ)
        have := le_max_left u (-(R : ℤ))
        omega))
      (Int.toNat_le.mpr (by
        have := min_le_right v (R : ℤ)
        have := le_max_right u (-(R : ℤ))
        omega))
    have ht_le :
        (if -(R : ℤ) ≤ u ∧ v ≤ (R : ℤ) then (0 : ℝ)
          else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) ≤
        (if -(R : ℤ) ≤ dyadicLeft inp ∧ dyadicRight inp ≤ (R : ℤ) then 0
          else 2 * (1 + s) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) := by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · positivity
      · exact absurd ⟨h2.1.trans hu, hv.trans h2.2⟩ h1
      · exact le_rfl
    have hp_le : (L' : ℝ) / (2 : ℝ) ^ inp.prec ≤ (L : ℝ) / (2 : ℝ) ^ inp.prec := by gcongr
    have hq_le :
        (if L' ≤ inp.quadPoints then (0 : ℝ) else 2 * ((L' : ℝ) / (inp.quadPoints : ℝ) + 1)) ≤
        (if L ≤ inp.quadPoints then 0 else 2 * ((L : ℝ) / (inp.quadPoints : ℝ) + 1)) := by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · positivity
      · exact absurd (hL'le.trans h2) h1
      · gcongr
    dsimp only [E]
    linarith
  have hEL := hhalf (dyadicLeft inp) (dyadicMid inp) le_rfl hmb.le (by
    unfold dyadicMid
    omega)
  have hER := hhalf (dyadicMid inp) (dyadicRight inp) ham.le le_rfl (by
    unfold dyadicMid dyadicRight
    have hpow := two_pow_sub_eq_two_mul hlevel
    omega)
  exact gaussianIntervalAngle_spec_of_error inp.sSq inp.tail inp.prec inp.quadPoints hquad
    (dyadicLeft inp) (dyadicMid inp) (dyadicRight inp) ham.le hmb.le (ham.trans hmb) hEL hER

section GaussianTreePolyTime
attribute [local irreducible] GaussianTreeInput.enc encRat encIntBin encNat encUnary

/-- Parameters of a clipped Gaussian interval mass query. -/
private structure IntervalMassInput where
  sSq : ℚ
  tail : ℕ
  prec : ℕ
  quadPoints : ℕ
  a : ℤ
  b : ℤ

private enc_structure encIntervalMassInput : IntervalMassInput where
  sSq : encRat, tail : encUnary, prec : encUnary, quadPoints : encUnary,
  a : encIntBin, b : encIntBin

/-- Parameters for evaluating `exactSumBranch` and `midpointSumBranch`. -/
private structure SumBranchInput where
  sSq : ℚ
  tail : ℕ
  prec : ℕ
  nq : ℕ
  len : ℕ
  left : ℤ

private enc_structure encSumBranchInput : SumBranchInput where
  sSq : encRat, tail : encUnary, prec : encUnary, nq : encUnary, len : encNat, left : encIntBin

attribute [local irreducible] encIntervalMassInput encSumBranchInput

private theorem computableInPolyTime_exactSumBranch :
    ComputableInPolyTime
      (fun q : SumBranchInput => exactSumBranch q.sSq q.tail q.prec q.nq q.len q.left)
      encSumBranchInput encNat := by
  have hnqBin := unary_to_binary.comp (encSumBranchInput_nq_polyTime .id')
  have hrange := range_binary.comp (encSumBranchInput_nq_polyTime .id')
  have hbody : ComputableInPolyTime
      (fun p : SumBranchInput × ℕ =>
        if p.2 < p.1.len then
          evalGaussWeight p.1.sSq p.1.tail p.1.prec ((p.1.left + (p.2 : ℤ) : ℤ) : ℚ)
        else 0)
      (encProd encSumBranchInput encNat) encNat := by
    have hf := fst encSumBranchInput encNat
    have hs := snd encSumBranchInput encNat
    have hx : ComputableInPolyTime
        (fun p : SumBranchInput × ℕ => ((p.1.left + (p.2 : ℤ) : ℤ) : ℚ))
        (encProd encSumBranchInput encNat) encRat := by polytime
    have hev := computableInPolyTime_evalGaussWeight
      (encSumBranchInput_sSq_polyTime hf)
      (encSumBranchInput_tail_polyTime hf)
      (encSumBranchInput_prec_polyTime hf) hx
    exact ite_decide (binary_lt' hs (encSumBranchInput_len_polyTime hf)) hev (const 0)
  unfold exactSumBranch
  exact binary_mul' hnqBin (binary_sum.comp (mapWithInput hrange hbody))

private theorem computableInPolyTime_midpointSumBranch :
    ComputableInPolyTime
      (fun q : SumBranchInput => midpointSumBranch q.sSq q.tail q.prec q.nq q.len q.left)
      encSumBranchInput encNat := by
  have hrange := range_binary.comp (encSumBranchInput_nq_polyTime .id')
  have hbody : ComputableInPolyTime
      (fun p : SumBranchInput × ℕ =>
        evalGaussWeight p.1.sSq p.1.tail p.1.prec
          ((p.1.left : ℚ) +
            ((2 * p.2 + 1 : ℕ) : ℚ) * (p.1.len : ℚ) / ((2 * p.1.nq : ℕ) : ℚ)))
      (encProd encSumBranchInput encNat) encNat := by
    have hf := fst encSumBranchInput encNat
    have hs := snd encSumBranchInput encNat
    have hnq2 : ComputableInPolyTime
        (fun p : SumBranchInput × ℕ => ((2 * p.1.nq : ℕ) : ℚ))
        (encProd encSumBranchInput encNat) encRat :=
      rat_natCast.comp
        (binary_mul' (const 2) (unary_to_binary.comp (encSumBranchInput_nq_polyTime hf)))
    have hx : ComputableInPolyTime
        (fun p : SumBranchInput × ℕ =>
          ((p.1.left : ℚ) +
            ((2 * p.2 + 1 : ℕ) : ℚ) * (p.1.len : ℚ) / ((2 * p.1.nq : ℕ) : ℚ)))
        (encProd encSumBranchInput encNat) encRat :=
      rat_add' (rat_intCast.comp (encSumBranchInput_left_polyTime hf))
        (rat_div' (rat_mul' (by polytime) (rat_natCast.comp (encSumBranchInput_len_polyTime hf)))
          hnq2)
    exact computableInPolyTime_evalGaussWeight
      (encSumBranchInput_sSq_polyTime hf)
      (encSumBranchInput_tail_polyTime hf)
      (encSumBranchInput_prec_polyTime hf) hx
  unfold midpointSumBranch
  exact binary_mul' (encSumBranchInput_len_polyTime .id')
    (binary_sum.comp (mapWithInput hrange hbody))

@[local fun_prop]
private theorem computableInPolyTime_clippedLeft {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ} {fa : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encIntBin) :
    ComputableInPolyTime (fun x => clippedLeft (fs x) (ft x) (fa x)) encIn encIntBin := by
  polytime [clippedLeft]

@[local fun_prop]
private theorem computableInPolyTime_clippedRight {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ} {fb : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfb : ComputableInPolyTime fb encIn encIntBin) :
    ComputableInPolyTime (fun x => clippedRight (fs x) (ft x) (fb x)) encIn encIntBin := by
  polytime [clippedRight]

@[local fun_prop]
private theorem computableInPolyTime_clippedLen {α : Type} {encIn : α ↪ List Bool}
    {fs : α → ℚ} {ft : α → ℕ} {fa fb : α → ℤ}
    (hfs : ComputableInPolyTime fs encIn encRat)
    (hft : ComputableInPolyTime ft encIn encUnary)
    (hfa : ComputableInPolyTime fa encIn encIntBin)
    (hfb : ComputableInPolyTime fb encIn encIntBin) :
    ComputableInPolyTime (fun x => clippedLen (fs x) (ft x) (fa x) (fb x)) encIn encNat := by
  polytime [clippedLen]

@[local fun_prop]
private theorem computableInPolyTime_effQuadPoints :
    ComputableInPolyTime effQuadPoints encUnary encUnary := by
  have hzero : ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool :=
    unary_to_binary.decide_eq' (const 0)
  exact ite_decide hzero (const 1) id'

attribute [local irreducible] gaussianClipRadius clippedLeft clippedRight clippedLen
  effQuadPoints exactSumBranch midpointSumBranch

private theorem computableInPolyTime_gaussianIntervalMass_struct :
    ComputableInPolyTime
      (fun q : IntervalMassInput => gaussianIntervalMass q.sSq q.tail q.prec q.quadPoints q.a q.b)
      encIntervalMassInput encNat := by
  have hleft : ComputableInPolyTime
      (fun q : IntervalMassInput => clippedLeft q.sSq q.tail q.a)
      encIntervalMassInput encIntBin := by polytime
  have hlen : ComputableInPolyTime
      (fun q : IntervalMassInput => clippedLen q.sSq q.tail q.a q.b)
      encIntervalMassInput encNat := by polytime
  have hnq : ComputableInPolyTime
      (fun q : IntervalMassInput => effQuadPoints q.quadPoints)
      encIntervalMassInput encUnary := by polytime
  have hsub : ComputableInPolyTime
      (fun q : IntervalMassInput =>
        (⟨q.sSq, q.tail, q.prec, effQuadPoints q.quadPoints,
          clippedLen q.sSq q.tail q.a q.b, clippedLeft q.sSq q.tail q.a⟩ : SumBranchInput))
      encIntervalMassInput encSumBranchInput := by polytime
  have hexact : ComputableInPolyTime
      (fun q : IntervalMassInput =>
        exactSumBranch q.sSq q.tail q.prec (effQuadPoints q.quadPoints)
          (clippedLen q.sSq q.tail q.a q.b) (clippedLeft q.sSq q.tail q.a))
      encIntervalMassInput encNat :=
    computableInPolyTime_exactSumBranch.comp hsub
  have hmid : ComputableInPolyTime
      (fun q : IntervalMassInput =>
        midpointSumBranch q.sSq q.tail q.prec (effQuadPoints q.quadPoints)
          (clippedLen q.sSq q.tail q.a q.b) (clippedLeft q.sSq q.tail q.a))
      encIntervalMassInput encNat :=
    computableInPolyTime_midpointSumBranch.comp hsub
  unfold gaussianIntervalMass
  dsimp only
  exact ite_decide (hlen.decide_eq' (const 0)) (const 0)
    (ite_decide (binary_le' hlen (unary_to_binary.comp hnq)) hexact hmid)

attribute [local irreducible] gaussianIntervalMass fixedArccosSqrt

@[local fun_prop]
private theorem computableInPolyTime_dyadicLeft :
    ComputableInPolyTime dyadicLeft GaussianTreeInput.enc encIntBin := by
  have := binary_two_pow
  polytime [dyadicLeft]

@[local fun_prop]
private theorem computableInPolyTime_dyadicMid :
    ComputableInPolyTime dyadicMid GaussianTreeInput.enc encIntBin := by
  have := binary_two_pow
  polytime [dyadicMid]

@[local fun_prop]
private theorem computableInPolyTime_dyadicRight :
    ComputableInPolyTime dyadicRight GaussianTreeInput.enc encIntBin := by
  have := binary_two_pow
  polytime [dyadicRight]

private theorem computableInPolyTime_treeHalfMass
    {fLo fHi : GaussianTreeInput → ℤ}
    (hfLo : ComputableInPolyTime fLo GaussianTreeInput.enc encIntBin)
    (hfHi : ComputableInPolyTime fHi GaussianTreeInput.enc encIntBin) :
    ComputableInPolyTime
      (fun inp : GaussianTreeInput =>
        gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints (fLo inp) (fHi inp))
      GaussianTreeInput.enc encNat :=
  computableInPolyTime_gaussianIntervalMass_struct.comp
    (encIntervalMassInput_mk_polyTime
      (GaussianTreeInput.enc_sSq_polyTime .id')
      (GaussianTreeInput.enc_tail_polyTime .id')
      (GaussianTreeInput.enc_prec_polyTime .id')
      (GaussianTreeInput.enc_quadPoints_polyTime .id')
      hfLo hfHi)

/-- The 1-D Grover–Rudolph Gaussian tree branching angle evaluator `gaussianTreeAngle` is
computable in polynomial time under `GaussianTreeInput.enc`. -/
@[fun_prop]
theorem computableInPolyTime_gaussianTreeAngle :
    ComputableInPolyTime gaussianTreeAngle GaussianTreeInput.enc encNat := by
  have hL := computableInPolyTime_treeHalfMass
    computableInPolyTime_dyadicLeft computableInPolyTime_dyadicMid
  have hR := computableInPolyTime_treeHalfMass
    computableInPolyTime_dyadicMid computableInPolyTime_dyadicRight
  have hargs : ComputableInPolyTime
      (fun inp : GaussianTreeInput =>
        ((inp.prec,
          gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints
            (dyadicLeft inp) (dyadicMid inp)),
         gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints
           (dyadicLeft inp) (dyadicMid inp) +
         gaussianIntervalMass inp.sSq inp.tail inp.prec inp.quadPoints
           (dyadicMid inp) (dyadicRight inp)))
      GaussianTreeInput.enc (encProd (encProd encUnary encNat) encNat) := by polytime
  unfold gaussianTreeAngle gaussianIntervalAngle
  dsimp only
  exact computableInPolyTime_fixedArccosSqrt.comp hargs

end GaussianTreePolyTime

/-! ### 5. Concrete verification examples -/

/-- At angle `0`, `fixedCos 4 0 = 16` (`cos(0) = 1` at scale `2 ^ 4`). -/
private example : fixedCos 4 0 = 16 := by decide

/-- At angle `1` (`16 / 2 ^ 4`), `fixedCos 4 16 = 9` (`cos(1) ≈ 0.5403`, `16 * cos(1) ≈ 8.645`). -/
private example : fixedCos 4 16 = 9 := by decide

/-- Exact computed output of `fixedArccosSqrt` at `p = 1 / 2`: `fixedArccosSqrt 1 1 2 = 1`
(`φ = π / 4`), verified directly from `fixedArccosSqrt_le` and `fixedArccosSqrt_spec`. -/
private example : fixedArccosSqrt 1 1 2 = 1 := by
  have hle := fixedArccosSqrt_le 1 1 2
  have hspec := fixedArccosSqrt_spec 1 1 2 (by omega) (by omega)
  dsimp only at hspec
  norm_num at hspec hle
  have hhalf_lt : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by norm_num) (by positivity)]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcases : fixedArccosSqrt 1 1 2 = 0 ∨ fixedArccosSqrt 1 1 2 = 1 ∨
      fixedArccosSqrt 1 1 2 = 2 := by omega
  rcases hcases with h | h | h
  · have h2 := hspec.2
    rw [h] at h2
    have h0 : dyadicHalfPiAngle 1 0 = 0 := by simp [dyadicHalfPiAngle]
    rw [h0, Real.sin_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h2
    linarith
  · exact h
  · have h1 := hspec.1
    rw [h] at h1
    have h2 : dyadicHalfPiAngle 1 2 = Real.pi / 2 := by
      unfold dyadicHalfPiAngle
      ring
    rw [h2, Real.cos_pi_div_two, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
    linarith

/-- Concrete non-vacuous regime check (`RHS < 1 / 2 < 1`): at the dyadic tree root
`⟨16, 2, 8, 8, 4, 0, 0⟩` (`[-8, 8) ⊆ [-10, 10]`, clipped half-length `L = 8 ≤ quadPoints`),
tail and quadrature errors both vanish and `gaussianTreeAngle_spec` certifies amplitude error
strictly below `1 / 2`. -/
private example :
    let inp : GaussianTreeInput := ⟨16, 2, 8, 8, 4, 0, 0⟩
    let wL := exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp)
    let wR := exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp)
    let φ := dyadicHalfPiAngle 8 (gaussianTreeAngle inp)
    gaussianTreeAngle inp ≤ 256 ∧
      |Real.cos φ - Real.sqrt (wL / (wL + wR))| < 1 / 2 ∧
      |Real.sin φ - Real.sqrt (wR / (wL + wR))| < 1 / 2 := by
  let inp : GaussianTreeInput := ⟨16, 2, 8, 8, 4, 0, 0⟩
  have hspec := gaussianTreeAngle_spec inp (by norm_num) (by decide) (by decide) (by decide)
  have hR : gaussianClipRadius inp.sSq inp.tail = 10 := by
    norm_num [inp, gaussianClipRadius]
    exact Nat.sqrt_eq' 8
  have hL : dyadicLeft inp = -8 := by decide
  have hM : dyadicMid inp = 0 := by decide
  have hRight : dyadicRight inp = 8 := by decide
  have hW_ge : (1 : ℝ) ≤
      exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp) +
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp) := by
    have h0 : (1 : ℝ) ≤
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp) := by
      rw [hM, hRight, exactGaussianIntervalMass]
      have hmem : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) 8 := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hsingle := Finset.single_le_sum
        (f := fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / ((16 : ℚ) : ℝ)))
        (fun z _ => (Real.exp_pos _).le) hmem
      simpa using hsingle
    linarith [exactGaussianIntervalMass_nonneg ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp)]
  have hE_eq :
      (if -(gaussianClipRadius inp.sSq inp.tail : ℤ) ≤ dyadicLeft inp ∧
            dyadicRight inp ≤ (gaussianClipRadius inp.sSq inp.tail : ℤ) then (0 : ℝ)
        else 2 * (1 + Real.sqrt (inp.sSq : ℝ)) * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) +
      ((min (2 ^ (inp.depth - inp.level - 1)) (2 * gaussianClipRadius inp.sSq inp.tail) : ℕ) : ℝ) /
        (2 : ℝ) ^ inp.prec +
      (if min (2 ^ (inp.depth - inp.level - 1)) (2 * gaussianClipRadius inp.sSq inp.tail) ≤
            inp.quadPoints then 0
        else 2 * (((min (2 ^ (inp.depth - inp.level - 1))
          (2 * gaussianClipRadius inp.sSq inp.tail) : ℕ) : ℝ) / (inp.quadPoints : ℝ) + 1)) =
      1 / 32 := by
    rw [hR, hL, hRight]
    norm_num [inp]
  have hsqrt_le : Real.sqrt (2 * (1 / 32 : ℝ) /
      (exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp) +
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp))) ≤ 1 / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    norm_num at hW_ge ⊢
    linarith
  have hrhs_lt : (2 : ℝ) ^ (-(8 : ℤ)) + Real.sqrt (2 * (1 / 32 : ℝ) /
      (exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicLeft inp) (dyadicMid inp) +
        exactGaussianIntervalMass ((16 : ℚ) : ℝ) (dyadicMid inp) (dyadicRight inp))) < 1 / 2 := by
    norm_num at *
    linarith
  dsimp only at hspec
  rw [hE_eq] at hspec
  exact ⟨gaussianTreeAngle_le inp, lt_of_le_of_lt hspec.1 hrhs_lt, lt_of_le_of_lt hspec.2 hrhs_lt⟩

end Cslib.GaussianTreeAngles
