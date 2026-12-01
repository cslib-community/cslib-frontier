/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.FixedPointExp
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.DDGTree.Rejection
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strict-PPT 1-D discrete Gaussian sampler (`sampleZ`)

This module constructs the finite-parameter strict probabilistic polynomial-time (`IsPPTOn`) 1-D
discrete Gaussian sampler `Cslib.Probability.sampleZ` together with explicit statistical-distance
(`CloseTo`) and support-radius certificates, without matrix or determinant dependencies.

On input `inp : SampleZInput` with rational squared width `sSq = s² > 0` and rational center `c`,
each trial draws a uniform integer proposal from the padded interval `[⌊c⌋ - R, ⌊c⌋ + R]` about
`⌊c⌋` (with `R = ⌊√⌊t² · s²⌋⌋ + 2`), containing the paper's window `ℤ ∩ [c - s · t, c + s · t]`,
and accepts via a `prec`-bit dyadic coin computed by the deterministic fixed-point Machin-`π` and
range-reduced `exp(-z)` primitives in `CslibFrontier.Computability.PolyTime.FixedPointExp`.
Repeating for at most `maxTrials` blocks with timeout fallback `⌊c⌋` realizes the capped-trial
variant of [GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (pp. 14–15). The asymptotic
`ω(log n)` endpoint is not formalized here (tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861) and
[#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)).

## Main definitions

* `Cslib.Probability.SampleZInput`, `Cslib.Probability.SampleZInput.enc`: input parameters and
  framing multi-tape Turing machine encoding for `sampleZ`.
* `Cslib.Probability.sampleZ`: finite-parameter strict-PPT 1-D discrete Gaussian sampler.

## Main results

* `Cslib.Probability.isPPTOn_sampleZ`: unconditional strict-PPT certificate for `sampleZ`.
* `Cslib.Probability.closeTo_eval_sampleZ_discreteGaussian`,
  `Cslib.Probability.closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le`:
  finite-parameter `CloseTo` certificates against `ZLattice.discreteGaussianInt` in dual-mass and
  smoothing-parameter forms.
* `Cslib.Probability.mem_support_sampleZ_abs_sub_le`: real distance support bound
  `|(z : ℝ) - inp.center| ≤ inp.tail * √(inp.sSq) + 3` for `0 < inp.sSq`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for Hard Lattices and New
  Cryptographic Constructions*][GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (full
  version of August 25, 2008, pp. 14–15).
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM ComputableInPolyTime Cslib.FixedPointExp
open Module Cslib.ProbComp ProbabilityTheory ZLattice
open scoped ENNReal RealInnerProductSpace Cslib.Probability.PMF

/-! ### 1. `SampleZInput`, search radius, weight numerator, and `sampleZ` -/

/-- Input specification for the 1-D discrete Gaussian sampler `sampleZ`. -/
structure SampleZInput where
  /-- Rational squared Gaussian width `s² > 0`. -/
  sSq : ℚ
  /-- Rational center `c`. -/
  center : ℚ
  /-- Unary tail-cutoff multiplier `t`. -/
  tail : ℕ
  /-- Unary dyadic acceptance-coin precision `prec`. -/
  prec : ℕ
  /-- Unary rejection-trial cap `maxTrials`. -/
  maxTrials : ℕ
  deriving DecidableEq, Repr

namespace SampleZInput

/-- Framing encoding of `SampleZInput`: binary rationals `sSq` and `center`, unary `tail`,
`prec`, and `maxTrials`. -/
enc_structure enc : SampleZInput where
  sSq : encRat, center : encRat, tail : encUnary, prec : encUnary, maxTrials : encUnary

end SampleZInput

open scoped SampleZInput

/-- Integer search radius `R = ⌊√(t² · ⌊s²⌋)⌋ + 2` (using floor of `t² · s²`). -/
private def sampleZRadius (inp : SampleZInput) : ℕ :=
  Nat.sqrt ((inp.tail ^ 2 * inp.sSq.num.natAbs) / inp.sSq.den) + 2

private theorem sampleZRadius_ge_two (inp : SampleZInput) : 2 ≤ sampleZRadius inp := by
  unfold sampleZRadius; omega

section SampleZRadiusPolyTime
attribute [local irreducible] SampleZInput.enc encRat encIntBin encNat encUnary

private theorem computableInPolyTime_sampleZRadius :
    ComputableInPolyTime sampleZRadius SampleZInput.enc encNat := by
  have htailSq : ComputableInPolyTime (fun inp : SampleZInput => inp.tail ^ 2)
      SampleZInput.enc encNat :=
    unary_to_binary.comp (by fun_prop)
  fun_prop [sampleZRadius]

end SampleZRadiusPolyTime
attribute [local fun_prop] computableInPolyTime_sampleZRadius

private theorem rat_eq_natAbs_div_den {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  conv_lhs => rw [Rat.cast_def, ← hnum, Int.cast_natCast]

private theorem sampleZRadius_target_sq (inp : SampleZInput) (hsSq : 0 < inp.sSq) :
    ((inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ)) ^ 2 =
      ((inp.tail ^ 2 * inp.sSq.num.natAbs : ℕ) : ℝ) / (inp.sSq.den : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hsSq.le), rat_eq_natAbs_div_den hsSq.le]
  push_cast; ring

private theorem lt_sampleZRadius_sub_one (inp : SampleZInput) (hsSq : 0 < inp.sSq) :
    (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) < (sampleZRadius inp : ℝ) - 1 := by
  set m : ℕ := (inp.tail ^ 2 * inp.sSq.num.natAbs) / inp.sSq.den
  have hden_pos : 0 < inp.sSq.den := inp.sSq.den_pos
  have hden_r : (0 : ℝ) < (inp.sSq.den : ℝ) := by exact_mod_cast hden_pos
  have hsq_lt :
      ((inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ)) ^ 2 < ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 := sampleZRadius_target_sq inp hsSq
    have h2 : ((inp.tail ^ 2 * inp.sSq.num.natAbs : ℕ) : ℝ) / (inp.sSq.den : ℝ) < (m : ℝ) + 1 := by
      rw [div_lt_iff₀' hden_r]
      exact_mod_cast Nat.lt_mul_div_succ (inp.tail ^ 2 * inp.sSq.num.natAbs) hden_pos
    have h3 : (m : ℝ) + 1 ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' m
    linarith only [h1, h2, h3]
  have hlt : (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) < ((Nat.sqrt m + 1 : ℕ) : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq_lt
  have hR : (sampleZRadius inp : ℝ) - 1 = ((Nat.sqrt m + 1 : ℕ) : ℝ) := by
    unfold sampleZRadius; push_cast; ring
  linarith only [hlt, hR]

private theorem sampleZRadius_le (inp : SampleZInput) (hsSq : 0 < inp.sSq) :
    (sampleZRadius inp : ℝ) ≤ (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) + 2 := by
  set m : ℕ := (inp.tail ^ 2 * inp.sSq.num.natAbs) / inp.sSq.den
  have hden_r : (0 : ℝ) < (inp.sSq.den : ℝ) := by exact_mod_cast inp.sSq.den_pos
  have hsq_le : ((Nat.sqrt m : ℕ) : ℝ) ^ 2 ≤ ((inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ)) ^ 2 := by
    have h1 : ((Nat.sqrt m : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast Nat.sqrt_le' m
    have h2 : (m : ℝ) ≤ ((inp.tail ^ 2 * inp.sSq.num.natAbs : ℕ) : ℝ) / (inp.sSq.den : ℝ) := by
      rw [le_div_iff₀ hden_r]
      exact_mod_cast Nat.div_mul_le_self (inp.tail ^ 2 * inp.sSq.num.natAbs) inp.sSq.den
    linarith only [h1, h2, sampleZRadius_target_sq inp hsSq]
  have hle : (Nat.sqrt m : ℝ) ≤ (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  unfold sampleZRadius
  push_cast
  linarith only [hle]

private theorem two_mul_sampleZRadius_add_one_le (inp : SampleZInput) (hsSq : 0 < inp.sSq)
    (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ)) :
    ((2 * sampleZRadius inp + 1 : ℕ) : ℝ) ≤
      (2 * (inp.tail : ℝ) + 6) * Real.sqrt (inp.sSq : ℝ) := by
  have hR := sampleZRadius_le inp hsSq
  rw [add_mul]
  push_cast
  linarith only [hR, hs1]

/-- Extra internal fixed-point guard bits for `sampleZWeightNum`. -/
private def sampleZShift (tail prec : ℕ) : ℕ :=
  3 * Nat.clog 2 (tail + 3) + Nat.clog 2 (prec + 16) + 12

private theorem sampleZShift_bound (tail prec : ℕ) :
    2 * (4 * (tail + 3) ^ 2) * (4 * (prec + sampleZShift tail prec + 2) + 4) ≤
      2 ^ sampleZShift tail prec := by
  have hA_ge : tail + 3 ≤ 2 ^ Nat.clog 2 (tail + 3) := Nat.le_pow_clog Nat.one_lt_two _
  have hB_ge : prec + 16 ≤ 2 ^ Nat.clog 2 (prec + 16) := Nat.le_pow_clog Nat.one_lt_two _
  have hcT : Nat.clog 2 (tail + 3) ≤ 2 ^ Nat.clog 2 (tail + 3) :=
    (Nat.clog_le_self 2 (tail + 3)).trans hA_ge
  have hcP : Nat.clog 2 (prec + 16) ≤ 2 ^ Nat.clog 2 (prec + 16) :=
    (Nat.clog_le_self 2 (prec + 16)).trans hB_ge
  unfold sampleZShift
  generalize Nat.clog 2 (tail + 3) = cT at hA_ge hcT ⊢
  generalize Nat.clog 2 (prec + 16) = cP at hB_ge hcP ⊢
  rw [pow_add, pow_add, mul_comm 3, pow_mul]
  generalize 2 ^ cT = A at hA_ge hcT ⊢
  generalize 2 ^ cP = B at hB_ge hcP ⊢
  have hK : 4 * (tail + 3) ^ 2 ≤ 4 * A ^ 2 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hA_ge 2)
  have hfac : 4 * (prec + (cT * 3 + cP + 12) + 2) + 4 ≤ 23 * (A * B) := by
    have hAB1 := Nat.mul_le_mul hcT (show 16 ≤ B by omega)
    have hAB2 := Nat.mul_le_mul (show 3 ≤ A by omega) hB_ge
    have hAB3 := Nat.mul_le_mul (show 3 ≤ A by omega) hcP
    omega
  calc
    2 * (4 * (tail + 3) ^ 2) * (4 * (prec + (cT * 3 + cP + 12) + 2) + 4) ≤
        2 * (4 * A ^ 2) * (23 * (A * B)) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hfac
    _ = 184 * (A ^ 3 * B) := by ring
    _ ≤ 2 ^ 12 * (A ^ 3 * B) := Nat.mul_le_mul_right _ (by decide)
    _ = A ^ 3 * B * 2 ^ 12 := by ring

private theorem computableInPolyTime_sampleZShift :
    ComputableInPolyTime (fun p : ℕ × ℕ => sampleZShift p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold sampleZShift
  have hT := binary_clog_two.comp
    (unary_to_binary.comp (unary_add' (fst encUnary encUnary) (const 3)))
  have hP := binary_clog_two.comp
    (unary_to_binary.comp (unary_add' (snd encUnary encUnary) (const 16)))
  exact unary_add' (unary_add' (unary_mul' (const 3) hT) hP) (const 12)

/-- Squared normalized rational distance `(x - c)² / s²`. -/
private def sampleZRatArg (inp : SampleZInput) (x : ℤ) : ℚ :=
  ((x : ℚ) - inp.center) ^ 2 / inp.sSq

section SampleZWeightPolyTime
attribute [local irreducible] SampleZInput.enc encRat encIntBin encNat encUnary

@[local fun_prop]
private theorem computableInPolyTime_sampleZRatArg :
    ComputableInPolyTime (fun p : SampleZInput × ℤ => sampleZRatArg p.1 p.2)
      (encPair SampleZInput.enc encIntBin) encRat := by
  fun_prop [sampleZRatArg]

/-- Fixed-point scaled exponent `zFp = ⌊piApprox qBits * r / K⌋` for `sampleZWeightNum`. -/
private def sampleZZFp (inp : SampleZInput) (x : ℤ) : ℕ :=
  let qBits := inp.prec + sampleZShift inp.tail inp.prec
  let K := 4 * (inp.tail + 3) ^ 2
  let r := sampleZRatArg inp x
  (piApprox qBits * r.num.natAbs) / (r.den * K)

@[local fun_prop]
private theorem computableInPolyTime_sampleZK :
    ComputableInPolyTime (fun inp : SampleZInput => 4 * (inp.tail + 3) ^ 2)
      SampleZInput.enc encUnary := by
  fun_prop

private theorem computableInPolyTime_sampleZShiftOfInput :
    ComputableInPolyTime (fun inp : SampleZInput => sampleZShift inp.tail inp.prec)
      SampleZInput.enc encUnary :=
  computableInPolyTime_sampleZShift.comp
    (g := fun inp : SampleZInput => (inp.tail, inp.prec)) (by fun_prop)

private theorem computableInPolyTime_sampleZQBits :
    ComputableInPolyTime (fun inp : SampleZInput => inp.prec + sampleZShift inp.tail inp.prec)
      SampleZInput.enc encUnary :=
  unary_add' (by fun_prop) computableInPolyTime_sampleZShiftOfInput

private theorem computableInPolyTime_sampleZZFp :
    ComputableInPolyTime (fun p : SampleZInput × ℤ => sampleZZFp p.1 p.2)
      (encPair SampleZInput.enc encIntBin) encNat := by
  have hpi := computableInPolyTime_piApprox.comp
    (computableInPolyTime_sampleZQBits.comp (fst SampleZInput.enc encIntBin))
  have hK := unary_to_binary.comp
    (computableInPolyTime_sampleZK.comp (fst SampleZInput.enc encIntBin))
  have hr := computableInPolyTime_sampleZRatArg
  exact binary_div' (binary_mul' hpi (by fun_prop)) (binary_mul' (by fun_prop) hK)

/-- Numerator `w ≤ 2 ^ inp.prec` approximating `2 ^ inp.prec * exp(-π (x - c)² / s²)` in
polynomial time. Returns `0` if `inp.sSq ≤ 0`. -/
private def sampleZWeightNum (inp : SampleZInput) (x : ℤ) : ℕ :=
  if inp.sSq ≤ 0 then 0
  else
    let shift := sampleZShift inp.tail inp.prec
    let qBits := inp.prec + shift
    let K := 4 * (inp.tail + 3) ^ 2
    let raw := expNegPow qBits (sampleZZFp inp x) K
    min (2 ^ inp.prec) ((raw + 2 ^ (shift - 1)) / 2 ^ shift)

private theorem sampleZWeightNum_le (inp : SampleZInput) (x : ℤ) :
    sampleZWeightNum inp x ≤ 2 ^ inp.prec := by
  unfold sampleZWeightNum
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

private theorem computableInPolyTime_sampleZWeightNum :
    ComputableInPolyTime (fun p : SampleZInput × ℤ => sampleZWeightNum p.1 p.2)
      (encPair SampleZInput.enc encIntBin) encNat := by
  have hfst := fst SampleZInput.enc encIntBin
  have hshift := computableInPolyTime_sampleZShiftOfInput.comp hfst
  have hqBits := computableInPolyTime_sampleZQBits.comp hfst
  have hK := computableInPolyTime_sampleZK.comp hfst
  have hraw : ComputableInPolyTime
      (fun p : SampleZInput × ℤ =>
        expNegPow (p.1.prec + sampleZShift p.1.tail p.1.prec) (sampleZZFp p.1 p.2)
          (4 * (p.1.tail + 3) ^ 2))
      (encPair SampleZInput.enc encIntBin) encNat :=
    ((hqBits.prod computableInPolyTime_sampleZZFp).prod hK).trans computableInPolyTime_expNegPow
  exact ite_decide (condition := fun p : SampleZInput × ℤ => p.1.sSq ≤ 0) (by fun_prop) (const 0)
    (binary_min' (by fun_prop) (binary_div' (binary_add' hraw (by fun_prop)) (by fun_prop)))

end SampleZWeightPolyTime
attribute [local fun_prop] computableInPolyTime_sampleZWeightNum

/-- Map a finite index `i : Fin (2 * R + 1)` to `cFloor - R + i : ℤ`. -/
private def finToInt (cFloor : ℤ) (R : ℕ) (i : Fin (2 * R + 1)) : ℤ :=
  cFloor - (R : ℤ) + (i.val : ℤ)

private theorem finToInt_injective (cFloor : ℤ) (R : ℕ) :
    Function.Injective (finToInt cFloor R) := by
  intro i j h
  unfold finToInt at h
  ext
  omega

/-- The floor `⌊c⌋` of the center satisfies `⌊c⌋ ≤ c < ⌊c⌋ + 1` over `ℝ`. -/
private theorem center_floor_bounds (inp : SampleZInput) :
    ((inp.center.floor : ℤ) : ℝ) ≤ inp.center ∧ (inp.center : ℝ) < inp.center.floor + 1 :=
  ⟨by exact_mod_cast Int.floor_le inp.center, by exact_mod_cast Int.lt_floor_add_one inp.center⟩

private theorem finToInt_abs_sub_le (inp : SampleZInput) (hsSq : 0 < inp.sSq)
    (i : Fin (2 * sampleZRadius inp + 1)) :
    |(finToInt inp.center.floor (sampleZRadius inp) i : ℝ) - (inp.center : ℝ)| ≤
      (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) + 3 := by
  have hR := sampleZRadius_le inp hsSq
  have hfl := center_floor_bounds inp
  have hi_le : (i.val : ℝ) ≤ 2 * (sampleZRadius inp : ℝ) := by
    exact_mod_cast (by omega : i.val ≤ 2 * sampleZRadius inp)
  rw [finToInt, abs_le]
  push_cast
  constructor <;> linarith only [hR, hfl.1, hfl.2, hi_le, (Nat.cast_nonneg i.val : (0 : ℝ) ≤ _)]

private theorem abs_sampleZWeightNum_div_sub_gaussianWeight_le
    (inp : SampleZInput) (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ))
    (i : Fin (2 * sampleZRadius inp + 1)) :
    let x := finToInt (inp.center.floor) (sampleZRadius inp) i
    |(sampleZWeightNum inp x : ℝ) / (2 : ℝ) ^ inp.prec -
        gaussianWeight (Real.sqrt (inp.sSq : ℝ)) ((x : ℝ) - (inp.center : ℝ))| ≤
      (2 : ℝ) ^ (-(inp.prec : ℤ)) := by
  intro x
  set s : ℝ := Real.sqrt (inp.sSq : ℝ)
  let R : ℕ := sampleZRadius inp
  set shift : ℕ := sampleZShift inp.tail inp.prec
  set qBits : ℕ := inp.prec + shift
  set K : ℕ := 4 * (inp.tail + 3) ^ 2
  set piFp : ℕ := piApprox qBits
  set r : ℚ := sampleZRatArg inp x
  set zFp : ℕ := sampleZZFp inp x
  set raw : ℕ := expNegPow qBits zFp K
  have hshift12 : 12 ≤ shift := by dsimp only [shift, sampleZShift]; omega
  have hqBits12 : 12 ≤ qBits := by omega
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ inp.prec := by positivity
  have h2q : (2 : ℝ) ^ qBits = (2 : ℝ) ^ inp.prec * (2 : ℝ) ^ shift := pow_add _ _ _
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hs0 : 0 < s := by linarith only [hs1]
  have hs_sq : s ^ 2 = (inp.sSq : ℝ) := Real.sq_sqrt (by exact_mod_cast hsSq.le)
  have hr_nonneg : (0 : ℚ) ≤ r := div_nonneg (sq_nonneg _) hsSq.le
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr_nonneg
  have hr_cast : (r : ℝ) = ((x : ℝ) - (inp.center : ℝ)) ^ 2 / s ^ 2 := by
    dsimp only [r, sampleZRatArg]; rw [hs_sq]; push_cast; rfl
  have hr_nat : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := rat_eq_natAbs_div_den hr_nonneg
  have hx_dist : |(x : ℝ) - (inp.center : ℝ)| ≤ ((inp.tail : ℝ) + 3) * s := by
    have h1 := finToInt_abs_sub_le inp hsSq i
    dsimp only [x, s] at h1 ⊢
    linarith only [h1, hs1]
  have hr_div_K : (r : ℝ) / (K : ℝ) ≤ 1 / 4 := by
    have hsq : ((x : ℝ) - (inp.center : ℝ)) ^ 2 ≤ (((inp.tail : ℝ) + 3) * s) ^ 2 :=
      sq_le_sq' (abs_le.mp hx_dist).1 (abs_le.mp hx_dist).2
    have hK_r : (K : ℝ) = 4 * ((inp.tail : ℝ) + 3) ^ 2 := by dsimp only [K]; push_cast; ring
    rw [hr_cast, hK_r, div_div, div_le_iff₀ (by positivity)]
    linarith only [hsq]
  have hrK0 : 0 ≤ (r : ℝ) / (K : ℝ) := by positivity
  set zReal : ℝ := Real.pi * (r : ℝ) / (K : ℝ)
  have hzReal : zReal = Real.pi * ((r : ℝ) / (K : ℝ)) := mul_div_assoc _ _ _
  have hzReal0 : 0 ≤ zReal := by rw [hzReal]; positivity
  have hpiErr : |(piFp : ℝ) / (2 : ℝ) ^ qBits - Real.pi| ≤ 1 / (2 : ℝ) ^ qBits := by
    have h := abs_piApprox_div_sub_pi_le qBits
    rwa [zpow_neg, zpow_natCast, ← one_div] at h
  have hdenK_pos : (0 : ℝ) < ((r.den * K : ℕ) : ℝ) := by positivity
  -- `zFp / 2 ^ qBits` is the floor of `(piFp / 2 ^ qBits) * (r / K)` at scale `2 ^ qBits`.
  have hexact : ((piFp * r.num.natAbs : ℕ) : ℝ) / ((r.den * K : ℕ) : ℝ) / (2 : ℝ) ^ qBits =
      ((piFp : ℝ) / (2 : ℝ) ^ qBits) * ((r : ℝ) / (K : ℝ)) := by
    rw [hr_nat]; push_cast; ring
  have hzFp_le_exact : (zFp : ℝ) / (2 : ℝ) ^ qBits ≤
      ((piFp : ℝ) / (2 : ℝ) ^ qBits) * ((r : ℝ) / (K : ℝ)) := by
    rw [← hexact]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ hdenK_pos).mpr ?_) h2q_pos.le
    exact_mod_cast Nat.div_mul_le_self (piFp * r.num.natAbs) (r.den * K)
  have hzFp_gt_exact :
      ((piFp : ℝ) / (2 : ℝ) ^ qBits) * ((r : ℝ) / (K : ℝ)) - 1 / (2 : ℝ) ^ qBits <
        (zFp : ℝ) / (2 : ℝ) ^ qBits := by
    have h1 : ((piFp * r.num.natAbs : ℕ) : ℝ) / ((r.den * K : ℕ) : ℝ) < (zFp : ℝ) + 1 := by
      rw [div_lt_iff₀' hdenK_pos]
      exact_mod_cast Nat.lt_mul_div_succ (piFp * r.num.natAbs) (Nat.mul_pos r.den_pos hKpos)
    have h3 := div_lt_div_of_pos_right h1 h2q_pos
    rw [hexact, add_div] at h3
    linarith only [h3]
  have hzErr : |zReal - (zFp : ℝ) / (2 : ℝ) ^ qBits| ≤ 2 / (2 : ℝ) ^ qBits := by
    have hpi1 := mul_le_mul_of_nonneg_right (abs_le.mp hpiErr).1 hrK0
    have hpi2 := mul_le_mul_of_nonneg_right (abs_le.mp hpiErr).2 hrK0
    have hq4 := mul_le_mul_of_nonneg_left hr_div_K (one_div_pos.mpr h2q_pos).le
    have h2 : 2 / (2 : ℝ) ^ qBits = 2 * (1 / (2 : ℝ) ^ qBits) := by ring
    rw [hzReal, abs_le, h2]
    constructor <;> linarith only [hpi1, hpi2, hq4, hzFp_le_exact, hzFp_gt_exact,
      one_div_pos.mpr h2q_pos]
  have hzFp_le : zFp ≤ 2 ^ qBits := by
    have h2q : (4096 : ℝ) ≤ (2 : ℝ) ^ qBits := by
      have : 2 ^ 12 ≤ 2 ^ qBits := Nat.pow_le_pow_right (by omega) hqBits12
      exact_mod_cast this
    have hzReal_le : zReal ≤ 3.15 / 4 := by
      rw [hzReal]
      linarith only [mul_le_mul (Real.pi_lt_d4.trans (by norm_num : (3.1416 : ℝ) < 3.15)).le
        hr_div_K hrK0 (by norm_num)]
    have h2div : 2 / (2 : ℝ) ^ qBits ≤ 2 / 4096 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2q
    have hzFp_lt : (zFp : ℝ) / (2 : ℝ) ^ qBits ≤ 1 := by
      linarith only [(abs_le.mp hzErr).1, hzReal_le, h2div]
    exact_mod_cast (div_le_one h2q_pos).mp hzFp_lt
  have hexp_err := abs_expNegPow_div_sub_exp_le qBits zFp K hzFp_le hzReal0 hzErr
  have hKz : -(K : ℝ) * zReal = -Real.pi * ‖(x : ℝ) - (inp.center : ℝ)‖ ^ 2 / s ^ 2 := by
    dsimp only [zReal]
    rw [hr_cast, Real.norm_eq_abs, sq_abs]
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    field_simp
  have hraw_err : |(raw : ℝ) / (2 : ℝ) ^ qBits -
      gaussianWeight s ((x : ℝ) - (inp.center : ℝ))| ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ inp.prec := by
    have hb_nat : 2 * (K * (4 * (qBits + 2) + 4)) ≤ 2 ^ shift := by
      simpa only [K, qBits, shift, Nat.mul_assoc] using sampleZShift_bound inp.tail inp.prec
    have hb_r : 2 * ((K : ℝ) * (4 * ((qBits : ℝ) + 2) + 4)) ≤ (2 : ℝ) ^ shift := by
      exact_mod_cast hb_nat
    have hbound : (K : ℝ) * (4 * ((qBits : ℝ) + 2) + 4) / (2 : ℝ) ^ qBits ≤
        (1 / 2 : ℝ) / (2 : ℝ) ^ inp.prec := by
      rw [div_le_div_iff₀ h2q_pos h2p_pos, h2q]
      linarith only [mul_le_mul_of_nonneg_left hb_r h2p_pos.le]
    unfold gaussianWeight
    rw [← hKz]
    exact hexp_err.trans hbound
  have hround_le : (raw + 2 ^ (shift - 1)) / 2 ^ shift ≤ 2 ^ inp.prec := by
    have h1 : raw + 2 ^ (shift - 1) < (2 ^ inp.prec + 1) * 2 ^ shift := by
      have hraw_le : raw ≤ 2 ^ qBits := expNegPow_le qBits zFp K
      have h2q : 2 ^ qBits = 2 ^ inp.prec * 2 ^ shift := pow_add _ _ _
      have hhalf : 2 ^ (shift - 1) < 2 ^ shift := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.add_mul, one_mul]
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr h1)
  have hw_eq : sampleZWeightNum inp x = (raw + 2 ^ (shift - 1)) / 2 ^ shift := by
    unfold sampleZWeightNum
    rw [ite_eq_right (not_le.mpr hsSq)]
    exact Nat.min_eq_right hround_le
  have hshift_err : |(((raw + 2 ^ (shift - 1)) / 2 ^ shift : ℕ) : ℝ) -
      (raw : ℝ) / (2 : ℝ) ^ shift| ≤ 1 / 2 :=
    abs_div_two_pow_round_sub_le raw shift (by omega)
  have hshift_scaled :
      |(((raw + 2 ^ (shift - 1)) / 2 ^ shift : ℕ) : ℝ) / (2 : ℝ) ^ inp.prec -
          (raw : ℝ) / (2 : ℝ) ^ qBits| ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ inp.prec := by
    rw [h2q, ← div_div, div_right_comm (raw : ℝ), ← sub_div, abs_div, abs_of_pos h2p_pos]
    exact div_le_div_of_nonneg_right hshift_err h2p_pos.le
  rw [hw_eq, zpow_neg, zpow_natCast]
  exact (abs_sub_le _ ((raw : ℝ) / (2 : ℝ) ^ qBits) _).trans
    ((add_le_add hshift_scaled hraw_err).trans_eq (by ring))

/-- Non-dependent single-block rejection specification for `sampleZ` outputting `Option ℤ`. -/
private def sampleZIntSpec (inp : SampleZInput) : BlockRejectionSpec ℤ where
  width := Nat.clog 2 (2 * sampleZRadius inp + 1) + inp.prec
  attempt bits :=
    let R := sampleZRadius inp
    let k := Nat.clog 2 (2 * R + 1)
    let idx := Cslib.BitString.binaryValue (bits.take k)
    let coin := Cslib.BitString.binaryValue (bits.drop k)
    if idx < 2 * R + 1 then
      let x : ℤ := inp.center.floor - (R : ℤ) + (idx : ℤ)
      if coin < sampleZWeightNum inp x then some x else none
    else none

/-- Finite-parameter strict-PPT capped-trial 1-D discrete Gaussian sampler after
[GentryPeikertVaikuntanathan2008], §4.1, Lemma 4.3 (p. 15). Proposals are drawn uniformly from the
padded integer interval `[⌊c⌋ - R, ⌊c⌋ + R]` about `⌊c⌋` (with `R = ⌊√⌊t² · s²⌋⌋ + 2`), which
contains the paper's window `ℤ ∩ [c - s · t, c + s · t]`; the asymptotic `ω(log n)` endpoint is not
formalized here (tracked in [#6861](https://github.com/cslib-community/cslib-frontier/issues/6861)
and [#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)). -/
noncomputable def sampleZ (inp : SampleZInput) : ProbComp ℤ :=
  sampleBlockCapped (sampleZIntSpec inp) (inp.center.floor) inp.maxTrials

section SampleZAttemptPolyTime
attribute [local irreducible] SampleZInput.enc encRat encIntBin encNat encUnary

@[local fun_prop]
private theorem computableInPolyTime_sampleZBitWidth :
    ComputableInPolyTime (fun inp : SampleZInput => Nat.clog 2 (2 * sampleZRadius inp + 1))
      SampleZInput.enc encUnary := by
  fun_prop

private theorem computableInPolyTime_sampleZAttempt :
    ComputableInPolyTime
      (fun p : SampleZInput × List Bool => (sampleZIntSpec p.1).attempt p.2)
      (encPair SampleZInput.enc encBits) (encOption encIntBin) := by
  have hfst := fst SampleZInput.enc encBits
  have hsnd := snd SampleZInput.enc encBits
  have hk := computableInPolyTime_sampleZBitWidth.comp hfst
  have hidx := bitsBinaryValue.comp (bitsTakeWithInput hsnd hk)
  have hcoin := bitsBinaryValue.comp (bitsDropWithInput hsnd hk)
  have hx : ComputableInPolyTime
      (fun p : SampleZInput × List Bool =>
        p.1.center.floor - (sampleZRadius p.1 : ℤ) + (Cslib.BitString.binaryValue
          (p.2.take (Nat.clog 2 (2 * sampleZRadius p.1 + 1))) : ℤ))
      (encPair SampleZInput.enc encBits) encIntBin := by
    fun_prop
  have hw := (hfst.prod hx).trans computableInPolyTime_sampleZWeightNum
  exact ite_decide (by fun_prop) (ite_decide (by fun_prop) (by fun_prop) (const none))
    (const none)

/-- Strict-PPT certificate for the 1-D discrete Gaussian sampler `sampleZ`. -/
theorem isPPTOn_sampleZ : IsPPTOn SampleZInput.enc encIntBin sampleZ :=
  isPPTOn_sampleBlockCapped (by fun_prop) (by fun_prop [sampleZIntSpec])
    computableInPolyTime_sampleZAttempt (by fun_prop)

end SampleZAttemptPolyTime

/-! ### 2. Distribution analysis of `sampleZ` via `CloseTo` -/

private def sampleZFinSpec (inp : SampleZInput) :
    BlockRejectionSpec (Fin (2 * sampleZRadius inp + 1)) where
  width := Nat.clog 2 (2 * sampleZRadius inp + 1) + inp.prec
  attempt bits :=
    let R := sampleZRadius inp
    let k := Nat.clog 2 (2 * R + 1)
    let idx := Cslib.BitString.binaryValue (bits.take k)
    let coin := Cslib.BitString.binaryValue (bits.drop k)
    if h : idx < 2 * R + 1 then
      let i : Fin (2 * R + 1) := ⟨idx, h⟩
      if coin < sampleZWeightNum inp (finToInt (inp.center.floor) R i) then some i else none
    else none

private theorem eval_sampleZ_eq_map_runCapped (inp : SampleZInput) :
    ProbComp.eval (sampleZ inp) =
      ((sampleZFinSpec inp).runCapped ⟨sampleZRadius inp, by omega⟩ inp.maxTrials).map
        (finToInt (inp.center.floor) (sampleZRadius inp)) := by
  have hdec := BlockRejectionSpec.decodeTrials_map (sampleZFinSpec inp)
    (finToInt (inp.center.floor) (sampleZRadius inp)) (sampleZIntSpec inp) rfl (fun bits => by
      dsimp only [sampleZIntSpec, sampleZFinSpec, finToInt]
      split_ifs <;> simp [*, finToInt])
  rw [sampleZ, eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    BlockRejectionSpec.runCapped, BlockRejectionSpec.runTrials, BlockRejectionSpec.runTrials]
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  have hw : (sampleZIntSpec inp).width = (sampleZFinSpec inp).width := rfl
  rw [hw]
  congr 1
  funext bits
  simp only [Function.comp_apply, hdec]
  cases (sampleZFinSpec inp).decodeTrials inp.maxTrials bits <;> simp [finToInt]

/-- A single trial accepts proposal `i` with probability `w_i / 2^prec / 2^k`, where `w_i` is the
dyadic weight numerator of `i` and `k` is the index width. -/
private theorem sampleZFinSpec_singleLaw_some (inp : SampleZInput)
    (i : Fin (2 * sampleZRadius inp + 1)) :
    (sampleZFinSpec inp).singleLaw (some i) =
      ENNReal.ofReal ((sampleZWeightNum inp (finToInt inp.center.floor (sampleZRadius inp) i) : ℝ) /
        2 ^ inp.prec / 2 ^ Nat.clog 2 (2 * sampleZRadius inp + 1)) := by
  classical
  set k := Nat.clog 2 (2 * sampleZRadius inp + 1)
  set w := sampleZWeightNum inp (finToInt inp.center.floor (sampleZRadius inp) i)
  -- The trial decodes an index value and a coin value from the two halves of its block.
  let g : ℕ → ℕ → Option (Fin (2 * sampleZRadius inp + 1)) := fun idx coin =>
    if h : idx < 2 * sampleZRadius inp + 1 then
      if coin < sampleZWeightNum inp (finToInt inp.center.floor (sampleZRadius inp) ⟨idx, h⟩)
      then some ⟨idx, h⟩ else none
    else none
  have hlaw : (sampleZFinSpec inp).singleLaw =
      (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun idx =>
        (PMF.uniformOfFintype (Fin (2 ^ inp.prec))).map fun coin => g idx.val coin.val := by
    rw [BlockRejectionSpec.singleLaw, show (sampleZFinSpec inp).width = k + inp.prec from rfl,
      show (sampleZFinSpec inp).attempt = fun tape =>
        g (BitString.binaryValue (tape.take k)) (BitString.binaryValue (tape.drop k)) from rfl,
      BitString.uniformList_map_split k inp.prec fun a b =>
        g (BitString.binaryValue a) (BitString.binaryValue b)]
    refine (PMF.bind_map _ BitString.binaryValue fun idx =>
      (BitString.uniformList inp.prec).map fun b => g idx (BitString.binaryValue b)).symm.trans ?_
    rw [BitString.uniformList_binaryValue, PMF.bind_map]
    congr 1 with idx : 1
    refine (PMF.map_comp BitString.binaryValue _ (g idx)).symm.trans ?_
    rw [BitString.uniformList_binaryValue, PMF.map_comp]
    rfl
  have hi_lt : i.val < 2 ^ k := i.isLt.trans_le (Nat.le_pow_clog (by omega) _)
  rw [hlaw, PMF.bind_apply, tsum_eq_single ⟨i.val, hi_lt⟩]
  · -- Only the index of `i` contributes, and its coin accepts exactly below `w`.
    have hmap : (fun coin : Fin (2 ^ inp.prec) => g i.val coin.val) =
        (fun b : Bool => if b then some i else none) ∘ fun coin => decide (coin.val < w) := by
      funext coin
      simp only [g, i.isLt, ↓reduceDIte, Function.comp_apply, decide_eq_true_eq]
      rfl
    have hinj : Function.Injective fun b : Bool => if b then some i else none := by
      intro a b h; cases a <;> cases b <;> simp_all
    rw [hmap, ← PMF.map_comp]
    refine (congrArg _ (PMF.map_apply_of_injective _ hinj true)).trans ?_
    rw [uniformFin_decide_lt, min_eq_right (sampleZWeightNum_le inp _),
      PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_eq_inv_mul]
    rfl
  · intro idx hne
    refine mul_eq_zero_of_right _ ((PMF.map_apply _ _ _).trans
      (tsum_eq_zero_iff.mpr fun coin => ?_))
    have hne_val : i.val ≠ idx.val := fun h => hne (Fin.ext h.symm)
    simp only [g]
    split_ifs <;> simp_all [Fin.ext_iff]

/-- The law on `Fin n` proportional to nonnegative real weights `w` with positive total. -/
private noncomputable def finWeightLaw {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) : PMF (Fin n) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i / ∑ j, w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hw i) hW.le, ← Finset.sum_div,
      div_self hW.ne', ENNReal.ofReal_one])

private theorem finWeightLaw_apply {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (i : Fin n) :
    finWeightLaw w hw hW i = ENNReal.ofReal (w i / ∑ j, w j) :=
  rfl

/-- Elementary `dist` bound between the normalized laws of two finite weight vectors. -/
private theorem dist_finWeightLaw_le {n : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hU : 0 < ∑ i, u i) (hV : 0 < ∑ i, v i) :
    dist (finWeightLaw u hu hU) (finWeightLaw v hv hV) ≤ (∑ i, |u i - v i|) / ∑ i, v i := by
  set U := ∑ i, u i
  set V := ∑ i, v i
  rw [PMF.dist_eq]
  have hterm (i : Fin n) :
      |(finWeightLaw u hu hU i).toReal - (finWeightLaw v hv hV i).toReal| ≤
        |u i - v i| / V + (u i / U) * (|V - U| / V) := by
    rw [finWeightLaw_apply, finWeightLaw_apply, ENNReal.toReal_ofReal (div_nonneg (hu i) hU.le),
      ENNReal.toReal_ofReal (div_nonneg (hv i) hV.le)]
    have hsplit : u i / U - v i / V = (u i - v i) / V + (u i / U) * ((V - U) / V) := by
      field_simp; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos hV, abs_of_nonneg (hu i), abs_of_pos hU]
  have hVU : |V - U| ≤ ∑ i, |u i - v i| := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : ∑ i, |(finWeightLaw u hu hU i).toReal - (finWeightLaw v hv hV i).toReal| ≤
      (∑ i, |u i - v i|) / V + |V - U| / V := calc
    _ ≤ ∑ i, (|u i - v i| / V + (u i / U) * (|V - U| / V)) := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, |u i - v i|) / V + |V - U| / V := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
        div_self hU.ne', one_mul]
  linarith only [hsum, div_le_div_of_nonneg_right hVU hV.le]

/-- Finite-parameter strict-PPT `CloseTo` step for `sampleZ` against `discreteGaussianInt` under
the 1-D dual-mass premise `ρ_{1/s}(ℤ* \ {0}) ≤ ε ≤ 1 / 2`, after
[GentryPeikertVaikuntanathan2008], §4.1, Lemmas 4.2–4.3 (pp. 14–15); the asymptotic `ω(log n)`
endpoint is not formalized here (tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861) and
[#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)). -/
theorem closeTo_eval_sampleZ_discreteGaussian
    (inp : SampleZInput) (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ))
    (ht : 1 ≤ inp.tail) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hdual : ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
      (1 / Real.sqrt (inp.sSq : ℝ)) 0 - 1 ≤ ε)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleZ inp))
      (discreteGaussianInt (Real.sqrt (inp.sSq : ℝ)) (by positivity) (inp.center : ℝ))
      (ENNReal.ofReal
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)))) := by
  set s : ℝ := Real.sqrt (inp.sSq : ℝ)
  have hs : 0 < s := by positivity
  set c : ℝ := (inp.center : ℝ)
  set cF : ℤ := inp.center.floor
  set R : ℕ := sampleZRadius inp
  set k : ℕ := Nat.clog 2 (2 * R + 1)
  set T : ℝ := 2 * (inp.tail : ℝ) + 6
  set μ : PMF ℤ := discreteGaussianInt s hs c
  set M : ℝ := ZLattice.gaussianMass intLatticeReal s c
  have hM : 0 < M := ZLattice.gaussianMass_pos intLatticeReal s hs c
  have hμ (x : ℤ) : μ x = ENNReal.ofReal (gaussianWeight s ((x : ℝ) - c) / M) := by
    rw [ENNReal.ofReal_div_of_pos hM]
    exact discreteGaussianInt_apply s hs c x
  set tailErr : ℝ := (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2))
  have htail := ZLattice.discreteGaussian_real_abs_sub_ge_le_of_dual_mass_le intLatticeReal
    s hs c (Nat.cast_nonneg inp.tail) ε (by linarith only [hε]) hdual
  have htailErr0 : 0 ≤ tailErr := by
    have : 0 < 1 - ε := by linarith only [hε]
    positivity
  have htailErr_le_half : tailErr ≤ 1 / 2 := by
    have ht1 : (1 : ℝ) ≤ (inp.tail : ℝ) := by exact_mod_cast ht
    have hpi := mul_le_mul Real.pi_gt_three.le (one_le_pow₀ ht1 (n := 2)) zero_le_one
      Real.pi_pos.le
    have hexp : Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2) ≤ 1 / 16 := calc
      _ ≤ Real.exp (-1) ^ 3 := by
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by push_cast; linarith only [hpi])
      _ ≤ 0.3678794412 ^ 3 := by gcongr; exact Real.exp_neg_one_lt_d9.le
      _ ≤ 1 / 16 := by norm_num
    have hrat : (1 + ε) / (1 - ε) ≤ 3 :=
      (div_le_iff₀ (by linarith only [hε])).mpr (by linarith only [hε])
    calc tailErr ≤ 3 * (2 * (1 / 16)) := by dsimp only [tailErr]; gcongr
      _ ≤ 1 / 2 := by norm_num
  -- 1. The proposal window `S = image (finToInt cF R) univ` contains `{x | |x - c| < t * s}`.
  let f := finToInt cF R
  let S : Finset ℤ := Finset.univ.image f
  have hfloor := center_floor_bounds inp
  have hnotS_tail : ∀ x : ℤ, x ∉ (S : Set ℤ) → (inp.tail : ℝ) * s ≤ |(x : ℝ) - c| := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hR := lt_sampleZRadius_sub_one inp hsSq
    have hlow : cF - (R : ℤ) - 1 < x := Int.cast_lt (R := ℝ) |>.mp <| by
      push_cast; linarith only [hfloor.1, hR, (abs_lt.mp hlt).1]
    have hhigh : x < cF + (R : ℤ) + 1 := Int.cast_lt (R := ℝ) |>.mp <| by
      push_cast; linarith only [hfloor.2, hR, (abs_lt.mp hlt).2]
    refine hx (Finset.mem_image.mpr ⟨⟨(x - (cF - (R : ℤ))).toNat, by omega⟩, Finset.mem_univ _, ?_⟩)
    dsimp only [f, finToInt]
    omega
  have hcompl_le : μ.toOuterMeasure (S : Set ℤ)ᶜ ≤ ENNReal.ofReal tailErr := by
    rw [show μ = _ from discreteGaussianInt_eq_map s hs c, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono fun z hz => ?_).trans htail
    simpa only [Set.mem_ofPred_eq, coe_intLatticeRealEquiv_symm] using hnotS_tail _ hz
  -- 2. Truncated weights `v i = ρ_s(x_i - c)` and approximate weights `u i = w_i / 2^prec`.
  let v : Fin (2 * R + 1) → ℝ := fun i => gaussianWeight s ((f i : ℝ) - c)
  let u : Fin (2 * R + 1) → ℝ := fun i => (sampleZWeightNum inp (f i) : ℝ) / 2 ^ inp.prec
  have hv (i : Fin (2 * R + 1)) : 0 ≤ v i := (gaussianWeight_pos _ _).le
  have hu (i : Fin (2 * R + 1)) : 0 ≤ u i := by positivity
  set V : ℝ := ∑ i, v i
  set U : ℝ := ∑ i, u i
  -- The window carries mass `V / M ≥ 1 - tailErr`, and `M ≥ s / 2`, so `V ≥ s / 4`.
  have hVM : 1 - tailErr ≤ V / M := by
    have hS_mass : μ.toOuterMeasure (S : Set ℤ) = ENNReal.ofReal (V / M) := by
      rw [PMF.toOuterMeasure_apply_finset, Finset.sum_image (finToInt_injective cF R).injOn,
        Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hv i) hM.le]
      exact Finset.sum_congr rfl fun i _ => hμ _
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (V / M + tailErr) := by
      rw [ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg fun i _ => hv i) hM.le) htailErr0,
        ← hS_mass, ← PMF.toOuterMeasure_add_compl_ennreal μ S]
      gcongr
    linarith only [ENNReal.one_le_ofReal.mp h1]
  have hV_ge : s / 4 ≤ V := by
    have hIcc := (ZLattice.gaussianMass_mem_Icc_of_dual_mass_le intLatticeReal s hs ε hdual c).1
    rw [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hIcc
    have := (le_div_iff₀ hM).mp (by linarith only [hVM, htailErr_le_half] : 1 / 2 ≤ V / M)
    linarith only [this, hIcc, mul_le_mul_of_nonneg_right hε hs.le]
  have hV_pos : 0 < V := by linarith only [hs, hV_ge]
  -- `∑ |u i - v i| ≤ T * s / 2^prec ≤ s / 8`, so `U ≥ s / 8`.
  have hsum_diff : ∑ i, |u i - v i| ≤ T * s / 2 ^ inp.prec := calc
    _ ≤ ∑ _i : Fin (2 * R + 1), 1 / (2 : ℝ) ^ inp.prec := Finset.sum_le_sum fun i _ => by
        simpa only [zpow_neg, zpow_natCast, ← one_div] using
          abs_sampleZWeightNum_div_sub_gaussianWeight_le inp hsSq hs1 i
    _ = ((2 * R + 1 : ℕ) : ℝ) / 2 ^ inp.prec := by simp [div_eq_mul_inv]
    _ ≤ T * s / 2 ^ inp.prec := by gcongr; exact two_mul_sampleZRadius_add_one_le inp hsSq hs1
  have hU_ge : s / 8 ≤ U := by
    have hprec_r : 8 * T ≤ (2 : ℝ) ^ inp.prec := by dsimp only [T]; exact_mod_cast hprec
    have hdiff_le : T * s / 2 ^ inp.prec ≤ s / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right hprec_r hs.le]
    have hsub : V - U ≤ ∑ i, |u i - v i| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_sub_comm _ _)
    linarith only [hV_ge, hsub, hsum_diff, hdiff_le]
  have hU_pos : 0 < U := by linarith only [hs, hU_ge]
  let pApprox := finWeightLaw u hu hU_pos
  let pTrunc := finWeightLaw v hv hV_pos
  -- 3. Step 1 (Timeout): a trial accepts with probability `U / 2^k ≥ 1 / (16 T)`.
  have hsingle (i : Fin (2 * R + 1)) :
      (sampleZFinSpec inp).singleLaw (some i) = ENNReal.ofReal (u i / 2 ^ k) :=
    sampleZFinSpec_singleLaw_some inp i
  have haccept_eq : (sampleZFinSpec inp).acceptProb = ENNReal.ofReal (U / 2 ^ k) := by
    rw [BlockRejectionSpec.acceptProb_eq_tsum_some, tsum_fintype, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => hsingle i
  have hsingle_factor (i : Fin (2 * R + 1)) :
      (sampleZFinSpec inp).singleLaw (some i) = (sampleZFinSpec inp).acceptProb * pApprox i := by
    rw [hsingle, haccept_eq, finWeightLaw_apply, ← ENNReal.ofReal_mul (by positivity)]
    change _ = ENNReal.ofReal (U / 2 ^ k * (u i / U))
    congr 1
    field_simp
  have h2k_lt : (2 : ℝ) ^ k < 2 * T * s := by
    have hR1 : 1 < 2 * R + 1 := by have := sampleZRadius_ge_two inp; omega
    have hclog_lt : 2 ^ k < 2 * (2 * R + 1) := by
      have h2 : 2 ^ k.pred < 2 * R + 1 := Nat.pow_pred_clog_lt_self 2 hR1
      have hk_pos : 0 < k := Nat.clog_pos Nat.one_lt_two hR1
      rw [← Nat.succ_pred_eq_of_pos hk_pos, pow_succ]
      omega
    have hclog_r : (2 : ℝ) ^ k < 2 * ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast hclog_lt
    linarith only [hclog_r, two_mul_sampleZRadius_add_one_le inp hsSq hs1]
  have haccept_ge : 1 / (16 * T) ≤ U / 2 ^ k := calc
    1 / (16 * T) = (s / 8) / (2 * T * s) := by field_simp; ring
    _ ≤ U / 2 ^ k := div_le_div₀ (by positivity) hU_ge (by positivity) h2k_lt.le
  have hrej_le : ((sampleZFinSpec inp).rejectProb ^ inp.maxTrials).toReal ≤
      (1 - 1 / (16 * T)) ^ inp.maxTrials := by
    have hadd := (sampleZFinSpec inp).acceptProb_add_rejectProb
    rw [haccept_eq] at hadd
    have hadd_r := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (BlockRejectionSpec.rejectProb_ne_top _),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hadd_r
    rw [ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith only [hadd_r, haccept_ge]) _
  have hstep1 : CloseTo ((sampleZFinSpec inp).runCapped ⟨R, by omega⟩ inp.maxTrials) pApprox
      (ENNReal.ofReal ((1 - 1 / (16 * T)) ^ inp.maxTrials)) :=
    closeTo_of_dist_le_ofReal
      ((BlockRejectionSpec.dist_runCapped_le hsingle_factor ⟨R, by omega⟩ inp.maxTrials).trans
        hrej_le)
  -- 4. Step 2 (Approximation): `pApprox` vs `pTrunc`.
  have hstep2 : CloseTo pApprox pTrunc
      (ENNReal.ofReal ((8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec)) := by
    refine closeTo_of_dist_le_ofReal ((dist_finWeightLaw_le hu hv hU_pos hV_pos).trans ?_)
    calc
      (∑ i, |u i - v i|) / V ≤ (T * s / 2 ^ inp.prec) / (s / 4) :=
        div_le_div₀ (by positivity) hsum_diff (by positivity) hV_ge
      _ = (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec := by field_simp; ring
  -- 5. Step 3 (Truncation): `pTrunc.map f` is `μ` conditioned on `S`, of mass `≥ 1 - tailErr`.
  have hstep3 : CloseTo (pTrunc.map f) μ (ENNReal.ofReal tailErr) := by
    refine (CloseTo.of_le_apply htailErr0 fun x => ?_).symm
    by_cases hx : x ∈ S
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [PMF.map_apply_of_injective _ (finToInt_injective cF R), finWeightLaw_apply, hμ,
        ← ENNReal.ofReal_mul (by linarith only [htailErr_le_half])]
      refine ENNReal.ofReal_le_ofReal (calc
        (1 - tailErr) * (v i / V) ≤ V / M * (v i / V) :=
          mul_le_mul_of_nonneg_right hVM (div_nonneg (hv i) hV_pos.le)
        _ = v i / M := by field_simp)
    · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hx' => hx ?_, mul_zero]
      · exact zero_le
      obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx'
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  -- Combine all 3 steps via `CloseTo.map` and `CloseTo.trans`.
  rw [eval_sampleZ_eq_map_runCapped]
  have h123 := ((hstep1.trans hstep2).map f).trans hstep3
  have ht1 : 0 ≤ (1 - 1 / (16 * T)) ^ inp.maxTrials := ENNReal.toReal_nonneg.trans hrej_le
  have ht2 : 0 ≤ (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec := by positivity
  rwa [← ENNReal.ofReal_add ht1 ht2, ← ENNReal.ofReal_add (add_nonneg ht1 ht2) htailErr0] at h123

/-- Smoothing-parameter (`η_ε(ℤ) ≤ √sSq`) form of the finite-parameter strict-PPT `CloseTo` step
`closeTo_eval_sampleZ_discreteGaussian`, after [GentryPeikertVaikuntanathan2008], §4.1,
Lemmas 4.2–4.3 (pp. 14–15); the asymptotic `ω(log n)` endpoint is not formalized here (tracked in
[#6861](https://github.com/cslib-community/cslib-frontier/issues/6861) and
[#1213](https://github.com/cslib-community/cslib-frontier/issues/1213)). -/
theorem closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le
    (inp : SampleZInput) (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ))
    (ht : 1 ≤ inp.tail) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter intLatticeReal ε ≤ Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo (ProbComp.eval (sampleZ inp))
      (discreteGaussianInt (Real.sqrt (inp.sSq : ℝ)) (by positivity) (inp.center : ℝ))
      (ENNReal.ofReal
        ((1 - 1 / (16 * (2 * inp.tail + 6 : ℝ))) ^ inp.maxTrials
          + (8 * inp.tail + 24 : ℝ) / (2 : ℝ) ^ inp.prec
          + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)))) :=
  closeTo_eval_sampleZ_discreteGaussian inp hsSq hs1 ht hε.le hε_le
    ((ZLattice.smoothingParameter_le_iff intLatticeReal (by positivity) hε).mp hη) hprec

/-- Every point in the support of `sampleZ inp` lies within `(inp.tail : ℝ) * √(inp.sSq) + 3` of
`inp.center` for `0 < inp.sSq` (including the timeout fallback `inp.center.floor`). -/
theorem mem_support_sampleZ_abs_sub_le (inp : SampleZInput) (hsSq : 0 < inp.sSq) {z : ℤ}
    (hz : z ∈ (ProbComp.eval (sampleZ inp)).support) :
    |(z : ℝ) - (inp.center : ℝ)| ≤ (inp.tail : ℝ) * Real.sqrt (inp.sSq : ℝ) + 3 := by
  rw [eval_sampleZ_eq_map_runCapped] at hz
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact finToInt_abs_sub_le inp hsSq i

end Cslib.Probability
