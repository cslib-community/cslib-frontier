/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import Mathlib.Analysis.Complex.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gaussian-integer arithmetic and rational rounding for quantum strategy witnesses

Shared `ℤ × ℤ` Gaussian-integer encoding, arithmetic operations, polynomial-time `@[fun_prop]`
certificates, and denominator-`q` floor rounding convergence (`tendsto_roundGauss`) used to
discretize finite-dimensional quantum strategies in both
`CslibFrontier/Computability/Complexity/Classes/MIPStar/RE.lean` (`MIP* ⊆ RE`) and
`CslibFrontier/Computability/Complexity/Classes/MIPStar/ValueSemidecider.lean` (zero-gap `ω* > 1/2`
semidecision).

## Main definitions

* `Cslib.Complexity.MIPStar.GaussInt`, `Cslib.Complexity.MIPStar.encGaussInt`: Gaussian integers
  `ℤ × ℤ` and their binary encoding `encProd encIntBin encIntBin`.
* `Cslib.Complexity.MIPStar.gZero`, `Cslib.Complexity.MIPStar.gToComplex`,
  `Cslib.Complexity.MIPStar.gMul`, `Cslib.Complexity.MIPStar.gConj`,
  `Cslib.Complexity.MIPStar.gNormSq`, `Cslib.Complexity.MIPStar.gAbsL1`,
  `Cslib.Complexity.MIPStar.gSum`: exact Gaussian-integer operations and coercion to `ℂ`.
* `Cslib.Complexity.MIPStar.roundGauss`: componentwise floor rounding `(⌊q * z.re⌋, ⌊q * z.im⌋)`.

## Main results

* `Cslib.Complexity.MIPStar.gToComplex_mul`, `Cslib.Complexity.MIPStar.gToComplex_conj`,
  `Cslib.Complexity.MIPStar.gNormSq_cast`, `Cslib.Complexity.MIPStar.gAbsL1_cast`,
  `Cslib.Complexity.MIPStar.gToComplex_gSum`: homomorphic casts to `ℂ` and `ℝ`.
* `Cslib.Complexity.MIPStar.computableInPolyTime_gMul`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_gConj`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_gNormSq`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_gAbsL1`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_gSum`: `@[fun_prop]` polynomial-time certificates.
* `Cslib.Complexity.MIPStar.tendsto_roundGauss`:
  convergence of denominator-`q` rounded Gaussian rationals as `q → ∞`.

## References

* Direct `CslibFrontier` dependencies authored by Karn Seth (`Complexity/PolyTime/Int/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Filter Topology Turing.MultiTapeTM

/-- Gaussian integer represented as a pair of binary integers `(re, im)`. -/
abbrev GaussInt := ℤ × ℤ

/-- Binary encoding of Gaussian integers. -/
abbrev encGaussInt : GaussInt ↪ List Bool :=
  encProd encIntBin encIntBin

/-- Zero Gaussian integer `(0, 0)`. -/
@[expose] def gZero : GaussInt := (0, 0)

/-- Coercion from a Gaussian integer `ℤ × ℤ` to `ℂ`. -/
@[expose] def gToComplex (z : GaussInt) : ℂ := ⟨z.1, z.2⟩

/-- Product of two Gaussian integers. -/
@[expose] def gMul (z w : GaussInt) : GaussInt :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Complex conjugate of a Gaussian integer. -/
@[expose] def gConj (z : GaussInt) : GaussInt := (z.1, -z.2)

/-- Squared Euclidean norm `re² + im²` of a Gaussian integer. -/
@[expose] def gNormSq (z : GaussInt) : ℤ := z.1 * z.1 + z.2 * z.2

/-- `ℓ¹` norm `|re| + |im|` of a Gaussian integer. -/
@[expose] def gAbsL1 (z : GaussInt) : ℤ := (z.1.natAbs : ℤ) + (z.2.natAbs : ℤ)

/-- Componentwise sum of a list of Gaussian integers. -/
@[expose] def gSum (l : List GaussInt) : GaussInt :=
  ((l.map Prod.fst).sum, (l.map Prod.snd).sum)

/-- `gToComplex` is multiplicative with respect to `gMul`. -/
theorem gToComplex_mul (z w : GaussInt) :
    gToComplex (gMul z w) = gToComplex z * gToComplex w := by
  apply Complex.ext <;> simp [gToComplex, gMul]

/-- `gToComplex` maps `gConj` to complex conjugation. -/
theorem gToComplex_conj (z : GaussInt) :
    gToComplex (gConj z) = star (gToComplex z) := by
  apply Complex.ext <;> simp [gToComplex, gConj]

/-- `gNormSq` casts to the squared complex norm `‖gToComplex z‖ ^ 2`. -/
theorem gNormSq_cast (z : GaussInt) : (gNormSq z : ℝ) = ‖gToComplex z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, gNormSq]
  simp [gToComplex]

/-- `gAbsL1` casts to the `ℓ¹` norm `|re| + |im|` of `gToComplex z`. -/
theorem gAbsL1_cast (z : GaussInt) :
    (gAbsL1 z : ℝ) = |(gToComplex z).re| + |(gToComplex z).im| := by
  simp [gAbsL1, gToComplex]

/-- `gToComplex` distributes over `gSum`. -/
theorem gToComplex_gSum (l : List GaussInt) :
    gToComplex (gSum l) = (l.map gToComplex).sum := by
  induction l with
  | nil => apply Complex.ext <;> simp [gToComplex, gSum]
  | cons a l ih =>
    apply Complex.ext <;> simp [gToComplex, gSum, ← ih]

/-- Polynomial-time certificate for `gMul`. -/
@[fun_prop]
theorem computableInPolyTime_gMul {γ : Type} {encIn : γ ↪ List Bool} {z w : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt)
    (hw : ComputableInPolyTime w encIn encGaussInt) :
    ComputableInPolyTime (fun x => gMul (z x) (w x)) encIn encGaussInt := by
  polytime [gMul]

/-- Polynomial-time certificate for `gConj`. -/
@[fun_prop]
theorem computableInPolyTime_gConj {γ : Type} {encIn : γ ↪ List Bool} {z : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt) :
    ComputableInPolyTime (fun x => gConj (z x)) encIn encGaussInt := by
  polytime [gConj]

/-- Polynomial-time certificate for `gNormSq`. -/
@[fun_prop]
theorem computableInPolyTime_gNormSq {γ : Type} {encIn : γ ↪ List Bool} {z : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt) :
    ComputableInPolyTime (fun x => gNormSq (z x)) encIn encIntBin := by
  polytime [gNormSq]

/-- Polynomial-time certificate for `gAbsL1`. -/
@[fun_prop]
theorem computableInPolyTime_gAbsL1 {γ : Type} {encIn : γ ↪ List Bool} {z : γ → GaussInt}
    (hz : ComputableInPolyTime z encIn encGaussInt) :
    ComputableInPolyTime (fun x => gAbsL1 (z x)) encIn encIntBin := by
  have _ : ComputableInPolyTime (fun a : ℤ => (a.natAbs : ℤ)) encIntBin encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp ComputableInPolyTime.intBin_natAbs
  polytime [gAbsL1]

/-- Polynomial-time certificate for `gSum`. -/
@[fun_prop]
theorem computableInPolyTime_gSum {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List GaussInt}
    (hl : ComputableInPolyTime l encIn (encList encGaussInt)) :
    ComputableInPolyTime (fun x => gSum (l x)) encIn encGaussInt := by
  polytime [gSum]

/-- Componentwise floor rounding of `z : ℂ` at denominator `q : ℕ`. -/
@[expose] noncomputable def roundGauss (q : ℕ) (z : ℂ) : GaussInt :=
  (⌊(q : ℝ) * z.re⌋, ⌊(q : ℝ) * z.im⌋)

/-- Denominator-`q` floor approximations `q⁻¹ * ⌊q * x⌋` converge to `x` as `q → ∞`. -/
private theorem tendsto_roundReal (x : ℝ) :
    Tendsto (fun q : ℕ => (q : ℝ)⁻¹ * (⌊(q : ℝ) * x⌋ : ℝ)) atTop (nhds x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs,
    show (q : ℝ)⁻¹ * (⌊(q : ℝ) * x⌋ : ℝ) - x = (q : ℝ)⁻¹ * ((⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x) by
      field_simp [hqpos.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hqpos)]
  have habs : |(⌊(q : ℝ) * x⌋ : ℝ) - (q : ℝ) * x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor ((q : ℝ) * x)],
      by linarith [Int.floor_le ((q : ℝ) * x)]⟩
  exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hqpos.le)).trans_eq (mul_one _)

/-- Denominator-`q` Gaussian-rational approximations `(q : ℂ)⁻¹ * gToComplex (roundGauss q z)`
converge to `z` as `q → ∞`. -/
theorem tendsto_roundGauss (z : ℂ) :
    Tendsto (fun q : ℕ => ((q : ℂ)⁻¹) * gToComplex (roundGauss q z)) atTop (nhds z) := by
  have hcomb := ((Complex.continuous_ofReal.tendsto z.re).comp (tendsto_roundReal z.re)).add
    (((Complex.continuous_ofReal.tendsto z.im).comp (tendsto_roundReal z.im)).mul
      (tendsto_const_nhds (x := Complex.I)))
  rw [Complex.re_add_im] at hcomb
  refine hcomb.congr fun q => ?_
  have hqR : ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hqR]
  apply Complex.ext <;> simp [gToComplex, roundGauss]

end Cslib.Complexity.MIPStar
