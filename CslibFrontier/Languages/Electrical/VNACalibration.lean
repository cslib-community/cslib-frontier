/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Scattering
public import CslibFrontier.Foundations.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Analysis.Normed.Field.Basic
import CslibFrontier.Foundations.GroupTheory.Calibration.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# VNA error correction at one frequency

A vector network analyzer measures a device through unknown error boxes. It solves for the boxes
from measurements of known standards, then inverts them. At one frequency this is exact algebra
over a field `K` (the complex numbers for the semantics, the Gaussian rationals for exact
checks). This file states the classical error models, the calibration solves in closed form, and
proves that they are exact and how they respond to wrong standard definitions.

## One port: three terms and open-short-load

The one-port error box (`Cslib.Electrical.VNA.OnePortError`: directivity `D`, source match `S`,
reflection tracking `R`) is a two-port whose termination by the load `Γ` is the measured value
(`OnePortError.measure`, the Möbius map `Γ ↦ D + R Γ / (1 - S Γ)`, by
`Cslib.Electrical.TwoPort.terminate`). Correction is de-embedding (`OnePortError.correct`, by
`TwoPort.deembed`), exact when `R ≠ 0` (`OnePortError.correct_measure`). Any error adapter `A`
reduces to its three terms (`OnePortError.ofAdapter`): terminating `A` is measuring with them
(`OnePortError.terminate_eq_measure`), since only the product `A₁₂ A₂₁` is observable.

The measurement equation is linear in `D`, `S` and `δ = D S - R`
(`OnePortError.measure_linear`), so three standards with defined reflection coefficients `c`
and raw measurements `m` give a `3 × 3` linear system. `oslSolve` is its solution by Cramer's
rule, with determinant `oslDenom c m`. This is the same expression as the `denom` of LibreVNA's
`computeOSL` (`calibration.cpp`, line 811, with standards in the order short, open, load), and
`R = D S - δ` is its line 815.

* `oslDenom_mul_prod`: on data measured through an error box,
  `oslDenom c m (1 - S c₀)(1 - S c₁)(1 - S c₂) = -R (c₀ - c₁)(c₁ - c₂)(c₂ - c₀)`. So `denom`
  is the Vandermonde determinant of the definitions times a nonzero factor.
* `oslSolve_eq_of_measure`: a nonsingular solve has exactly one solution;
  `measure_oslSolve`: the solve reproduces the measurements.

## One port as a Möbius instrument

The one-port calibration is the Möbius instance of the generic layer
`CslibFrontier.Foundations.GroupTheory.Calibration.Basic`: the instrument is an element of
`PGL(2, K)` acting on the extended line `OnePoint K`, where three distinct points identify it
(`OnePoint.fixingSubgroup_range_eq_bot`).

* `OnePortError.toPGL`: the error box as a Möbius map, with determinant `R`;
  `OnePortError.toPGL_smul_coe` and `OnePortError.toPGL_inv_smul_coe`: it measures, and its
  inverse corrects, away from resonances; `OnePortError.toPGL_injective`.
  `OnePortError.correct_measure` is the identity `g⁻¹ • g • Γ = Γ` read through these.
* `oslMobius c m`: the **projective solve**, the Möbius map of the Cramer matrix `oslMatrix`
  (determinant: the product of the two Vandermonde determinants, `det_oslMatrix`), taking any
  pairwise distinct measurements to any pairwise distinct definitions (`oslMobius_smul_coe`).
  `oslMobius_smul_infty_eq_zero_iff`: `oslDenom c m = 0` iff it sends `∞` to `0`, that is, iff
  the identified instrument is not a 3-term box.
* `oslDenom_ne_zero_iff`: on data measured through a box, the system is nonsingular iff the
  three definitions are pairwise distinct; the substantial direction is proved through the
  identification of the instrument. `oslDenom_ne_zero_iff_fixingSubgroup`: over a field with an
  element other than `0` and `1`, `oslDenom ≠ 0` iff the definitions identify every Möbius
  instrument, so it is the instance's identifiability condition.
* `oslSolve_measure`: **exact recovery**. With pairwise distinct definitions, the solve returns
  the true error box: it reproduces the measurements, and three distinct standards identify.

## Two ports: twelve terms, SOLT and the wave-matrix correction

`TwoPortError` holds the twelve terms: per port the three one-port terms, and per driven port
`i` the receiver match `L i`, transmission tracking `T i` and isolation `I i` (LibreVNA's
`L[i][j]`, `T[i][j]`, `I[i][j]`, `calibration.h`, lines 151–160). `TwoPortError.measure` is the
classical forward/reverse model. `TwoPortError.correct` is the correction `S = b a⁻¹` from the
incident and reflected wave matrices `a`, `b` built column by column from the raw data, as in
LibreVNA's `correctMeasurement` (`calibration.cpp`, lines 378–398).

* `TwoPortError.reflected_measure`: on measured data, `b = A a` column by column, where `A` is the
  device; so `TwoPortError.correct_measure` returns the device exactly whenever `a` is
  invertible.
* `TwoPortError.measure_rev_of_isolated`: on a device that does not transmit, the raw
  transmission is the isolation term; this is how the isolation is measured.
* `solt`: the SOLT solve. OSL at each port, then the receiver match and the transmission
  tracking from a defined through (any two-port with `S₁₂ S₂₁ ≠ 0`, like LibreVNA's `Sideal`,
  `calibration.cpp`, lines 854–856), and the measured isolation. `solt_measure`: **exact
  recovery** of all twelve terms under `SOLTRegular`. `correct_solt_measure` is the end-to-end
  statement.
* `soltNoRx_measure_eq_iff`: the solve without receiver match (`SOLTwithoutRxMatch`, lines
  863–872) returns the true terms iff the receiver match is zero: it assumes a perfectly matched
  receiver, and nothing else.

## Sensitivity to the standards' definitions

Suppose the standards' true reflection coefficients are `x` but they are defined as `c'`, with
errors `ε = c' - x`. With the nodes `x` and `j`, `k` the other two indices, let
`κᵢ(z) = (z - xᵢ) / ((xᵢ - xⱼ)(xᵢ - x k))`
(`nodeFactor`) and `ℓᵢ` the Lagrange basis (`lagrangeFactor`).

* `correct_oslSolve_eq_smul`: with pairwise distinct definitions, the corrected value of a load
  `z` is `oslMobius c' x • z`, the Möbius map taking the true values to the definitions, whatever
  the error box (`Cslib.Calibration.inv_smul_smul_eq_smul`).
* `correct_oslSolve_sub`: the corrected value of a load `z` is off by exactly
  `(Σ εᵢ ℓᵢ(z) + Σ εⱼ (ε k) κᵢ(z)) / (1 - Σ εᵢ κᵢ(z))` (`oslErrNum / oslErrDen`). It does **not
  depend on the error box**: the corrected value is the Möbius map taking `xᵢ` to `c'ᵢ`. The
  identity also holds when two definitions coincide, where the solved box has `R = 0` and is not
  a Möbius map; so it is proved by direct algebra rather than from `correct_oslSolve_eq_smul`.
* `sub_correct_oslSolve`: the same identity with the roles swapped, with nodes at the defined
  standards `c'` and the point at the corrected value. Both are known after calibration.
* `norm_oslErr_le`, `norm_sub_correct_oslSolve_le`: over a normed field, writing `|a|` for the
  norm, if `|εᵢ| ≤ rᵢ` and `Σ rᵢ |κᵢ| < 1`, the error is at most
  `(Σ rᵢ |ℓᵢ| + Σ rⱼ (r k) |κᵢ|) / (1 - Σ rᵢ |κᵢ|)`. This is a closed-form bound, without
  derivatives. It blows up when two standards are defined close together, since then `κ` and
  `ℓ` are large.

The closed forms are computable, so on Gaussian-rational data the solves and corrections are
checked exactly by the kernel; see `CslibFrontierTests.VNACalibration`.

## Main definitions

* `Cslib.Electrical.VNA.OnePortError`, `OnePortError.measure`, `OnePortError.correct`,
  `oslDenom`, `oslSolve`.
* `OnePortError.toPGL`, `oslMatrix`, `oslMobius`.
* `TwoPortError`, `TwoPortError.measure`, `TwoPortError.correct`, `solt`, `soltNoRx`.
* `oslErrNum`, `oslErrDen`.

## Main results

* `oslDenom_mul_prod`, `oslDenom_ne_zero_iff`, `oslSolve_measure`.
* `OnePortError.toPGL_smul_coe`, `OnePortError.toPGL_inv_smul_coe`,
  `OnePortError.toPGL_injective`, `det_oslMatrix`, `oslMobius_smul_coe`,
  `oslMobius_smul_infty_eq_zero_iff`, `oslDenom_ne_zero_iff_fixingSubgroup`.
* `TwoPortError.correct_measure`, `solt_measure`, `soltNoRx_measure_eq_iff`,
  `correct_solt_measure`.
* `correct_oslSolve_eq_smul`, `correct_oslSolve_sub`, `sub_correct_oslSolve`, `norm_oslErr_le`,
  `norm_sub_correct_oslSolve_le`.

## References

The error models are the classical ones of Hewlett-Packard, *Applying Error Correction to
Network Analyzer Measurements*, Application Note 1287-3, publication 5965-7709E, 1997: the
3-term one-port calibration from three standards (p. 4, "One-Port Calibration") and the 12-term
forward and reverse two-port model and its correction (p. 6, Figure 5). The proofs here do not
follow a source. The sensitivity identity and bound are not taken from a source; they are
proved here.

LibreVNA (jankae, `github.com/jankae/LibreVNA`, commit `e21e2fe218b7cc61dca85f3897a945711118389d`,
`Software/PC_Application/LibreVNA-GUI/Calibration/`) is cited only for the choices it makes, by
file and line. None of its code is used. Agreement of its floating-point formulas with these
closed forms is not claimed.
-/

public section

namespace Cslib.Electrical.VNA

open TwoPort

open scoped MatrixGroups OnePoint

variable {K : Type*} [Field K]

/-! ## The one-port error box -/

/-- The **one-port (3-term) error terms** at one frequency: the reflection coefficient `Γ` at the
reference plane is measured as `D + R Γ / (1 - S Γ)`. -/
@[ext]
structure OnePortError (K : Type*) where
  /-- The directivity `e₀₀`. -/
  D : K
  /-- The source match `e₁₁`. -/
  S : K
  /-- The reflection tracking `e₁₀ e₀₁`. -/
  R : K

namespace OnePortError

/-- The error box as a two-port between the instrument (port 1) and the reference plane
(port 2), normalized so that `S₂₁ = 1`; only the product `S₁₂ S₂₁ = R` is observable. -/
@[expose] def box (e : OnePortError K) : Matrix (Fin 2) (Fin 2) K := !![e.D, e.R; 1, e.S]

/-- The **measured** reflection coefficient of a load `Γ` at the reference plane:
`D + R Γ / (1 - S Γ)`, the termination of the error box by `Γ`. -/
@[expose] def measure (e : OnePortError K) (Γ : K) : K := terminate e.box Γ

/-- The **corrected** reflection coefficient of a measured value `m`: the de-embedding
`(m - D) / (R + S (m - D))` of the error box. -/
@[expose] def correct (e : OnePortError K) (m : K) : K := deembed e.box m

/-- The 3-term error box of a general error adapter `A`: only `A₁₂ A₂₁` is observable. -/
@[expose] def ofAdapter (A : Matrix (Fin 2) (Fin 2) K) : OnePortError K :=
  ⟨A 0 0, A 1 1, A 0 1 * A 1 0⟩

/-- The measurement in closed form. -/
theorem measure_eq (e : OnePortError K) (Γ : K) :
    e.measure Γ = e.D + e.R * Γ / (1 - e.S * Γ) := by
  simp [measure, terminate, box]

/-- The correction in closed form. -/
theorem correct_eq (e : OnePortError K) (m : K) :
    e.correct m = (m - e.D) / (e.R + e.S * (m - e.D)) := by
  simp [correct, deembed, box]

/-- Terminating any error adapter `A` is measuring with its 3-term error box. -/
theorem terminate_eq_measure (A : Matrix (Fin 2) (Fin 2) K) (Γ : K) :
    terminate A Γ = (ofAdapter A).measure Γ := by
  simp only [measure_eq, ofAdapter, terminate]

/-- Measuring a corrected value returns it, when `R ≠ 0` and `R + S (m - D) ≠ 0`. -/
theorem measure_correct {e : OnePortError K} (hR : e.R ≠ 0) {m : K}
    (hm : e.R + e.S * (m - e.D) ≠ 0) : e.measure (e.correct m) = m :=
  terminate_deembed (by simpa [box] using hR) (by simpa [box] using hm)

/-! ### The error box as a Möbius map -/

section Mobius

variable [DecidableEq K]

/-- The error box as a **Möbius map** of the extended line `OnePoint K`: the class in
`PGL(2, K)` of `!![R - D S, D; -S, 1]`, whose determinant is `R`. -/
def toPGL (e : OnePortError K) (hR : e.R ≠ 0) : PGL(2, K) :=
  Matrix.ProjGenLinGroup.mk <| Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![e.R - e.D * e.S, e.D; -e.S, 1]
    (by rwa [Matrix.det_fin_two_of, show (e.R - e.D * e.S) * 1 - e.D * -e.S = e.R by ring])

/-- The Möbius map of the error box takes a load `Γ` to its measurement, when
`1 - S Γ ≠ 0`. -/
theorem toPGL_smul_coe {e : OnePortError K} (hR : e.R ≠ 0) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.toPGL hR • (Γ : OnePoint K) = (e.measure Γ : OnePoint K) := by
  have hΓ' : -e.S * Γ + 1 ≠ 0 := by rwa [neg_mul, neg_add_eq_sub]
  simp only [toPGL, OnePoint.pgl_mk_smul, OnePoint.smul_some_eq_ite,
    Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ite_eq_right hΓ']
  congr 1
  rw [measure_eq, eq_comm, add_div' _ _ _ hΓ, div_eq_div_iff hΓ hΓ']
  ring

/-- The inverse Möbius map corrects a measurement `m`, when `R + S (m - D) ≠ 0`. -/
theorem toPGL_inv_smul_coe {e : OnePortError K} (hR : e.R ≠ 0) {m : K}
    (hm : e.R + e.S * (m - e.D) ≠ 0) :
    (e.toPGL hR)⁻¹ • (m : OnePoint K) = (e.correct m : OnePoint K) := by
  have h : 1 - e.S * e.correct m ≠ 0 := by
    rw [correct_eq, show 1 - e.S * ((m - e.D) / (e.R + e.S * (m - e.D))) =
      e.R / (e.R + e.S * (m - e.D)) by field_simp; ring]
    exact div_ne_zero hR hm
  rw [inv_smul_eq_iff, toPGL_smul_coe hR h, measure_correct hR hm]

omit [DecidableEq K] in
/-- Error boxes are determined by their Möbius maps. -/
theorem toPGL_injective {e e' : OnePortError K} (hR : e.R ≠ 0) (hR' : e'.R ≠ 0)
    (h : e.toPGL hR = e'.toPGL hR') : e = e' := by
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 h
  have hij (i j : Fin 2) :=
    congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) i j) hu
  have h00 := hij 0 0
  have h01 := hij 0 1
  have h10 := hij 1 0
  have h11 := hij 1 1
  simp only [Fin.isValue, Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
    Matrix.diagonal_apply_eq, Matrix.cons_val_one, ne_eq, one_ne_zero, not_false_eq_true,
    Matrix.diagonal_apply_ne, mul_zero, add_zero, zero_ne_one, zero_add, neg_mul, neg_inj, one_mul,
    Units.val_eq_one] at h00 h01 h10 h11
  ext <;> simp_all

end Mobius

/-- **Exact one-port correction**: correcting the measurement of `Γ` returns `Γ`, when the
reflection tracking `R` is nonzero and `1 - S Γ ≠ 0`. This is the identity `g⁻¹ • g • Γ = Γ` of
the Möbius map `g = e.toPGL hR`. -/
theorem correct_measure {e : OnePortError K} (hR : e.R ≠ 0) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.correct (e.measure Γ) = Γ := by
  classical
  have hm : e.R + e.S * (e.measure Γ - e.D) ≠ 0 := by
    rw [measure_eq, add_sub_cancel_left, show e.R + e.S * (e.R * Γ / (1 - e.S * Γ)) =
      e.R / (1 - e.S * Γ) by field_simp; ring]
    exact div_ne_zero hR hΓ
  apply OnePoint.coe_injective
  rw [← toPGL_inv_smul_coe hR hm, ← toPGL_smul_coe hR hΓ, inv_smul_smul]

/-- The measurement equation with its denominator cleared:
`m (1 - S Γ) = D (1 - S Γ) + R Γ`, when `1 - S Γ ≠ 0`. -/
private theorem measure_mul (e : OnePortError K) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.measure Γ * (1 - e.S * Γ) = e.D * (1 - e.S * Γ) + e.R * Γ := by
  rw [measure_eq, add_mul, div_mul_cancel₀ _ hΓ]

/-- The measurement equation is **linear in `D`, `S` and `δ = D S - R`**:
`m = D + Γ m S - Γ δ`, when `1 - S Γ ≠ 0`. -/
theorem measure_linear (e : OnePortError K) {Γ : K} (hΓ : 1 - e.S * Γ ≠ 0) :
    e.measure Γ = e.D + Γ * e.measure Γ * e.S - Γ * (e.D * e.S - e.R) := by
  linear_combination e.measure_mul hΓ

end OnePortError

/-! ## Open-short-load: the three-standard solve -/

/-- The determinant of the OSL solve, for defined reflection coefficients `c` and measured values
`m` of three standards (in LibreVNA's order: short, open, load):
`c₂ c₁ (m₁ - m₂) + c₂ c₀ (m₂ - m₀) + c₁ c₀ (m₀ - m₁)`. -/
@[expose] def oslDenom (c m : Fin 3 → K) : K :=
  c 2 * c 1 * (m 1 - m 2) + c 2 * c 0 * (m 2 - m 0) + c 1 * c 0 * (m 0 - m 1)

/-- Cramer numerator of the directivity in the OSL solve. -/
@[expose] def oslNumD (c m : Fin 3 → K) : K :=
  m 0 * c 1 * c 2 * (m 1 - m 2) + m 1 * c 0 * c 2 * (m 2 - m 0) + m 2 * c 0 * c 1 * (m 0 - m 1)

/-- Cramer numerator of the source match in the OSL solve. -/
@[expose] def oslNumS (c m : Fin 3 → K) : K :=
  c 0 * (m 2 - m 1) + c 1 * (m 0 - m 2) + c 2 * (m 1 - m 0)

/-- Cramer numerator of `δ = D S - R` in the OSL solve. -/
@[expose] def oslNumδ (c m : Fin 3 → K) : K :=
  m 1 * m 2 * (c 2 - c 1) + m 0 * m 2 * (c 0 - c 2) + m 0 * m 1 * (c 1 - c 0)

/-- The **OSL solve**: the error terms that map the defined reflection coefficients `c` of three
standards to their measured values `m`, by Cramer's rule on the linear system
`mᵢ = D + cᵢ mᵢ S - cᵢ δ`, and `R = D S - δ`. -/
@[expose] def oslSolve (c m : Fin 3 → K) : OnePortError K :=
  let d := oslDenom c m
  ⟨oslNumD c m / d, oslNumS c m / d, oslNumD c m / d * (oslNumS c m / d) - oslNumδ c m / d⟩

/-- Cramer's rule for the OSL system: any `(D, S, δ)` satisfying the three linear equations is
`oslSolve`'s numerators over `oslDenom`. -/
private theorem osl_cramer {c m : Fin 3 → K} {D S δ : K}
    (h : ∀ i, m i = D + c i * m i * S - c i * δ) :
    D * oslDenom c m = oslNumD c m ∧ S * oslDenom c m = oslNumS c m ∧
      δ * oslDenom c m = oslNumδ c m := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [oslDenom, oslNumD, oslNumS, oslNumδ]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(c 1 * c 2 * (m 1 - m 2))) * h0 - c 0 * c 2 * (m 2 - m 0) * h1 -
      c 0 * c 1 * (m 0 - m 1) * h2
  · linear_combination (c 2 - c 1) * h0 + (c 0 - c 2) * h1 + (c 1 - c 0) * h2
  · linear_combination (c 2 * m 2 - c 1 * m 1) * h0 + (c 0 * m 0 - c 2 * m 2) * h1 +
      (c 1 * m 1 - c 0 * m 0) * h2

/-- The OSL solve satisfies its linear system whenever `oslDenom c m ≠ 0`. -/
private theorem oslSolve_linear {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) (i : Fin 3) :
    m i = (oslSolve c m).D + c i * m i * (oslSolve c m).S -
      c i * ((oslSolve c m).D * (oslSolve c m).S - (oslSolve c m).R) := by
  simp only [oslSolve]
  rw [show ∀ a b r : K, a * b - (a * b - r) = r by intros; ring]
  field_simp
  simp only [oslDenom, oslNumD, oslNumS, oslNumδ] at hd ⊢
  fin_cases i <;> simp <;> ring

/-- **The OSL solve reproduces the measurements**: when `oslDenom c m ≠ 0`, the solved error box
measures each standard `cᵢ` as `mᵢ` (where `1 - S cᵢ ≠ 0` for the solved `S`). -/
theorem measure_oslSolve {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) {i : Fin 3}
    (hi : 1 - (oslSolve c m).S * c i ≠ 0) : (oslSolve c m).measure (c i) = m i := by
  have h := oslSolve_linear hd i
  rw [OnePortError.measure_eq, add_div' _ _ _ hi, div_eq_iff hi]
  linear_combination -h

/-- **Uniqueness of the OSL solve**: when `oslDenom c m ≠ 0`, every error box that measures each
standard `cᵢ` as `mᵢ` (with `1 - S cᵢ ≠ 0`) is `oslSolve c m`. -/
theorem oslSolve_eq_of_measure {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) {e : OnePortError K}
    (hS : ∀ i, 1 - e.S * c i ≠ 0) (hm : ∀ i, e.measure (c i) = m i) : oslSolve c m = e := by
  obtain ⟨hD, hS', hδ⟩ := osl_cramer (D := e.D) (S := e.S) (δ := e.D * e.S - e.R) fun i => by
    have := e.measure_linear (hS i)
    rw [hm i] at this
    exact this
  simp only [oslSolve]
  ext
  · rw [← hD]; field_simp
  · rw [← hS']; field_simp
  · rw [← hD, ← hS', ← hδ]; field_simp; ring

/-- **The firmware's `denom` is a Vandermonde determinant.** On data measured through an error
box `e` (with `1 - S cᵢ ≠ 0`),
`oslDenom c m (1 - S c₀)(1 - S c₁)(1 - S c₂) = -R (c₀ - c₁)(c₁ - c₂)(c₂ - c₀)`. -/
theorem oslDenom_mul_prod {e : OnePortError K} {c m : Fin 3 → K} (hS : ∀ i, 1 - e.S * c i ≠ 0)
    (hm : ∀ i, m i = e.measure (c i)) :
    oslDenom c m * ((1 - e.S * c 0) * (1 - e.S * c 1) * (1 - e.S * c 2)) =
      -e.R * ((c 0 - c 1) * (c 1 - c 2) * (c 2 - c 0)) := by
  have h0 := e.measure_mul (hS 0)
  have h1 := e.measure_mul (hS 1)
  have h2 := e.measure_mul (hS 2)
  rw [← hm] at h0 h1 h2
  simp only [oslDenom]
  linear_combination c 0 * (c 1 - c 2) * (1 - e.S * c 1) * (1 - e.S * c 2) * h0 +
    c 1 * (c 2 - c 0) * (1 - e.S * c 0) * (1 - e.S * c 2) * h1 +
    c 2 * (c 0 - c 1) * (1 - e.S * c 0) * (1 - e.S * c 1) * h2

/-- With `R ≠ 0`, distinct loads have distinct measurements. -/
private theorem measure_ne_measure {e : OnePortError K} (hR : e.R ≠ 0) {a b : K}
    (ha : 1 - e.S * a ≠ 0) (hb : 1 - e.S * b ≠ 0) (h : a ≠ b) : e.measure a ≠ e.measure b :=
  fun hm => h <| calc
    a = e.correct (e.measure a) := (OnePortError.correct_measure hR ha).symm
    _ = e.correct (e.measure b) := by rw [hm]
    _ = b := OnePortError.correct_measure hR hb

/-- With `R ≠ 0`, pairwise distinct loads have pairwise distinct measurements. -/
private theorem measure_distinct {e : OnePortError K} (hR : e.R ≠ 0) {x : Fin 3 → K}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) :
    e.measure (x 0) ≠ e.measure (x 1) ∧ e.measure (x 1) ≠ e.measure (x 2) ∧
      e.measure (x 2) ≠ e.measure (x 0) :=
  ⟨measure_ne_measure hR (hS 0) (hS 1) hx.1, measure_ne_measure hR (hS 1) (hS 2) hx.2.1,
    measure_ne_measure hR (hS 2) (hS 0) hx.2.2⟩

/-- The solved reflection tracking is nonzero when both the definitions and the measurements are
pairwise distinct: `R` is the product of their Vandermonde factors over `oslDenom²`. -/
private theorem oslSolve_R_ne_zero {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0)
    (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0) (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) :
    (oslSolve c m).R ≠ 0 := by
  have h : (oslSolve c m).R = (c 0 - c 1) * (c 1 - c 2) * (c 2 - c 0) *
      ((m 0 - m 1) * (m 1 - m 2) * (m 2 - m 0)) / oslDenom c m ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hd)]
    simp only [oslSolve]
    field_simp
    simp only [oslDenom, oslNumD, oslNumS, oslNumδ]
    ring
  rw [h]
  obtain ⟨h01, h12, h20⟩ := hc
  obtain ⟨g01, g12, g20⟩ := hm
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 hd) <;>
    simp [sub_eq_zero, h01, h12, h20, g01, g12, g20]

/-- The solved source match does not resonate with any defined standard, when both the
definitions and the measurements are pairwise distinct. -/
private theorem oslSolve_S_ne {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0)
    (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0) (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0)
    (i : Fin 3) : 1 - (oslSolve c m).S * c i ≠ 0 := by
  have h : 1 - (oslSolve c m).S * c i = (oslDenom c m - oslNumS c m * c i) / oslDenom c m := by
    simp only [oslSolve]
    field_simp
  rw [h]
  refine div_ne_zero ?_ hd
  obtain ⟨h01, h12, h20⟩ := hc
  obtain ⟨g01, g12, g20⟩ := hm
  have key : ∀ j : Fin 3, oslDenom c m - oslNumS c m * c j =
      (m (j + 1) - m (j + 2)) * (c j - c (j + 1)) * (c j - c (j + 2)) := by
    intro j
    fin_cases j <;> simp [oslDenom, oslNumS] <;> ring
  rw [key]
  fin_cases i <;>
    simp [sub_eq_zero, h01, h12, h20, h01.symm, h12.symm, h20.symm, g01, g12, g20]

/-- On data measured through `e`, a nonsingular OSL solve forces `R ≠ 0`: with `R = 0` every
measurement is `D`. -/
private theorem R_ne_zero_of_oslDenom {e : OnePortError K} {x c : Fin 3 → K}
    (hd : oslDenom c (fun i => e.measure (x i)) ≠ 0) : e.R ≠ 0 := by
  intro hR
  apply hd
  simp [oslDenom, OnePortError.measure_eq, hR]

/-- Three values are pairwise distinct iff they are distinct points of the extended line. -/
private theorem coe_injective_iff {K : Type*} {c : Fin 3 → K} :
    Function.Injective (fun i => (c i : OnePoint K)) ↔ c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨fun h => ⟨fun e => absurd (h (congrArg _ e)) (by decide),
    fun e => absurd (h (congrArg _ e)) (by decide), fun e => absurd (h (congrArg _ e)) (by decide)⟩,
    fun ⟨h01, h12, h20⟩ i j hij => ?_⟩
  have := OnePoint.coe_injective hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all [eq_comm])

/-- The **Cramer matrix** of the OSL solve, `!![d, -n_D; n_S, -n_δ]`: in homogeneous coordinates,
the correction `w ↦ (w d - n_D) / (w n_S - n_δ)` of the solved error box. -/
def oslMatrix (c m : Fin 3 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![oslDenom c m, -oslNumD c m; oslNumS c m, -oslNumδ c m]

/-- The determinant of the Cramer matrix is the product of the Vandermonde determinants of the
definitions and of the measurements. -/
theorem det_oslMatrix (c m : Fin 3 → K) :
    (oslMatrix c m).det =
      (c 0 - c 1) * (c 1 - c 2) * (c 2 - c 0) * ((m 0 - m 1) * (m 1 - m 2) * (m 2 - m 0)) := by
  simp only [oslMatrix, Matrix.det_fin_two_of, oslDenom, oslNumD, oslNumS, oslNumδ]
  ring

/-- The **projective OSL solve**: the Möbius map that the Cramer matrix defines, taking the
measurements `m` to the definitions `c` whenever both are pairwise distinct
(`oslMobius_smul_coe`); the identity otherwise. It is defined even when `oslDenom c m = 0`. -/
def oslMobius [DecidableEq K] (c m : Fin 3 → K) : PGL(2, K) :=
  if h : (oslMatrix c m).det ≠ 0 then
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h)
  else 1

section Mobius

variable [DecidableEq K] {c m : Fin 3 → K}

omit [DecidableEq K] in
private theorem det_oslMatrix_ne_zero (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) : (oslMatrix c m).det ≠ 0 := by
  rw [det_oslMatrix]
  obtain ⟨h01, h12, h20⟩ := hc
  obtain ⟨g01, g12, g20⟩ := hm
  simp [sub_eq_zero, h01, h12, h20, g01, g12, g20]

/-- The Möbius map of the Cramer matrix, at a point and at infinity. -/
private theorem oslMobius_smul (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) (x : OnePoint K) :
    oslMobius c m • x =
      Matrix.GeneralLinearGroup.mkOfDetNeZero _ (det_oslMatrix_ne_zero hc hm) • x := by
  rw [oslMobius, dite_eq_left (det_oslMatrix_ne_zero hc hm), OnePoint.pgl_mk_smul]

/-- **The projective OSL solve is correct**: when the definitions `c` and the measurements `m`
are pairwise distinct, `oslMobius c m` takes each `mᵢ` to `cᵢ`. -/
theorem oslMobius_smul_coe (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) (i : Fin 3) :
    oslMobius c m • (m i : OnePoint K) = (c i : OnePoint K) := by
  have key : oslDenom c m * m i + -oslNumD c m = c i * (oslNumS c m * m i + -oslNumδ c m) := by
    fin_cases i <;> simp [oslDenom, oslNumD, oslNumS, oslNumδ] <;> ring
  have hden : oslNumS c m * m i + -oslNumδ c m ≠ 0 := by
    intro h0
    have h1 : oslDenom c m * m i + -oslNumD c m = 0 := by rw [key, h0, mul_zero]
    apply det_oslMatrix_ne_zero hc hm
    simp only [oslMatrix, Matrix.det_fin_two_of]
    linear_combination oslDenom c m * h0 - oslNumS c m * h1
  rw [oslMobius_smul hc hm, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, oslMatrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, ite_eq_right hden]
  congr 1
  rw [div_eq_iff hden]
  linear_combination key

/-- **What `oslDenom` decides.** For pairwise distinct definitions and measurements, the
instrument is always identified as a Möbius map (`oslMobius_smul_coe`); `oslDenom c m = 0` iff
that map sends `∞` to `0`, i.e. iff the identified instrument would read the zero load at
infinity, so that it is not a 3-term error box. -/
theorem oslMobius_smul_infty_eq_zero_iff (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0)
    (hm : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0) :
    oslMobius c m • (∞ : OnePoint K) = ((0 : K) : OnePoint K) ↔ oslDenom c m = 0 := by
  rw [oslMobius_smul hc hm, OnePoint.smul_infty_eq_ite]
  simp only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero, oslMatrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  by_cases hS : oslNumS c m = 0
  · simp only [hS, ite_true, OnePoint.infty_ne_coe, false_iff]
    intro hd
    apply det_oslMatrix_ne_zero hc hm
    simp [oslMatrix, Matrix.det_fin_two_of, hd, hS]
  · simp [hS]

end Mobius

/-- On data measured through an error box with `R ≠ 0` (and `1 - S cᵢ ≠ 0`), the OSL system is
nonsingular **iff the three defined reflection coefficients are pairwise distinct**.

Via the Möbius layer: distinct definitions identify the instrument (sharp 3-transitivity), so
the projective solve `oslMobius` is the inverse of the error box's Möbius map; that map reads the
zero load at the finite value `D`, so by `oslMobius_smul_infty_eq_zero_iff`, `oslDenom ≠ 0`.
Conversely two equal definitions give two equal rows. -/
theorem oslDenom_ne_zero_iff {e : OnePortError K} (hR : e.R ≠ 0) {c m : Fin 3 → K}
    (hS : ∀ i, 1 - e.S * c i ≠ 0) (hm : ∀ i, m i = e.measure (c i)) :
    oslDenom c m ≠ 0 ↔ c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  classical
  refine ⟨fun hd => ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩, fun hc hd => ?_⟩
  · simp only [oslDenom, hm, h]; ring
  · simp only [oslDenom, hm, h]; ring
  · simp only [oslDenom, hm, h]; ring
  have hm' : m 0 ≠ m 1 ∧ m 1 ≠ m 2 ∧ m 2 ≠ m 0 := by
    simp only [hm]
    exact measure_distinct hR hS hc
  -- The projective solve is the inverse of the error box.
  have hinv : oslMobius c m = (e.toPGL hR)⁻¹ :=
    Cslib.Calibration.eq_of_smul_eq (OnePoint.fixingSubgroup_range_eq_bot
      (coe_injective_iff.2 hm')) fun i => by
        rw [oslMobius_smul_coe hc hm', eq_inv_smul_iff, hm, OnePortError.toPGL_smul_coe hR (hS i)]
  have hinf := (oslMobius_smul_infty_eq_zero_iff hc hm').2 hd
  rw [hinv, inv_smul_eq_iff, OnePortError.toPGL_smul_coe hR (by simp)] at hinf
  exact OnePoint.infty_ne_coe _ hinf

/-- **`oslDenom` is the identifiability condition.** On data measured through an error box with
`R ≠ 0` (and `1 - S cᵢ ≠ 0`), over a field with an element other than `0` and `1`, the OSL system
is nonsingular iff the definitions have a trivial joint stabilizer among the Möbius maps, i.e.
iff the three standards identify every Möbius instrument. -/
theorem oslDenom_ne_zero_iff_fixingSubgroup [DecidableEq K] (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    {e : OnePortError K} (hR : e.R ≠ 0) {c m : Fin 3 → K} (hS : ∀ i, 1 - e.S * c i ≠ 0)
    (hm : ∀ i, m i = e.measure (c i)) :
    oslDenom c m ≠ 0 ↔
      fixingSubgroup PGL(2, K) (Set.range fun i => (c i : OnePoint K)) = ⊥ := by
  rw [oslDenom_ne_zero_iff hR hS hm, OnePoint.fixingSubgroup_range_eq_bot_iff hK, coe_injective_iff]

/-- **Exact OSL recovery**: if three standards with pairwise distinct defined reflection
coefficients `c` are measured through an error box `e` with `R ≠ 0` (and `1 - S cᵢ ≠ 0`), the
OSL solve returns `e`. The solved box reproduces the measurements (`measure_oslSolve`), and three
distinct standards identify a Möbius map (`OnePoint.fixingSubgroup_range_eq_bot`). -/
theorem oslSolve_measure {e : OnePortError K} (hR : e.R ≠ 0) {c : Fin 3 → K}
    (hS : ∀ i, 1 - e.S * c i ≠ 0) (hc : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0) :
    oslSolve c (fun i => e.measure (c i)) = e := by
  classical
  have hd := (oslDenom_ne_zero_iff hR hS fun _ => rfl).2 hc
  have hm := measure_distinct hR hS hc
  have hPR := oslSolve_R_ne_zero hd hc hm
  have hPS := oslSolve_S_ne hd hc hm
  refine OnePortError.toPGL_injective hPR hR <| Cslib.Calibration.eq_of_smul_eq
    (OnePoint.fixingSubgroup_range_eq_bot (coe_injective_iff.2 hc)) fun i => ?_
  rw [OnePortError.toPGL_smul_coe hPR (hPS i), OnePortError.toPGL_smul_coe hR (hS i),
    measure_oslSolve hd (hPS i)]

/-! ## Sensitivity of OSL to the standards' definitions -/

/-- The OSL correction in Cramer form: `(w d - n_D) / (w n_S - n_δ)`, when `oslDenom c m ≠ 0`. -/
private theorem correct_oslSolve {c m : Fin 3 → K} (hd : oslDenom c m ≠ 0) (w : K) :
    (oslSolve c m).correct w =
      (w * oslDenom c m - oslNumD c m) / (w * oslNumS c m - oslNumδ c m) := by
  rw [OnePortError.correct_eq]
  simp only [oslSolve]
  rw [show oslNumD c m / oslDenom c m * (oslNumS c m / oslDenom c m) - oslNumδ c m / oslDenom c m +
      oslNumS c m / oslDenom c m * (w - oslNumD c m / oslDenom c m) =
      (w * oslNumS c m - oslNumδ c m) / oslDenom c m by field_simp; ring,
    show w - oslNumD c m / oslDenom c m = (w * oslDenom c m - oslNumD c m) / oslDenom c m by
      field_simp,
    div_div_div_cancel_right₀ hd]

/-- The node factor `κᵢ(z) = (z - xᵢ) / ((xᵢ - x (i+1))(xᵢ - x (i+2)))` of three nodes `x`
(indices mod 3). -/
@[expose] def nodeFactor (x : Fin 3 → K) (z : K) (i : Fin 3) : K :=
  (z - x i) / ((x i - x (i + 1)) * (x i - x (i + 2)))

/-- The Lagrange basis `ℓᵢ(z) = (z - x (i+1))(z - x (i+2)) / ((xᵢ - x (i+1))(xᵢ - x (i+2)))` of
three nodes
`x` (indices mod 3). -/
@[expose] def lagrangeFactor (x : Fin 3 → K) (z : K) (i : Fin 3) : K :=
  (z - x (i + 1)) * (z - x (i + 2)) / ((x i - x (i + 1)) * (x i - x (i + 2)))

/-- The numerator of the OSL error: `Σᵢ (εᵢ ℓᵢ(z) + ε (i+1) ε (i+2) κᵢ(z))`. -/
@[expose] def oslErrNum (x ε : Fin 3 → K) (z : K) : K :=
  ∑ i, (ε i * lagrangeFactor x z i + ε (i + 1) * ε (i + 2) * nodeFactor x z i)

/-- The denominator of the OSL error: `1 - Σᵢ εᵢ κᵢ(z)`. -/
@[expose] def oslErrDen (x ε : Fin 3 → K) (z : K) : K :=
  1 - ∑ i, ε i * nodeFactor x z i

/-- The Cramer numerators of the solve on the true standards `x` against the definitions
`x + ε`, as `oslErrNum` and `oslErrDen`. -/
private theorem osl_err_identities {x ε : Fin 3 → K} (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0)
    (z : K) :
    z * oslNumS (x + ε) x - oslNumδ (x + ε) x =
        (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * oslErrDen x ε z ∧
      z * oslDenom (x + ε) x - oslNumD (x + ε) x =
        (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) * (z * oslErrDen x ε z + oslErrNum x ε z) := by
  obtain ⟨h01, h12, h20⟩ := hx
  have a := sub_ne_zero.2 h01
  have b := sub_ne_zero.2 h12
  have c := sub_ne_zero.2 h20
  have a' := sub_ne_zero.2 h01.symm
  have b' := sub_ne_zero.2 h12.symm
  have c' := sub_ne_zero.2 h20.symm
  simp only [oslNumS, oslNumδ, oslDenom, oslNumD, oslErrDen, oslErrNum, nodeFactor,
    lagrangeFactor, Fin.sum_univ_three, Pi.add_apply]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  constructor <;> field_simp <;> ring

/-- The OSL solve on data measured through `e`, against definitions `c'`, in terms of the solve
on the true standards `x`: the Cramer combinations scale by
`R² / ((1 - S x₀)(1 - S x₁)(1 - S x₂)(1 - S z))`. -/
private theorem osl_box_identities {e : OnePortError K} {x c' : Fin 3 → K} {z : K}
    (hS : ∀ i, 1 - e.S * x i ≠ 0) (hz : 1 - e.S * z ≠ 0) :
    (e.measure z * oslDenom c' (fun i => e.measure (x i)) -
        oslNumD c' (fun i => e.measure (x i))) *
        ((1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z)) =
      e.R ^ 2 * (z * oslDenom c' x - oslNumD c' x) ∧
    (e.measure z * oslNumS c' (fun i => e.measure (x i)) -
        oslNumδ c' (fun i => e.measure (x i))) *
        ((1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z)) =
      e.R ^ 2 * (z * oslNumS c' x - oslNumδ c' x) := by
  have h0 : 1 - x 0 * e.S ≠ 0 := by rw [mul_comm]; exact hS 0
  have h1 : 1 - x 1 * e.S ≠ 0 := by rw [mul_comm]; exact hS 1
  have h2 : 1 - x 2 * e.S ≠ 0 := by rw [mul_comm]; exact hS 2
  have h3 : 1 - z * e.S ≠ 0 := by rw [mul_comm]; exact hz
  have h0' := hS 0
  have h1' := hS 1
  have h2' := hS 2
  simp only [OnePortError.measure_eq, oslDenom, oslNumD, oslNumS, oslNumδ]
  constructor <;> field_simp <;> ring

/-- **The OSL error with wrong standard definitions.** Standards whose true reflection
coefficients are `x` (pairwise distinct) are defined as `c'`, with errors `ε = c' - x`. A load
`z` measured through any error box `e` (with `1 - S xᵢ ≠ 0`, `1 - S z ≠ 0`) and corrected with
the OSL solve is off by exactly `oslErrNum x ε z / oslErrDen x ε z`, when the solve is
nonsingular (which forces `R ≠ 0`) and `oslErrDen ≠ 0`. In particular **the error does not
depend on the error box**: the corrected value is the Möbius map taking each `xᵢ` to `c'ᵢ`,
evaluated at `z`. -/
theorem correct_oslSolve_sub {e : OnePortError K} {x c' : Fin 3 → K}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : K}
    (hz : 1 - e.S * z ≠ 0) (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hQ : oslErrDen x (c' - x) z ≠ 0) :
    (oslSolve c' (fun i => e.measure (x i))).correct (e.measure z) - z =
      oslErrNum x (c' - x) z / oslErrDen x (c' - x) z := by
  have hR := R_ne_zero_of_oslDenom hd
  obtain ⟨hn, hm⟩ := osl_box_identities (c' := c') hS hz
  obtain ⟨hQ', hN'⟩ := osl_err_identities (ε := c' - x) hx z
  rw [add_sub_cancel] at hQ' hN'
  have hV : (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hx.1) (sub_ne_zero.2 hx.2.2.symm))
      (sub_ne_zero.2 hx.2.1)
  have hP : (1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hS 0) (hS 1)) (hS 2)) hz
  rw [hQ'] at hm
  rw [hN'] at hn
  set V := (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)
  set P := (1 - e.S * x 0) * (1 - e.S * x 1) * (1 - e.S * x 2) * (1 - e.S * z)
  have hRV : e.R ^ 2 * V ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR) hV
  rw [correct_oslSolve hd, eq_div_of_mul_eq hP hn, eq_div_of_mul_eq hP hm]
  field_simp
  ring

/-- **Instrument-independence, as a Möbius map.** Standards whose true reflection coefficients
are `x` are defined as `c'`, both pairwise distinct. A load `z` measured through any error box `e`
and corrected with the OSL solve on the definitions is read as `oslMobius c' x • z`: the Möbius
map taking each true value `xᵢ` to its definition `c'ᵢ`, which **does not depend on `e`**. This
is `Cslib.Calibration.inv_smul_smul_eq_smul` for `PGL(2, K)`, where three distinct definitions
identify. `correct_oslSolve_sub` gives the error in closed form, and holds also for coincident
definitions, where the solved box is singular and no Möbius map is involved. -/
theorem correct_oslSolve_eq_smul [DecidableEq K] {e : OnePortError K} (hR : e.R ≠ 0)
    {x c' : Fin 3 → K} (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0)
    (hc' : c' 0 ≠ c' 1 ∧ c' 1 ≠ c' 2 ∧ c' 2 ≠ c' 0) (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : K}
    (hz : 1 - e.S * z ≠ 0) (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0) :
    ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z) : OnePoint K) =
      oslMobius c' x • (z : OnePoint K) := by
  have hm := measure_distinct hR hS hx
  set P := oslSolve c' fun i => e.measure (x i)
  have hPR : P.R ≠ 0 := oslSolve_R_ne_zero hd hc' hm
  have hPS : ∀ i, 1 - P.S * c' i ≠ 0 := oslSolve_S_ne hd hc' hm
  rw [← OnePortError.toPGL_inv_smul_coe hPR hPw, ← OnePortError.toPGL_smul_coe hR hz]
  exact Cslib.Calibration.inv_smul_smul_eq_smul
    (OnePoint.fixingSubgroup_range_eq_bot (coe_injective_iff.2 hc'))
    (fun i => oslMobius_smul_coe hc' hx i) (fun i => by
      rw [OnePortError.toPGL_smul_coe hPR (hPS i), OnePortError.toPGL_smul_coe hR (hS i),
        measure_oslSolve hd (hPS i)]) _

/-- **The OSL error in terms of known quantities.** In the setting of `correct_oslSolve_sub`,
let `g` be the corrected value, computed with the solved error box. Then the true load is
`z = g + oslErrNum c' (x - c') g / oslErrDen c' (x - c') g`: the nodes are the *defined*
standards `c'` and the point is the *corrected* value, both known to the user, and only the
definition errors `x - c'` are unknown. The two hypotheses on the solve, `hd` (it is
nonsingular) and `hPw` (the correction of the measured load has a nonzero denominator), are
checkable on the data. -/
theorem sub_correct_oslSolve {e : OnePortError K} {x c' : Fin 3 → K}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hc' : c' 0 ≠ c' 1 ∧ c' 1 ≠ c' 2 ∧ c' 2 ≠ c' 0)
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : K} (hz : 1 - e.S * z ≠ 0)
    (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0) :
    z - (oslSolve c' fun i => e.measure (x i)).correct (e.measure z) =
      oslErrNum c' (x - c') ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) /
        oslErrDen c' (x - c') ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) := by
  have hR := R_ne_zero_of_oslDenom hd
  have hm := measure_distinct hR hS hx
  set P := oslSolve c' fun i => e.measure (x i)
  have hPR : P.R ≠ 0 := oslSolve_R_ne_zero hd hc' hm
  have hPS : ∀ i, 1 - P.S * c' i ≠ 0 := oslSolve_S_ne hd hc' hm
  have hPz : 1 - P.S * P.correct (e.measure z) ≠ 0 := by
    rw [OnePortError.correct_eq, show 1 - P.S * ((e.measure z - P.D) /
        (P.R + P.S * (e.measure z - P.D))) = P.R / (P.R + P.S * (e.measure z - P.D)) by
      field_simp; ring]
    exact div_ne_zero hPR hPw
  have hmP : (fun i => P.measure (c' i)) = fun i => e.measure (x i) :=
    funext fun i => measure_oslSolve hd (hPS i)
  have hdx : oslDenom x (fun i => P.measure (c' i)) ≠ 0 := by
    rw [hmP]
    exact (oslDenom_ne_zero_iff hR hS fun _ => rfl).2 hx
  -- The denominator of the forward identity at the solved box: by the scalings of
  -- `osl_box_identities` it is a nonzero multiple of the solve's denominator at `e`.
  have hQ : oslErrDen c' (x - c') (P.correct (e.measure z)) ≠ 0 := by
    have hw : e.measure z * oslNumS x (fun i => e.measure (x i)) -
        oslNumδ x (fun i => e.measure (x i)) ≠ 0 := by
      intro h0
      have h1 := (osl_box_identities (c' := x) hS hz).2
      have h2 := (osl_err_identities (ε := 0) hx z).1
      rw [add_zero] at h2
      rw [h0, zero_mul, h2] at h1
      simp [oslErrDen, hR, sub_eq_zero, hx.1, hx.2.1, hx.2.2.symm] at h1
    intro h0
    apply hw
    have h1 := (osl_box_identities (e := P) (x := c') (c' := x) (z := P.correct (e.measure z))
      hPS hPz).2
    have h2 := (osl_err_identities (ε := x - c') hc' (P.correct (e.measure z))).1
    rw [add_sub_cancel, h0, mul_zero] at h2
    rw [h2, mul_zero, hmP, OnePortError.measure_correct hPR hPw] at h1
    exact (mul_eq_zero.1 h1).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hPS 0) (hPS 1)) (hPS 2)) hPz)
  have key := correct_oslSolve_sub hc' hPS hPz hdx hQ
  rw [hmP, oslSolve_measure hR hS hx, OnePortError.measure_correct hPR hPw,
    OnePortError.correct_measure hR hz] at key
  exact key

/-! ## The two-port 12-term model -/

/-- A two-port seen from port `i`: `orient 0 A = A`, and `orient 1 A` swaps the port numbering,
so that `orient i A` has the driven port first. -/
@[expose] def orient (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  !![A i i, A i i.rev; A i.rev i, A i.rev i.rev]

/-- The **two-port (12-term) error terms** at one frequency. With port `i` driven and the other
port `i.rev` receiving:
* `port i` holds the directivity, source match and reflection tracking of port `i`;
* `L i` is the receiver (load) match presented at port `i.rev`;
* `T i` is the transmission tracking from port `i` to port `i.rev`;
* `I i` is the isolation (leakage) from port `i` to port `i.rev`.

These are LibreVNA's `D[i]`, `S[i]`, `R[i]` and `L[i][j]`, `T[i][j]`, `I[i][j]` with `j = i.rev`
(`calibration.h`, lines 151–160). -/
@[ext]
structure TwoPortError (K : Type*) where
  /-- The one-port error terms of each port. -/
  port : Fin 2 → OnePortError K
  /-- The receiver match at the other port, when port `i` is driven. -/
  L : Fin 2 → K
  /-- The transmission tracking from port `i` to the other port. -/
  T : Fin 2 → K
  /-- The isolation from port `i` to the other port. -/
  I : Fin 2 → K

namespace TwoPortError

/-- The input reflection coefficient of the device `A` driven at port `i` while its other port
is terminated by the receiver match `L i`. -/
@[expose] def loadedInput (E : TwoPortError K) (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) K) : K :=
  terminate (orient i A) (E.L i)

/-- The transmitted wave, per unit of tracking, when port `i` is driven:
`A_ji / ((1 - S_i Γ_in) (1 - A_jj L_i))` with `j = i.rev`. -/
@[expose] def transmitted (E : TwoPortError K) (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) K) : K :=
  A i.rev i / ((1 - (E.port i).S * E.loadedInput i A) * (1 - A i.rev i.rev * E.L i))

/-- The **12-term model**: the raw matrix measured on a device with scattering matrix `A`.
Column `i` is the experiment driving port `i`:
`M_ii = D_i + R_i Γ_in / (1 - S_i Γ_in)` with `Γ_in` the input reflection of `A` loaded by
`L_i`, and `M_ji = I_i + T_i A_ji / ((1 - S_i Γ_in) (1 - A_jj L_i))`. -/
@[expose] def measure (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r i => if r = i then (E.port i).measure (E.loadedInput i A)
    else E.I i + E.T i * E.transmitted i A

/-- The incident-wave matrix of the correction: column `i` holds the waves incident on the
device in the experiment driving port `i`, `a_ii = 1 + (S_i / R_i) (M_ii - D_i)` and
`a_ji = L_i (M_ji - I_i) / T_i` (LibreVNA, `calibration.cpp`, lines 389–394). -/
@[expose] def incident (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r i => if r = i then 1 + (E.port i).S / (E.port i).R * (M i i - (E.port i).D)
    else E.L i * (M r i - E.I i) / E.T i

/-- The reflected-wave matrix of the correction: `b_ii = (M_ii - D_i) / R_i` and
`b_ji = (M_ji - I_i) / T_i`. -/
@[expose] def reflected (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r i => if r = i then (M i i - (E.port i).D) / (E.port i).R
    else (M r i - E.I i) / E.T i

/-- The **corrected** scattering matrix of a raw measurement `M`: `b a⁻¹` with the wave
matrices `reflected` and `incident` (LibreVNA, `calibration.cpp`, line 398), with the `2 × 2`
inverse in closed form, `det⁻¹ [[d, -b], [-c, a]]`, so that it computes. -/
@[expose] def correct (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  let a := E.incident M
  E.reflected M * ((a 0 0 * a 1 1 - a 0 1 * a 1 0)⁻¹ • !![a 1 1, -a 0 1; -a 1 0, a 0 0])

/-- The correction is `b a⁻¹`. -/
theorem correct_eq (E : TwoPortError K) (M : Matrix (Fin 2) (Fin 2) K) :
    E.correct M = E.reflected M * (E.incident M)⁻¹ := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv']
  rfl

/-- The nondegeneracy of the model at a device `A`: nonzero tracking terms, and the two
loops of each experiment (source match against the loaded input, and the device's output against
the receiver match) are not resonant. -/
structure Regular (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) : Prop where
  /-- The reflection tracking terms are nonzero. -/
  R_ne_zero : ∀ i, (E.port i).R ≠ 0
  /-- The transmission tracking terms are nonzero. -/
  T_ne_zero : ∀ i, E.T i ≠ 0
  /-- The source match does not resonate with the loaded input. -/
  source_loop : ∀ i, 1 - (E.port i).S * E.loadedInput i A ≠ 0
  /-- The device's output does not resonate with the receiver match. -/
  load_loop : ∀ i, 1 - A i.rev i.rev * E.L i ≠ 0

private theorem rev_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

/-- One column of `reflected_measure`: the waves of the experiment driving port `i`. -/
private theorem reflected_measure_column {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K}
    {i : Fin 2} (hR : (E.port i).R ≠ 0) (hT : E.T i ≠ 0)
    (hs : 1 - (E.port i).S * E.loadedInput i A ≠ 0) (hl : 1 - A i.rev i.rev * E.L i ≠ 0) :
    E.reflected (E.measure A) i i = A i i * E.incident (E.measure A) i i +
        A i i.rev * E.incident (E.measure A) i.rev i ∧
      E.reflected (E.measure A) i.rev i = A i.rev i * E.incident (E.measure A) i i +
        A i.rev i.rev * E.incident (E.measure A) i.rev i := by
  have hA : A i i = E.loadedInput i A - A i i.rev * A i.rev i * E.L i /
      (1 - A i.rev i.rev * E.L i) := by
    simp [loadedInput, terminate, orient]
  simp only [reflected, incident, measure, transmitted, Matrix.of_apply, ite_true, rev_ne i,
    ite_false, OnePortError.measure_eq]
  generalize E.loadedInput i A = Γ at hs hA ⊢
  rw [hA]
  have hs' : 1 - Γ * (E.port i).S ≠ 0 := by rwa [mul_comm]
  have hl' : 1 - E.L i * A i.rev i.rev ≠ 0 := by rwa [mul_comm]
  constructor <;> field_simp <;> ring

/-- **The wave matrices of a measurement are the device's waves**: on data measured through a
regular model, `reflected = A * incident`, column by column. -/
theorem reflected_measure {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K}
    (h : E.Regular A) : E.reflected (E.measure A) = A * E.incident (E.measure A) := by
  have c0 := reflected_measure_column (h.R_ne_zero 0) (h.T_ne_zero 0) (h.source_loop 0)
    (h.load_loop 0)
  have c1 := reflected_measure_column (h.R_ne_zero 1) (h.T_ne_zero 1) (h.source_loop 1)
    (h.load_loop 1)
  simp only [show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl] at c0 c1
  ext r i
  fin_cases r <;> fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, c0.1, c0.2, c1.1, c1.2] <;> ring

/-- **Exact two-port correction**: on data measured through a regular 12-term model, the
correction `b a⁻¹` returns the device's scattering matrix, whenever the incident-wave matrix `a`
is invertible. -/
theorem correct_measure {E : TwoPortError K} {A : Matrix (Fin 2) (Fin 2) K} (h : E.Regular A)
    (ha : (E.incident (E.measure A)).det ≠ 0) : E.correct (E.measure A) = A := by
  rw [correct_eq, reflected_measure h, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ha), Matrix.mul_one]

/-- The raw reflection measured at the driven port. -/
theorem measure_diag (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    E.measure A i i = (E.port i).measure (E.loadedInput i A) := by
  simp [measure]

/-- The raw transmission measured at the receiving port. -/
theorem measure_rev (E : TwoPortError K) (A : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    E.measure A i.rev i = E.I i + E.T i * E.transmitted i A := by
  simp [measure, rev_ne]

/-- **Isolation**: on a device that does not transmit from port `i` (`A_ji = 0`), the raw
transmission measurement is the isolation term. -/
theorem measure_rev_of_isolated (E : TwoPortError K) {A : Matrix (Fin 2) (Fin 2) K} {i : Fin 2}
    (h : A i.rev i = 0) : E.measure A i.rev i = E.I i := by
  simp [measure_rev, transmitted, h]

end TwoPortError

/-! ## SOLT: short, open, load and a defined through -/

/-- The input reflection coefficient of the through seen from port `i`, corrected with that
port's OSL terms. -/
@[expose] def thruInput (c m : Fin 2 → Fin 3 → K) (Mt : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    K :=
  (oslSolve (c i) (m i)).correct (Mt i i)

/-- The receiver match solved from the through: the load that the through `St`, seen from port
`i`, transforms into the corrected input reflection `thruInput`. -/
@[expose] def soltL (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    K :=
  deembed (orient i St) (thruInput c m Mt i)

/-- The transmission tracking solved from the through, given the receiver match `L`:
`(Mt_ji - I_i) (1 - S_i Γ_in) (1 - St_jj L_i) / St_ji`. -/
@[expose] def soltT (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K)
    (iso L : Fin 2 → K) (i : Fin 2) : K :=
  (Mt i.rev i - iso i) *
      ((1 - (oslSolve (c i) (m i)).S * thruInput c m Mt i) * (1 - St i.rev i.rev * L i)) /
    St i.rev i

/-- The **SOLT solve**. Inputs: at each port `i`, the defined reflection coefficients `c i` of
three standards and their raw measurements `m i`; the defined scattering matrix `St` of the
through (any two-port with `St₁₂ St₂₁ ≠ 0`) and its raw measurement `Mt`; and the measured
isolation `iso` (zero when no isolation standard is measured). -/
@[expose] def solt (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K)
    (iso : Fin 2 → K) : TwoPortError K :=
  ⟨fun i => oslSolve (c i) (m i), soltL c m St Mt, soltT c m St Mt iso (soltL c m St Mt), iso⟩

/-- The SOLT solve **without receiver match**: `solt`, with the receiver match then replaced by
`0` (as LibreVNA's `SOLTwithoutRxMatch` does, `calibration.cpp`, lines 863–872; the transmission
tracking is still solved with the receiver match). -/
@[expose] def soltNoRx (c m : Fin 2 → Fin 3 → K) (St Mt : Matrix (Fin 2) (Fin 2) K)
    (iso : Fin 2 → K) : TwoPortError K :=
  { solt c m St Mt iso with L := 0 }

section SOLT

variable {E : TwoPortError K} {c : Fin 2 → Fin 3 → K} {St : Matrix (Fin 2) (Fin 2) K}

/-- The hypotheses of exact SOLT recovery: a regular model at the through, the OSL hypotheses at
each port, and a through that transmits both ways. -/
structure SOLTRegular (E : TwoPortError K) (c : Fin 2 → Fin 3 → K)
    (St : Matrix (Fin 2) (Fin 2) K) : Prop where
  /-- The model is regular at the through. -/
  regular : E.Regular St
  /-- The source match does not resonate with any reflect standard. -/
  source_ne : ∀ i k, 1 - (E.port i).S * c i k ≠ 0
  /-- The reflect standards of each port are pairwise distinct. -/
  distinct : ∀ i, c i 0 ≠ c i 1 ∧ c i 1 ≠ c i 2 ∧ c i 2 ≠ c i 0
  /-- The through transmits both ways. -/
  thru : St 0 1 * St 1 0 ≠ 0

private theorem SOLTRegular.port (h : SOLTRegular E c St) (i : Fin 2) :
    oslSolve (c i) (fun k => (E.port i).measure (c i k)) = E.port i :=
  oslSolve_measure (h.regular.R_ne_zero i) (h.source_ne i) (h.distinct i)

private theorem SOLTRegular.thruInput (h : SOLTRegular E c St) (i : Fin 2) :
    thruInput c (fun i k => (E.port i).measure (c i k)) (E.measure St) i = E.loadedInput i St := by
  rw [VNA.thruInput, h.port i, E.measure_diag]
  exact OnePortError.correct_measure (h.regular.R_ne_zero i) (h.regular.source_loop i)

private theorem SOLTRegular.soltL (h : SOLTRegular E c St) (i : Fin 2) :
    soltL c (fun i k => (E.port i).measure (c i k)) St (E.measure St) i = E.L i := by
  rw [VNA.soltL, h.thruInput i, TwoPortError.loadedInput]
  have hl := h.regular.load_loop i
  refine deembed_terminate ?_ (by simpa [orient] using hl)
  obtain ⟨h01, h10⟩ := mul_ne_zero_iff.1 h.thru
  fin_cases i <;> simp [orient, h01, h10]

private theorem SOLTRegular.soltT (h : SOLTRegular E c St) (i : Fin 2) :
    soltT c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I E.L i = E.T i := by
  have hji : St i.rev i ≠ 0 := by
    obtain ⟨h01, h10⟩ := mul_ne_zero_iff.1 h.thru
    fin_cases i <;> simp [h01, h10]
  have hs := h.regular.source_loop i
  have hl := h.regular.load_loop i
  rw [VNA.soltT, h.thruInput i, h.port i, E.measure_rev, TwoPortError.transmitted]
  field_simp
  ring

/-- **Exact SOLT recovery**: if the reflect standards and the through are measured through a
12-term model `E` satisfying `SOLTRegular`, and the isolation is measured exactly, the SOLT solve
returns `E`. -/
theorem solt_measure (h : SOLTRegular E c St) :
    solt c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I = E := by
  ext1
  · exact funext h.port
  · exact funext h.soltL
  · simp only [solt, funext h.soltL]
    exact funext h.soltT
  · rfl

/-- **What `SOLTwithoutRxMatch` assumes**: on data measured through a 12-term model satisfying
`SOLTRegular`, the solve without receiver match returns the model **iff its receiver match is
zero** in both directions. -/
theorem soltNoRx_measure_eq_iff (h : SOLTRegular E c St) :
    soltNoRx c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I = E ↔ E.L = 0 := by
  rw [soltNoRx, solt_measure h]
  refine ⟨fun hE => (congrArg TwoPortError.L hE).symm, fun hL => ?_⟩
  ext1 <;> simp [hL]

/-- **End-to-end exactness**: calibrating by SOLT on exact standards and then correcting the raw
measurement of a device `A` returns `A`, whenever the model is regular at `A` and the
incident-wave matrix is invertible. -/
theorem correct_solt_measure (h : SOLTRegular E c St) {A : Matrix (Fin 2) (Fin 2) K}
    (hA : E.Regular A) (ha : (E.incident (E.measure A)).det ≠ 0) :
    (solt c (fun i k => (E.port i).measure (c i k)) St (E.measure St) E.I).correct
      (E.measure A) = A := by
  rw [solt_measure h, TwoPortError.correct_measure hA ha]

end SOLT

/-! ## A closed-form bound -/

section Bound

variable {𝕜 : Type*} [NormedField 𝕜]

/-- **Closed-form bound on the OSL error.** Writing `|a|` for the norm: if the definition errors
satisfy `|εᵢ| ≤ rᵢ` and `Σ rᵢ |κᵢ(z)| < 1`, then `oslErrDen x ε z ≠ 0` and
`|oslErrNum / oslErrDen| ≤ (Σ (rᵢ |ℓᵢ(z)| + r (i+1) r (i+2) |κᵢ(z)|)) / (1 - Σ rᵢ |κᵢ(z)|)`. -/
theorem norm_oslErr_le {x ε : Fin 3 → 𝕜} {z : 𝕜} {r : Fin 3 → ℝ} (hε : ∀ i, ‖ε i‖ ≤ r i)
    (h1 : ∑ i, r i * ‖nodeFactor x z i‖ < 1) :
    oslErrDen x ε z ≠ 0 ∧ ‖oslErrNum x ε z / oslErrDen x ε z‖ ≤
      (∑ i, (r i * ‖lagrangeFactor x z i‖ + r (i + 1) * r (i + 2) * ‖nodeFactor x z i‖)) /
        (1 - ∑ i, r i * ‖nodeFactor x z i‖) := by
  have hr : ∀ i, 0 ≤ r i := fun i => (norm_nonneg _).trans (hε i)
  have hs : ‖∑ i, ε i * nodeFactor x z i‖ ≤ ∑ i, r i * ‖nodeFactor x z i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hε i) (norm_nonneg _))
  have hQ : 1 - ∑ i, r i * ‖nodeFactor x z i‖ ≤ ‖oslErrDen x ε z‖ := by
    have := norm_sub_norm_le (1 : 𝕜) (∑ i, ε i * nodeFactor x z i)
    rw [norm_one] at this
    rw [oslErrDen]
    linarith
  have hpos : 0 < 1 - ∑ i, r i * ‖nodeFactor x z i‖ := by linarith
  have hN : ‖oslErrNum x ε z‖ ≤
      ∑ i, (r i * ‖lagrangeFactor x z i‖ + r (i + 1) * r (i + 2) * ‖nodeFactor x z i‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans
      (add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hε i) (norm_nonneg _))
        (by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hε _) (hε _) (norm_nonneg _) (hr _)) (norm_nonneg _))))
  refine ⟨norm_pos_iff.1 (hpos.trans_le hQ), ?_⟩
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hN) hN hpos hQ

/-- **A posteriori bound on the OSL error**: in the setting of `sub_correct_oslSolve`, with the
definition errors bounded in norm by `rᵢ`, the distance from the corrected value `g` to the
true load is at most the bound of `norm_oslErr_le` at nodes `c'` and point `g`, whenever
`Σ rᵢ |κᵢ(g)| < 1`. Everything in the bound is known after calibration. -/
theorem norm_sub_correct_oslSolve_le {e : OnePortError 𝕜} {x c' : Fin 3 → 𝕜}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hc' : c' 0 ≠ c' 1 ∧ c' 1 ≠ c' 2 ∧ c' 2 ≠ c' 0)
    (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : 𝕜} (hz : 1 - e.S * z ≠ 0)
    (hd : oslDenom c' (fun i => e.measure (x i)) ≠ 0)
    (hPw : (oslSolve c' fun i => e.measure (x i)).R + (oslSolve c' fun i => e.measure (x i)).S *
      (e.measure z - (oslSolve c' fun i => e.measure (x i)).D) ≠ 0)
    {r : Fin 3 → ℝ} (hε : ∀ i, ‖x i - c' i‖ ≤ r i)
    (h1 : ∑ i, r i * ‖nodeFactor c'
      ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖ < 1) :
    ‖z - (oslSolve c' fun i => e.measure (x i)).correct (e.measure z)‖ ≤
      (∑ i, (r i * ‖lagrangeFactor c'
          ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖ +
        r (i + 1) * r (i + 2) * ‖nodeFactor c'
          ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖)) /
        (1 - ∑ i, r i * ‖nodeFactor c'
          ((oslSolve c' fun i => e.measure (x i)).correct (e.measure z)) i‖) := by
  obtain ⟨hQ, hb⟩ := norm_oslErr_le (x := c') (ε := x - c') hε h1
  rw [sub_correct_oslSolve hx hc' hS hz hd hPw]
  exact hb

end Bound

end Cslib.Electrical.VNA
