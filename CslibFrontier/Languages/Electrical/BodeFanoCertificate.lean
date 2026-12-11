/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.BodeFano
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog

/-!
# Bode–Fano impossibility certificates

Kernel-checkable negative certificates for broadband matching (#11354, milestone 3). From
rational data they prove that **no** positive-real rest of the circuit (an admittance `Y'` with
rational coefficients, or `Z'` for the series load) gives the load a reflection coefficient `ρ`
that meets a specification on a band. A lossless matching network in front of a resistive source
is meant to be such a rest of the circuit, and then `|ρ|` is the reflection seen at the source;
both links are #11354 milestone 1 and are not proved here.

* `Immittance.bodeFanoImpossible R C f₁ f₂ x ℓ D r` checks `0 < R`, `0 < C`, `0 ≤ f₁ ≤ f₂`,
  `0 < x`, `ℓ ≤ log x` (by `Real.logLowerOk`) and `2 (f₂ - f₁) R C ℓ > 1`. Soundness
  (`Immittance.not_forall_norm_le_of_bodeFanoImpossible`): then no positive-real admittance `Y'`
  gives `|ρ(i 2πf)| ≤ 1 / x` at every `f ∈ [f₁, f₂]` for the parallel `R–C` load.
* `Immittance.bodeFanoImpossibleDB` takes the specification as a return loss of at least `L` dB,
  `|ρ|² ≤ 10^(-L/10)`. It checks `x² ≤ 10^(L/10)` with `dbLe`
  (`Immittance.not_forall_returnLossDB_of_bodeFanoImpossibleDB`).
* `Immittance.bodeFanoImpossibleRL` is the series `R–L` load: `2 (f₂ - f₁) L ℓ > R`
  (`Immittance.not_forall_norm_le_of_bodeFanoImpossibleRL`).

Clients (#11354, milestone 4): `Immittance.not_forall_norm_le_fiftyOhm_tenPicofarad` shows that no
positive-real rest of the circuit gives `50 Ω ∥ 10 pF` a reflection `|ρ| ≤ 1/10` (a `20 dB` return
loss) over `0–500 MHz`; for contrast, the
L-section `Immittance.lSectionAdmittance` (a `25 nH` series inductor in front of the matched
source, positive real by `Immittance.lSectionAdmittance_positiveReal`) meets `|ρ(iω)| ≤ 1/10` for
`0 ≤ ω ≤ 8.7 · 10⁸ rad/s` (`Immittance.norm_reflection_lSection_le`), certified by the band check
`Immittance.checkOn` of `CslibFrontier.Languages.Electrical.PortImmittance`.

In hertz the factor `π` cancels: `(2πf₂ - 2πf₁) log x ≤ π / (RC)` is `2 (f₂ - f₁) R C log x ≤ 1`,
so no rational bound on `π` is needed. When a check fails it proves nothing.
-/

public section

open Real Set Cslib.LinearAlgebra
open Complex (I)

namespace Cslib.Electrical

namespace Immittance

/-- The Bode–Fano certificate for a parallel `R–C` load and the specification `|ρ| ≤ 1 / x` on
the band `[f₁, f₂]` (in hertz). `ℓ` is a rational lower bound on `log x`, checked by
`Real.logLowerOk D r`. -/
@[expose] def bodeFanoImpossible (R C f₁ f₂ x ℓ : ℚ) (D r : ℕ) : Bool :=
  decide (0 < R) && decide (0 < C) && decide (0 ≤ f₁) && decide (f₁ ≤ f₂) && decide (0 < x) &&
    Real.logLowerOk D r x ℓ && decide (1 < 2 * (f₂ - f₁) * R * C * ℓ)

/-- From a reflection bound `|ρ| ≤ 1 / x` and `ℓ ≤ log x` to a contradiction with
`1 < k ℓ`, given the band inequality `k log x ≤ 1` with `k ≥ 0`. -/
private theorem band_contra {k ℓ x : ℝ} (hk : 0 ≤ k) (hℓ : ℓ ≤ Real.log x) (hk1 : 1 < k * ℓ)
    (hb : k * Real.log x ≤ 1) : False := by
  nlinarith [mul_le_mul_of_nonneg_left hℓ hk]

/-- **Soundness of `bodeFanoImpossible`.** If the check passes, then for every positive-real
admittance `Y'` of the rest of the circuit, the reflection coefficient
`ρ = (R - Z) / (R + Z)` with `Z = 1 / (sC + Y')` exceeds `1 / x` in modulus at some frequency of
the band. -/
theorem not_forall_norm_le_of_bodeFanoImpossible {R C f₁ f₂ x ℓ : ℚ} {D r : ℕ}
    (h : bodeFanoImpossible R C f₁ f₂ x ℓ D r = true) {Y : Immittance} (hY : Y.PositiveReal) :
    ¬ ∀ f ∈ Icc (f₁ : ℝ) f₂, ‖((R : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
      + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹) / ((R : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
      + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ 1 / (x : ℝ) := by
  simp only [bodeFanoImpossible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hC⟩, h₀⟩, h₁₂⟩, hx⟩, hlog⟩, hk⟩ := h
  intro hspec
  have hb := hY.parallelRC_band_le (R := R) (C := C) (f₁ := f₁) (f₂ := f₂) (Γ₀ := 1 / (x : ℝ))
    (by exact_mod_cast hR) (by exact_mod_cast hC) (by exact_mod_cast h₀) (by exact_mod_cast h₁₂)
    (by have : (0 : ℝ) < x := by exact_mod_cast hx
        positivity) hspec
  rw [one_div_one_div] at hb
  have hk' : (1 : ℝ) < 2 * (f₂ - f₁) * R * C * ℓ := by exact_mod_cast hk
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have h₁₂' : (f₁ : ℝ) ≤ f₂ := by exact_mod_cast h₁₂
  have hk0 : (0 : ℝ) ≤ 2 * (f₂ - f₁) * R * C := by
    have := sub_nonneg.mpr h₁₂'
    positivity
  exact band_contra hk0 (Real.le_log_of_logLowerOk hlog)
    hk' hb

/-- The certificate for a return-loss specification in decibels: at least `L` dB on `[f₁, f₂]`,
that is `|ρ|² ≤ 10^(-L/10)`. The check `dbLe (x * x) L` gives `x ≤ 10^(L/20)`. -/
@[expose] def bodeFanoImpossibleDB (R C f₁ f₂ L x ℓ : ℚ) (D r : ℕ) : Bool :=
  decide (0 < R) && decide (0 < C) && decide (0 ≤ f₁) && decide (f₁ ≤ f₂) && decide (0 < x) &&
    dbLe (x * x) L && Real.logLowerOk D r x ℓ && decide (1 < 2 * (f₂ - f₁) * R * C * ℓ)

/-- **Soundness of `bodeFanoImpossibleDB`.** If the check passes, no positive-real admittance
`Y'` gives a return loss of at least `L` dB, `|ρ(i 2πf)|² ≤ 10^(-L/10)`, at every frequency of
the band. -/
theorem not_forall_returnLossDB_of_bodeFanoImpossibleDB {R C f₁ f₂ L x ℓ : ℚ} {D r : ℕ}
    (h : bodeFanoImpossibleDB R C f₁ f₂ L x ℓ D r = true) {Y : Immittance}
    (hY : Y.PositiveReal) :
    ¬ ∀ f ∈ Icc (f₁ : ℝ) f₂, ‖((R : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
      + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹) / ((R : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * (C : ℝ)
      + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ^ 2 ≤ ((10 : ℝ) ^ ((L : ℝ) / 10))⁻¹ := by
  simp only [bodeFanoImpossibleDB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hR, hC⟩, h₀⟩, h₁₂⟩, hx⟩, hdb⟩, hlog⟩, hk⟩ := h
  rw [dbLe_eq_true_iff] at hdb
  intro hspec
  set T : ℝ := (10 : ℝ) ^ ((L : ℝ) / 10)
  have hT : 0 < T := by positivity
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hb := hY.parallelRC_band_le (R := R) (C := C) (f₁ := f₁) (f₂ := f₂)
    (Γ₀ := (Real.sqrt T)⁻¹) (by exact_mod_cast hR) (by exact_mod_cast hC) (by exact_mod_cast h₀)
    (by exact_mod_cast h₁₂) (inv_pos.mpr (Real.sqrt_pos.mpr hT))
    fun f hf => by
      rw [← Real.sqrt_inv, Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr hT.le)]
      simpa using hspec f hf
  rw [one_div, inv_inv] at hb
  have hxT : Real.log x ≤ Real.log (Real.sqrt T) := Real.log_le_log hx'
    ((Real.le_sqrt hx'.le hT.le).mpr (by push_cast at hdb; nlinarith [hdb.2]))
  have h₁₂' : (f₁ : ℝ) ≤ f₂ := by exact_mod_cast h₁₂
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hk0 : (0 : ℝ) ≤ 2 * (f₂ - f₁) * R * C := by
    have := sub_nonneg.mpr h₁₂'
    positivity
  exact band_contra hk0 ((Real.le_log_of_logLowerOk hlog).trans hxT) (by exact_mod_cast hk)
    hb

/-- The certificate for the dual series `R–L` load and the specification `|ρ| ≤ 1 / x` on
`[f₁, f₂]`: `2 (f₂ - f₁) L ℓ > R`. -/
@[expose] def bodeFanoImpossibleRL (R L f₁ f₂ x ℓ : ℚ) (D r : ℕ) : Bool :=
  decide (0 < R) && decide (0 < L) && decide (0 ≤ f₁) && decide (f₁ ≤ f₂) && decide (0 < x) &&
    Real.logLowerOk D r x ℓ && decide (R < 2 * (f₂ - f₁) * L * ℓ)

/-- **Soundness of `bodeFanoImpossibleRL`.** If the check passes, then for every positive-real
impedance `Z'`, the reflection coefficient `ρ = (Z - R) / (Z + R)` with `Z = sL + Z'` exceeds
`1 / x` in modulus at some frequency of the band. -/
theorem not_forall_norm_le_of_bodeFanoImpossibleRL {R L f₁ f₂ x ℓ : ℚ} {D r : ℕ}
    (h : bodeFanoImpossibleRL R L f₁ f₂ x ℓ D r = true) {Z : Immittance} (hZ : Z.PositiveReal) :
    ¬ ∀ f ∈ Icc (f₁ : ℝ) f₂, ‖((((2 * π * f : ℝ) : ℂ) * I) * (L : ℝ)
      + Z.eval (((2 * π * f : ℝ) : ℂ) * I) - (R : ℝ)) / ((((2 * π * f : ℝ) : ℂ) * I) * (L : ℝ)
      + Z.eval (((2 * π * f : ℝ) : ℂ) * I) + (R : ℝ))‖ ≤ 1 / (x : ℝ) := by
  simp only [bodeFanoImpossibleRL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hR, hL⟩, h₀⟩, h₁₂⟩, hx⟩, hlog⟩, hk⟩ := h
  intro hspec
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hb := hZ.seriesRL_band_le (R := R) (L := L) (f₁ := f₁) (f₂ := f₂) (Γ₀ := 1 / (x : ℝ)) hR'
    (by exact_mod_cast hL) (by exact_mod_cast h₀) (by exact_mod_cast h₁₂)
    (by have : (0 : ℝ) < x := by exact_mod_cast hx
        positivity) hspec
  rw [one_div_one_div] at hb
  have hk' : (1 : ℝ) < 2 * (f₂ - f₁) * L / R * ℓ := by
    rw [div_mul_eq_mul_div, one_lt_div hR']
    exact_mod_cast hk
  have h₁₂' : (f₁ : ℝ) ≤ f₂ := by exact_mod_cast h₁₂
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hk0 : (0 : ℝ) ≤ 2 * (f₂ - f₁) * L / R := by
    have := sub_nonneg.mpr h₁₂'
    positivity
  refine band_contra hk0 (Real.le_log_of_logLowerOk hlog)
    hk' ?_
  rw [div_mul_eq_mul_div, div_le_one hR']
  exact hb

/-- The specification of #11354, milestone 4: `R = 50 Ω` in parallel with `C = 10 pF`, a return
loss of at least `20 dB` (`|ρ| ≤ 1/10`) over `0–500 MHz`. Here `2 B R C = 1/2` and
`ℓ = 23/10 ≤ log 10`, so `2 B R C ℓ = 23/20 > 1` and the certificate passes. -/
private example :
    bodeFanoImpossible 50 (1 / 10 ^ 11) 0 (5 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12 = true := by
  decide +kernel

/-- The same specification in decibels: `x = 10`, `x² = 100 ≤ 10^(20/10)`. -/
private example :
    bodeFanoImpossibleDB 50 (1 / 10 ^ 11) 0 (5 * 10 ^ 8) 20 10 (23 / 10) (10 ^ 6) 12 = true := by
  decide +kernel

/-- The dual load: `R = 50 Ω` in series with `L = 25 nH` (`L / R = 1/2 ns`), `|ρ| ≤ 1/10` over
`0–500 MHz`: `2 B L ℓ = 57.5 > 50`. -/
private example :
    bodeFanoImpossibleRL 50 (25 / 10 ^ 9) 0 (5 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12 = true := by
  decide +kernel

/-- A weaker specification passes no check: over `0–400 MHz`, `2 B R C log 10 ≈ 0.92 < 1`, so
every `ℓ ≤ log 10` fails the last condition. -/
private example : bodeFanoImpossible 50 (1 / 10 ^ 11) 0 (4 * 10 ^ 8) 10 (23 / 10) (10 ^ 6) 12
    = false := by
  decide +kernel

/-! ### Clients (#11354, milestone 4) -/

/-- **`50 Ω ∥ 10 pF` cannot keep `|ρ| ≤ 1/10` (`20 dB` return loss) over `0–500 MHz`.** For
every positive-real admittance `Y'` of the rest of the circuit (meant: a lossless matching network
in front of a resistive source, a link not proved here), `|ρ(i 2πf)| > 1/10` somewhere in the
band. -/
theorem not_forall_norm_le_fiftyOhm_tenPicofarad {Y : Immittance} (hY : Y.PositiveReal) :
    ¬ ∀ f ∈ Icc (0 : ℝ) (5 * 10 ^ 8), ‖((50 : ℝ) - ((((2 * π * f : ℝ) : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
      + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹) / ((50 : ℝ) + ((((2 * π * f : ℝ) : ℂ) * I)
      * (1 / 10 ^ 11 : ℝ) + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ 1 / 10 := by
  have h := not_forall_norm_le_of_bodeFanoImpossible (R := 50) (C := 1 / 10 ^ 11) (f₁ := 0)
    (f₂ := 5 * 10 ^ 8) (x := 10) (ℓ := 23 / 10) (D := 10 ^ 6) (r := 12) (by decide +kernel) hY
  simpa using h

/-- The admittance `1 / (50 + s L)` with `L = 25 nH`: a series inductor in front of a matched
`50 Ω` source, the rest of the circuit of an L-section match. -/
def lSectionAdmittance : Immittance := ⟨[1], [50, 25 / 10 ^ 9]⟩

private theorem aeval_lSection_den (s : ℂ) :
    Polynomial.aeval s (Polynomial.ofCoeffList lSectionAdmittance.den) = 50 + 25 / 10 ^ 9 * s := by
  simp [lSectionAdmittance, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]

private theorem lSection_eval (s : ℂ) :
    lSectionAdmittance.eval s = 1 / (50 + 25 / 10 ^ 9 * s) := by
  rw [eval_def, aeval_lSection_den]
  simp [lSectionAdmittance, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil]

/-- The L-section admittance is positive real. -/
theorem lSectionAdmittance_positiveReal : lSectionAdmittance.PositiveReal := fun s hs => by
  have hre : 0 < (50 + 25 / 10 ^ 9 * s).re := by
    rw [show (50 + 25 / 10 ^ 9 * s : ℂ) = ((50 : ℝ) : ℂ) + ((25 / 10 ^ 9 : ℝ) : ℂ) * s by
      push_cast
      ring, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    positivity
  refine ⟨fun h => by
    rw [aeval_lSection_den] at h
    simp [h] at hre, ?_⟩
  rw [lSection_eval, one_div, Complex.inv_re]
  exact div_nonneg hre.le (Complex.normSq_nonneg _)

/-- The reflection coefficient of the L-section match as an immittance:
`ρ = (sτ)² / (2 + 2 sτ + (sτ)²)` with `τ = RC = 1/2 ns`, from `L = R² C`. -/
private def lSectionReflection : Immittance :=
  ⟨[0, 0, 1 / (4 * 10 ^ 18)], [2, 1 / 10 ^ 9, 1 / (4 * 10 ^ 18)]⟩

/-- On `0 ≤ ω ≤ 8.7 · 10⁸ rad/s` (about `0–138 MHz`), `|ρ(iω)| ≤ 1/10`. -/
private theorem lSectionReflection_checkOn :
    lSectionReflection.checkOn ⟨0, some (87 * 10 ^ 7)⟩ { absHi := some (1 / 10) } = true := by
  decide +kernel

/-- With `L = R² C`, the reflection coefficient of the load `R ∥ C` behind the admittance
`1 / (R + s L)` is `(sRC)² / (2 + 2 sRC + (sRC)²)`. -/
private theorem reflection_lSection {R C s : ℂ} (hR : R ≠ 0) (hd : R + R ^ 2 * C * s ≠ 0)
    (he : s * C * (R + R ^ 2 * C * s) + 1 ≠ 0) :
    (R - (s * C + 1 / (R + R ^ 2 * C * s))⁻¹) / (R + (s * C + 1 / (R + R ^ 2 * C * s))⁻¹)
      = (s * R * C) ^ 2 / (2 + 2 * (s * R * C) + (s * R * C) ^ 2) := by
  set d := R + R ^ 2 * C * s
  set e := s * C * d + 1
  have hy : (s * C + 1 / d)⁻¹ = d / e := by
    rw [show s * C + 1 / d = e / d by
      simp only [e]
      field_simp, inv_div]
  rw [hy, show R - d / e = (R * e - d) / e by field_simp,
    show R + d / e = (R * e + d) / e by field_simp, div_div_div_cancel_right₀ he,
    show R * e - d = R * (s * R * C) ^ 2 by
      simp only [e, d]
      ring,
    show R * e + d = R * (2 + 2 * (s * R * C) + (s * R * C) ^ 2) by
      simp only [e, d]
      ring,
    mul_div_mul_left _ _ hR]

private theorem lSection_den_ne_zero {R C ω : ℝ} (hR : 0 < R) :
    (R : ℂ) + (R : ℂ) ^ 2 * (C : ℂ) * ((ω : ℂ) * I) ≠ 0 := fun h => by
  rw [show (R : ℂ) + (R : ℂ) ^ 2 * (C : ℂ) * ((ω : ℂ) * I) = (R : ℂ) + ((R ^ 2 * C * ω : ℝ) : ℂ) * I
    by
      push_cast
      ring] at h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero, Complex.zero_re] at this
  linarith

private theorem lSection_e_ne_zero {R C ω : ℝ} (hR : 0 < R) (hC : 0 < C) :
    (ω : ℂ) * I * (C : ℂ) * ((R : ℂ) + (R : ℂ) ^ 2 * (C : ℂ) * ((ω : ℂ) * I)) + 1 ≠ 0 := fun h => by
  rw [show (ω : ℂ) * I * (C : ℂ) * ((R : ℂ) + (R : ℂ) ^ 2 * (C : ℂ) * ((ω : ℂ) * I)) + 1
    = ((1 - R ^ 2 * C ^ 2 * ω ^ 2 : ℝ) : ℂ) + ((R * C * ω : ℝ) : ℂ) * I by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add, Complex.zero_re, Complex.zero_im] at h1 h2
  have hω : ω = 0 := (mul_eq_zero.mp h2).resolve_left (mul_pos hR hC).ne'
  rw [hω] at h1
  norm_num at h1

private theorem norm_lSection_eq (ω : ℝ) :
    ‖((50 : ℝ) - (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ) + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)
      / ((50 : ℝ) + (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)‖
      = ‖lSectionReflection.eval ((ω : ℂ) * I)‖ := by
  have hL : (25 / 10 ^ 9 : ℂ) = ((50 : ℝ) : ℂ) ^ 2 * ((1 / 10 ^ 11 : ℝ) : ℂ) := by
    push_cast
    norm_num
  have hd := lSection_den_ne_zero (R := 50) (C := 1 / 10 ^ 11) (ω := ω) (by norm_num)
  have he := lSection_e_ne_zero (R := 50) (C := 1 / 10 ^ 11) (ω := ω) (by norm_num) (by norm_num)
  rw [lSection_eval, show (50 : ℂ) = ((50 : ℝ) : ℂ) by norm_num, hL,
    reflection_lSection (by norm_num) hd he, eval_def]
  simp only [lSectionReflection, Polynomial.ofCoeffList_cons, Polynomial.ofCoeffList_nil,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_zero, add_zero, map_zero,
    zero_add, eq_ratCast]
  congr 1
  push_cast
  ring

/-- **A feasible match, for contrast.** The L-section (`Y' = 1 / (50 + s · 25 nH)`, so `L = R² C`)
keeps `|ρ(iω)| ≤ 1/10` for `0 ≤ ω ≤ 8.7 · 10⁸ rad/s`, about `0–138 MHz`: a return loss of
`20 dB` over a band well below the `≈ 434 MHz` that the Bode–Fano limit allows (hand computation,
untrusted). Here `ρ = (sτ)² / (2 + 2sτ + (sτ)²)` with `τ = RC`. -/
theorem norm_reflection_lSection_le {ω : ℝ} (hω : ω ∈ Icc (0 : ℝ) (87 * 10 ^ 7)) :
    ‖((50 : ℝ) - (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ) + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)
      / ((50 : ℝ) + (((ω : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + lSectionAdmittance.eval ((ω : ℂ) * I))⁻¹)‖ ≤ 1 / 10 := by
  rw [norm_lSection_eq]
  have hmem : FreqBand.Mem ⟨0, some (87 * 10 ^ 7)⟩ ω :=
    ⟨by simp, fun b hb => by
      obtain rfl := Option.mem_some_iff.mp hb
      rw [abs_of_nonneg hω.1]
      exact_mod_cast hω.2⟩
  obtain ⟨-, -, -, -, -, -, habs⟩ := encloses_of_checkOn lSectionReflection_checkOn hω.1 hmem
  have := habs _ rfl
  push_cast at this
  exact this

/-- In particular the L-section, which meets `20 dB` up to about `138 MHz`, does not meet it over
`0–500 MHz`. -/
private example : ¬ ∀ f ∈ Icc (0 : ℝ) (5 * 10 ^ 8), ‖((50 : ℝ) - ((((2 * π * f : ℝ) : ℂ) * I)
    * (1 / 10 ^ 11 : ℝ) + lSectionAdmittance.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)
      / ((50 : ℝ) + ((((2 * π * f : ℝ) : ℂ) * I) * (1 / 10 ^ 11 : ℝ)
        + lSectionAdmittance.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ 1 / 10 :=
  not_forall_norm_le_fiftyOhm_tenPicofarad lSectionAdmittance_positiveReal

end Immittance

end Cslib.Electrical
