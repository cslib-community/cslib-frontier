/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortImmittance
public import CslibFrontier.Languages.Electrical.SeriesBranch

/-!
# Impedance bounds of series R–L and R–L–C branches on frequency bands

The impedance of a series R–L branch is `Z (s) = R + L s`, and that of a series R–L–C branch is
`Z (s) = R + L s + 1 / (C s)` (`Cslib.Electrical.seriesRLImpedance`,
`Cslib.Electrical.seriesRLCImpedance`, here with real element values). These are the driving-point
impedances of the branch realizations `Cslib.Electrical.seriesRL` and `Cslib.Electrical.seriesRLC`
(`drivingPointImpedance_seriesRL`, `drivingPointImpedance_seriesRLC`).

At `s = i ω` the resistance is `R` and the reactance is `X = ω L` or `X = ω L - 1 / (ω C)`. For
`ω > 0` and positive element values, `X` increases with `ω`, with `L` and with `C`. So on a band
`ω ∈ [lo, hi]` and for every element value in a box `R ∈ [R₁, R₂]`, `L ∈ [L₁, L₂]`,
`C ∈ [C₁, C₂]` (`Cslib.Electrical.RLBox`, `Cslib.Electrical.RLCBox`), the reactance lies between
its values at the two corners `(lo, L₁, C₁)` and `(hi, L₂, C₂)`, and `|Z|² = R² + X²` lies between
`R₁²` plus the squared distance of that interval from `0` and `R₂²` plus the larger squared end
point. `RLBox.impedanceBounds` and `RLCBox.impedanceBounds` are these bounds as a
`Cslib.Electrical.ImmittanceBounds`, with the modulus bounds rounded outward to rationals
(`sqrtBelow`, `sqrtAbove`). They hold by a proof, for real element values, with no band check
(`RLBox.impedance_holds`, `RLCBox.impedance_holds`); the admittance bounds follow by
`ImmittanceBounds.inv`. The reactance bounds are attained at the corners, and a sign of the
upper or lower reactance bound is the statement "capacitive on this band" or "inductive on this
band" for every element value of the box.

A band whose lower edge is `0` is allowed: the reactance of an R–L–C branch then has no lower
bound, and the impedance no upper bound, while the admittance bounds stay finite. The statements
are for `ω > 0`, since `1 / (C s)` is the junk value `0` at `s = 0`.

`ImmittanceBounds.covers E E'` checks that each bound of `E'` is implied by one of `E`, so that
a computed enclosure can be stated with rounded, readable bounds (`ImmittanceBounds.Holds.mono`).

## Main definitions

* `Cslib.Electrical.seriesRLImpedance`, `Cslib.Electrical.seriesRLCImpedance`.
* `Cslib.Electrical.RLBox`, `Cslib.Electrical.RLCBox`, their `Mem`, `valid` and
  `impedanceBounds`.
* `Cslib.Electrical.sqrtBelow`, `Cslib.Electrical.sqrtAbove`, `ImmittanceBounds.covers`.

## Main results

* `Cslib.Electrical.drivingPointImpedance_seriesRL`,
  `Cslib.Electrical.drivingPointImpedance_seriesRLC`,
  `Cslib.Electrical.drivingPointAdmittance_seriesRLC`: the link to the branch realizations.
* `Cslib.Electrical.RLBox.impedance_holds`, `Cslib.Electrical.RLCBox.impedance_holds`: the
  bounds on a band, for every element value of the box.
* `Cslib.Electrical.ImmittanceBounds.Holds.mono`.
-/

public section

open Complex Set Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### Rational bounds on square roots -/

/-- A rational lower bound on `√q`, within `2⁻⁴⁰`: `⌊√⌊4⁴⁰ q⌋⌋ / 2⁴⁰`. -/
@[expose] def sqrtBelow (q : ℚ) : ℚ := (Nat.sqrt ⌊q * 4 ^ 40⌋₊ : ℚ) / 2 ^ 40

/-- A rational upper bound on `√q`, within `2⁻³⁹` for `q ≥ 0`: `(⌊√⌈4⁴⁰ q⌉⌋ + 1) / 2⁴⁰`. -/
@[expose] def sqrtAbove (q : ℚ) : ℚ := ((Nat.sqrt ⌈q * 4 ^ 40⌉₊ + 1 : ℕ) : ℚ) / 2 ^ 40

/-- `sqrtBelow q` is at most `√x` for every real `x ≥ q`. -/
theorem sqrtBelow_le {q : ℚ} (hq : 0 ≤ q) {x : ℝ} (hx : 0 ≤ x) (h : (q : ℝ) ≤ x ^ 2) :
    (sqrtBelow q : ℝ) ≤ x := by
  set m := ⌊q * 4 ^ 40⌋₊
  have h1 : ((Nat.sqrt m : ℚ)) ^ 2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  have h2 : (m : ℚ) ≤ q * 4 ^ 40 := Nat.floor_le (by positivity)
  have hsq : sqrtBelow q ^ 2 ≤ q := by
    rw [sqrtBelow, div_pow, div_le_iff₀ (by positivity)]
    calc (Nat.sqrt m : ℚ) ^ 2 ≤ q * 4 ^ 40 := h1.trans h2
      _ = q * (2 ^ 40) ^ 2 := by norm_num
  have h0 : (0 : ℝ) ≤ sqrtBelow q := by rw [sqrtBelow]; positivity
  have : ((sqrtBelow q : ℝ)) ^ 2 ≤ x ^ 2 := by
    calc ((sqrtBelow q : ℝ)) ^ 2 = ((sqrtBelow q ^ 2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ q := by exact_mod_cast hsq
      _ ≤ x ^ 2 := h
  exact (pow_le_pow_iff_left₀ h0 hx two_ne_zero).1 this

/-- `sqrtAbove q` is at least `√x` for every real `0 ≤ x ≤ q`. -/
theorem le_sqrtAbove {q : ℚ} {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ q) : x ≤ sqrtAbove q := by
  set m := ⌈q * 4 ^ 40⌉₊
  have h1 : (m : ℚ) < ((Nat.sqrt m + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have h2 : q * 4 ^ 40 ≤ m := Nat.le_ceil _
  have hsq : q ≤ sqrtAbove q ^ 2 := by
    rw [sqrtAbove, div_pow, le_div_iff₀ (by positivity)]
    calc q * (2 ^ 40) ^ 2 = q * 4 ^ 40 := by norm_num
      _ ≤ _ := (h2.trans h1.le)
  have h0 : (0 : ℝ) ≤ sqrtAbove q := by rw [sqrtAbove]; positivity
  have : x ^ 2 ≤ ((sqrtAbove q : ℝ)) ^ 2 := by
    calc x ^ 2 ≤ q := h
      _ ≤ ((sqrtAbove q ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
      _ = ((sqrtAbove q : ℝ)) ^ 2 := by push_cast; ring
  exact (pow_le_pow_iff_left₀ hx h0 two_ne_zero).1 this

/-! ### Weaker bounds -/

namespace ImmittanceBounds

/-- Whether a lower bound `a` implies the lower bound `a'`: `a'` is `none`, or both are given
and `a' ≤ a`. -/
@[expose] def loCovers (a a' : Option ℚ) : Bool :=
  a'.all fun y => a.any fun x => decide (y ≤ x)

/-- Whether an upper bound `b` implies the upper bound `b'`. -/
@[expose] def hiCovers (b b' : Option ℚ) : Bool :=
  b'.all fun y => b.any fun x => decide (x ≤ y)

/-- **`E` covers `E'`**: each bound of `E'` is implied by the bound of `E` on the same quantity,
so every value satisfying `E` satisfies `E'` (`Holds.mono`). -/
@[expose] def covers (E E' : ImmittanceBounds) : Bool :=
  loCovers E.reLo E'.reLo && hiCovers E.reHi E'.reHi && loCovers E.imLo E'.imLo &&
    hiCovers E.imHi E'.imHi && loCovers E.absLo E'.absLo && hiCovers E.absHi E'.absHi

private theorem lo_of_loCovers {a a' : Option ℚ} (h : loCovers a a' = true) {t : ℝ}
    (ha : ∀ x ∈ a, (x : ℝ) ≤ t) : ∀ y ∈ a', (y : ℝ) ≤ t := by
  intro y hy
  simp only [loCovers, Option.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, hyx⟩ := h y hy
  exact (by exact_mod_cast hyx : (y : ℝ) ≤ x).trans (ha x hx)

private theorem hi_of_hiCovers {b b' : Option ℚ} (h : hiCovers b b' = true) {t : ℝ}
    (hb : ∀ x ∈ b, t ≤ (x : ℝ)) : ∀ y ∈ b', t ≤ (y : ℝ) := by
  intro y hy
  simp only [hiCovers, Option.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, hxy⟩ := h y hy
  exact (hb x hx).trans (by exact_mod_cast hxy)

/-- **Weakening**: a value satisfying `E` satisfies every `E'` that `E` covers. -/
theorem Holds.mono {E E' : ImmittanceBounds} {z : ℂ} (h : E.Holds z) (hc : E.covers E' = true) :
    E'.Holds z := by
  simp only [covers, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨lo_of_loCovers c1 h1, hi_of_hiCovers c2 h2, lo_of_loCovers c3 h3, hi_of_hiCovers c4 h4,
    lo_of_loCovers c5 h5, hi_of_hiCovers c6 h6⟩

end ImmittanceBounds

/-! ### Branch impedances -/

/-- The impedance `R + L s` of a series R–L branch at `s`. -/
@[expose] noncomputable def seriesRLImpedance (R L : ℝ) (s : ℂ) : ℂ := R + L * s

/-- The impedance `R + L s + 1 / (C s)` of a series R–L–C branch at `s`. -/
@[expose] noncomputable def seriesRLCImpedance (R L C : ℝ) (s : ℂ) : ℂ := R + L * s + 1 / (C * s)

/-- At `s = i ω` the R–L impedance has resistance `R` and reactance `ω L`. -/
theorem seriesRLImpedance_mul_I (R L ω : ℝ) :
    seriesRLImpedance R L (ω * I) = ⟨R, L * ω⟩ := by
  apply Complex.ext <;> simp [seriesRLImpedance]

/-- At `s = i ω` the R–L–C impedance has resistance `R` and reactance `ω L - 1 / (ω C)`. -/
theorem seriesRLCImpedance_mul_I (R L C ω : ℝ) :
    seriesRLCImpedance R L C (ω * I) = ⟨R, L * ω - 1 / (C * ω)⟩ := by
  have h : (1 : ℂ) / (C * (ω * I)) = ((-(1 / (C * ω)) : ℝ) : ℂ) * I := by
    rw [one_div, show (C : ℂ) * (ω * I) = ((C * ω : ℝ) : ℂ) * I by push_cast; ring, mul_inv,
      Complex.inv_I]
    push_cast
    ring
  rw [seriesRLCImpedance, h]
  apply Complex.ext <;> simp [sub_eq_add_neg]

/-- **The impedance of the realization `seriesRL R L`** is `R + L s`, at every `s`. -/
theorem drivingPointImpedance_seriesRL (R L : ℚ) (hL : L ≠ 0) (s : ℂ) :
    drivingPointImpedance (seriesRL R L).toSystem s = seriesRLImpedance R L s := by
  rw [drivingPointImpedance, seriesRL_transferFunction R L hL, seriesRLImpedance, neg_div, inv_neg,
    neg_neg, inv_div, div_one]
  push_cast
  ring

/-- **The impedance of the realization `seriesRLC R L C`** is `R + L s + 1 / (C s)`, at every
`s ≠ 0`. -/
theorem drivingPointImpedance_seriesRLC (R L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) {s : ℂ}
    (hs : s ≠ 0) :
    drivingPointImpedance (seriesRLC R L C).toSystem s = seriesRLCImpedance R L C s := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC
  rw [drivingPointImpedance, seriesRLC_transferFunction R L C hL hC, seriesRLCImpedance, neg_div,
    inv_neg, neg_neg, inv_div]
  push_cast
  field_simp
  ring

/-- **The admittance of the realization `seriesRLC R L C`** is `1 / (R + L s + 1 / (C s))`, at
every `s ≠ 0`. -/
theorem drivingPointAdmittance_seriesRLC (R L C : ℚ) (hL : L ≠ 0) (hC : C ≠ 0) {s : ℂ}
    (hs : s ≠ 0) :
    drivingPointAdmittance (seriesRLC R L C).toSystem s = (seriesRLCImpedance R L C s)⁻¹ := by
  rw [← drivingPointImpedance_seriesRLC R L C hL hC hs, drivingPointImpedance_eq_inv, inv_inv]

/-- **The admittance of the realization `seriesRL R L`** is `1 / (R + L s)`, at every `s`. -/
theorem drivingPointAdmittance_seriesRL (R L : ℚ) (hL : L ≠ 0) (s : ℂ) :
    drivingPointAdmittance (seriesRL R L).toSystem s = (seriesRLImpedance R L s)⁻¹ := by
  rw [← drivingPointImpedance_seriesRL R L hL s, drivingPointImpedance_eq_inv, inv_inv]

/-! ### Boxes of element values and their bounds -/

/-- **Ranges of the element values of a series R–L branch**: `R ∈ [R₁, R₂]`, `L ∈ [L₁, L₂]`. -/
structure RLBox where
  /-- The least resistance. -/
  R₁ : ℚ
  /-- The greatest resistance. -/
  R₂ : ℚ
  /-- The least inductance. -/
  L₁ : ℚ
  /-- The greatest inductance. -/
  L₂ : ℚ
  deriving DecidableEq, Repr

/-- **Ranges of the element values of a series R–L–C branch**: those of an `RLBox`, and
`C ∈ [C₁, C₂]`. -/
structure RLCBox extends RLBox where
  /-- The least capacitance. -/
  C₁ : ℚ
  /-- The greatest capacitance. -/
  C₂ : ℚ
  deriving DecidableEq, Repr

private theorem sq_le_sq_of_le {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) : a ^ 2 ≤ x ^ 2 :=
  pow_le_pow_left₀ ha h 2

private theorem normSq_eq (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

namespace RLBox

/-- The element values `R` and `L` are in the box. -/
@[expose] def Mem (P : RLBox) (R L : ℝ) : Prop :=
  R ∈ Icc (P.R₁ : ℝ) P.R₂ ∧ L ∈ Icc (P.L₁ : ℝ) P.L₂

/-- The box has nonnegative element values: `0 ≤ R₁` and `0 ≤ L₁`. -/
@[expose] def valid (P : RLBox) : Bool := decide (0 ≤ P.R₁) && decide (0 ≤ P.L₁)

/-- **The impedance bounds** of a series R–L branch on the band `B` (with `0 ≤ B.lo`): resistance
in `[R₁, R₂]`, reactance in `[lo L₁, hi L₂]`, and modulus between the rounded square roots of
`R₁² + (lo L₁)²` and `R₂² + (hi L₂)²`. -/
@[expose] def impedanceBounds (P : RLBox) (B : FreqBand) : ImmittanceBounds where
  reLo := some P.R₁
  reHi := some P.R₂
  imLo := some (B.lo * P.L₁)
  imHi := B.hi.map (· * P.L₂)
  absLo := some (sqrtBelow (P.R₁ ^ 2 + (B.lo * P.L₁) ^ 2))
  absHi := B.hi.map fun h => sqrtAbove (P.R₂ ^ 2 + (h * P.L₂) ^ 2)

/-- **The R–L bounds hold**: for every element value of a valid box and every `ω ≥ 0` of the band
`B` (with `0 ≤ B.lo`), the impedance `R + i ω L` satisfies `P.impedanceBounds B`. -/
theorem impedance_holds {P : RLBox} (hP : P.valid = true) {B : FreqBand} (hB : 0 ≤ B.lo)
    {R L : ℝ} (hm : P.Mem R L) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    (P.impedanceBounds B).Holds (seriesRLImpedance R L (ω * I)) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨hR0, hL0⟩ := hP
  obtain ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := hm
  have hR0' : (0 : ℝ) ≤ P.R₁ := by exact_mod_cast hR0
  have hL0' : (0 : ℝ) ≤ P.L₁ := by exact_mod_cast hL0
  have hB' : (0 : ℝ) ≤ B.lo := by exact_mod_cast hB
  obtain ⟨hlo, hhi⟩ := hω
  rw [abs_of_nonneg h0] at hlo hhi
  have hX1 : (B.lo : ℝ) * P.L₁ ≤ L * ω := by
    rw [mul_comm L]; exact mul_le_mul hlo hL1 hL0' h0
  have hX0 : (0 : ℝ) ≤ B.lo * P.L₁ := mul_nonneg hB' hL0'
  rw [seriesRLImpedance_mul_I]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha; exact hR1
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha; exact hR2
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha; push_cast; exact hX1
  · intro a ha
    simp only [impedanceBounds, Option.mem_def, Option.map_eq_some_iff] at ha
    obtain ⟨h, hh, rfl⟩ := ha
    push_cast
    rw [mul_comm L]
    exact mul_le_mul (hhi h hh) hL2 (hL0'.trans hL1) ((hB'.trans hlo).trans (hhi h hh))
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha
    refine sqrtBelow_le (by positivity) (norm_nonneg _) ?_
    rw [normSq_eq]
    push_cast
    exact add_le_add (sq_le_sq_of_le hR0' hR1) (sq_le_sq_of_le hX0 hX1)
  · intro a ha
    simp only [impedanceBounds, Option.mem_def, Option.map_eq_some_iff] at ha
    obtain ⟨h, hh, rfl⟩ := ha
    refine le_sqrtAbove (norm_nonneg _) ?_
    rw [normSq_eq]
    push_cast
    have hX2 : L * ω ≤ h * P.L₂ := by
      rw [mul_comm L]
      exact mul_le_mul (hhi h hh) hL2 (hL0'.trans hL1) ((hB'.trans hlo).trans (hhi h hh))
    exact add_le_add (sq_le_sq_of_le (hR0'.trans hR1) hR2)
      (sq_le_sq_of_le (hX0.trans hX1) hX2)

end RLBox

namespace RLCBox

/-- The element values `R`, `L` and `C` are in the box. -/
@[expose] def Mem (P : RLCBox) (R L C : ℝ) : Prop :=
  P.toRLBox.Mem R L ∧ C ∈ Icc (P.C₁ : ℝ) P.C₂

/-- The box has nonnegative resistance and inductance and positive capacitance. -/
@[expose] def valid (P : RLCBox) : Bool := P.toRLBox.valid && decide (0 < P.C₁)

/-- The lower reactance bound `lo L₁ - 1 / (lo C₁)` on a band with `lo > 0`; none if `lo = 0`. -/
@[expose] def reactanceLo (P : RLCBox) (B : FreqBand) : Option ℚ :=
  if 0 < B.lo then some (B.lo * P.L₁ - 1 / (B.lo * P.C₁)) else none

/-- The upper reactance bound `hi L₂ - 1 / (hi C₂)`; none on a half-line. -/
@[expose] def reactanceHi (P : RLCBox) (B : FreqBand) : Option ℚ :=
  B.hi.map fun h => h * P.L₂ - 1 / (h * P.C₂)

/-- The distance from `0` of the reactance interval: the lower bound if it is positive, minus the
upper bound if that is negative, otherwise `0`. -/
@[expose] def reactanceGap (P : RLCBox) (B : FreqBand) : ℚ :=
  match P.reactanceLo B, P.reactanceHi B with
  | some a, _ => if 0 < a then a else (P.reactanceHi B).elim 0 fun b => max (-b) 0
  | none, some b => max (-b) 0
  | none, none => 0

/-- **The impedance bounds** of a series R–L–C branch on the band `B`: resistance in `[R₁, R₂]`,
reactance between `reactanceLo` and `reactanceHi`, and modulus between the rounded square roots
of `R₁² + reactanceGap²` and of `R₂²` plus the larger squared reactance bound. -/
@[expose] def impedanceBounds (P : RLCBox) (B : FreqBand) : ImmittanceBounds where
  reLo := some P.R₁
  reHi := some P.R₂
  imLo := P.reactanceLo B
  imHi := P.reactanceHi B
  absLo := some (sqrtBelow (P.R₁ ^ 2 + P.reactanceGap B ^ 2))
  absHi := Option.map₂ (fun a b => sqrtAbove (P.R₂ ^ 2 + max (a ^ 2) (b ^ 2)))
    (P.reactanceLo B) (P.reactanceHi B)

/-- **The R–L–C bounds hold**: for every element value of a valid box and every `ω > 0` of the
band `B` (with `0 ≤ B.lo`), the impedance `R + i (ω L - 1 / (ω C))` satisfies
`P.impedanceBounds B`. -/
theorem impedance_holds {P : RLCBox} (hP : P.valid = true) {B : FreqBand} (hB : 0 ≤ B.lo)
    {R L C : ℝ} (hm : P.Mem R L C) {ω : ℝ} (h0 : 0 < ω) (hω : B.Mem ω) :
    (P.impedanceBounds B).Holds (seriesRLCImpedance R L C (ω * I)) := by
  simp only [valid, RLBox.valid, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨hR0, hL0⟩, hC0⟩ := hP
  obtain ⟨⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩, ⟨hC1, hC2⟩⟩ := hm
  have hR0' : (0 : ℝ) ≤ P.R₁ := by exact_mod_cast hR0
  have hL0' : (0 : ℝ) ≤ P.L₁ := by exact_mod_cast hL0
  have hC0' : (0 : ℝ) < P.C₁ := by exact_mod_cast hC0
  have hB' : (0 : ℝ) ≤ B.lo := by exact_mod_cast hB
  have hC : 0 < C := hC0'.trans_le hC1
  have hL : 0 ≤ L := hL0'.trans hL1
  obtain ⟨hlo, hhi⟩ := hω
  rw [abs_of_pos h0] at hlo hhi
  set X := L * ω - 1 / (C * ω)
  -- the reactance between its corner values
  have hXlo : ∀ a ∈ P.reactanceLo B, (a : ℝ) ≤ X := by
    intro a ha
    simp only [reactanceLo] at ha
    split_ifs at ha with hpos
    · simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha
      have hpos' : (0 : ℝ) < B.lo := by exact_mod_cast hpos
      push_cast
      have h1 : (B.lo : ℝ) * P.L₁ ≤ L * ω := by
        rw [mul_comm L]; exact mul_le_mul hlo hL1 hL0' h0.le
      have h2 : 1 / (C * ω) ≤ 1 / ((B.lo : ℝ) * P.C₁) :=
        one_div_le_one_div_of_le (mul_pos hpos' hC0') (by rw [mul_comm C]; nlinarith)
      linarith
    · simp at ha
  have hXhi : ∀ b ∈ P.reactanceHi B, X ≤ (b : ℝ) := by
    intro b hb
    simp only [reactanceHi, Option.mem_def, Option.map_eq_some_iff] at hb
    obtain ⟨h, hh, rfl⟩ := hb
    have hωh := hhi h hh
    push_cast
    have h1 : L * ω ≤ h * (P.L₂ : ℝ) := by
      rw [mul_comm L]; exact mul_le_mul hωh hL2 hL (h0.le.trans hωh)
    have h2 : 1 / ((h : ℝ) * P.C₂) ≤ 1 / (C * ω) :=
      one_div_le_one_div_of_le (mul_pos hC h0) (by rw [mul_comm C]; nlinarith)
    linarith
  have hgap : (P.reactanceGap B : ℝ) ^ 2 ≤ X ^ 2 := by
    have hneg : ∀ b ∈ P.reactanceHi B, ((max (-b) 0 : ℚ) : ℝ) ^ 2 ≤ X ^ 2 := by
      intro b hb
      have := hXhi b hb
      push_cast
      rcases le_total (-(b : ℝ)) 0 with h | h
      · rw [max_eq_right h]; simpa using sq_nonneg X
      · rw [max_eq_left h]; nlinarith
    unfold reactanceGap
    rcases hlo' : P.reactanceLo B with _ | a <;> rcases hhi' : P.reactanceHi B with _ | b
    · simpa using sq_nonneg X
    · exact hneg b hhi'
    · dsimp only
      split_ifs with ha
      · have := hXlo a hlo'
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        nlinarith
      · simpa using sq_nonneg X
    · dsimp only
      split_ifs with ha
      · have := hXlo a hlo'
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        nlinarith
      · simp only [Option.elim_some]; exact hneg b hhi'
  rw [seriesRLCImpedance_mul_I]
  refine ⟨?_, ?_, hXlo, hXhi, ?_, ?_⟩
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha; exact hR1
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha; exact hR2
  · intro a ha; simp only [impedanceBounds, Option.mem_def, Option.some.injEq] at ha
    subst ha
    refine sqrtBelow_le (by positivity) (norm_nonneg _) ?_
    rw [normSq_eq]
    push_cast
    exact add_le_add (sq_le_sq_of_le hR0' hR1) hgap
  · intro c hc
    simp only [impedanceBounds, Option.mem_def] at hc
    rcases hlo' : P.reactanceLo B with _ | a <;> rcases hhi' : P.reactanceHi B with _ | b <;>
      simp only [hlo', hhi', Option.map₂_none_left, Option.map₂_none_right, Option.map₂_some_some,
        reduceCtorEq, Option.some.injEq] at hc
    subst hc
    refine le_sqrtAbove (norm_nonneg _) ?_
    rw [normSq_eq]
    push_cast
    have hx := abs_le_max_abs_abs (hXlo a hlo') (hXhi b hhi')
    have hX2 : X ^ 2 ≤ max ((a : ℝ) ^ 2) ((b : ℝ) ^ 2) := by
      rw [← sq_abs X, ← sq_abs (a : ℝ), ← sq_abs (b : ℝ)]
      rcases le_total |(a : ℝ)| |(b : ℝ)| with h | h
      · rw [max_eq_right h] at hx
        exact (sq_le_sq_of_le (abs_nonneg _) hx).trans (le_max_right _ _)
      · rw [max_eq_left h] at hx
        exact (sq_le_sq_of_le (abs_nonneg _) hx).trans (le_max_left _ _)
    exact add_le_add (sq_le_sq_of_le (hR0'.trans hR1) hR2) hX2

end RLCBox

end Cslib.Electrical
