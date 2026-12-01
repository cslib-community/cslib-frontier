/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate

/-!
# Kernel-checked gain margins

For a SISO entry `L = H i j` of the transfer function of a rational model
`G : Cslib.LinearAlgebra.RatLTI n m p`, read as a loop gain, this module checks the **gain margin**:
at every phase crossover, a frequency `ω > 0` where `L (i ω)` is a negative real number
(`Im L = 0`, `Re L < 0`, that is `arg (-L) = 0`), the gain satisfies `‖L‖ ≤ 1 / g`. As in
`CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate`, every check is a Boolean function that
the kernel evaluates by `decide +kernel`, and nothing needs `A` to be Hurwitz: poles at `s = 0`
are allowed.

## The phase crossovers as polynomial signs

Where `χ (i ω) ≠ 0`, `L (i ω) = (R (ω²) + i ω I (ω²)) / Q (ω²)` with `Q (ω²) = |χ (i ω)|² > 0`
(`RatLTI.transferFunction_eq_phaseParts`), so for `ω > 0`, `Im L = 0` exactly when `I (ω²) = 0`,
and then `Re L < 0` exactly when `R (ω²) < 0`. A certificate (`Cslib.LinearAlgebra.MarginBand`)
partitions `(0, ∞)` into consecutive bands `[0, ω₁], [ω₁, ω₂], …, [ω_k, ∞)` and says, for each
band, why it holds no phase crossover with too large a gain (`RatLTI.marginBandOk`):

* `noCrossover`: `I` has no root for `ω²` in the band, so `Im L ≠ 0` there;
* `rightHalf`: `R ≥ 0` on the band, so `Re L ≥ 0` there;
* `gainBound`: `‖L‖² ≤ γ²` on the band (`RatLTI.gainLe`).

Each kind also checks that `Q` has no root on the band. For the first two, the factor `uᵏ` of
`Q` and of `I` at `u = ω² = 0` is removed before the root test, as in `RatLTI.crossoverIn`, so the
first band may start at `0` for a loop with poles at the origin.

## Gain margins over a gain interval

For a loop gain `K L₀` with an uncertain real gain `K ∈ [k₋, k₊]`, `k₋ > 0`, the phase crossovers
do not depend on `K`, and `‖K L₀‖ ≤ 1 / g` there for every such `K` once `‖L₀‖ ≤ 1 / (g k₊)`.
`RatLTI.gainMarginGe G i j bands k₋ k₊ g` checks the partition with `γ = 1 / (g k₊)`, and
`RatLTI.gainMargin_of_gainMarginGe` states the margin at every phase crossover of every `K L₀`.
Its consequence `RatLTI.one_add_ne_zero_of_gainMarginGe` is the reading of a gain margin as a
statement about the return difference: for every factor `c ∈ (0, g)`, `1 + c K L₀ (i ω) ≠ 0` at
every `ω > 0`, so no gain increase by less than `g` puts the point `-1` on the frequency response.

The **infinite gain margin** is the case without phase crossovers in the left half-plane:
`RatLTI.noPhaseCrossover` accepts a partition without `gainBound` bands, and then
`1 + c L (i ω) ≠ 0` for every `c > 0` and `ω > 0` (`RatLTI.one_add_ne_zero_of_noPhaseCrossover`).

As for phase margins, a gain margin is not a stability proof: without an encirclement count
(Nyquist) it does not show that the closed loop is stable.

## Refutations

`RatLTI.gainMarginRefuted G i j a b K g` refutes `‖K L‖ ≤ 1 / g` at the phase crossovers: on
`[a, b]`, `0 < a`, the values of `I` at `a²` and `b²` (exact rationals) have opposite signs or
vanish, `Q` has no root, and `R < 0` and `‖K L‖ > 1 / g` throughout. By the intermediate value
theorem `L` has a phase crossover in `[a, b]` with `‖K L‖ > 1 / g`
(`RatLTI.exists_phaseCrossover_of_gainMarginRefuted`), and some factor `c ∈ (0, g)` makes
`1 + c K L` vanish there.

## Main definitions

* `Cslib.LinearAlgebra.CrossoverKind`, `Cslib.LinearAlgebra.MarginBand`.
* `RatLTI.marginBandOk`, `RatLTI.marginBandsOk`.
* `RatLTI.gainMarginGe`, `RatLTI.noPhaseCrossover`, `RatLTI.gainMarginRefuted`.

## Main results

* `RatLTI.gainMargin_of_gainMarginGe`, `RatLTI.one_add_ne_zero_of_gainMarginGe`.
* `RatLTI.not_phaseCrossover_of_noPhaseCrossover`, `RatLTI.one_add_ne_zero_of_noPhaseCrossover`.
* `RatLTI.exists_phaseCrossover_of_gainMarginRefuted`,
  `RatLTI.exists_one_add_eq_zero_of_gainMarginRefuted`.
-/

public section

open Matrix Polynomial Complex Set Cslib.RealRoot

namespace Cslib.LinearAlgebra

/-- How a band of a gain-margin certificate deals with the phase crossovers in it. -/
inductive CrossoverKind where
  /-- No phase crossover: `Im L ≠ 0` on the band. -/
  | noCrossover
  /-- The crossings of the real axis are on its nonnegative part: `Re L ≥ 0` on the band. -/
  | rightHalf
  /-- The gain is bounded on the band: `‖L‖ ≤ 1 / g`. -/
  | gainBound
  deriving DecidableEq

/-- A band of a gain-margin certificate: its kind and its upper edge (`none` for `∞`). The lower
edge is the upper edge of the previous band, or `0` for the first. -/
structure MarginBand where
  /-- How the band deals with the phase crossovers. -/
  kind : CrossoverKind
  /-- The upper edge, in the model's angular-frequency unit, or `none` for a half-line. -/
  hi : Option ℚ

namespace RatLTI

variable {n m p : ℕ} (G : RatLTI n m p)

/-! ### Bands -/

/-- **The check of one band** `B` of the kind `k`, for the entry `(i, j)`; `γsq = some γ²` is the
bound of a `gainBound` band, and `none` rejects that kind. -/
@[expose] def marginBandOk (i : Fin p) (j : Fin m) (γsq : Option ℚ) (B : FreqBand) :
    CrossoverKind → Bool
  | .noCrossover => G.resolventOk && decide (0 ≤ B.lo) &&
      rootFreeOn (G.gainDen.dropWhile (· == 0)) (B.lo * B.lo) B.sqHi &&
      rootFreeOn ((G.phaseParts i j).2.dropWhile (· == 0)) (B.lo * B.lo) B.sqHi
  | .rightHalf => G.resolventOk && decide (0 ≤ B.lo) &&
      rootFreeOn (G.gainDen.dropWhile (· == 0)) (B.lo * B.lo) B.sqHi &&
      nonnegOn (G.phaseParts i j).1 (B.lo * B.lo) B.sqHi
  | .gainBound => match γsq with
    | some γ => G.gainLe i j B γ
    | none => false

/-- **The check of a partition** of `[lo, ∞)` into the consecutive bands `bs`: each band runs from
the upper edge of the previous one (or `lo`) to its own, and the last band is a half-line. -/
@[expose] def marginBandsOk (i : Fin p) (j : Fin m) (γsq : Option ℚ) : ℚ → List MarginBand → Bool
  | _, [] => false
  | lo, [b] => b.hi.isNone && G.marginBandOk i j γsq ⟨lo, none⟩ b.kind
  | lo, b :: b' :: bs => match b.hi with
    | some hi => G.marginBandOk i j γsq ⟨lo, some hi⟩ b.kind && marginBandsOk i j γsq hi (b' :: bs)
    | none => false

/-- Real and imaginary parts of the transfer function on the imaginary axis: where `Q (ω²) ≠ 0`,
`Re H = R (ω²) / Q (ω²)` and `Im H = ω I (ω²) / Q (ω²)`. -/
private theorem re_im_transferFunction (hc : G.resolventOk = true) (i : Fin p) (j : Fin m)
    {ω : ℝ} (hQ : aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0) :
    (G.toSystem.transferFunction ((ω : ℂ) * I) i j).re =
        aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) / aeval (ω ^ 2) (ofCoeffList G.gainDen) ∧
      (G.toSystem.transferFunction ((ω : ℂ) * I) i j).im =
        ω * aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2) /
          aeval (ω ^ 2) (ofCoeffList G.gainDen) := by
  have hs : aeval ((ω : ℂ) * I) (ofCoeffList G.charCoeffs) ≠ 0 := fun h0 => hQ (by
    rw [gainDen, ← normSq_aeval, h0, map_zero])
  rw [G.transferFunction_eq_phaseParts hc i j hs]
  constructor
  · simp [div_ofReal_re]
  · simp [div_ofReal_im]

/-- `Q (ω²) > 0` from `Q (ω²) ≠ 0`. -/
private theorem gainDen_pos {ω : ℝ} (hQ : aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0) :
    0 < aeval (ω ^ 2) (ofCoeffList G.gainDen) :=
  lt_of_le_of_ne (by rw [gainDen, ← normSq_aeval]; exact normSq_nonneg _) hQ.symm

/-- The `ω²` of a positive `ω` of a band lies in the band of `u = ω²`. -/
private theorem sq_mem {B : FreqBand} (hlo : 0 ≤ B.lo) {ω : ℝ} (hω : B.Mem ω) :
    ω ^ 2 ∈ bandSet (B.lo * B.lo) B.sqHi :=
  FreqBand.sq_mem_bandSet hlo hω

/-- `Q (ω²) ≠ 0` at a positive `ω` of a band where `Q` without its factor `uᵏ` has no root. -/
private theorem gainDen_ne_zero_of_strip {B : FreqBand} (hlo : 0 ≤ B.lo)
    (hQ : rootFreeOn (G.gainDen.dropWhile (· == 0)) (B.lo * B.lo) B.sqHi = true) {ω : ℝ}
    (h0 : 0 < ω) (hω : B.Mem ω) : aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0 := by
  refine aeval_ne_zero_of_dropWhile (by positivity) ?_
  rw [← eval_map_algebraMap]
  exact eval_ne_zero_of_rootFreeOn hQ (sq_mem hlo hω)

/-- **Soundness of the check of one band**: at a phase crossover `ω > 0` of the band, the band is
of the kind `gainBound` and `‖H‖² ≤ γ²`. -/
private theorem marginBandOk_sound {i : Fin p} {j : Fin m} {γsq : Option ℚ} {B : FreqBand}
    {k : CrossoverKind} (h : G.marginBandOk i j γsq B k = true) {ω : ℝ} (h0 : 0 < ω)
    (hω : B.Mem ω) (him : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0)
    (hre : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0) :
    ∃ γ ∈ γsq, ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 ≤ γ := by
  cases k with
  | noCrossover =>
    simp only [marginBandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hlo⟩, hQ⟩, hI⟩ := h
    have hQ' := G.gainDen_ne_zero_of_strip hlo hQ h0 hω
    have hI' : aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2) ≠ 0 := by
      refine aeval_ne_zero_of_dropWhile (by positivity) ?_
      rw [← eval_map_algebraMap]
      exact eval_ne_zero_of_rootFreeOn hI (sq_mem hlo hω)
    rw [(G.re_im_transferFunction hc i j hQ').2] at him
    exact absurd him (div_ne_zero (mul_ne_zero h0.ne' hI') hQ')
  | rightHalf =>
    simp only [marginBandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hlo⟩, hQ⟩, hR⟩ := h
    have hQ' := G.gainDen_ne_zero_of_strip hlo hQ h0 hω
    have hR' : 0 ≤ aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) := by
      rw [← eval_map_algebraMap]
      exact eval_nonneg_of_nonnegOn hR (sq_mem hlo hω)
    rw [(G.re_im_transferFunction hc i j hQ').1] at hre
    exact absurd hre (not_lt.2 (div_nonneg hR' (G.gainDen_pos hQ').le))
  | gainBound =>
    cases γsq with
    | none => simp [marginBandOk] at h
    | some γ => exact ⟨γ, rfl, G.sq_norm_le_of_gainLe h hω⟩

/-- **Soundness of the check of a partition**: at every phase crossover `ω > 0`, `ω ≥ lo`, the
bound `‖H‖² ≤ γ²` holds for the `γ²` of `γsq`. -/
private theorem marginBandsOk_sound {i : Fin p} {j : Fin m} {γsq : Option ℚ} {ω : ℝ} (h0 : 0 < ω)
    (him : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0)
    (hre : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0) :
    ∀ {lo : ℚ} {bs : List MarginBand}, G.marginBandsOk i j γsq lo bs = true → (lo : ℝ) ≤ ω →
      ∃ γ ∈ γsq, ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 ≤ γ
  | _, [], h, _ => by simp [marginBandsOk] at h
  | lo, [b], h, hlo => by
    simp only [marginBandsOk, Bool.and_eq_true] at h
    exact G.marginBandOk_sound h.2 h0
      ⟨by rw [abs_of_pos h0]; exact hlo, fun b hb => by simp at hb⟩ him hre
  | lo, b :: b' :: bs, h, hlo => by
    rcases hb : b.hi with _ | hi
    · simp [marginBandsOk, hb] at h
    · simp only [marginBandsOk, hb, Bool.and_eq_true] at h
      rcases le_or_gt ω hi with hle | hgt
      · exact G.marginBandOk_sound h.1 h0 ⟨by rw [abs_of_pos h0]; exact hlo, fun b' hb' => by
          rw [Option.mem_def, Option.some.injEq] at hb'; subst hb'; rw [abs_of_pos h0]
          exact hle⟩ him hre
      · exact marginBandsOk_sound h0 him hre h.2 hgt.le

/-! ### Gain margins -/

/-- **Gain-margin check** for the loop gains `K H i j` with `K ∈ [k₋, k₊]` and the margin factor
`g`: `0 < k₋`, `0 < g`, and the partition `bands` of `[0, ∞)` with the bound
`γ² = 1 / (g k₊)²` on its `gainBound` bands. -/
@[expose] def gainMarginGe (i : Fin p) (j : Fin m) (bands : List MarginBand) (kmin kmax g : ℚ) :
    Bool :=
  decide (0 < kmin) && decide (0 < g) &&
    G.marginBandsOk i j (some (1 / ((g * kmax) * (g * kmax)))) 0 bands

/-- **Gain margin at every phase crossover, for every gain in the interval.** If the gain-margin
check accepts, then for every real `K ∈ [k₋, k₊]` and every `ω > 0` at which `K H (i ω) i j` is a
negative real number, `‖K H (i ω) i j‖ ≤ 1 / g`. -/
theorem gainMargin_of_gainMarginGe {i : Fin p} {j : Fin m} {bands : List MarginBand}
    {kmin kmax g : ℚ} (h : G.gainMarginGe i j bands kmin kmax g = true) {K : ℝ}
    (hK₁ : (kmin : ℝ) ≤ K) (hK₂ : K ≤ kmax) {ω : ℝ} (h0 : 0 < ω)
    (him : ((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0)
    (hre : ((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0) :
    ‖(K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ≤ 1 / g := by
  simp only [gainMarginGe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hg⟩, hB⟩ := h
  have hk' : (0 : ℝ) < kmin := by exact_mod_cast hk
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hK : 0 < K := hk'.trans_le hK₁
  rw [re_ofReal_mul] at hre
  rw [im_ofReal_mul] at him
  obtain ⟨γ, hγ, hle⟩ := G.marginBandsOk_sound h0 ((mul_eq_zero.1 him).resolve_left hK.ne')
    (neg_of_mul_neg_right hre hK.le) hB (by simpa using h0.le)
  rw [Option.mem_def, Option.some.injEq] at hγ
  subst hγ
  set x := ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖
  push_cast at hle
  have hkmax : (0 : ℝ) < kmax := hK.trans_le hK₂
  have hx : x ≤ 1 / (g * kmax) := by
    have hx0 : 0 ≤ x := norm_nonneg _
    have hpos : (0 : ℝ) < g * kmax := mul_pos hg' hkmax
    rw [show (1 : ℝ) / (g * kmax * (g * kmax)) = (1 / (g * kmax)) ^ 2 by ring] at hle
    exact (pow_le_pow_iff_left₀ hx0 (by positivity) two_ne_zero).1 hle
  rw [norm_mul, norm_real, Real.norm_of_nonneg hK.le]
  calc K * x ≤ kmax * (1 / (g * kmax)) :=
        mul_le_mul hK₂ hx (norm_nonneg _) hkmax.le
    _ = 1 / g := by field_simp

/-- **The gain margin as a statement about the return difference.** If the gain-margin check
accepts, then for every `K ∈ [k₋, k₊]`, every factor `c ∈ (0, g)` and every `ω > 0`,
`1 + c K H (i ω) i j ≠ 0`. -/
theorem one_add_ne_zero_of_gainMarginGe {i : Fin p} {j : Fin m} {bands : List MarginBand}
    {kmin kmax g : ℚ} (h : G.gainMarginGe i j bands kmin kmax g = true) {K : ℝ}
    (hK₁ : (kmin : ℝ) ≤ K) (hK₂ : K ≤ kmax) {c : ℝ} (hc₀ : 0 < c) (hc : c < g) {ω : ℝ}
    (h0 : 0 < ω) : 1 + (c : ℂ) * ((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j) ≠ 0 := by
  intro h1
  set w := (K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j with hwdef
  have hw : w = ((-(1 / c) : ℝ) : ℂ) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
    push_cast
    field_simp
    linear_combination h1
  have hle := G.gainMargin_of_gainMarginGe h hK₁ hK₂ h0 (by rw [← hwdef, hw, ofReal_im])
    (by rw [← hwdef, hw, ofReal_re]; simp [hc₀])
  rw [← hwdef] at hle
  rw [hw, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at hle
  have hg : (0 : ℝ) < g := hc₀.trans hc
  rw [div_le_div_iff₀ hc₀ hg] at hle
  linarith

/-! ### Infinite gain margins -/

/-- **No phase crossover in the left half-plane**: a partition of `[0, ∞)` into `noCrossover` and
`rightHalf` bands. -/
@[expose] def noPhaseCrossover (i : Fin p) (j : Fin m) (bands : List MarginBand) : Bool :=
  G.marginBandsOk i j none 0 bands

/-- **Infinite gain margin.** If the check accepts, `H (i ω) i j` is not a negative real number at
any `ω > 0`. -/
theorem not_phaseCrossover_of_noPhaseCrossover {i : Fin p} {j : Fin m} {bands : List MarginBand}
    (h : G.noPhaseCrossover i j bands = true) {ω : ℝ} (h0 : 0 < ω)
    (him : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0) :
    0 ≤ (G.toSystem.transferFunction ((ω : ℂ) * I) i j).re := by
  by_contra hre
  obtain ⟨γ, hγ, -⟩ := G.marginBandsOk_sound h0 him (not_le.1 hre) h (by simpa using h0.le)
  simp at hγ

/-- **Infinite gain margin as a statement about the return difference**: if the check accepts,
`1 + c H (i ω) i j ≠ 0` for every gain `c > 0` and every `ω > 0`. -/
theorem one_add_ne_zero_of_noPhaseCrossover {i : Fin p} {j : Fin m} {bands : List MarginBand}
    (h : G.noPhaseCrossover i j bands = true) {c : ℝ} (hc : 0 < c) {ω : ℝ} (h0 : 0 < ω) :
    1 + (c : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j ≠ 0 := by
  intro h1
  set w := G.toSystem.transferFunction ((ω : ℂ) * I) i j with hwdef
  have hw : w = ((-(1 / c) : ℝ) : ℂ) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
    linear_combination h1
  have := G.not_phaseCrossover_of_noPhaseCrossover h h0 (by rw [← hwdef, hw, ofReal_im])
  rw [← hwdef, hw, ofReal_re] at this
  have : 0 < 1 / c := by positivity
  linarith

/-! ### Refutations -/

/-- **Gain-margin refutation** on `[a, b]` for the gain `K` and the factor `g`: `0 < a < b`,
`0 < K`, `0 < g`, the resolvent check, `Q` has no root for `ω² ∈ [a², b²]`, `I (a²) I (b²) ≤ 0`,
and `R < 0` and `γ² Q - N < 0` with `γ² = 1 / (g K)²` for `ω² ∈ [a², b²]`
(`Cslib.RealRoot.negIcc`). -/
@[expose] def gainMarginRefuted (i : Fin p) (j : Fin m) (a b K g : ℚ) : Bool :=
  decide (0 < a ∧ a < b) && decide (0 < K) && decide (0 < g) && G.resolventOk &&
    rootFreeOn G.gainDen (a * a) (some (b * b)) &&
    decide (evalAt (G.phaseParts i j).2 (a * a) * evalAt (G.phaseParts i j).2 (b * b) ≤ 0) &&
    negIcc (G.phaseParts i j).1 (a * a) (b * b) &&
    negIcc (CoeffList.sub (CoeffList.smul (1 / ((g * K) * (g * K))) G.gainDen) (G.gainNum i j))
      (a * a) (b * b)

/-- **A phase crossover with too large a gain.** If the refutation check accepts, then `K H i j`
has a phase crossover `ω ∈ [a, b]` (`K H (i ω) i j` is a negative real number) with
`1 / g < ‖K H (i ω) i j‖`. -/
theorem exists_phaseCrossover_of_gainMarginRefuted {i : Fin p} {j : Fin m} {a b K g : ℚ}
    (h : G.gainMarginRefuted i j a b K g = true) :
    ∃ ω : ℝ, (a : ℝ) ≤ ω ∧ ω ≤ b ∧
      (((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0 ∧
      (((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0 ∧
      1 / (g : ℝ) < ‖((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ := by
  simp only [gainMarginRefuted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha0, hab⟩, hK⟩, hg⟩, hc⟩, hQ⟩, hsign⟩, hR⟩, hN⟩ := h
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hsq : ∀ ω ∈ Icc (a : ℝ) b, (((a * a : ℚ) : ℝ) ≤ ω ^ 2 ∧ ω ^ 2 ≤ ((b * b : ℚ) : ℝ)) := by
    rintro ω ⟨h1, h2⟩
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩
  have hQne : ∀ ω ∈ Icc (a : ℝ) b, aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0 := by
    intro ω hω
    rw [← eval_map_algebraMap]
    exact eval_ne_zero_of_rootFreeOn hQ ⟨(hsq ω hω).1, fun b' hb' => by
      rw [Option.mem_def, Option.some.injEq] at hb'; subst hb'; exact (hsq ω hω).2⟩
  -- a root of `I (ω²)` in `[a, b]`
  set f : ℝ → ℝ := fun ω => aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2)
  have hcont : ContinuousOn f (uIcc (a : ℝ) b) :=
    ((Polynomial.continuous_aeval _).comp (continuous_pow 2)).continuousOn
  have hfa : f a = evalAt (G.phaseParts i j).2 (a * a) := by
    simp only [f]; rw [show (a : ℝ) ^ 2 = ((a * a : ℚ) : ℝ) by push_cast; ring, aeval_ratCast]
  have hfb : f b = evalAt (G.phaseParts i j).2 (b * b) := by
    simp only [f]; rw [show (b : ℝ) ^ 2 = ((b * b : ℚ) : ℝ) by push_cast; ring, aeval_ratCast]
  have hsign' : f a * f b ≤ 0 := by rw [hfa, hfb]; exact_mod_cast hsign
  have h0 : (0 : ℝ) ∈ uIcc (f a) (f b) := by
    rw [mem_uIcc]
    rcases le_total (f a) 0 with hx | hx <;> rcases le_total (f b) 0 with hy | hy
    · rcases mul_eq_zero.1 (le_antisymm hsign' (mul_nonneg_of_nonpos_of_nonpos hx hy)) with
        h' | h'
      · exact Or.inr ⟨hy, h'.ge⟩
      · exact Or.inl ⟨hx, h'.ge⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · rcases mul_eq_zero.1 (le_antisymm hsign' (mul_nonneg hx hy)) with h' | h'
      · exact Or.inl ⟨h'.le, hy⟩
      · exact Or.inr ⟨h'.le, hx⟩
  obtain ⟨ω, hω, hfω⟩ := intermediate_value_uIcc hcont h0
  rw [uIcc_of_le hab'] at hω
  have hQ' := hQne ω hω
  have hω0 : 0 < ω := ha0'.trans_le hω.1
  obtain ⟨hre, him⟩ := G.re_im_transferFunction hc i j hQ'
  have hqpos := G.gainDen_pos hQ'
  have hsqω := hsq ω hω
  have hR' : aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) < 0 := by
    rw [← eval_map_algebraMap]; exact eval_neg_of_negIcc hR hsqω.1 hsqω.2
  have hN' := eval_neg_of_negIcc hN hsqω.1 hsqω.2
  rw [eval_map_algebraMap] at hN'
  simp only [CoeffList.ofCoeffList_sub, CoeffList.ofCoeffList_smul, map_sub, map_mul, aeval_C,
    eq_ratCast, sub_neg] at hN'
  have hunit := (G.gainDen_ne_zero_iff hc ω).1 hQ'
  have hH := G.sq_norm_transferFunction hc i j hunit
  refine ⟨ω, hω.1, hω.2, ?_, ?_, ?_⟩
  · rw [im_ofReal_mul, him]; simp only [f] at hfω; rw [hfω]; simp
  · rw [re_ofReal_mul, hre]; exact mul_neg_of_pos_of_neg hK' (div_neg_of_neg_of_pos hR' hqpos)
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hK'.le]
    set x := ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖
    have hx2 : 1 / ((g : ℝ) * K * (g * K)) < x ^ 2 := by
      rw [hH, lt_div_iff₀ hqpos]; push_cast at hN'; exact hN'
    have hpos : (0 : ℝ) < g * K := mul_pos hg' hK'
    have hx : 1 / ((g : ℝ) * K) < x := by
      rw [show (1 : ℝ) / (g * K * (g * K)) = (1 / (g * K)) ^ 2 by ring] at hx2
      exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hx2
    calc 1 / (g : ℝ) = K * (1 / (g * K)) := by field_simp
      _ < K * x := mul_lt_mul_of_pos_left hx hK'

/-- **A factor below `g` that puts `-1` on the frequency response.** If the refutation check
accepts, some `ω ∈ [a, b]` and some factor `c ∈ (0, g)` give `1 + c K H (i ω) i j = 0`: the gain
margin of `K H i j` is below `g`. -/
theorem exists_one_add_eq_zero_of_gainMarginRefuted {i : Fin p} {j : Fin m} {a b K g : ℚ}
    (h : G.gainMarginRefuted i j a b K g = true) :
    ∃ ω : ℝ, (a : ℝ) ≤ ω ∧ ω ≤ b ∧ ∃ c : ℝ, 0 < c ∧ c < g ∧
      1 + (c : ℂ) * (((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j) = 0 := by
  obtain ⟨ω, h₁, h₂, him, hre, hgt⟩ := G.exists_phaseCrossover_of_gainMarginRefuted h
  set w := ((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j
  have hg : (0 : ℝ) < g := by
    simp only [gainMarginRefuted, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.1.1.1.2
  have hx : 0 < ‖w‖ := (one_div_pos.2 hg).trans hgt
  have hw : w = ((-‖w‖ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re]
      have := Complex.abs_re_eq_norm.2 him
      rw [abs_of_neg hre] at this; linarith
    · rw [ofReal_im, him]
  set x := ‖w‖ with hxdef
  refine ⟨ω, h₁, h₂, 1 / x, by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ hx]; rw [div_lt_iff₀ hg] at hgt; linarith
  · change 1 + ((1 / x : ℝ) : ℂ) * w = 0
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [hw]; push_cast
    rw [one_div, mul_neg, inv_mul_cancel₀ hx']; ring

end RatLTI

end Cslib.LinearAlgebra
