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
at every phase crossover, a frequency `ω` where `i ω I - A` is invertible and `L (i ω)` is a
negative real number (`Im L = 0`, `Re L < 0`, that is `arg (-L) = 0`), the gain satisfies
`‖L‖ ≤ 1 / g`, and the same margin holds for the high-frequency feedthrough limit
`D i j = lim_{ω → ∞} L (i ω)`. As in `CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate`,
every check is a Boolean function that the kernel evaluates by `decide +kernel`, and nothing needs
`A` to be Hurwitz: poles at `s = 0` are allowed (see below).

## The phase crossovers as polynomial signs

Where `χ (i ω) ≠ 0`, `L (i ω) = (R (ω²) + i ω I (ω²)) / Q (ω²)` with `Q (ω²) = |χ (i ω)|² > 0`
(`RatLTI.transferFunction_eq_phaseParts`), so for `ω ≠ 0`, `Im L = 0` exactly when `I (ω²) = 0`,
and then `Re L < 0` exactly when `R (ω²) < 0`. A certificate is a list of
`Cslib.LinearAlgebra.MarginBand`s with lower edges `0, ω₁, …, ω_k`, which stand for the bands
`[0, ω₁], [ω₁, ω₂], …, [ω_k, ∞)` (`Cslib.LinearAlgebra.coverBands`); it says, for each band, why
it holds no phase crossover with too large a gain (`RatLTI.marginBandOk`):

* `noCrossover`: `I` has no root for `ω²` in the band, so `Im L ≠ 0` there;
* `rightHalf`: `R ≥ 0` on the band, so `Re L ≥ 0` there;
* `gainBound`: `‖L‖² ≤ γ²` on the band (`RatLTI.gainLe`).

Each kind also checks that `Q` has no root on the band, so `i ω I - A` is invertible for every
`ω ≠ 0` (`RatLTI.isUnit_of_gainMarginGe`, `RatLTI.isUnit_of_noPhaseCrossover`). For the first two,
the factor `uᵏ` of `Q` and of `I` at `u = ω² = 0` is removed before the root test, as in
`RatLTI.crossoverIn`, so the first band may start at `0` for a loop with poles at the origin.

## Boundary frequencies (`ω = 0` and `ω → ∞`)

Because `Im L (i ω) = ω I (ω²) / Q (ω²)` vanishes automatically at `ω = 0`, a `noCrossover` band
starting at `0` does not constrain the DC value `L (0) = R (0) / Q (0)`; similarly, a loop with
nonzero direct feedthrough approaches `D i j` as `ω → ∞` without necessarily crossing the negative
real axis at any finite `ω`. Both checkers therefore test these two boundary points explicitly:

* **DC (`ω = 0`)**: when `Q (0) ≠ 0` (equivalently `IsUnit (-G.toSystem.A)`), `noPhaseCrossover`
  checks `0 ≤ R (0)` and `gainMarginGe` checks `-Q (0) ≤ R (0) * (g * k₊)` (which holds whenever
  `0 ≤ R (0)` and otherwise enforces `|L (0)| ≤ 1 / (g k₊)` since `Q (0) > 0`). When `Q (0) = 0`,
  `A` has a pole at the origin (`s = 0`), so `L (0)` is undefined (a junk matrix-inverse value)
  and the DC test is skipped; the soundness theorems then apply for `ω ≠ 0` only.
* **Feedthrough (`ω → ∞`)**: `noPhaseCrossover` checks `0 ≤ D i j`
  (`RatLTI.feedthrough_nonneg_of_noPhaseCrossover`) and `gainMarginGe` checks
  `-D i j * (g * k₊) ≤ 1` (`RatLTI.one_add_feedthrough_ne_zero_of_gainMarginGe`).

## Gain margins over a gain interval

For a loop gain `K L₀` with an uncertain real gain `K ∈ [k₋, k₊]`, `k₋ > 0`, the phase crossovers
do not depend on `K`, and `‖K L₀‖ ≤ 1 / g` there for every such `K` once `‖L₀‖ ≤ 1 / (g k₊)`.
`RatLTI.gainMarginGe G i j bands k₋ k₊ g` checks the DC and feedthrough bounds together with the
partition at `γ = 1 / (g k₊)`, and `RatLTI.gainMargin_of_gainMarginGe` states the margin at every
phase crossover `ω` (with `ω ≠ 0 ∨ IsUnit (-G.toSystem.A)`) of every `K L₀`. Its consequences
`RatLTI.one_add_ne_zero_of_gainMarginGe` and `RatLTI.one_add_feedthrough_ne_zero_of_gainMarginGe`
state the margin on the return difference: for every factor `c ∈ (0, g)`, `1 + c K L₀ (i ω) ≠ 0`
at every such `ω` and `1 + c K D i j ≠ 0` at `ω → ∞`, so no gain increase by less than `g` puts
`-1` on the frequency response.

The **infinite gain margin** is the case without phase crossovers in the left half-plane:
`RatLTI.noPhaseCrossover` checks the DC and feedthrough nonnegativity conditions and accepts a
partition without `gainBound` bands, giving `0 ≤ D i j` and `1 + c L (i ω) ≠ 0` for every `c > 0`
and every `ω` with `ω ≠ 0 ∨ IsUnit (-G.toSystem.A)`
(`RatLTI.one_add_ne_zero_of_noPhaseCrossover`).

As for phase margins, a gain margin is not a stability proof: without an encirclement count
(Nyquist) it does not show that the closed loop is stable.

## Refutations

`RatLTI.gainMarginRefuted G i j a b K g` refutes `‖K L‖ ≤ 1 / g` at the phase crossovers: on
`[a, b]`, `0 < a`, the values of `I` at `a²` and `b²` (exact rationals) have opposite signs or
vanish, `Q` has no root, and `R < 0` and `‖K L‖ > 1 / g` throughout. By the intermediate value
theorem `L` has a positive phase crossover `ω ∈ [a, b]` where `i ω I - A` is invertible (`IsUnit`,
ruling out junk-inverse values at imaginary-axis poles) and `‖K L‖ > 1 / g`
(`RatLTI.exists_phaseCrossover_of_gainMarginRefuted`), some factor `c ∈ (0, g)` makes `1 + c K L`
vanish there (`RatLTI.exists_one_add_eq_zero_of_gainMarginRefuted`), and no `gainMarginGe`
certificate with upper gain bound `k₊ ≥ K` and margin `g' ≥ g` is accepted
(`RatLTI.gainMarginGe_eq_false_of_gainMarginRefuted`).

## Main definitions

* `Cslib.LinearAlgebra.CrossoverKind`, `Cslib.LinearAlgebra.MarginBand`.
* `RatLTI.marginBandOk`.
* `RatLTI.gainMarginGe`, `RatLTI.noPhaseCrossover`, `RatLTI.gainMarginRefuted`.

## Main results

* `RatLTI.gainMargin_of_gainMarginGe`, `RatLTI.one_add_ne_zero_of_gainMarginGe`,
  `RatLTI.one_add_feedthrough_ne_zero_of_gainMarginGe`, `RatLTI.isUnit_of_gainMarginGe`.
* `RatLTI.not_phaseCrossover_of_noPhaseCrossover`, `RatLTI.one_add_ne_zero_of_noPhaseCrossover`,
  `RatLTI.feedthrough_nonneg_of_noPhaseCrossover`, `RatLTI.isUnit_of_noPhaseCrossover`.
* `RatLTI.exists_phaseCrossover_of_gainMarginRefuted`,
  `RatLTI.exists_one_add_eq_zero_of_gainMarginRefuted`,
  `RatLTI.gainMarginGe_eq_false_of_gainMarginRefuted`.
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

/-- A band of a gain-margin certificate: it starts at `|ω| = lo`, ends where the next band of the
list starts (or extends to `∞`, `Cslib.LinearAlgebra.coverBands`), and says how it deals with the
phase crossovers in it. -/
structure MarginBand where
  /-- The lower edge, in the model's angular-frequency unit. -/
  lo : ℚ
  /-- How the band deals with the phase crossovers. -/
  kind : CrossoverKind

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

/-- `Q (ω²) ≠ 0` at a nonzero `ω` of a band where `Q` without its factor `uᵏ` has no root. -/
private theorem gainDen_ne_zero_of_strip {B : FreqBand} (hlo : 0 ≤ B.lo)
    (hQ : rootFreeOn (G.gainDen.dropWhile (· == 0)) (B.lo * B.lo) B.sqHi = true) {ω : ℝ}
    (h0 : ω ≠ 0) (hω : B.Mem ω) : aeval (ω ^ 2) (ofCoeffList G.gainDen) ≠ 0 := by
  refine aeval_ne_zero_of_dropWhile (pow_ne_zero 2 h0) ?_
  rw [← eval_map_algebraMap]
  exact eval_ne_zero_of_rootFreeOn hQ (FreqBand.sq_mem_bandSet hlo hω)

/-- **Soundness of the check of one band**: at a phase crossover `ω ≠ 0` of the band, the band is
of the kind `gainBound` and `‖H‖² ≤ γ²`. -/
private theorem marginBandOk_sound {i : Fin p} {j : Fin m} {γsq : Option ℚ} {B : FreqBand}
    {k : CrossoverKind} (h : G.marginBandOk i j γsq B k = true) {ω : ℝ} (h0 : ω ≠ 0)
    (hω : B.Mem ω) (him : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0)
    (hre : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0) :
    ∃ γ ∈ γsq, ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ^ 2 ≤ γ := by
  cases k with
  | noCrossover =>
    simp only [marginBandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hlo⟩, hQ⟩, hI⟩ := h
    have hQ' := G.gainDen_ne_zero_of_strip hlo hQ h0 hω
    have hI' : aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2) ≠ 0 := by
      refine aeval_ne_zero_of_dropWhile (pow_ne_zero 2 h0) ?_
      rw [← eval_map_algebraMap]
      exact eval_ne_zero_of_rootFreeOn hI (FreqBand.sq_mem_bandSet hlo hω)
    rw [(G.re_im_transferFunction hc i j hQ').2] at him
    exact absurd him (div_ne_zero (mul_ne_zero h0 hI') hQ')
  | rightHalf =>
    simp only [marginBandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, hlo⟩, hQ⟩, hR⟩ := h
    have hQ' := G.gainDen_ne_zero_of_strip hlo hQ h0 hω
    have hR' : 0 ≤ aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) := by
      rw [← eval_map_algebraMap]
      exact eval_nonneg_of_nonnegOn hR (FreqBand.sq_mem_bandSet hlo hω)
    rw [(G.re_im_transferFunction hc i j hQ').1] at hre
    exact absurd hre (not_lt.2 (div_nonneg hR' (G.gainDen_pos hQ').le))
  | gainBound =>
    cases γsq with
    | none => simp [marginBandOk] at h
    | some γ => exact ⟨γ, rfl, G.sq_norm_le_of_gainLe h hω⟩

/-- `i ω I - A` is invertible at a nonzero `ω` of any accepted margin band. -/
private theorem isUnit_of_marginBandOk {i : Fin p} {j : Fin m} {γsq : Option ℚ} {B : FreqBand}
    {k : CrossoverKind} (h : G.marginBandOk i j γsq B k = true) {ω : ℝ} (h0 : ω ≠ 0)
    (hω : B.Mem ω) :
    IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      G.toSystem.A.map (algebraMap ℝ ℂ)) := by
  cases k with
  | noCrossover | rightHalf =>
    simp only [marginBandOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (G.gainDen_ne_zero_iff h.1.1.1 ω).1 (G.gainDen_ne_zero_of_strip h.1.1.2 h.1.2 h0 hω)
  | gainBound =>
    cases γsq with
    | none => simp [marginBandOk] at h
    | some γ => exact G.isUnit_of_gainLe h hω

/-- At DC (`ω = 0`), when `-A` is invertible and a margin band is accepted, `Q (0) ≠ 0`,
`0 < Q (0)`, and `Re (H 0 i j) = R (0) / Q (0)`. -/
private theorem dc_re_of_marginBandOk {i : Fin p} {j : Fin m} {γsq : Option ℚ} {B : FreqBand}
    {k : CrossoverKind} (h : G.marginBandOk i j γsq B k = true) (hA : IsUnit (-G.toSystem.A)) :
    evalAt G.gainDen 0 ≠ 0 ∧ (0 : ℝ) < evalAt G.gainDen 0 ∧
      (G.toSystem.transferFunction (((0 : ℝ) : ℂ) * I) i j).re =
        (evalAt (G.phaseParts i j).1 0 : ℝ) / (evalAt G.gainDen 0 : ℝ) := by
  have hc : G.resolventOk = true := by
    cases k with
    | noCrossover | rightHalf =>
      simp only [marginBandOk, Bool.and_eq_true] at h
      exact h.1.1.1
    | gainBound =>
      cases γsq with
      | none => simp [marginBandOk] at h
      | some γ =>
        simp only [marginBandOk, gainLe, Bool.and_eq_true] at h
        exact h.1.1.1
  have hU0 : IsUnit ((((0 : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      G.toSystem.A.map (algebraMap ℝ ℂ)) := by
    have hmap : ((((0 : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) = (algebraMap ℝ ℂ).mapMatrix (-G.toSystem.A) := by
      ext r s
      simp
    exact hmap ▸ hA.map (algebraMap ℝ ℂ).mapMatrix
  have hQ := (G.gainDen_ne_zero_iff hc 0).2 hU0
  have hQeq : aeval ((0 : ℝ) ^ 2) (ofCoeffList G.gainDen) = (evalAt G.gainDen 0 : ℝ) := by
    simpa using aeval_sq_ratCast G.gainDen 0
  have hReq : aeval ((0 : ℝ) ^ 2) (ofCoeffList (G.phaseParts i j).1) =
      (evalAt (G.phaseParts i j).1 0 : ℝ) := by
    simpa using aeval_sq_ratCast (G.phaseParts i j).1 0
  have hQpos : (0 : ℝ) < evalAt G.gainDen 0 := hQeq ▸ G.gainDen_pos hQ
  refine ⟨by exact_mod_cast hQpos.ne', hQpos, ?_⟩
  rw [(G.re_im_transferFunction hc i j hQ).1, hQeq, hReq]

/-- `w = -1 / c` where `1 + c w = 0`. -/
private theorem eq_neg_one_div_of_one_add_mul_eq_zero {c : ℝ} (hc : 0 < c) {w : ℂ}
    (h : 1 + (c : ℂ) * w = 0) : w = ((-(1 / c) : ℝ) : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp
  linear_combination h

/-! ### Gain margins -/

/-- **Gain-margin check** for the loop gains `K H i j` with `K ∈ [k₋, k₊]` and the margin factor
`g`: `0 < k₋`, `0 < g`, the first band starts at `0`, the high-frequency feedthrough satisfies
`-D i j * (g * k₊) ≤ 1`, the DC endpoint satisfies `-Q (0) ≤ R (0) * (g * k₊)` whenever
`Q (0) ≠ 0` (when `Q (0) = 0`, `A` has a pole at the origin and DC is skipped), and each band of
`coverBands MarginBand.lo bands` is accepted with `γ² = 1 / (g k₊)²` on the `gainBound` bands. -/
@[expose] def gainMarginGe (i : Fin p) (j : Fin m) (bands : List MarginBand) (kmin kmax g : ℚ) :
    Bool :=
  decide (0 < kmin) && decide (0 < g) && decide (bands.head?.map MarginBand.lo = some 0) &&
    decide (-((G.D.getD i []).getD j 0) * (g * kmax) ≤ 1) &&
    (evalAt G.gainDen 0 == 0 ||
      decide (-evalAt G.gainDen 0 ≤ evalAt (G.phaseParts i j).1 0 * (g * kmax))) &&
    (coverBands MarginBand.lo bands).all fun x =>
      G.marginBandOk i j (some (1 / ((g * kmax) * (g * kmax)))) x.1 x.2.kind

/-- **An accepted gain-margin check excludes nonzero imaginary-axis poles**: `i ω I - A` is
invertible at every `ω ≠ 0`, so the transfer function away from DC is not a junk value. -/
theorem isUnit_of_gainMarginGe {i : Fin p} {j : Fin m} {bands : List MarginBand}
    {kmin kmax g : ℚ} (h : G.gainMarginGe i j bands kmin kmax g = true) {ω : ℝ} (h0 : ω ≠ 0) :
    IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      G.toSystem.A.map (algebraMap ℝ ℂ)) := by
  simp only [gainMarginGe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨x, hx, hω⟩ := exists_mem_coverBands h.1.1.1.2 ω
  exact G.isUnit_of_marginBandOk (h.2 x hx) h0 hω

/-- **Gain margin at every phase crossover, for every gain in the interval.** If the gain-margin
check accepts, then for every real `K ∈ [k₋, k₊]` and every `ω` with
`ω ≠ 0 ∨ IsUnit (-G.toSystem.A)` at which `K H (i ω) i j` is a negative real number,
`‖K H (i ω) i j‖ ≤ 1 / g`. When `A` has a pole at `s = 0` (`Q (0) = 0`), the DC point `ω = 0` is
excluded by `IsUnit (-G.toSystem.A)`. -/
theorem gainMargin_of_gainMarginGe {i : Fin p} {j : Fin m} {bands : List MarginBand}
    {kmin kmax g : ℚ} (h : G.gainMarginGe i j bands kmin kmax g = true) {K : ℝ}
    (hK₁ : (kmin : ℝ) ≤ K) (hK₂ : K ≤ kmax) {ω : ℝ}
    (hω : ω ≠ 0 ∨ IsUnit (-G.toSystem.A))
    (him : ((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0)
    (hre : ((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0) :
    ‖(K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ≤ 1 / g := by
  simp only [gainMarginGe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hk, hg⟩, hlo⟩, -⟩, hdc⟩, hB⟩ := h
  have hk' : (0 : ℝ) < kmin := by exact_mod_cast hk
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hK : 0 < K := hk'.trans_le hK₁
  have hkmax : (0 : ℝ) < kmax := hK.trans_le hK₂
  rw [re_ofReal_mul] at hre
  rw [im_ofReal_mul] at him
  obtain ⟨x, hx, hωB⟩ := exists_mem_coverBands hlo ω
  set y := ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖
  have hy : y ≤ 1 / (g * kmax) := by
    rcases eq_or_ne ω 0 with rfl | hne
    · obtain ⟨hQne, hQpos, hre0⟩ :=
        G.dc_re_of_marginBandOk (hB x hx) (hω.resolve_left (not_not.2 rfl))
      have hdc' : -(evalAt G.gainDen 0 : ℝ) ≤
          (evalAt (G.phaseParts i j).1 0 : ℝ) * (g * kmax) := by
        exact_mod_cast hdc.resolve_left hQne
      have him0 : (G.toSystem.transferFunction (((0 : ℝ) : ℂ) * I) i j).im = 0 :=
        (mul_eq_zero.1 him).resolve_left hK.ne'
      have hre_neg : (G.toSystem.transferFunction (((0 : ℝ) : ℂ) * I) i j).re < 0 :=
        neg_of_mul_neg_right hre hK.le
      have hy_eq : y = -(G.toSystem.transferFunction (((0 : ℝ) : ℂ) * I) i j).re := by
        simp only [y]
        rw [← Complex.abs_re_eq_norm.2 him0, abs_of_neg hre_neg]
      rw [hy_eq, hre0, ← neg_div, div_le_iff₀ hQpos, one_div_mul_eq_div,
        le_div_iff₀ (mul_pos hg' hkmax)]
      linarith
    · obtain ⟨γ, hγ, hle⟩ := G.marginBandOk_sound (hB x hx) hne hωB
        ((mul_eq_zero.1 him).resolve_left hK.ne') (neg_of_mul_neg_right hre hK.le)
      rw [Option.mem_def, Option.some.injEq] at hγ
      subst hγ
      push_cast at hle
      have hpos' : (0 : ℝ) < g * kmax := mul_pos hg' hkmax
      rw [show (1 : ℝ) / (g * kmax * (g * kmax)) = (1 / (g * kmax)) ^ 2 by ring] at hle
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle
  rw [norm_mul, norm_real, Real.norm_of_nonneg hK.le]
  calc K * y ≤ kmax * (1 / (g * kmax)) :=
        mul_le_mul hK₂ hy (norm_nonneg _) hkmax.le
    _ = 1 / g := by field_simp

/-- **The gain margin as a statement about the return difference.** If the gain-margin check
accepts, then for every `K ∈ [k₋, k₊]`, every factor `c ∈ (0, g)` and every `ω` with
`ω ≠ 0 ∨ IsUnit (-G.toSystem.A)`, `1 + c K H (i ω) i j ≠ 0`. -/
theorem one_add_ne_zero_of_gainMarginGe {i : Fin p} {j : Fin m} {bands : List MarginBand}
    {kmin kmax g : ℚ} (h : G.gainMarginGe i j bands kmin kmax g = true) {K : ℝ}
    (hK₁ : (kmin : ℝ) ≤ K) (hK₂ : K ≤ kmax) {c : ℝ} (hc₀ : 0 < c) (hc : c < g) {ω : ℝ}
    (hω : ω ≠ 0 ∨ IsUnit (-G.toSystem.A)) :
    1 + (c : ℂ) * ((K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j) ≠ 0 := by
  intro h1
  set w := (K : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j with hwdef
  have hw := eq_neg_one_div_of_one_add_mul_eq_zero hc₀ h1
  have hle := G.gainMargin_of_gainMarginGe h hK₁ hK₂ hω (by rw [← hwdef, hw, ofReal_im])
    (by rw [← hwdef, hw, ofReal_re]; simp [hc₀])
  rw [← hwdef] at hle
  rw [hw, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at hle
  have hg : (0 : ℝ) < g := hc₀.trans hc
  rw [div_le_div_iff₀ hc₀ hg] at hle
  linarith

/-- **High-frequency feedthrough bound (`ω → ∞`) of a finite gain margin**: if `gainMarginGe`
accepts, then for every `K ∈ [k₋, k₊]` and every factor `c ∈ (0, g)`,
`1 + c K D i j ≠ 0`. -/
theorem one_add_feedthrough_ne_zero_of_gainMarginGe {i : Fin p} {j : Fin m}
    {bands : List MarginBand} {kmin kmax g : ℚ}
    (h : G.gainMarginGe i j bands kmin kmax g = true) {K : ℝ} (hK₁ : (kmin : ℝ) ≤ K)
    (hK₂ : K ≤ kmax) {c : ℝ} (hc₀ : 0 < c) (hc : c < g) :
    1 + c * K * G.toSystem.D i j ≠ 0 := by
  simp only [gainMarginGe, Bool.and_eq_true, decide_eq_true_eq] at h
  have hk' : (0 : ℝ) < kmin := by exact_mod_cast h.1.1.1.1.1
  have hK : 0 < K := hk'.trans_le hK₁
  have hd : -(G.toSystem.D i j) * ((g : ℝ) * kmax) ≤ 1 := by
    have hdq : -(((G.D.getD i []).getD j 0 : ℚ) : ℝ) * ((g : ℝ) * kmax) ≤ 1 := by
      exact_mod_cast h.1.1.2
    simpa [toSystem, Mathlib.Tactic.Matrix.ofLists_apply,
      Mathlib.Tactic.Matrix.ofList_apply] using hdq
  rcases le_or_gt 0 (G.toSystem.D i j) with hD | hD
  · nlinarith [mul_nonneg (mul_pos hc₀ hK).le hD]
  · have hck : c * K < (g : ℝ) * kmax := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hck (neg_pos.2 hD)]

/-! ### Infinite gain margins -/

/-- **No phase crossover in the left half-plane**: the first band starts at `0`, the feedthrough
satisfies `0 ≤ D i j`, the DC endpoint satisfies `0 ≤ R (0)` whenever `Q (0) ≠ 0` (when
`Q (0) = 0`, `A` has a pole at the origin and DC is skipped), and each band of
`coverBands MarginBand.lo bands` is an accepted `noCrossover` or `rightHalf` band. -/
@[expose] def noPhaseCrossover (i : Fin p) (j : Fin m) (bands : List MarginBand) : Bool :=
  decide (bands.head?.map MarginBand.lo = some 0) &&
    decide (0 ≤ (G.D.getD i []).getD j 0) &&
    (evalAt G.gainDen 0 == 0 || decide (0 ≤ evalAt (G.phaseParts i j).1 0)) &&
    (coverBands MarginBand.lo bands).all fun x => G.marginBandOk i j none x.1 x.2.kind

/-- **An accepted infinite gain-margin check excludes nonzero imaginary-axis poles**: `i ω I - A`
is invertible at every `ω ≠ 0`, so the transfer function away from DC is not a junk value. -/
theorem isUnit_of_noPhaseCrossover {i : Fin p} {j : Fin m} {bands : List MarginBand}
    (h : G.noPhaseCrossover i j bands = true) {ω : ℝ} (h0 : ω ≠ 0) :
    IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      G.toSystem.A.map (algebraMap ℝ ℂ)) := by
  simp only [noPhaseCrossover, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨x, hx, hω⟩ := exists_mem_coverBands h.1.1.1 ω
  exact G.isUnit_of_marginBandOk (h.2 x hx) h0 hω

/-- **High-frequency feedthrough limit (`ω → ∞`) of an infinite gain margin**: if
`noPhaseCrossover` accepts, the direct-feedthrough entry `D i j` is nonnegative. -/
theorem feedthrough_nonneg_of_noPhaseCrossover {i : Fin p} {j : Fin m} {bands : List MarginBand}
    (h : G.noPhaseCrossover i j bands = true) : 0 ≤ G.toSystem.D i j := by
  simp only [noPhaseCrossover, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa [toSystem, Mathlib.Tactic.Matrix.ofLists_apply, Mathlib.Tactic.Matrix.ofList_apply] using
    (Rat.cast_nonneg (K := ℝ)).2 h.1.1.2

/-- **Infinite gain margin.** If the check accepts, `H (i ω) i j` is not a negative real number at
any `ω` with `ω ≠ 0 ∨ IsUnit (-G.toSystem.A)`. When `A` has a pole at `s = 0` (`Q (0) = 0`),
the DC point `ω = 0` is excluded by `IsUnit (-G.toSystem.A)`. -/
theorem not_phaseCrossover_of_noPhaseCrossover {i : Fin p} {j : Fin m} {bands : List MarginBand}
    (h : G.noPhaseCrossover i j bands = true) {ω : ℝ}
    (hω : ω ≠ 0 ∨ IsUnit (-G.toSystem.A))
    (him : (G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0) :
    0 ≤ (G.toSystem.transferFunction ((ω : ℂ) * I) i j).re := by
  simp only [noPhaseCrossover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hlo, -⟩, hdc⟩, hB⟩ := h
  obtain ⟨x, hx, hωB⟩ := exists_mem_coverBands hlo ω
  rcases eq_or_ne ω 0 with rfl | hne
  · obtain ⟨hQne, hQpos, hre0⟩ :=
      G.dc_re_of_marginBandOk (hB x hx) (hω.resolve_left (not_not.2 rfl))
    have hR0 : (0 : ℝ) ≤ evalAt (G.phaseParts i j).1 0 := by exact_mod_cast hdc.resolve_left hQne
    rw [hre0]
    exact div_nonneg hR0 hQpos.le
  · by_contra hre
    obtain ⟨γ, hγ, -⟩ := G.marginBandOk_sound (hB x hx) hne hωB him (not_le.1 hre)
    simp at hγ

/-- **Infinite gain margin as a statement about the return difference**: if the check accepts,
`1 + c H (i ω) i j ≠ 0` for every gain `c > 0` and every `ω` with
`ω ≠ 0 ∨ IsUnit (-G.toSystem.A)`. -/
theorem one_add_ne_zero_of_noPhaseCrossover {i : Fin p} {j : Fin m} {bands : List MarginBand}
    (h : G.noPhaseCrossover i j bands = true) {c : ℝ} (hc : 0 < c) {ω : ℝ}
    (hω : ω ≠ 0 ∨ IsUnit (-G.toSystem.A)) :
    1 + (c : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j ≠ 0 := by
  intro h1
  set w := G.toSystem.transferFunction ((ω : ℂ) * I) i j with hwdef
  have hw := eq_neg_one_div_of_one_add_mul_eq_zero hc h1
  have := G.not_phaseCrossover_of_noPhaseCrossover h hω (by rw [← hwdef, hw, ofReal_im])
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
has a positive phase crossover `ω ∈ [a, b]` where `i ω I - A` is invertible (`K H (i ω) i j` is a
defined negative real number, not a junk-inverse value) with `1 / g < ‖K H (i ω) i j‖`. -/
theorem exists_phaseCrossover_of_gainMarginRefuted {i : Fin p} {j : Fin m} {a b K g : ℚ}
    (h : G.gainMarginRefuted i j a b K g = true) :
    ∃ ω : ℝ, 0 < ω ∧ (a : ℝ) ≤ ω ∧ ω ≤ b ∧
      IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      (((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).im = 0 ∧
      (((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j).re < 0 ∧
      1 / (g : ℝ) < ‖((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ := by
  simp only [gainMarginRefuted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha0, hab⟩, hK⟩, hg⟩, hc⟩, hQ⟩, hsign⟩, hR⟩, hN⟩ := h
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  -- a root of `I (ω²)` in `[a, b]`
  set f : ℝ → ℝ := fun ω => aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2)
  have hf (x : ℚ) : f x = evalAt (G.phaseParts i j).2 (x * x) := by
    simp only [f]; rw [show (x : ℝ) ^ 2 = ((x * x : ℚ) : ℝ) by push_cast; ring, aeval_ratCast]
  have h0 : (0 : ℝ) ∈ uIcc (f a) (f b) := by
    rcases mul_nonpos_iff.1 (show f a * f b ≤ 0 by rw [hf, hf]; exact_mod_cast hsign) with h | h
    exacts [mem_uIcc.2 (Or.inr ⟨h.2, h.1⟩), mem_uIcc.2 (Or.inl h)]
  obtain ⟨ω, hω, hfω⟩ := intermediate_value_uIcc
    ((Polynomial.continuous_aeval _).comp (continuous_pow 2)).continuousOn h0
  rw [uIcc_of_le (by exact_mod_cast hab.le)] at hω
  have hωpos : 0 < ω := (Rat.cast_pos.2 ha0).trans_le hω.1
  have hB : FreqBand.Mem ⟨a, some b⟩ ω := by
    simpa [FreqBand.Mem, abs_of_pos hωpos] using hω
  have hsq := FreqBand.sq_mem_bandSet ha0.le hB
  obtain ⟨hqpos, hunit⟩ := G.gainDen_pos_of_rootFreeOn (B := ⟨a, some b⟩) hc ha0.le hQ hB
  obtain ⟨hre, him⟩ := G.re_im_transferFunction hc i j hqpos.ne'
  have hR' : aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).1) < 0 := by
    rw [← eval_map_algebraMap]; exact eval_neg_of_negIcc hR hsq.1 (hsq.2 _ rfl)
  have hN' := eval_neg_of_negIcc hN hsq.1 (hsq.2 _ rfl)
  rw [eval_map_algebraMap] at hN'
  simp only [CoeffList.ofCoeffList_sub, CoeffList.ofCoeffList_smul, map_sub, map_mul, aeval_C,
    eq_ratCast, sub_neg] at hN'
  have hH := G.sq_norm_transferFunction hc i j hunit
  refine ⟨ω, hωpos, hω.1, hω.2, hunit, ?_, ?_, ?_⟩
  · have : aeval (ω ^ 2) (ofCoeffList (G.phaseParts i j).2) = 0 := hfω
    rw [im_ofReal_mul, him, this]; simp
  · rw [re_ofReal_mul, hre]; exact mul_neg_of_pos_of_neg hK' (div_neg_of_neg_of_pos hR' hqpos)
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hK'.le]
    set x := ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖
    have hx2 : 1 / ((g : ℝ) * K * (g * K)) < x ^ 2 := by
      rw [hH, lt_div_iff₀ hqpos]; push_cast at hN'; exact hN'
    have hx : 1 / ((g : ℝ) * K) < x := by
      rw [show (1 : ℝ) / (g * K * (g * K)) = (1 / (g * K)) ^ 2 by ring] at hx2
      exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hx2
    calc 1 / (g : ℝ) = K * (1 / (g * K)) := by field_simp
      _ < K * x := mul_lt_mul_of_pos_left hx hK'

/-- **A factor below `g` that puts `-1` on the frequency response.** If the refutation check
accepts, some `ω > 0` in `[a, b]` where `i ω I - A` is invertible and some factor `c ∈ (0, g)`
give `1 + c K H (i ω) i j = 0`: the gain margin of `K H i j` is below `g`. -/
theorem exists_one_add_eq_zero_of_gainMarginRefuted {i : Fin p} {j : Fin m} {a b K g : ℚ}
    (h : G.gainMarginRefuted i j a b K g = true) :
    ∃ ω : ℝ, 0 < ω ∧ (a : ℝ) ≤ ω ∧ ω ≤ b ∧
      IsUnit (((ω : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      ∃ c : ℝ, 0 < c ∧ c < g ∧
        1 + (c : ℂ) * (((K : ℝ) : ℂ) * G.toSystem.transferFunction ((ω : ℂ) * I) i j) = 0 := by
  obtain ⟨ω, hωpos, h₁, h₂, hunit, him, hre, hgt⟩ :=
    G.exists_phaseCrossover_of_gainMarginRefuted h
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
  refine ⟨ω, hωpos, h₁, h₂, hunit, 1 / x, by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ hx]; rw [div_lt_iff₀ hg] at hgt; linarith
  · change 1 + ((1 / x : ℝ) : ℂ) * w = 0
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [hw]; push_cast
    rw [one_div, mul_neg, inv_mul_cancel₀ hx']; ring

/-- **An accepted gain-margin refutation rules out every gain-margin certificate** whose upper
gain bound satisfies `K ≤ kmax` and whose margin factor satisfies `g ≤ g'`, for any lower bound
`kmin` and band partition `bands`. -/
theorem gainMarginGe_eq_false_of_gainMarginRefuted {i : Fin p} {j : Fin m}
    {a b K g kmin kmax g' : ℚ} (h : G.gainMarginRefuted i j a b K g = true)
    (hkmax : K ≤ kmax) (hg : g ≤ g') (bands : List MarginBand) :
    G.gainMarginGe i j bands kmin kmax g' = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨ω, hωpos, -, -, -, him, hre, hgt⟩ := G.exists_phaseCrossover_of_gainMarginRefuted h
  simp only [gainMarginRefuted, Bool.and_eq_true, decide_eq_true_eq] at h
  have hK : (0 : ℝ) < K := by exact_mod_cast h.1.1.1.1.1.1.2
  have hgpos : (0 : ℝ) < g := by exact_mod_cast h.1.1.1.1.1.2
  simp only [gainMarginGe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨-, -⟩, hlo⟩, -⟩, -⟩, hB⟩ := hc
  obtain ⟨x, hx, hωB⟩ := exists_mem_coverBands hlo ω
  rw [im_ofReal_mul] at him
  rw [re_ofReal_mul] at hre
  obtain ⟨γ, hγ, hle⟩ := G.marginBandOk_sound (hB x hx) hωpos.ne' hωB
    ((mul_eq_zero.1 him).resolve_left hK.ne') (neg_of_mul_neg_right hre hK.le)
  rw [Option.mem_def, Option.some.injEq] at hγ
  subst hγ
  push_cast at hle
  have hkmax' : (K : ℝ) ≤ kmax := by exact_mod_cast hkmax
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have hg'pos : (0 : ℝ) < g' := hgpos.trans_le hg'
  have hkmaxpos : (0 : ℝ) < kmax := hK.trans_le hkmax'
  have hsq : (1 : ℝ) / ((g' : ℝ) * kmax * (g' * kmax)) = (1 / ((g' : ℝ) * kmax)) ^ 2 := by ring
  rw [hsq] at hle
  have hnorm := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle
  rw [norm_mul, norm_real, Real.norm_of_nonneg hK.le] at hgt
  have hbound : (K : ℝ) * ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖ ≤ 1 / (g : ℝ) :=
    calc (K : ℝ) * ‖G.toSystem.transferFunction ((ω : ℂ) * I) i j‖
        ≤ kmax * (1 / ((g' : ℝ) * kmax)) :=
          mul_le_mul hkmax' hnorm (norm_nonneg _) hkmaxpos.le
      _ = 1 / (g' : ℝ) := by field_simp
      _ ≤ 1 / (g : ℝ) := one_div_le_one_div_of_le hgpos hg'
  linarith

end RatLTI

end Cslib.LinearAlgebra
