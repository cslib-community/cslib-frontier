/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.InterconnectionGain
import CslibFrontierTests.TIDA060021Board

/-! # TIDA-060021: the frequency specification of the two-stage chain, from the stages

The two MFB stages of `CslibFrontierTests.TIDA060021` have checked gain bands, 32 per stage on
the same band edges. This module composes them (#9019, milestone 2): the cascade
`cascadeLTI = stage1LTI.series stage2LTI` (`RatLTI.series`) gets the band
`lo₁ lo₂ ≤ ‖H‖ ≤ hi₁ hi₂` on each band (`cascade_gain_bands`), from
`RatLTI.le_sq_norm_series_of_gainGe` and `RatLTI.sq_norm_series_le_of_gainLe`, with no kernel
check of the cascade. The stages share their band edges, so the common refinement is the list of
stage bands itself. Its DC gain is the product of the stages' (`cascade_dcGain`).

## What the composition certifies

Relative to the DC gain `g₀ ≈ 99.845` (`39.99 dB`), from the stage certificates alone:

| | composed (this file) | flattened board, ideal source (`TIDA060021Board`) |
|---|---|---|
| at most `+3/100 dB` on `[0, 1.04 MHz]` (`cascade_passband_le`) | holds | `+1 dB` certified |
| within `1 dB` of DC (`cascade_flat`) | on `[0, 500 kHz]` | on `[0, 590 kHz]` |
| half-power point (`cascade_cutoff`) | in `[0.9, 1.1] MHz` | in `[1.05, 1.06] MHz` |
| attenuation on `[4.53 MHz, ∞)` (`cascade_stopband`) | at least `39.46 dB` | at least `39.46 dB` |
| `40 dB` re DC (`cascade_stopband_40`) | from `5 MHz` | from `4.61 MHz` |

The stopband bound is as tight as the direct one: on `[4.53, 5] MHz` both stages' gains decrease,
so their maxima are attained at the same frequency and the product of the maxima is the maximum
of the product. In the passband the two stages move in opposite directions (stage 2 peaks near
`1.3 MHz` while stage 1 rolls off), and the product of the per-band extremes is up to about
`0.7 dB` wider than the cascade's gain on the band (`direct_bands`, a direct check of two bands
of the 10-state `cascadeLTI` by #8974: `[71.31, 77.30]` on `0.9–1.04 MHz`, against the composed
`[69.11, 79.75]`). Narrower bands near the cutoff, in the stage certificates, would narrow the
composed bracket.

## Loading

`RatLTI.series` assumes that stage 2 does not load stage 1. Stage 1's model includes a stand-in
load, `R6 = 732 Ω` to ground, for stage 2's input; the true input impedance of stage 2 depends on
frequency. So `cascadeLTI` is not the flattened board, and the theorems here are about
`cascadeLTI`. Numerically (untrusted, floating point), `‖H_cascade‖` agrees with
`(999 / 500) ‖H_ideal‖`, the ideal-source board with its output divider removed, within
`0.005 dB` from DC to `100 MHz`: the OPA2810 in feedback has a small output impedance and stage
2's input is dominated by `R6` into a virtual ground. For stages with a large output impedance or
a strongly frequency-dependent load the discrepancy is not small, and the composition has to go
through the two-port cascade of `CslibFrontier.Languages.Electrical.TwoPort` instead.

## Kernel cost (`decide +kernel`, one thread)

The composed specification needs no check of the cascade: the decibel levels of the composed
bands are rational comparisons (`cascade_levels`). The direct check of two bands of `cascadeLTI`
(`direct_bands_check`) computes the 10-state resolvent. Times are in the PR description.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021Cascade

open Real Cslib.LinearAlgebra CslibFrontierTests.TIDA060021 CslibFrontierTests.TIDA060021Board

/-- The cascade of the two stage models: stage 1's output drives stage 2. -/
def cascadeLTI : RatLTI 10 1 1 := stage1LTI.series stage2LTI

/-- The cascade's gain at `f` hertz. -/
noncomputable def cascadeGain (f : ℝ) : ℝ := ‖hzGain cascadeLTI.toSystem 0 f‖

/-- The band of a cascade from the bands of its stages on the same edges: the bounds multiply. -/
def cascadeBand (b₁ b₂ : GainBand) : GainBand := ⟨b₁.flo, b₁.fhi, b₁.lo * b₂.lo, b₁.hi * b₂.hi⟩

/-- The composed bands. -/
def cascadeBands : List GainBand := List.zipWith cascadeBand stage1Bands stage2Bands

/-- The two stages' band lists have the same edges. -/
theorem bands_edges :
    stage1Bands.map (fun b => (b.flo, b.fhi)) = stage2Bands.map (fun b => (b.flo, b.fhi)) := by
  decide +kernel

/-- One composed band: if `b₁` and `b₂` are checked bands of the stages with the same edges, the
cascade's gain is in `[lo₁ lo₂, hi₁ hi₂]` on them. -/
theorem cascadeBand_bounds {b₁ b₂ : GainBand} (h₁ : b₁.check stage1LTI 0 = true)
    (h₂ : b₂.check stage2LTI 0 = true) (he : (b₁.flo, b₁.fhi) = (b₂.flo, b₂.fhi)) {f : ℝ}
    (hf : (cascadeBand b₁ b₂).Mem f) :
    ((cascadeBand b₁ b₂).lo : ℝ) ≤ cascadeGain f ∧ cascadeGain f ≤ (cascadeBand b₁ b₂).hi := by
  simp only [Prod.mk.injEq] at he
  have hf₁ : b₁.Mem f := by simpa only [GainBand.Mem, cascadeBand] using hf
  have hf₂ : b₂.Mem f := by simpa only [GainBand.Mem, cascadeBand, he.1, he.2] using hf
  simp only [GainBand.check, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  obtain ⟨⟨⟨⟨h₀₁, hlo₁⟩, hle₁⟩, hge₁⟩, hle₁'⟩ := h₁
  obtain ⟨⟨⟨⟨h₀₂, hlo₂⟩, hle₂⟩, hge₂⟩, hle₂'⟩ := h₂
  have hω₁ := GainBand.mem_toFreqBand h₀₁ hf₁
  have hω₂ := GainBand.mem_toFreqBand h₀₂ hf₂
  have hlo := RatLTI.le_sq_norm_series_of_gainGe (G₁ := stage1LTI) (G₂ := stage2LTI)
    (sq_nonneg _) hge₁ hge₂ hω₁ hω₂ (i := 0) (j := 0)
  have hhi := RatLTI.sq_norm_series_le_of_gainLe (G₁ := stage1LTI) (G₂ := stage2LTI)
    hle₁' hle₂' hω₁ hω₂ (i := 0) (j := 0)
  have hl : (0 : ℝ) ≤ b₁.lo * b₂.lo := by exact_mod_cast mul_nonneg hlo₁ hlo₂
  have hh : (0 : ℝ) ≤ b₁.hi * b₂.hi := by
    exact_mod_cast mul_nonneg (hlo₁.trans hle₁) (hlo₂.trans hle₂)
  simp only [cascadeBand, cascadeGain, cascadeLTI, hzGain]
  push_cast at hlo hhi hl hh ⊢
  constructor
  · exact (pow_le_pow_iff_left₀ hl (norm_nonneg _) two_ne_zero).1 (by rw [mul_pow]; exact hlo)
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) hh two_ne_zero).1 (by rw [mul_pow]; exact hhi)

/-- Composition along two band lists with the same edges. -/
private theorem zip_bounds : ∀ (T₁ T₂ : List GainBand),
    T₁.map (fun b => (b.flo, b.fhi)) = T₂.map (fun b => (b.flo, b.fhi)) →
    (∀ b ∈ T₁, b.check stage1LTI 0 = true) → (∀ b ∈ T₂, b.check stage2LTI 0 = true) →
    ∀ b ∈ List.zipWith cascadeBand T₁ T₂, ∀ f, b.Mem f →
      (b.lo : ℝ) ≤ cascadeGain f ∧ cascadeGain f ≤ b.hi
  | [], _, _, _, _, b, hb, _, _ => by simp at hb
  | _ :: _, [], _, _, _, b, hb, _, _ => by simp at hb
  | b₁ :: T₁, b₂ :: T₂, he, h₁, h₂, b, hb, f, hf => by
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [List.zipWith_cons_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact cascadeBand_bounds (h₁ _ (by simp)) (h₂ _ (by simp)) he.1 hf
    · exact zip_bounds T₁ T₂ he.2 (fun b hb => h₁ b (by simp [hb]))
        (fun b hb => h₂ b (by simp [hb])) b hb f hf

/-- **The composed gain bands of the cascade**: on each band `b` of `cascadeBands`, which cover
`[0, ∞)` (`cascadeBands_cover`), `b.lo ≤ ‖H (2π f i)‖ ≤ b.hi`, from the stage certificates. -/
theorem cascade_gain_bands : ∀ b ∈ cascadeBands, ∀ f : ℝ, b.Mem f →
    (b.lo : ℝ) ≤ cascadeGain f ∧ cascadeGain f ≤ b.hi :=
  zip_bounds _ _ bands_edges (List.all_eq_true.1 stage1_bands_check)
    (List.all_eq_true.1 stage2_bands_check)

/-- The composed bands cover `[0, ∞)`, and the sections used below. -/
theorem cascadeBands_cover :
    coversFrom 0 cascadeBands = true ∧ coversTo 0 1040000 (cascadeBands.take 10) = true ∧
      coversTo 0 500000 (cascadeBands.take 5) = true ∧
      coversTo 0 900000 (cascadeBands.take 9) = true ∧
      coversFrom 1100000 (cascadeBands.drop 11) = true ∧
      coversFrom 4530000 (cascadeBands.drop 22) = true ∧
      coversFrom 5000000 (cascadeBands.drop 23) = true := by
  decide +kernel

/-! ### The DC gain -/

/-- The cascade's DC gain, `g₀ = (412499999874/20600434717) (10128749993007/2031312473783)`. -/
def g₀ : ℚ := 412499999874/20600434717 * (10128749993007/2031312473783)

private theorem hzGain_zero_eq {n : ℕ} {G : RatLTI n 1 1} {v : ℚ}
    (h : G.dcCheck = true ∧ G.dcGain = [[v]]) : hzGain G.toSystem 0 0 = (v : ℂ) := by
  simp only [hzGain, mul_zero, Complex.ofReal_zero, zero_mul]
  rw [G.transferFunction_zero_eq h.1, h.2]
  norm_num [Mathlib.Tactic.Matrix.ofLists_apply, Mathlib.Tactic.Matrix.ofList_apply]

/-- **The DC gain of the cascade** is the product of the stages', `g₀ ≈ 99.845`. -/
theorem cascade_dcGain : cascadeGain 0 = g₀ := by
  have hb₁ : stage1Bands[0]'(by decide) = ⟨0, some 100000, 3983/200, 5007/250⟩ := rfl
  have hb₂ : stage2Bands[0]'(by decide) = ⟨0, some 100000, 49853/10000, 24983/5000⟩ := rfl
  have h₁ := List.all_eq_true.1 stage1_bands_check _ (List.getElem_mem (l := stage1Bands)
    (n := 0) (by decide))
  have h₂ := List.all_eq_true.1 stage2_bands_check _ (List.getElem_mem (l := stage2Bands)
    (n := 0) (by decide))
  rw [hb₁] at h₁
  rw [hb₂] at h₂
  simp only [GainBand.check, Bool.and_eq_true] at h₁ h₂
  have hm₁ := GainBand.mem_toFreqBand (b := ⟨0, some 100000, 3983/200, 5007/250⟩) le_rfl
    (f := 0) ⟨by norm_num, fun h hh => by rw [Option.mem_some_iff] at hh; subst hh; norm_num⟩
  have hm₂ := GainBand.mem_toFreqBand (b := ⟨0, some 100000, 49853/10000, 24983/5000⟩) le_rfl
    (f := 0) ⟨by norm_num, fun h hh => by rw [Option.mem_some_iff] at hh; subst hh; norm_num⟩
  have e := RatLTI.transferFunction_series_apply stage1LTI stage2LTI
    (stage1LTI.isUnit_of_gainGe h₁.1.2 hm₁) (stage2LTI.isUnit_of_gainGe h₂.1.2 hm₂) 0 0
  have e₁ := hzGain_zero_eq stage1_dc_check
  have e₂ := hzGain_zero_eq stage2_dc_check
  simp only [hzGain, mul_zero, Complex.ofReal_zero, zero_mul] at e e₁ e₂
  simp only [cascadeGain, hzGain, mul_zero, Complex.ofReal_zero, zero_mul]
  change ‖(stage1LTI.series stage2LTI).toSystem.transferFunction 0 0 0‖ = _
  rw [e, e₁, e₂, g₀, norm_mul]
  norm_num [Complex.norm_real]

/-! ### The specification, from the composed bands -/

/-- The levels of the composed bands, against `g₀`. -/
theorem cascade_levels :
    (cascadeBands.take 10).all (fun b => dbLe (b.hi ^ 2 / g₀ ^ 2) (3/100)) = true ∧
      (cascadeBands.take 5).all (fun b => dbGe (b.lo ^ 2 / g₀ ^ 2) (-1)) = true ∧
      (cascadeBands.take 9).all (fun b => dbGe (b.lo ^ 2 / g₀ ^ 2) (-3)) = true ∧
      (cascadeBands.drop 11).all (fun b => dbLe (b.hi ^ 2 / g₀ ^ 2) (-3)) = true ∧
      (cascadeBands.drop 22).all (fun b => dbLe (b.hi ^ 2 / g₀ ^ 2) (-(3946/100))) = true ∧
      (cascadeBands.drop 23).all (fun b => decide (b.hi ≤ g₀ / 100)) = true ∧
      cascadeBands.all (fun b => decide (0 ≤ b.lo)) = true := by
  decide +kernel

private theorem mem_take {k : ℕ} {b : GainBand} (h : b ∈ cascadeBands.take k) :
    b ∈ cascadeBands := List.mem_of_mem_take h

private theorem mem_drop {k : ℕ} {b : GainBand} (h : b ∈ cascadeBands.drop k) :
    b ∈ cascadeBands := List.mem_of_mem_drop h

/-- An upper decibel level on a section of the composed bands. -/
private theorem le_db {T : List GainBand} (hT : ∀ b ∈ T, b ∈ cascadeBands) {L : ℚ}
    (hc : T.all (fun b => dbLe (b.hi ^ 2 / g₀ ^ 2) L) = true) {f : ℝ} (hf : ∃ b ∈ T, b.Mem f) :
    cascadeGain f ≤ (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ := by
  obtain ⟨b, hb, hm⟩ := hf
  have h := (cascade_gain_bands b (hT b hb) f hm).2
  refine le_db_of_sq_le (norm_nonneg _) ?_ (by norm_num [g₀]) (List.all_eq_true.1 hc b hb)
  have h0 : 0 ≤ cascadeGain f := norm_nonneg _
  push_cast
  nlinarith

/-- A lower decibel level on a section of the composed bands. -/
private theorem db_le {T : List GainBand} (hT : ∀ b ∈ T, b ∈ cascadeBands) {L : ℚ}
    (hc : T.all (fun b => dbGe (b.lo ^ 2 / g₀ ^ 2) L) = true) {f : ℝ} (hf : ∃ b ∈ T, b.Mem f) :
    (10 : ℝ) ^ ((L : ℝ) / 20) * g₀ ≤ cascadeGain f := by
  obtain ⟨b, hb, hm⟩ := hf
  have h := (cascade_gain_bands b (hT b hb) f hm).1
  have hlo : (0 : ℝ) ≤ b.lo := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.1 cascade_levels.2.2.2.2.2.2 b (hT b hb))
  refine db_le_of_le_sq (norm_nonneg _) ?_ (by norm_num [g₀]) (List.all_eq_true.1 hc b hb)
  push_cast
  nlinarith

/-- **No passband peaking** of the cascade: on `[0, 1.04 MHz]` its gain is at most `3/100 dB`
above the DC gain. -/
theorem cascade_passband_le {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 1040000) :
    cascadeGain f ≤ (10 : ℝ) ^ (((3/100 : ℚ) : ℝ) / 20) * cascadeGain 0 := by
  rw [cascade_dcGain]
  exact le_db (fun _ => mem_take) cascade_levels.1
    (exists_mem_of_coversTo cascadeBands_cover.2.1 (by simpa using h₀) (by simpa using h₁))

/-- **The flat part of the passband**, from the stages: on `[0, 500 kHz]` the cascade is within
`1 dB` of its DC gain. -/
theorem cascade_flat {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 500000) :
    (10 : ℝ) ^ (((-1 : ℚ) : ℝ) / 20) * cascadeGain 0 ≤ cascadeGain f := by
  rw [cascade_dcGain]
  exact db_le (fun _ => mem_take) cascade_levels.2.1
    (exists_mem_of_coversTo cascadeBands_cover.2.2.1 (by simpa using h₀) (by simpa using h₁))

/-- **The half-power point lies in `[0.9, 1.1] MHz`**, from the stages. -/
theorem cascade_cutoff :
    (∀ f : ℝ, 0 ≤ f → f ≤ 900000 →
      (10 : ℝ) ^ (((-3 : ℚ) : ℝ) / 20) * cascadeGain 0 ≤ cascadeGain f) ∧
    (∀ f : ℝ, 1100000 ≤ f →
      cascadeGain f ≤ (10 : ℝ) ^ (((-3 : ℚ) : ℝ) / 20) * cascadeGain 0) := by
  rw [cascade_dcGain]
  refine ⟨fun f h₀ h₁ => ?_, fun f h₀ => ?_⟩
  · exact db_le (fun _ => mem_take) cascade_levels.2.2.1
      (exists_mem_of_coversTo cascadeBands_cover.2.2.2.1 (by simpa using h₀) (by simpa using h₁))
  · exact le_db (fun _ => mem_drop) cascade_levels.2.2.2.1
      (exists_mem_of_coversFrom cascadeBands_cover.2.2.2.2.1 (by simpa using h₀))

/-- **The stopband attenuation of the cascade, from the stages**: from `4.53 MHz` on the gain is
at least `3946/100 dB` below the DC gain. -/
theorem cascade_stopband {f : ℝ} (h : 4530000 ≤ f) :
    cascadeGain f ≤ (10 : ℝ) ^ (((-(3946/100) : ℚ) : ℝ) / 20) * cascadeGain 0 := by
  rw [cascade_dcGain]
  exact le_db (fun _ => mem_drop) cascade_levels.2.2.2.2.1
    (exists_mem_of_coversFrom cascadeBands_cover.2.2.2.2.2.1 (by simpa using h))

/-- **`40 dB` from `5 MHz` on**, from the stages. -/
theorem cascade_stopband_40 {f : ℝ} (h : 5000000 ≤ f) : cascadeGain f ≤ cascadeGain 0 / 100 := by
  rw [cascade_dcGain]
  obtain ⟨b, hb, hm⟩ := exists_mem_of_coversFrom cascadeBands_cover.2.2.2.2.2.2 (by simpa using h)
  have h1 := (cascade_gain_bands b (mem_drop hb) f hm).2
  have h2 := of_decide_eq_true (List.all_eq_true.1 cascade_levels.2.2.2.2.2.1 b hb)
  have h2' : (b.hi : ℝ) ≤ (g₀ : ℝ) / 100 := by exact_mod_cast h2
  linarith

/-! ### A direct check of the cascade -/

/-- Two bands of the cascade checked directly on the 10-state model, with bounds within `0.03 %`
of its extremes (numerically, untrusted). -/
def directBands : List GainBand :=
  [⟨900000, some 1040000, 7131/100, 7730/100⟩, ⟨4530000, some 5000000, 7116/10000, 10615/10000⟩]

/-- The kernel check of `directBands` on `cascadeLTI`. -/
theorem direct_bands_check : directBands.all (·.check cascadeLTI 0) = true := by
  decide +kernel

/-- **The direct bands**, against the composed ones on the same edges: `[71.31, 77.30]` directly
and `[69.11, 79.75]` composed on `0.9–1.04 MHz`; `[0.7116, 1.0615]` directly and
`[0.7114, 1.0619]` composed on `4.53–5 MHz`. -/
theorem direct_bands : ∀ b ∈ directBands, ∀ f : ℝ, b.Mem f →
    (b.lo : ℝ) ≤ cascadeGain f ∧ cascadeGain f ≤ b.hi :=
  fun b hb _ hf => GainBand.bounds_of_check (List.all_eq_true.1 direct_bands_check b hb) hf

/-- The composed bands on the same edges, for the comparison in `direct_bands`. -/
example : cascadeBands[9]?.map (fun b => (b.flo, b.lo, b.hi)) =
      some (900000, 3039/250 * (56853/10000), 1699/125 * (58673/10000)) ∧
    cascadeBands[22]?.map (fun b => (b.flo, b.lo, b.hi)) =
      some (4530000, 5431/5000 * (13099/20000), 13123/10000 * (16183/20000)) := by
  decide +kernel

end CslibFrontierTests.TIDA060021Cascade
