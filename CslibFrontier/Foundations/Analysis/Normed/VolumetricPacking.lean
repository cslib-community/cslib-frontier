/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.OrderClosed

/-!
# Volumetric lower bounds for covering and packing numbers

In any finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E`, comparing
Haar volumes of balls yields the volumetric lower bound `(R / ε) ^ d ≤ N(closedBall x₀ R, ε) ≤
M(closedBall x₀ R, ε)` for every `0 ≤ R` and `0 < ε`. This complements the volumetric upper
bounds in `CslibFrontier/Foundations/Analysis/Normed/CoveringNumber.lean` ([Vershynin2018]).

## Main results

* `Cslib.Metric.pow_div_le_card_of_cover_closedBall`: any finite `ε`-cover `T` of
  `Metric.closedBall x₀ R` satisfies `(R / ε) ^ dim E ≤ T.card`.
* `Cslib.Metric.pow_div_le_coveringNumber_closedBall_toNat`:
  `(R / ε) ^ dim E ≤ (coveringNumber (closedBall x₀ R) ε).toNat`.
* `Cslib.Metric.pow_div_le_packingNumber_closedBall_toNat`:
  `(R / ε) ^ dim E ≤ (packingNumber (closedBall x₀ R) ε).toNat`.
* `Cslib.Metric.exists_separated_closedBall_of_volumetric`: existence of an explicit finite
  strictly `ε`-separated subset `P ⊆ Metric.closedBall x₀ R` with `(R / ε) ^ dim E ≤ P.card`.

## References

* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018]
-/

public section

open scoped ENNReal

namespace Cslib.Metric

section VolumetricLower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory

/-- **Volumetric covering lower bound for a finite-dimensional ball** ([Vershynin2018]): in any
finite-dimensional real normed space `E` of dimension `d`, every finite `ε`-cover `T` of
`Metric.closedBall x₀ R` (`0 ≤ R`, `0 < ε`) satisfies `(R / ε) ^ d ≤ T.card`. -/
theorem pow_div_le_card_of_cover_closedBall {x₀ : E} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    {T : Finset E} (hT : ∀ x ∈ Metric.closedBall x₀ R, ∃ y ∈ T, dist x y ≤ ε) :
    (R / ε) ^ Module.finrank ℝ E ≤ (T.card : ℝ) := by
  classical
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hdim : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    rw [hdim, pow_zero]
    obtain ⟨y, hy, _⟩ := hT x₀ (Metric.mem_closedBall_self hR)
    exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩
  rcases hR.eq_or_lt with rfl | hRpos
  · have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
    rw [zero_div, zero_pow hdim.ne']
    exact Nat.cast_nonneg _
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hball_eq (y : E) {r : ℝ} (hr : 0 ≤ r) :
      μ (Metric.ball y r) = ENNReal.ofReal r ^ Module.finrank ℝ E * μ (Metric.ball 0 1) := by
    rw [μ.addHaar_ball y hr, ENNReal.ofReal_pow hr]
  have hpos1 : 0 < μ (Metric.ball (0 : E) 1) :=
    IsOpen.measure_pos μ Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hlt1 : μ (Metric.ball (0 : E) 1) < ⊤ :=
    ProperSpace.isCompact_closedBall (0 : E) 1 |>.measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall)
  have hbound : ∀ δ : ℝ, ε < δ →
      R ^ Module.finrank ℝ E ≤ (T.card : ℝ) * δ ^ Module.finrank ℝ E := by
    intro δ hδ
    have hδpos : 0 < δ := hε.trans hδ
    have hsub : Metric.ball x₀ R ⊆ ⋃ y ∈ T, Metric.ball y δ := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hT x (Metric.ball_subset_closedBall hx)
      exact Set.mem_biUnion hy (Metric.mem_ball.2 (hxy.trans_lt hδ))
    have hineq :
        ENNReal.ofReal R ^ Module.finrank ℝ E * μ (Metric.ball 0 1) ≤
          ((T.card : ℝ≥0∞) * ENNReal.ofReal δ ^ Module.finrank ℝ E) * μ (Metric.ball 0 1) := by
      calc ENNReal.ofReal R ^ Module.finrank ℝ E * μ (Metric.ball 0 1)
          = μ (Metric.ball x₀ R) := (hball_eq x₀ hRpos.le).symm
        _ ≤ μ (⋃ y ∈ T, Metric.ball y δ) := measure_mono hsub
        _ ≤ ∑ y ∈ T, μ (Metric.ball y δ) := measure_biUnion_finset_le T _
        _ = ∑ _y ∈ T, ENNReal.ofReal δ ^ Module.finrank ℝ E * μ (Metric.ball 0 1) :=
            Finset.sum_congr rfl fun y _ => hball_eq y hδpos.le
        _ = ((T.card : ℝ≥0∞) * ENNReal.ofReal δ ^ Module.finrank ℝ E) * μ (Metric.ball 0 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hreal := (ENNReal.mul_le_mul_iff_left hpos1.ne' hlt1.ne).1 hineq
    rw [← ENNReal.ofReal_pow hRpos.le, ← ENNReal.ofReal_pow hδpos.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hreal
    exact hreal
  have hlim : R ^ Module.finrank ℝ E ≤ (T.card : ℝ) * ε ^ Module.finrank ℝ E := by
    have hcont : Continuous (fun δ : ℝ => (T.card : ℝ) * δ ^ Module.finrank ℝ E) :=
      continuous_const.mul (continuous_pow _)
    have htend : Filter.Tendsto (fun n : ℕ => ε + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds ε) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) <|
      Filter.Eventually.of_forall fun n => hbound _ (lt_add_of_pos_right ε (by positivity))
  rw [div_pow, div_le_iff₀ (pow_pos hε _)]
  exact hlim

/-- **Volumetric external covering lower bound** ([Vershynin2018]):
`(R / ε) ^ dim E ≤ (coveringNumber (closedBall x₀ R) ε).toNat`. -/
theorem pow_div_le_coveringNumber_closedBall_toNat (x₀ : E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    (R / ε) ^ Module.finrank ℝ E ≤ ((coveringNumber (Metric.closedBall x₀ R) ε).toNat : ℝ) := by
  have hlt : coveringNumber (Metric.closedBall x₀ R) ε < ⊤ :=
    (coveringNumber_le_internalCoveringNumber _ _).trans_lt <|
      (internalCoveringNumber_le_packingNumber _ hε.le).trans_lt
        (packingNumber_closedBall_lt_top x₀ hR hε)
  obtain ⟨T, hTcard, hT⟩ := exists_cover_of_coveringNumber_lt_top hlt
  have hnat : (coveringNumber (Metric.closedBall x₀ R) ε).toNat = T.card := by
    rw [← hTcard, ENat.toNat_natCast]
  rw [hnat]
  exact pow_div_le_card_of_cover_closedBall hR hε hT

/-- **Volumetric packing lower bound** ([Vershynin2018]):
`(R / ε) ^ dim E ≤ (packingNumber (closedBall x₀ R) ε).toNat`. -/
theorem pow_div_le_packingNumber_closedBall_toNat (x₀ : E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    (R / ε) ^ Module.finrank ℝ E ≤ ((packingNumber (Metric.closedBall x₀ R) ε).toNat : ℝ) := by
  have hle : coveringNumber (Metric.closedBall x₀ R) ε ≤ packingNumber (Metric.closedBall x₀ R) ε :=
    (coveringNumber_le_internalCoveringNumber _ _).trans
      (internalCoveringNumber_le_packingNumber _ hε.le)
  exact (pow_div_le_coveringNumber_closedBall_toNat x₀ hR hε).trans <|
    Nat.cast_le.2 (ENat.toNat_le_toNat hle (packingNumber_closedBall_lt_top x₀ hR hε).ne)

/-- **Explicit volumetric packing witness**: in any finite-dimensional real normed space `E`,
for `0 ≤ R` and `0 < ε`, there exists a finite strictly `ε`-separated subset
`P ⊆ Metric.closedBall x₀ R` of cardinality at least `(R / ε) ^ dim E`. -/
theorem exists_separated_closedBall_of_volumetric (x₀ : E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ P : Finset E, (R / ε) ^ Module.finrank ℝ E ≤ (P.card : ℝ) ∧
      (∀ x ∈ P, x ∈ Metric.closedBall x₀ R) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε < dist x y := by
  classical
  let sizes : Set ℕ := {m | ∃ P : Finset E, P.card = m ∧
    (∀ x ∈ P, x ∈ Metric.closedBall x₀ R) ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ε < dist x y}
  have hne : sizes.Nonempty := ⟨0, ∅, rfl, by simp, by simp⟩
  have hbd : BddAbove sizes := ⟨⌊(1 + 2 * R / ε) ^ Module.finrank ℝ E⌋₊, by
    rintro m ⟨P, rfl, hPball, hPsep⟩
    exact Nat.le_floor (card_le_of_separated_closedBall hR hε hPball hPsep)⟩
  obtain ⟨P, hPmax, hPball, hPsep⟩ := Nat.sSup_mem hne hbd
  refine ⟨P, pow_div_le_card_of_cover_closedBall (x₀ := x₀) hR hε fun x hx => ?_, hPball, hPsep⟩
  by_contra! hfar
  have hxP : x ∉ P := fun hmem => (hfar x hmem).not_ge ((dist_self x).trans_le hε.le)
  have hins : (insert x P).card ∈ sizes :=
    ⟨insert x P, rfl,
      fun y hy => (Finset.mem_insert.1 hy).elim (· ▸ hx) (hPball y),
      fun y hy z hz hyz => by
        rcases Finset.mem_insert.1 hy with rfl | hy' <;>
          rcases Finset.mem_insert.1 hz with rfl | hz'
        exacts [(hyz rfl).elim, hfar z hz', (hfar y hy').trans_eq (dist_comm _ _),
          hPsep y hy' z hz' hyz]⟩
  have hle : (insert x P).card ≤ sSup sizes := le_csSup hbd hins
  rw [Finset.card_insert_of_notMem hxP, ← hPmax] at hle
  omega

end VolumetricLower

end Cslib.Metric
