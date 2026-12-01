/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.Basic
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Switched.Switch
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Switched.SwitchedLayout
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Scores

/-!
# One sample controls every frontier of the median-switched layout

Fix a simple subcubic graph `H` on `Fin n`, a decay rate `q ∈ [0, 1)`, and a truncation radius
`R`. For a sample `ω : Fin n → ℝ` of independent standard Gaussians, score each vertex `v` by
`y ω v = ⟪unitKernelRow H q R v, WithLp.toLp 2 ω⟫`. Because `q < 1`, the unit kernel rows are
pairwise distinct (`unitKernelRow_ne_of_ne`), so `y ω` is almost surely injective.

Over a symmetric grid `{-T, -(M - 1) δ, ..., 0, ..., (M - 1) δ, T}` with `δ = T / M`, every
negative-level inner frontier is covered by the next grid inner frontier to its left plus a single
half-open cell `(a, b]`:

`innerFrontier H y t ⊆ innerFrontier H y a ∪ cellSet y a b` for `a ≤ t ≤ b`,

and every positive-level outer frontier is covered symmetrically by the next grid outer frontier
to its right plus the same cell. Only `4 M + 6` local vertex-count events are tracked:
`M` inner frontiers below zero, `M` outer frontiers above zero, `2 M` cell counts, `2` tails
beyond `±T`, and the `4` counts making up `lowerZero` and `upperZero` at level zero.

Every vertex event depends only on the coordinates of `ω` in the closed ball of radius `R + 1`
around `v`, so by `Cslib.Circuits.Frontier.Gaussian.measureReal_deviation_le` each count deviates
from its mean by `ε n` with probability at most `4 ^ (2 * R + 2) / (ε ^ 2 * n)`. Per-vertex
expectations are bounded by `kappa ρ` via `starFrontier` (for `t ≠ 0`) and `switch_bound` (at
`t = 0`), by `δ / √(2π)` on cells, and by `1 / T ^ 2` on the two tails.

## Main definitions

* `Cslib.Circuits.Frontier.Switched.vertexScore`: the Gaussian vertex score `y ω v`.
* `Cslib.Circuits.Frontier.Switched.switchedBound`: the per-vertex load bound for a good sample.

## Main results

* `Cslib.Circuits.Frontier.Switched.unitKernelRow_ne_of_ne`: unit kernel rows at `0 ≤ q < 1` are
  distinct for distinct vertices.
* `Cslib.Circuits.Frontier.Switched.exists_good_labeling`: for all large `n`, some injective
  vertex labeling `y : Fin n → ℝ` bounds every negative inner frontier, positive outer frontier,
  `lowerZero`, and `upperZero` by `switchedBound ρ T ε M * n`.

## References

* [S. Gaspers, *Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
  Exponential Algorithms*][Gaspers2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Switched

open Cslib.Circuits.Frontier.Gaussian

/-- The per-vertex switched frontier bound at correlation floor `ρ`, truncation level `T`,
deviation slack `ε`, and `M` half-axis grid cells of width `δ = T / M`. -/
noncomputable def switchedBound (ρ T ε : ℝ) (M : ℕ) : ℝ :=
  max (1 / T ^ 2 + ε) (kappa ρ + (T / M) / √(2 * π) + 2 * ε)

/-- The Gaussian vertex score `⟪unitKernelRow H q R v, WithLp.toLp 2 ω⟫`. -/
noncomputable def vertexScore {n : ℕ} (H : SimpleGraph (Fin n)) (q : ℝ) (R : ℕ)
    (ω : Fin n → ℝ) (v : Fin n) : ℝ :=
  ⟪unitKernelRow H q R v, WithLp.toLp 2 ω⟫

/-! ### Kernel row distinctness and injectivity -/

/-- For `0 ≤ q < 1`, distinct vertices have distinct unit kernel rows: comparing their ratios at
`u` and `v` yields `1 ≤ q ^ 2 < 1`. -/
theorem unitKernelRow_ne_of_ne {V : Type*} [Fintype V] (H : SimpleGraph V) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℕ) {u v : V} (huv : u ≠ v) :
    unitKernelRow H q R u ≠ unitKernelRow H q R v := by
  intro heq
  have hk (w : V) : 0 < ‖kernelRow H q R w‖ := one_pos.trans_le <| by
    simpa [kernelRow_self] using PiLp.norm_apply_le (kernelRow H q R w) w
  have hku := hk u
  have hkv := hk v
  have hk_le : ∀ a b : V, a ≠ b → kernelRow H q R a b ≤ q := fun a b hab => by
    rw [kernelRow_apply]
    split_ifs with hd
    · have hpos : 1 ≤ H.dist a b := by
        by_contra h
        have h0 : H.dist a b = 0 := by omega
        have hreach : H.Reachable a b :=
          SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) hd)
        exact hab ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr hreach))
      exact (pow_le_pow_of_le_one hq0 hq1.le hpos).trans (by rw [pow_one])
    · exact hq0
  have hu := congrArg (fun x : EuclideanSpace ℝ V => x u) heq
  have hv := congrArg (fun x : EuclideanSpace ℝ V => x v) heq
  simp only [unitKernelRow, PiLp.smul_apply, smul_eq_mul, kernelRow_self, mul_one] at hu hv
  have hvu : ‖kernelRow H q R v‖ = ‖kernelRow H q R u‖ * kernelRow H q R v u := by
    have hmul := congrArg (fun x => x * (‖kernelRow H q R u‖ * ‖kernelRow H q R v‖)) hu
    field_simp [hku.ne', hkv.ne'] at hmul
    linarith
  have huv' : ‖kernelRow H q R u‖ = ‖kernelRow H q R v‖ * kernelRow H q R u v := by
    have hmul := congrArg (fun x => x * (‖kernelRow H q R u‖ * ‖kernelRow H q R v‖)) hv
    field_simp [hku.ne', hkv.ne'] at hmul
    linarith
  have hprod : ‖kernelRow H q R u‖ ≤ ‖kernelRow H q R u‖ * (q * q) := by
    have h1 : ‖kernelRow H q R v‖ ≤ ‖kernelRow H q R u‖ * q := by
      rw [hvu]; exact mul_le_mul_of_nonneg_left (hk_le v u huv.symm) hku.le
    calc ‖kernelRow H q R u‖ = ‖kernelRow H q R v‖ * kernelRow H q R u v := huv'
      _ ≤ (‖kernelRow H q R u‖ * q) * q :=
        mul_le_mul h1 (hk_le u v huv) (kernelRow_nonneg hq0 R u v) (mul_nonneg hku.le hq0)
      _ = ‖kernelRow H q R u‖ * (q * q) := by ring
  have hqq : q * q < 1 := by nlinarith
  nlinarith

/-- For `0 ≤ q < 1`, the Gaussian vertex score `vertexScore H q R ω` is almost surely injective. -/
theorem measureReal_not_injective_vertexScore {n : ℕ} (H : SimpleGraph (Fin n)) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      {ω | ¬Function.Injective (vertexScore H q R ω)} = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (t := ⋃ p : Fin n × Fin n, ⋃ (_ : p.1 ≠ p.2),
    WithLp.toLp 2 ⁻¹' {x | ⟪unitKernelRow H q R p.1 - unitKernelRow H q R p.2, x⟫ = 0})
    (fun ω hω => ?_) (measure_iUnion_null fun p => measure_iUnion_null fun hp =>
      (measurePreserving_toLp_pi_gaussianReal (Fin n)).preimage_null
        (measure_stdGaussian_inner_eq_zero
          (sub_ne_zero.mpr (unitKernelRow_ne_of_ne H hq0 hq1 R hp))))
  obtain ⟨u, v, heq, hne⟩ : ∃ u v, vertexScore H q R ω u = vertexScore H q R ω v ∧ u ≠ v := by
    simpa [Function.Injective] using hω
  refine mem_iUnion₂.mpr ⟨(u, v), hne, ?_⟩
  rw [mem_preimage, mem_ofPred_eq, inner_sub_left, sub_eq_zero]
  exact heq

/-! ### Deterministic grid comparison -/

/-- Any negative-level inner frontier is covered by the next grid inner frontier to its left plus
the corresponding half-open cell `(a, b]`. -/
theorem innerFrontier_subset_grid {n : ℕ} (H : SimpleGraph (Fin n)) (y : Fin n → ℝ)
    {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    innerFrontier H y t ⊆ innerFrontier H y a ∪ cellSet y a b := by
  classical
  intro u hu
  simp only [innerFrontier, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨hut, w, huw, htw⟩ := hu
  by_cases hua : y u ≤ a
  · exact Finset.mem_union_left _ (by
      simp only [innerFrontier, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hua, w, huw, lt_of_le_of_lt hat htw⟩)
  · exact Finset.mem_union_right _ (by
      simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨not_le.mp hua, hut.trans htb⟩)

/-- Any positive-level outer frontier is covered by the next grid outer frontier to its right plus
the corresponding half-open cell `(a, b]`. -/
theorem outerFrontier_subset_grid {n : ℕ} (H : SimpleGraph (Fin n)) (y : Fin n → ℝ)
    {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    outerFrontier H y t ⊆ outerFrontier H y b ∪ cellSet y a b := by
  classical
  intro w hw
  simp only [outerFrontier, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨htw, u, huw, hut⟩ := hw
  by_cases hwb : b < y w
  · exact Finset.mem_union_left _ (by
      simp only [outerFrontier, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hwb, u, huw, hut.trans htb⟩)
  · exact Finset.mem_union_right _ (by
      simp only [cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨lt_of_le_of_lt hat htw, not_lt.mp hwb⟩)

/-! ### Locality and expectation bounds -/

open Classical in
private theorem card_not_disjoint_closedBall_simple {n : ℕ} (H : SimpleGraph (Fin n))
    (hdeg : ∀ v, H.degree v ≤ 3) (R : ℕ) (v : Fin n) :
    (Finset.univ.filter fun w => ¬Disjoint (closedBall H v (R + 1)) (closedBall H w (R + 1))).card
      ≤ 4 ^ (2 * R + 2) := by
  refine (Finset.card_le_card fun w hw => ?_).trans
    (SimpleGraph.card_edist_le_le (fun u => hdeg u) v (2 * (R + 1)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨z, hvz, hwz⟩ := not_disjoint_iff.mp hw
  calc H.edist v w ≤ H.edist v z + H.edist z w := SimpleGraph.edist_triangle
    _ = H.edist v z + H.edist w z := by rw [SimpleGraph.edist_comm (u := z)]
    _ ≤ (R + 1 : ℕ) + (R + 1 : ℕ) := add_le_add hvz hwz
    _ = ((2 * (R + 1) : ℕ) : ℕ∞) := by push_cast; ring

private theorem vertexScore_congr {n : ℕ} {H : SimpleGraph (Fin n)} {q : ℝ} {R : ℕ}
    {v w : Fin n} (hvw : H.edist v w ≤ 1) {ω ω' : Fin n → ℝ}
    (hω : ∀ z ∈ closedBall H v (R + 1), ω z = ω' z) :
    vertexScore H q R ω w = vertexScore H q R ω' w := by
  apply inner_toLp_congr (S := closedBall H v (R + 1)) _ hω
  intro z hz
  refine unitKernelRow_eq_zero_of_lt (not_le.mp fun hle => hz ?_)
  change H.edist v z ≤ ((R + 1 : ℕ) : ℕ∞)
  calc H.edist v z ≤ H.edist v w + H.edist w z := SimpleGraph.edist_triangle
    _ ≤ 1 + (R : ℕ) := add_le_add hvw hle
    _ = ((R + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- The event that vertex `v` lies in the vertex set `S` read off the scores of the sample. -/
private def scoreEvent {n : ℕ} (H : SimpleGraph (Fin n)) (q : ℝ) (R : ℕ)
    (S : (Fin n → ℝ) → Finset (Fin n)) (v : Fin n) : Set (Fin n → ℝ) :=
  {ω | v ∈ S (vertexScore H q R ω)}

open Classical in
/-- **Concentration of score events.** If membership of `v` in `S y` is a measurable condition
that only reads `y` on `v` and its neighbors, then the number of vertices in `S` deviates from its
mean by `ε n` with probability at most `4 ^ (2 R + 2) / (ε ^ 2 n)`. -/
private theorem measureReal_deviation_scoreEvent_le {n : ℕ} (H : SimpleGraph (Fin n))
    (hdeg : ∀ v, H.degree v ≤ 3) (q : ℝ) (R : ℕ) {ε : ℝ} (hε : 0 < ε) (hn : (0 : ℝ) < n)
    (S : (Fin n → ℝ) → Finset (Fin n))
    (hm : ∀ v, MeasurableSet {y : Fin n → ℝ | v ∈ S y})
    (hloc : ∀ v (y y' : Fin n → ℝ), y v = y' v → (∀ w, H.Adj v w → y w = y' w) →
      (v ∈ S y ↔ v ∈ S y')) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real (deviation (scoreEvent H q R S) (ε * n))
      ≤ ((4 ^ (2 * R + 2) : ℕ) : ℝ) / (ε ^ 2 * n) := by
  have hscore : Measurable fun ω v => vertexScore H q R ω v :=
    measurable_pi_iff.mpr fun v => (continuous_const.inner continuous_id).measurable.comp
      (PiLp.continuous_toLp 2 _).measurable
  have hdep (v) : DependsOn (· ∈ scoreEvent H q R S v) (closedBall H v (R + 1)) :=
    fun ω ω' hω => propext <| hloc v _ _ (vertexScore_congr (by simp) hω) fun w hw =>
      vertexScore_congr (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl hw)) hω
  refine (measureReal_deviation_le (fun v => hscore (hm v)) _ hdep
    (card_not_disjoint_closedBall_simple H hdeg R) (by positivity)).trans_eq ?_
  rw [Fintype.card_fin]
  field_simp

/-- Outside the deviation event, the vertex set `S` is smaller than its mean plus the slack. -/
private theorem card_lt_of_notMem_deviation {n : ℕ} {H : SimpleGraph (Fin n)} {q : ℝ} {R : ℕ}
    {S : (Fin n → ℝ) → Finset (Fin n)} {c : ℝ} {ω : Fin n → ℝ}
    (h : ω ∉ deviation (scoreEvent H q R S) c) :
    ((S (vertexScore H q R ω)).card : ℝ) <
      ∑ v, (Measure.pi fun _ : Fin n => gaussianReal 0 1).real (scoreEvent H q R S v) + c := by
  have h' := ncard_lt_of_notMem_deviation h
  rwa [show {v | ω ∈ scoreEvent H q R S v} = ↑(S (vertexScore H q R ω)) from rfl,
    Set.ncard_coe_finset] at h'

/-- A sample event whose image in `EuclideanSpace` lies in `S` has probability at most the
standard Gaussian mass of `S`. -/
private theorem measureReal_pi_le_stdGaussian {n : ℕ} {s : Set (Fin n → ℝ)}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : ∀ ω ∈ s, WithLp.toLp 2 ω ∈ S) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real s ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real S :=
  ENNReal.toReal_mono (measure_ne_top _ _) <|
    (measure_mono (show s ⊆ WithLp.toLp 2 ⁻¹' S from h)).trans
    ((measurePreserving_toLp_pi_gaussianReal (Fin n)).measure_preimage_le S)

/-! ### Neighbor stars -/

section Neighbors

variable {n : ℕ} (H : SimpleGraph (Fin n))

open Classical in
/-- An enumeration of the neighbors of `v` by `Fin (H.degree v)`. -/
private noncomputable def nbrEquiv (v : Fin n) : H.neighborFinset v ≃ Fin (H.degree v) :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (H.card_neighborFinset_eq_degree v))

open Classical in
/-- The neighbors of `v`, indexed by `Fin (H.degree v)`. -/
private noncomputable def nbr (v : Fin n) (i : Fin (H.degree v)) : Fin n :=
  ((nbrEquiv H v).symm i).val

open Classical in
private theorem adj_nbr {v : Fin n} (i : Fin (H.degree v)) : H.Adj v (nbr H v i) :=
  (H.mem_neighborFinset v _).mp (Subtype.property _)

open Classical in
private theorem exists_adj_iff {v : Fin n} {p : Fin n → Prop} :
    (∃ w, H.Adj v w ∧ p w) ↔ ∃ i, p (nbr H v i) :=
  ⟨fun ⟨w, hw, h⟩ => ⟨nbrEquiv H v ⟨w, (H.mem_neighborFinset v w).mpr hw⟩,
    by simpa [nbr] using h⟩, fun ⟨i, h⟩ => ⟨_, adj_nbr H i, h⟩⟩

open Classical in
private theorem forall_adj_iff {v : Fin n} {p : Fin n → Prop} :
    (∀ w, H.Adj v w → p w) ↔ ∀ i, p (nbr H v i) :=
  ⟨fun h i => h _ (adj_nbr H i), fun h w hw => by
    simpa [nbr] using h (nbrEquiv H v ⟨w, (H.mem_neighborFinset v w).mpr hw⟩)⟩

variable {H} {ρ : ℝ} (hρ0 : 0 < ρ) (hρs : ρ ≤ rStar) {r : Fin n → EuclideanSpace ℝ (Fin n)}
  (hr : ∀ v, ‖r v‖ = 1) (hadj : ∀ u w, H.Adj u w → ρ ≤ ⟪r u, r w⟫)
include hρ0 hρs hr hadj

open Classical in
/-- `starFrontier` for the star of `v` in `H`, with unit rows `r` correlated along edges. -/
private theorem measureReal_star_le (hdeg : ∀ v, H.degree v ≤ 3) (v : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      {ω | t ≤ ⟪r v, WithLp.toLp 2 ω⟫ ∧ ∃ w, H.Adj v w ∧ ⟪r w, WithLp.toLp 2 ω⟫ ≤ t} ≤
      kappa ρ :=
  (measureReal_pi_le_stdGaussian fun _ h => by
    simpa only [mem_ofPred_eq, exists_adj_iff H] using h).trans
    (starFrontier hρ0 hρs (hdeg v) (hr v) (fun _ => hr _) (fun i => hadj _ _ (adj_nbr H i)) ht)

open Classical in
/-- `switch_bound` for the star of `v` in `H`, with unit rows `r` correlated along edges. -/
private theorem measureReal_switch_le (hdeg : ∀ v, H.degree v ≤ 3) (v : Fin n) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {ω | ⟪r v, WithLp.toLp 2 ω⟫ ≤ 0 ∧ ∃ w, H.Adj v w ∧ 0 ≤ ⟪r w, WithLp.toLp 2 ω⟫} +
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {ω | 0 ≤ ⟪r v, WithLp.toLp 2 ω⟫ ∧ H.degree v = 3 ∧
          ∀ w, H.Adj v w → ⟪r w, WithLp.toLp 2 ω⟫ ≤ 0} ≤ kappa ρ := by
  refine le_trans (add_le_add (measureReal_pi_le_stdGaussian fun _ h => by
    simpa only [mem_ofPred_eq, exists_adj_iff H] using h) ?_)
    (switch_bound hρ0 hρs (hdeg v) (hr v) (fun _ => hr _) (fun i => hadj _ _ (adj_nbr H i)))
  split_ifs with hd
  · exact measureReal_pi_le_stdGaussian fun _ ⟨h0, _, hall⟩ => ⟨h0, (forall_adj_iff H).mp hall⟩
  · simp [hd]

end Neighbors

/-! ### Expected frontier sizes -/

private theorem measureReal_cell_le {n : ℕ} (H : SimpleGraph (Fin n)) (q : ℝ) (R : ℕ)
    (v : Fin n) (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      (scoreEvent H q R (cellSet · a (a + δ)) v) ≤ δ / √(2 * π) := by
  refine (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)).trans
    (measureReal_window_le (y := -unitKernelRow H q R v) (by simp [norm_unitKernelRow])
      (-(a + δ)) hδ)
  simp only [scoreEvent, cellSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
    inner_neg_left] at h ⊢
  dsimp only [vertexScore] at h
  constructor <;> linarith

section Frontiers

variable {n : ℕ} {H : SimpleGraph (Fin n)} {q : ℝ} {R : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
  (hρs : ρ ≤ rStar)
  (hadj : ∀ u w, H.Adj u w → ρ ≤ ⟪unitKernelRow H q R u, unitKernelRow H q R w⟫)
include hρ0 hρs hadj

open Classical in
private theorem measureReal_innerFrontier_le (hdeg : ∀ v, H.degree v ≤ 3) (v : Fin n) {t : ℝ}
    (ht : t ≤ 0) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      (scoreEvent H q R (innerFrontier H · t) v) ≤ kappa ρ := by
  refine (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)).trans
    (measureReal_star_le hρ0 hρs (r := -unitKernelRow H q R) (by simp [norm_unitKernelRow])
      (by simpa only [Pi.neg_apply, inner_neg_neg] using hadj) hdeg v (neg_nonneg.mpr ht))
  simp only [scoreEvent, innerFrontier, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq, Pi.neg_apply, inner_neg_left] at h ⊢
  dsimp only [vertexScore] at h
  obtain ⟨h1, w, hw, h2⟩ := h
  exact ⟨by linarith, w, hw, by linarith⟩

open Classical in
private theorem measureReal_outerFrontier_le (hdeg : ∀ v, H.degree v ≤ 3) (v : Fin n) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
      (scoreEvent H q R (outerFrontier H · t) v) ≤ kappa ρ := by
  refine (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)).trans
    (measureReal_star_le hρ0 hρs (norm_unitKernelRow q R) hadj hdeg v ht)
  simp only [scoreEvent, outerFrontier, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq] at h ⊢
  obtain ⟨h1, u, hu, h2⟩ := h
  exact ⟨h1.le, u, hu.symm, h2⟩

open Classical in
private theorem measureReal_lowerZero_vertex_le (hdeg : ∀ v, H.degree v ≤ 3) (v : Fin n) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        (scoreEvent H q R (innerFrontier H · 0) v) +
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        (scoreEvent H q R (fun y => (crossFull H y).filter fun x => 0 < y x) v) ≤ kappa ρ := by
  refine le_trans (add_le_add (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _))
    (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)))
    (measureReal_switch_le hρ0 hρs (norm_unitKernelRow q R) hadj hdeg v) <;>
  simp only [scoreEvent, innerFrontier, crossFull, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq] at h ⊢
  · obtain ⟨h1, w, hw, h2⟩ := h
    exact ⟨h1, w, hw, h2.le⟩
  · obtain ⟨⟨h3, hall⟩, hpos⟩ := h
    exact ⟨hpos.le, h3, fun z hz => not_lt.mp fun hlt => hpos.not_ge ((hall z hz).mpr hlt)⟩

open Classical in
private theorem measureReal_upperZero_vertex_le (hdeg : ∀ v, H.degree v ≤ 3) (v : Fin n) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        (scoreEvent H q R (outerFrontier H · 0) v) +
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        (scoreEvent H q R (fun y => (crossFull H y).filter fun x => y x ≤ 0) v) ≤ kappa ρ := by
  refine le_trans (add_le_add (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _))
    (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)))
    (measureReal_switch_le hρ0 hρs (r := -unitKernelRow H q R) (by simp [norm_unitKernelRow])
      (by simpa only [Pi.neg_apply, inner_neg_neg] using hadj) hdeg v) <;>
  simp only [scoreEvent, outerFrontier, crossFull, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ofPred_eq, Pi.neg_apply, inner_neg_left] at h ⊢ <;>
  dsimp only [vertexScore] at h
  · obtain ⟨h1, u, hu, h2⟩ := h
    exact ⟨by linarith, u, hu.symm, by linarith⟩
  · obtain ⟨⟨h3, hall⟩, hle⟩ := h
    exact ⟨by linarith, h3, fun z hz => by linarith [(hall z hz).mp hle]⟩

end Frontiers

/-! ### Simultaneous union bound for one good labeling -/

open Classical in
/-- **A good labeling.** For a simple graph `H` on `Fin n` of maximum degree at most `3`, with
adjacent `unitKernelRow` correlation at least `ρ ∈ (0, rStar]` and `0 ≤ q < 1`, once
`n > (4 * M + 6) * 4 ^ (2 * R + 2) / ε ^ 2`, there exists an injective labeling `y : Fin n → ℝ`
whose negative-level inner frontiers, positive-level outer frontiers, `lowerZero`, and `upperZero`
are all strictly bounded by `switchedBound ρ T ε M * n`. -/
theorem exists_good_labeling {n : ℕ} (H : SimpleGraph (Fin n)) (hdeg : ∀ v, H.degree v ≤ 3)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρs : ρ ≤ rStar)
    (hadj : ∀ u w, H.Adj u w → ρ ≤ ⟪unitKernelRow H q R u, unitKernelRow H q R w⟫)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {M : ℕ} (hM : 0 < M)
    (hlarge : ((4 * M + 6 : ℕ) : ℝ) * ((4 ^ (2 * R + 2) : ℕ) : ℝ) / ε ^ 2 < n) :
    ∃ y : Fin n → ℝ, Function.Injective y ∧
      (∀ t : ℝ, t < 0 → ((innerFrontier H y t).card : ℝ) < switchedBound ρ T ε M * n) ∧
      (∀ t : ℝ, 0 < t → ((outerFrontier H y t).card : ℝ) < switchedBound ρ T ε M * n) ∧
      ((lowerZero H y : ℕ) : ℝ) < switchedBound ρ T ε M * n ∧
      ((upperZero H y : ℕ) : ℝ) < switchedBound ρ T ε M * n := by
  set P := Measure.pi fun _ : Fin n => gaussianReal 0 1
  set δ : ℝ := T / M
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hδpos : 0 < δ := div_pos hT hMpos
  have hMδ : M * δ = T := by simp only [δ]; field_simp
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hlarge
  set c : ℝ := ε * n
  set p : ℝ := ((4 ^ (2 * R + 2) : ℕ) : ℝ) / (ε ^ 2 * n)
  let ev := scoreEvent H q R
  let dev (S : (Fin n → ℝ) → Finset (Fin n)) := deviation (ev S) c
  -- Each tracked vertex set deviates from its mean with probability at most `p`; unfolding the
  -- set discharges the measurability and locality side conditions.
  have hdev (S : (Fin n → ℝ) → Finset (Fin n))
      (hm : ∀ v, MeasurableSet {y : Fin n → ℝ | v ∈ S y} := by
        intro v
        simp only [innerFrontier, outerFrontier, cellSet, crossFull, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact measurableSet_setOfPred.mpr (by fun_prop))
      (hloc : ∀ v (y y' : Fin n → ℝ), y v = y' v → (∀ w, H.Adj v w → y w = y' w) →
        (v ∈ S y ↔ v ∈ S y') := by
        intro v y y' hv hadj
        clear * - hv hadj
        have hadj' (w) (h : H.Adj w v) := hadj w h.symm
        simp only [innerFrontier, outerFrontier, cellSet, crossFull, Finset.mem_filter,
          Finset.mem_univ, true_and, hv] <;> grind -ring -linarith) : P.real (dev S) ≤ p :=
    measureReal_deviation_scoreEvent_le H hdeg q R hε hn0 S hm hloc
  have hU {s t : Set (Fin n → ℝ)} {a b : ℝ} (hs : P.real s ≤ a) (ht : P.real t ≤ b) :
      P.real (s ∪ t) ≤ a + b :=
    (measureReal_union_le s t).trans (add_le_add hs ht)
  -- Track `4 M + 6` vertex sets: the two tails and the four sets making up `lowerZero` and
  -- `upperZero`, and per grid cell on each half-axis a frontier and the cell itself.
  have hconst := hU (hU (hU (hU (hU (hdev fun y => Finset.univ.filter (y · ≤ -T))
    (hdev fun y => Finset.univ.filter (T < y ·))) (hdev (innerFrontier H · 0)))
    (hdev fun y => (crossFull H y).filter (0 < y ·))) (hdev (outerFrontier H · 0)))
    (hdev fun y => (crossFull H y).filter (y · ≤ 0))
  have hsmall : M * (p + p + (p + p)) + (p + p + p + p + p + p) + 0 < 1 := by
    convert mul_div_mul_sq_lt_one hε.ne' hn0 hlarge using 1
    simp only [p]
    field_simp
    push_cast
    ring
  obtain ⟨ω, hgrid, hconst, hinj⟩ := exists_sample_of_grid_bounds
    (fun i (_ : i < M) => hU (hdev (innerFrontier H · (-T + i * δ)))
      (hdev (cellSet · (-T + i * δ) (-T + i * δ + δ))))
    (fun i (_ : i < M) => hU (hdev (outerFrontier H · (i * δ + δ)))
      (hdev (cellSet · (i * δ) (i * δ + δ)))) hconst
    (measureReal_not_injective_vertexScore H hq0 hq1 R).le hsmall
  simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hgrid hconst hinj
  obtain ⟨⟨⟨⟨⟨htLo, htHi⟩, hin0⟩, hcrHi⟩, hout0⟩, hcrLo⟩ := hconst
  -- Outside every deviation event, each tracked set is below its mean plus `ε n`.
  set y : Fin n → ℝ := vertexScore H q R ω
  have hmean {f : Fin n → ℝ} {b : ℝ} (hb : ∀ v, f v ≤ b) : ∑ v, f v ≤ n * b := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ b fun v _ => hb v
  have hmaxL : (1 / T ^ 2 + ε) * n ≤ switchedBound ρ T ε M * n :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le
  have hmaxR : (kappa ρ + δ / √(2 * π) + 2 * ε) * n ≤ switchedBound ρ T ε M * n :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hn0.le
  have tail_le {s : Finset (Fin n)} {S : (Fin n → ℝ) → Finset (Fin n)} (hdevS : ω ∉ dev S)
      (hsS : s ⊆ S y) (habs : ∀ v, ev S v ⊆ {ω' | T ≤ |vertexScore H q R ω' v|}) :
      (s.card : ℝ) < switchedBound ρ T ε M * n := by
    have hc := card_lt_of_notMem_deviation hdevS
    have hm := hmean fun v => (measureReal_mono (habs v) (measure_ne_top _ _)).trans
      (measureReal_le_abs_le (norm_unitKernelRow q R v) hT)
    have : (s.card : ℝ) ≤ (S y).card := by exact_mod_cast Finset.card_le_card hsS
    linarith
  have grid_le {s : Finset (Fin n)} {a : ℝ} {S : (Fin n → ℝ) → Finset (Fin n)}
      (hdevS : ω ∉ dev S) (hdevC : ω ∉ dev (cellSet · a (a + δ)))
      (hS : ∀ v, P.real (ev S v) ≤ kappa ρ) (hsub : s ⊆ S y ∪ cellSet y a (a + δ)) :
      (s.card : ℝ) < switchedBound ρ T ε M * n := by
    have h1 := card_lt_of_notMem_deviation hdevS
    have h2 := card_lt_of_notMem_deviation hdevC
    have := hmean hS
    have := hmean fun v => measureReal_cell_le H q R v a hδpos.le
    have : (s.card : ℝ) ≤ (S y).card + (cellSet y a (a + δ)).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  have zero_le {S₁ S₂ : (Fin n → ℝ) → Finset (Fin n)} (hd₁ : ω ∉ dev S₁) (hd₂ : ω ∉ dev S₂)
      (hpt : ∀ v, P.real (ev S₁ v) + P.real (ev S₂ v) ≤ kappa ρ) :
      (((S₁ y).card + (S₂ y).card : ℕ) : ℝ) < switchedBound ρ T ε M * n := by
    have h1 := card_lt_of_notMem_deviation hd₁
    have h2 := card_lt_of_notMem_deviation hd₂
    have hsum : ∑ v, P.real (ev S₁ v) + ∑ v, P.real (ev S₂ v) ≤ n * kappa ρ := by
      rw [← Finset.sum_add_distrib]; exact hmean hpt
    have : 0 ≤ δ / √(2 * π) * n := by positivity
    push_cast
    linarith
  refine ⟨y, hinj, fun t ht => ?_, fun t ht => ?_,
    (zero_le hin0 hcrHi (measureReal_lowerZero_vertex_le hρ0 hρs hadj hdeg) :),
    (zero_le hout0 hcrLo (measureReal_upperZero_vertex_le hρ0 hρs hadj hdeg) :)⟩
  · by_cases htT : t ≤ -T
    · refine tail_le htLo (fun v hv => ?_) fun v ω' h => ?_
      · simp only [innerFrontier, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hv.1.trans htT
      · simp only [ev, scoreEvent, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ofPred_eq] at h ⊢
        rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨i, hi, hlo, hhi⟩ := exists_grid_index (M := M) hδpos (not_le.mp htT).le (by linarith)
    have hi' := mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ M by exact_mod_cast hi) hδpos.le
    exact grid_le (hgrid i hi).1.1 (hgrid i hi).1.2
      (fun v => measureReal_innerFrontier_le hρ0 hρs hadj hdeg v (by linarith))
      (innerFrontier_subset_grid H y hlo (by linarith))
  · by_cases htT : T ≤ t
    · refine tail_le htHi (fun v hv => ?_) fun v ω' h => ?_
      · simp only [outerFrontier, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact htT.trans_lt hv.1
      · simp only [ev, scoreEvent, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_ofPred_eq] at h ⊢
        exact h.le.trans (le_abs_self _)
    obtain ⟨i, hi, hlo, hhi⟩ := exists_grid_index (a := 0) (M := M) hδpos ht.le (by linarith)
    rw [zero_add] at hlo hhi
    exact grid_le (hgrid i hi).2.1 (hgrid i hi).2.2
      (fun v => measureReal_outerFrontier_le hρ0 hρs hadj hdeg v (by positivity))
      (outerFrontier_subset_grid H y hlo (by linarith))

end Cslib.Circuits.Frontier.Switched
