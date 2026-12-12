/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.Straddle
import CslibFrontier.Tactic.LinarithCast

/-!
# One sample controls every frontier of the median layout

Let `G` be a loopless multigraph on `h` vertices in which every vertex has three edges, so that
it has `3h/2` edges. Score its edges by a Gaussian sample and lay out its vertices by the medians
of their scores (`Cslib.Circuits.Frontier.Multigraph.exists_width_le_of_edgeScore`), with the grid
`-T, -T + δ, ..., T` of `M` windows of width `δ = 2T / M`. Four families of counts control the
frontiers: the vertices straddling each grid threshold, the edges scoring in each window, and the
edges scoring in each tail.

Each count is a sum of indicators of local events, which concentrates by the second-moment bound
(`Cslib.Circuits.Frontier.Gaussian.measureReal_deviation_le`): it deviates from its mean by
`ε h` with probability `O(1 / (ε ^ 2 h))`. For any loopless multigraph of maximum degree at most
three and any local unit edge vectors `vec`, a union bound over the grid cost deviations, window
counts, and both tails leaves a single sample controlling all of them simultaneously
(`Cslib.Circuits.Frontier.Gaussian.exists_vecScore_grid_sample`). The means are at most `μ h`
straddling vertices at each threshold, `(3h/2) δ / √(2π)` edges in each window and `(3h/2) / T ^ 2`
edges in each tail, so the width is at most `h · cubicBoundOfMean μ T ε M`
(`Cslib.Circuits.Frontier.Gaussian.exists_good_sample_of_mean`), and with the straddling bound,
`h · cubicBound ρ₀ T ε M` (`Cslib.Circuits.Frontier.Gaussian.exists_good_sample`).

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.vecScore`: Gaussian edge score for arbitrary edge vectors.
* `Cslib.Circuits.Frontier.Gaussian.edgeScoreEvent`: an event about the score of one edge.
* `Cslib.Circuits.Frontier.Gaussian.cubicBound`,
  `Cslib.Circuits.Frontier.Gaussian.cubicBoundOfMean`: the width per vertex of the median layout
  of a good sample.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.exists_vecScore_grid_sample`: simultaneous grid-window and
  tail concentration for local unit edge vectors alongside any bounded family of grid cost
  deviations.
* `Cslib.Circuits.Frontier.Gaussian.exists_good_sample_of_mean`,
  `Cslib.Circuits.Frontier.Gaussian.exists_good_sample`: a good sample.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

open SimpleGraph (closedBall)

namespace Cslib.Circuits.Frontier.Gaussian

/-- The width per vertex of the median layout of a good sample, when the expected number of
vertices straddling any threshold is at most `μ` per vertex: the tails beyond `T`, the windows of
width `2T / M`, and deviations `ε` per vertex. -/
noncomputable def cubicBoundOfMean (μ T ε : ℝ) (M : ℕ) : ℝ :=
  max (9 / (2 * T ^ 2) + 3 * ε) (μ + 9 / 2 * (2 * T / M) / √(2 * π) + 4 * ε)

/-- The width per vertex of the median layout of a good sample, when adjacent kernel rows have
inner product at least `ρ₀`. -/
noncomputable def cubicBound (ρ₀ T ε : ℝ) (M : ℕ) : ℝ :=
  cubicBoundOfMean (straddleBound ρ₀) T ε M

variable {V E : Type*} [Fintype V] (G : Multigraph V E)

/-- Gaussian edge score attached to an edge-vector family `vec : E → EuclideanSpace ℝ V`. -/
noncomputable def vecScore (vec : E → EuclideanSpace ℝ V) (ω : V → ℝ) (e : E) : ℝ :=
  ⟪vec e, WithLp.toLp 2 ω⟫

/-- The event that the score of `e` satisfies `p`. -/
def edgeScoreEvent (q : ℝ) (R : ℕ) (p : ℝ → Prop) (e : E) : Set (V → ℝ) :=
  {ω | p (edgeScore G q R ω e)}

variable {G} {q : ℝ} {R : ℕ}

/-- The Gaussian score `vecScore vec · e` is a measurable function of the sample. -/
theorem measurable_vecScore (vec : E → EuclideanSpace ℝ V) (e : E) :
    Measurable fun ω => vecScore vec ω e := by
  unfold vecScore
  fun_prop

/-- An event about the score of `e` depends only on the coordinates of the sample in the closed
ball of radius `R + 1` around the source of `e`. -/
theorem dependsOn_edgeScoreEvent (q : ℝ) (R : ℕ) (p : ℝ → Prop) (e : E) :
    DependsOn (· ∈ edgeScoreEvent G q R p e) (closedBall G.toSimpleGraph (G.src e) (R + 1)) := by
  intro ω ω' hω
  simp only [edgeScoreEvent, mem_ofPred_eq, edgeScore_congr (Or.inl rfl) hω]

/-- The handshake lemma for a loopless multigraph whose vertices have three edges:
`|E| = 3 |V| / 2`. -/
theorem card_edges_eq [Fintype E] (hloop : G.Loopless)
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) :
    (Fintype.card E : ℝ) = 3 / 2 * Fintype.card V := by
  have hsum := G.sum_ncard_incidenceSet hloop
  simp only [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have : ((Fintype.card V * 3 : ℕ) : ℝ) = ((2 * Nat.card E : ℕ) : ℝ) := by exact_mod_cast hsum
  rw [← Nat.card_eq_fintype_card (α := E)]
  cast_linarith

/-- For a loopless multigraph of maximum degree at most three and local unit edge vectors `vec`
vanishing outside `closedBall G.toSimpleGraph (G.src e) (R + 1)`, when
`|V| > ((C + 3 / 2) * K + 3) * vertexOverlap 3 R / ε ^ 2` and each grid cost-deviation event has
probability at most `C * |V| * vertexOverlap 3 R / (ε * |V|) ^ 2`, some Gaussian sample avoids
every `costDev i` and keeps every grid window edge count and both tail edge counts (`< -T` and
`≥ T`) below their Gaussian upper bounds plus `ε * |V|`. -/
theorem exists_vecScore_grid_sample [Finite E] (hloop : G.Loopless) (hdeg : G.MaxDegreeLE 3)
    {vec : E → EuclideanSpace ℝ V} {R : ℕ} (hunit : ∀ e, ‖vec e‖ = 1)
    (hsupp : ∀ {e : E} {z : V}, z ∉ closedBall G.toSimpleGraph (G.src e) (R + 1) → vec e z = 0)
    {T ε C : ℝ} {K : ℕ} (hT : 0 < T) (hε : 0 < ε) (hC : 0 ≤ C)
    {costDev : ℕ → Set (V → ℝ)}
    (large : ((C + 3 / 2) * K + 3) * (vertexOverlap 3 R : ℝ) / ε ^ 2 < Fintype.card V)
    (hCost : ∀ i < K, (Measure.pi fun _ : V => gaussianReal 0 1).real (costDev i) ≤
      C * Fintype.card V * (vertexOverlap 3 R : ℝ) / (ε * Fintype.card V) ^ 2) :
    let δ := 2 * T / K
    let n : ℝ := Fintype.card V
    ∃ ω, (∀ i < K, ω ∉ costDev i ∧
      ({e | -T + i * δ ≤ vecScore vec ω e ∧ vecScore vec ω e < -T + i * δ + δ}.ncard : ℝ) <
        3 / 2 * n * (δ / √(2 * π)) + ε * n) ∧
      ({e | vecScore vec ω e < -T}.ncard : ℝ) < 3 / 2 * n * (1 / T ^ 2) + ε * n ∧
      ({e | T ≤ vecScore vec ω e}.ncard : ℝ) < 3 / 2 * n * (1 / T ^ 2) + ε * n := by
  have := Fintype.ofFinite E
  let n : ℝ := Fintype.card V
  let D : ℝ := vertexOverlap 3 R
  let δ := 2 * T / K
  have hn : 0 < n := lt_of_le_of_lt (by positivity) large
  have hc : 0 < ε * n := mul_pos hε hn
  have hE : (Fintype.card E : ℝ) ≤ 3 / 2 * n := by
    have hsum := G.sum_ncard_incidenceSet hloop
    have hle : ∑ v : V, (G.incidenceSet v).ncard ≤ Fintype.card V * 3 := by
      refine (Finset.sum_le_sum fun v _ => hdeg v).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : (2 * Nat.card E : ℝ) ≤ (Fintype.card V * 3 : ℕ) := by exact_mod_cast hsum ▸ hle
    rw [Nat.card_eq_fintype_card] at h2
    dsimp [n]
    cast_linarith
  let P := Measure.pi fun _ : V => gaussianReal 0 1
  let ev (p : ℝ → Prop) (e : E) : Set (V → ℝ) := {ω | p (vecScore vec ω e)}
  have hEdge {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
      P.real (deviation (ev p) (ε * n)) ≤ 3 / 2 * n * D / (ε * n) ^ 2 := by
    have hdev : P.real (deviation (ev p) (ε * n)) ≤ Fintype.card E * D / (ε * n) ^ 2 :=
      measureReal_deviation_le (A := ev p) (fun e => measurable_vecScore vec e hp)
        (fun e => closedBall G.toSimpleGraph (G.src e) (R + 1))
        (fun e ω ω' hω => congrArg p (inner_toLp_congr (fun _ hz => hsupp hz) hω))
        (fun e => card_not_disjoint_closedBall_src_le hdeg R e) hc
    exact hdev.trans (by gcongr)
  have hsmall : K * (C * n * D / (ε * n) ^ 2 + 3 / 2 * n * D / (ε * n) ^ 2) +
      3 / 2 * n * D / (ε * n) ^ 2 + 3 / 2 * n * D / (ε * n) ^ 2 < 1 := by
    convert mul_div_mul_sq_lt_one hε.ne' hn large using 1
    ring
  obtain ⟨ω, hmid, hlo, hhi⟩ := exists_sample_of_grid_bounds hCost
    (fun i _ => hEdge (p := fun x => -T + i * δ ≤ x ∧ x < -T + i * δ + δ) measurableSet_Ico)
    (hEdge (p := (· < -T)) measurableSet_Iio)
    (hEdge (p := (T ≤ ·)) measurableSet_Ici) hsmall
  have count_lt {p : ℝ → Prop} {b : ℝ} (hb : 0 ≤ b)
      (hmean : ∀ e, P.real (ev p e) ≤ b)
      (hdev : ω ∉ deviation (ev p) (ε * n)) :
      ({e | p (vecScore vec ω e)}.ncard : ℝ) < 3 / 2 * n * b + ε * n := by
    have hcount := ncard_lt_of_notMem_deviation hdev
    rw [show {e | ω ∈ ev p e} = {e | p (vecScore vec ω e)} from rfl] at hcount
    have hsum : ∑ e : E, P.real (ev p e) ≤ 3 / 2 * n * b := by
      calc ∑ e : E, P.real (ev p e)
          ≤ (Fintype.card E : ℝ) * b :=
            (Finset.sum_le_sum fun e _ => hmean e).trans_eq (by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        _ ≤ 3 / 2 * n * b := mul_le_mul_of_nonneg_right hE hb
    exact hcount.trans_le (add_le_add hsum le_rfl)
  have tail (p : ℝ → Prop) (hp : ∀ x, p x → T ≤ |x|) (hdev : ω ∉ deviation (ev p) (ε * n)) :
      ({e | p (vecScore vec ω e)}.ncard : ℝ) < 3 / 2 * n * (1 / T ^ 2) + ε * n :=
    count_lt (b := 1 / T ^ 2) (by positivity)
      (fun e => (measureReal_mono (μ := P) fun _ hω => hp _ hω).trans
        (measureReal_le_abs_le (hunit e) hT)) hdev
  have hδ : 0 ≤ δ := by positivity
  refine ⟨ω, fun i hi => ⟨(hmid i hi).1, ?_⟩,
    tail (· < -T) (fun x hx => by rw [abs_of_neg (by linarith)]; linarith) hlo,
    tail (T ≤ ·) (fun x hx => hx.trans (le_abs_self x)) hhi⟩
  exact count_lt (p := fun x => -T + i * δ ≤ x ∧ x < -T + i * δ + δ) (b := δ / √(2 * π))
    (by positivity) (fun e => measureReal_window_le (hunit e) (-T + i * δ) hδ) (hmid i hi).2

/-- **A good sample, from the mean of the straddling counts.** Let `G` be a loopless multigraph
whose vertices have three edges, let adjacent kernel rows have inner product above `-1`, and let
every threshold be straddled by at most `μ |V|` vertices in expectation. If `G` has more than
`(3 M + 3) vertexOverlap 3 R / ε ^ 2` vertices, some Gaussian sample gives a median layout of
width at most `|V| · cubicBoundOfMean μ T ε M`. -/
theorem exists_good_sample_of_mean [Finite E] (hloop : G.Loopless)
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (hq : 0 ≤ q) (R : ℕ) {ρ₀ : ℝ} (hρ₀ : -1 < ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {M : ℕ} (hM : 0 < M) (large : (3 * M + 3) * (vertexOverlap 3 R : ℝ) / ε ^ 2 < Nat.card V)
    {μ : ℝ} (hmean : ∀ t, ∑ v, (Measure.pi fun _ : V => gaussianReal 0 1).real
      (straddleEvent G q R t v) ≤ Nat.card V * μ) :
    ∃ σ : Layout V, (G.width σ : ℝ) ≤ Nat.card V * cubicBoundOfMean μ T ε M := by
  classical
  set h : ℝ := ((Nat.card V : ℕ) : ℝ) with hh
  set δ : ℝ := 2 * T / M with hδ
  set c : ℝ := ε * h with hc
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hδpos : 0 < δ := by positivity
  have hhpos : 0 < h := lt_of_le_of_lt (by positivity) large
  have hdeg : G.MaxDegreeLE 3 := fun v => (h3 v).le
  have hlarge : ((1 + 3 / 2) * M + 3) * (vertexOverlap 3 R : ℝ) / ε ^ 2 < Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt (by gcongr; linarith) large
  obtain ⟨ω, hmid, hlow, hhigh⟩ := exists_vecScore_grid_sample hloop hdeg
    (norm_edgeVector hloop hdeg hq hρ₀ hρ) (fun hz => edgeVector_apply_eq_zero (Or.inl rfl) hz)
    hT hε zero_le_one (K := M)
    (costDev := fun i => deviation (straddleEvent G q R (-T + i * δ)) (ε * Fintype.card V))
    hlarge fun i _ => by
      simpa only [one_mul] using measureReal_deviation_le
        (fun v => measurableSet_straddleEvent q R _ v)
        (fun v => closedBall G.toSimpleGraph v (R + 1))
        (fun v => dependsOn_straddleEvent q R _ v)
        (fun v => card_not_disjoint_closedBall_le hdeg (by norm_num) R v)
        (mul_pos hε (by rwa [← Nat.card_eq_fintype_card]))
  rw [← Nat.card_eq_fintype_card] at hmid hlow hhigh
  set B := h * cubicBoundOfMean μ T ε M
  have hB1 : h * (9 / (2 * T ^ 2) + 3 * ε) ≤ B :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hhpos.le
  have hB2 : h * (μ + 9 / 2 * δ / √(2 * π) + 4 * ε) ≤ B :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hhpos.le
  have htail_eq : 3 * (3 / 2 * h * (1 / T ^ 2) + ε * h) = h * (9 / (2 * T ^ 2) + 3 * ε) := by
    ring
  have hlo' : ({e | edgeScore G q R ω e < -T}.ncard : ℝ) < 3 / 2 * h * (1 / T ^ 2) + ε * h := hlow
  have hhi' : ({e | T ≤ edgeScore G q R ω e}.ncard : ℝ) < 3 / 2 * h * (1 / T ^ 2) + ε * h := hhigh
  refine Multigraph.exists_width_le_of_edgeScore h3 (edgeScore G q R ω) hδpos M
    (a := -T) (B := B) (by linarith)
    (by rw [show -T + M * δ = T by rw [hδ]; field_simp; ring]; linarith) fun i hi => ?_
  rw [show -T + ((i : ℝ) + 1) * δ = -T + i * δ + δ by ring]
  have hS : ({v | G.EdgeStraddles (edgeScore G q R ω) (-T + i * δ) v}.ncard : ℝ) < h * μ + c :=
    (ncard_lt_of_notMem_deviation (hmid i hi).1).trans_le (add_le_add (hmean (-T + i * δ)) le_rfl)
  have hW : ({e | -T + i * δ ≤ edgeScore G q R ω e ∧
      edgeScore G q R ω e < -T + i * δ + δ}.ncard : ℝ) <
      3 / 2 * h * (δ / √(2 * π)) + ε * h := (hmid i hi).2
  have hwin_eq : (h * μ + c) + 3 * (3 / 2 * h * (δ / √(2 * π)) + ε * h) =
      h * (μ + 9 / 2 * δ / √(2 * π) + 4 * ε) := by rw [hc]; ring
  linarith

omit [Fintype V] in
/-- **A good sample.** Let `G` be a loopless multigraph whose vertices have three edges, and let
adjacent kernel rows have inner product at least `ρ₀ ≥ 0`. If `G` has more than
`(3 M + 3) vertexOverlap 3 R / ε ^ 2` vertices, some Gaussian sample gives a median layout of
width at most `|V| · cubicBound ρ₀ T ε M`. -/
theorem exists_good_sample [Finite V] [Finite E] (hloop : G.Loopless)
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (hq : 0 ≤ q) (R : ℕ) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {M : ℕ} (hM : 0 < M) (large : (3 * M + 3) * (vertexOverlap 3 R : ℝ) / ε ^ 2 < Nat.card V) :
    ∃ σ : Layout V, (G.width σ : ℝ) ≤ Nat.card V * cubicBound ρ₀ T ε M := by
  have := Fintype.ofFinite V
  refine exists_good_sample_of_mean hloop h3 hq R (by linarith) hρ hT hε hM large fun t => ?_
  refine (Finset.sum_le_sum fun v _ =>
    measureReal_straddleEvent_le hloop h3 hq hρ₀ hρ t v).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end Cslib.Circuits.Frontier.Gaussian
