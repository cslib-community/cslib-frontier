/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Coefficient
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.DepthOne
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Subtree
import Mathlib.Tactic.Positivity

/-!
# Carving-width and branchwidth of cubic multigraphs below Gaspers' `c₃`

Every linear layout of a cubic multigraph `G` is a caterpillar carving decomposition, so
`G.carvingWidth ≤ G.cutwidth` (assuming `|V| ≥ 2`). Whereas any linear layout must sweep across the
balanced cut on a path—forcing Gaspers' switched Gaussian layout to pay
`c₃ = (3 / (4π)) arccos (5 / 6) ≈ 0.139822` per vertex—a binary carving tree can place its top split
*away* from the median (`t₀ < 0`) and bisect the two resulting subgraphs independently along
distinct tree branches.

1. **Level-zero off-median cut and greedy `1`-vertex flips** (`Carving.LevelZero`). At a single
   threshold `t₀ ∈ [-3 / 10, 0]`, define `A₀ = {v | 2 ≤ #{e ∈ inc(v) | score e < t₀}}` and
   `R₀ = A₀ᶜ`. Without any grid windows, charging low cross-edges outside `A₀` and high cross-edges
   inside `A₀` gives `|G.edgeCut A₀| ≤ #{v | G.EdgeStraddles score t₀ v}`
   (`≤ (exp (-t₀^2 / 2) p + o(1)) |V|`), while the exact half-edge identity
   `2 E_{< t₀} + k₂ = 3 |A₀| + k₁` cancels the off-median vertex excess in the Lyapunov potential
   `Φ_p(S) = p |S| + (1 / 2 - p) |G.edgeCut S|`, bounding both `Φ_p(A₀)` and `Φ_p(R₀)` by
   `(carvingAt t₀ + o(1)) |V|`. Greedy `1`-vertex flips eliminate all vertices with `≥ 2` cut edges
   on their side while decreasing both `|G.edgeCut A|` and `Φ_p` on both sides, leaving `A*` and
   `R*` whose induced subgraphs have minimum degree at least `2`.
2. **Depth-one `CappedCompression` symmetric bisection** (`Carving.DepthOne`). On each
   `X ∈ {A*, R*}`, compress `H = G.induce X` with vertex weights `w(x) = 1 + |inc_G(x) ∩ ∂X| ≤ 2`
   and weight cap `M`. By `CappedCompression.card_deg_three_add_le_of_two_le_deg`,
   `#Q₃ ≤ |X| - |∂X| + O(|V| / M)`. A symmetric (`t = 0`) Gaussian cut on `Q₃` paired with
   independent fair signs on low-degree blocks puts every block on each side with probability
   `1 / 2`, concentrating via `WeightedSecondMoment` to bisect `X = X₁ ⊔ X₂` with
   `|X_i| ≤ 0.46 |V|` and `|G.edgeCut X_i| ≤ Φ_p(X) + o(|V|) ≤ (carvingAt t₀ + o(1)) |V|`.
3. **Depths two through five and leaf peeling** (`Carving.Subtree`). Four rounds of symmetric
   (`t = 0`) Gaussian bisections on `G` halve piece sizes below `0.03 |V|` while keeping every cut
   below `(carvingAt t₀ + o(1)) |V|`, after which `BinTree.ofSet` peels individual vertices with
   cuts at most `3 · 0.03 |V| < carvingAt t₀ · |V|`. Combining with
   `Multigraph.branchwidth_le_carvingWidth` yields
   `G.branchwidth ≤ G.carvingWidth ≤ (carvingCoefficient + ξ) |V| ≤ (0.137432 + ξ) |V|`.

## Main results

* `Cslib.Circuits.Frontier.Carving.exists_carvingWidth_le_carvingAt`: parametric carving-width bound
  `(carvingAt t₀ + ξ) |V|` for `t₀ ∈ [-3 / 10, 0]`.
* `Cslib.Circuits.Frontier.Carving.exists_carvingWidth_le_carvingCoefficient`: asymptotic
  carving-width bound `(carvingCoefficient + ξ) |V|` on loopless cubic multigraphs.
* `Cslib.Circuits.Frontier.Carving.exists_carvingWidth_le_137432`: explicit rational carving-width
  bound `(137432 / 1000000 + ξ) |V|`.
* `Cslib.Circuits.Frontier.Carving.exists_branchwidth_le_carvingCoefficient`,
  `Cslib.Circuits.Frontier.Carving.exists_branchwidth_le_137432`: corresponding branchwidth bounds.

## Implementation notes

This top-level module publicly imports only `Carving.Coefficient` and `Carving.Decompositions`,
keeping the proof stages in `Carving.LevelZero`, `Carving.DepthOne`, and `Carving.Subtree` as
private imports so downstream clients of the headline theorems pay minimal transitive import cost.
-/

public section

open Real Set

namespace Cslib.Circuits.Frontier.Carving

open Cslib.Circuits.Frontier.Gaussian Cslib.Circuits.Frontier.Multigraph

/-- Choose correlation parameters `(q, R, ρ₀)` with `straddleBound ρ₀ ≤ gaussianCoefficient + δ`. -/
private theorem exists_straddle_params {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℝ) (R : ℕ) (ρ₀ : ℝ), 0 ≤ q ∧ 0 ≤ ρ₀ ∧
      ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R ∧
      straddleBound ρ₀ ≤ gaussianCoefficient + δ := by
  set g : ℝ := 2 * √2 / 3 with hg
  have hsqrt_lo : (7 : ℝ) / 5 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp
    ((continuous_arccos.comp (by fun_prop : Continuous fun ρ : ℝ => (1 + 3 * ρ) / 4)
      ).continuousAt (x := g)) (2 * π * δ / 3) (by positivity)
  set ρ₀ := g - min η (1 / 4) / 2 with hρ₀
  have hmin : 0 < min η (1 / 4) := lt_min hη (by norm_num)
  have hρ₀g : ρ₀ < g := by linarith
  have hρ₀_nonneg : 0 ≤ ρ₀ := by
    rw [hρ₀, hg]
    linarith [min_le_right η (1 / 4)]
  have h3 : vertexCorrelation 3 = g := by norm_num [vertexCorrelation, hg]
  obtain ⟨q, R, hq, hρ⟩ := exists_decay_radius_degree (by norm_num : 2 ≤ 3) (ρ := ρ₀)
    (h3.symm ▸ hρ₀g)
  norm_num at hρ
  refine ⟨q, R, ρ₀, hq, hρ₀_nonneg, hρ, ?_⟩
  have hdist : dist ρ₀ g < η := by
    rw [Real.dist_eq, hρ₀, abs_of_neg (by linarith)]
    linarith [min_le_left η (1 / 4)]
  have hc := (le_abs_self _).trans (hcont hdist).le
  simp only [Function.comp_apply] at hc
  rw [straddleBound, gaussianCoefficient_eq, ← hg, straddleBound]
  have hpi := pi_pos
  calc 3 / (2 * π) * arccos ((1 + 3 * ρ₀) / 4)
      ≤ 3 / (2 * π) * (arccos ((1 + 3 * g) / 4) + 2 * π * δ / 3) := by
        gcongr
        linarith only [hc]
    _ = 3 / (2 * π) * arccos ((1 + 3 * g) / 4) + δ := by field_simp

/-! ### Main carving-width and branchwidth theorems -/

/-- **Parametric carving-width bound.** For every threshold `t₀ ∈ [-3 / 10, 0]` and every `ξ > 0`,
all sufficiently large finite loopless cubic multigraphs `G` satisfy
`(G.carvingWidth : ℝ) ≤ (carvingAt t₀ + ξ) * Nat.card V`. -/
theorem exists_carvingWidth_le_carvingAt {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-3 / 10 : ℝ) 0) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (V E : Type*) [Finite V] [Finite E] (G : Multigraph V E), G.Loopless →
      (∀ v, (G.incidenceSet v).ncard = 3) → N₀ < Nat.card V →
        (G.carvingWidth : ℝ) ≤ (carvingAt t₀ + ξ) * Nat.card V := by
  -- Choose correlation, compression-cap, and concentration parameters for all levels.
  set δ := min ξ (1 / 1000)
  have hδ : 0 < δ := lt_min hξ (by norm_num)
  have hδ_le_ξ : δ ≤ ξ := min_le_left _ _
  have hδ_small : δ ≤ 1 / 1000 := min_le_right _ _
  obtain ⟨q₁, R₁, ρ₁, hq₁, hρ₁, hcorr₁, hstrad₁⟩ :=
    exists_straddle_params (by positivity : 0 < δ / 8)
  have hgap2 : 0 < 3 / 20 - gaussianCoefficient :=
    sub_pos.mpr gaussianCoefficient_lt_three_twentieths
  obtain ⟨q₂, R₂, ρ₂, hq₂, hρ₂, hcorr₂, hstrad₂⟩ := exists_straddle_params hgap2
  have hstrad₂' : straddleBound ρ₂ ≤ 3 / 20 := by linarith
  set M₁ : ℕ := ⌈768 / δ⌉₊ + 2
  have hM₁_2 : 2 ≤ M₁ := Nat.le_add_left 2 _
  have hM₁_real : 768 / δ ≤ (M₁ : ℝ) :=
    (Nat.le_ceil (768 / δ)).trans (Nat.cast_le.mpr (Nat.le_add_right _ 2))
  set η₁ := min (δ / 16) (1 / 1000)
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by norm_num)
  have hη₁_δ : η₁ ≤ δ / 16 := min_le_left _ _
  have hη₁_1000 : η₁ ≤ 1 / 1000 := min_le_right _ _
  set N_raw : ℝ :=
    max (3 * (vertexOverlap 3 R₁ : ℝ) / (δ / 16) ^ 2)
      (max (4 * (M₁ : ℝ) ^ 2 * (vertexOverlap 3 R₁ : ℝ) / η₁ ^ 2)
        (5 * (vertexOverlap 3 (R₂ + 1) : ℝ) / (1 / 10000) ^ 2))
  refine ⟨⌈N_raw⌉₊ + 1, fun V E _ _ G hloop h3 hN => ?_⟩
  have hN_gt : N_raw < Nat.card V :=
    (Nat.le_ceil N_raw).trans_lt (by exact_mod_cast (Nat.lt_of_succ_lt hN))
  have hlarge0 : 3 * (vertexOverlap 3 R₁ : ℝ) / (δ / 16) ^ 2 < Nat.card V :=
    (le_max_left _ _).trans_lt hN_gt
  have hlarge1 : 4 * (M₁ : ℝ) ^ 2 * (vertexOverlap 3 R₁ : ℝ) / η₁ ^ 2 < Nat.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN_gt
  have hlarge2 : 5 * (vertexOverlap 3 (R₂ + 1) : ℝ) / (1 / 10000) ^ 2 < Nat.card V :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN_gt
  have hV_nonempty : Nonempty V := Finite.card_pos_iff.mp (by omega)
  set β := carvingAt t₀ + δ
  have hβ_ge : 134 / 1000 ≤ β := by linarith [carvingAt_ge_134_of_mem_Icc ht₀]
  -- Step 1: Level-zero off-median cut + greedy flips.
  obtain ⟨A, Rset, hAR⟩ :=
    exists_levelZero_partition hloop h3 ht₀ hδ hδ_small hq₁ hρ₁ hcorr₁ hstrad₁ hlarge0
  -- Step 2: Build a bounded binary partition tree on each half `X ∈ {A, Rset}`.
  have build_half (X : Set V) (hX_sz : (X.ncard : ℝ) ≤ 43 / 50 * Nat.card V)
      (hX_cut : ((G.edgeCut X).ncard : ℝ) ≤ β * Nat.card V)
      (hLX : lyap gaussianCoefficient G X ≤ (carvingAt t₀ + δ / 4) * Nat.card V)
      (hminX : ∀ v ∈ X, (G.incidenceSet v ∩ G.edgeCut X).ncard ≤ 1) :
      ∃ o : Option (BinTree V), HasBoundedBinTree G (β * Nat.card V) X o := by
    obtain ⟨X₁, X₂, hbis⟩ :=
      bisect_compressed_zero hloop h3 hq₁ hρ₁ hcorr₁ hδ hstrad₁ hM₁_2 hM₁_real hη₁ hη₁_δ
        hlarge1 X hminX
    have hh_pos : (0 : ℝ) < Nat.card V := by exact_mod_cast (by omega : 0 < Nat.card V)
    have hη_mul : η₁ * (Nat.card V : ℝ) ≤ 1 / 1000 * Nat.card V :=
      mul_le_mul_of_nonneg_right hη₁_1000 hh_pos.le
    have hδN : 0 ≤ δ * (Nat.card V : ℝ) := mul_nonneg hδ.le hh_pos.le
    have hβ_eq : β * (Nat.card V : ℝ) = carvingAt t₀ * Nat.card V + δ * Nat.card V :=
      add_mul (carvingAt t₀) δ (Nat.card V)
    obtain ⟨o₁, ho₁⟩ := exists_binTree_of_subset hloop h3 hq₂ hρ₂ hcorr₂ hstrad₂' hlarge2 hβ_ge
      (Y := X₁) (by linarith only [hbis.left_card_le, hX_sz, hη_mul])
      (by linarith only [hbis.left_edgeCut_le, hLX, hδN, hβ_eq])
    obtain ⟨o₂, ho₂⟩ := exists_binTree_of_subset hloop h3 hq₂ hρ₂ hcorr₂ hstrad₂' hlarge2 hβ_ge
      (Y := X₂) (by linarith only [hbis.right_card_le, hX_sz, hη_mul])
      (by linarith only [hbis.right_edgeCut_le, hLX, hδN, hβ_eq])
    exact ⟨BinTree.joinOpt o₁ o₂,
      joinOpt_isPartition_cut hbis.disjoint hbis.union_eq hX_cut ho₁ ho₂⟩
  -- Step 3: Join the two halves and convert the binary partition tree to a carving-width bound.
  obtain ⟨oA, hoA⟩ := build_half A hAR.left_card_le hAR.edgeCut_left_le hAR.lyap_left_le
    hAR.left_cut_deg_le_one
  obtain ⟨oR, hoR⟩ := build_half Rset hAR.right_card_le hAR.edgeCut_right_le hAR.lyap_right_le
    hAR.right_cut_deg_le_one
  have hcut_univ : ((G.edgeCut Set.univ).ncard : ℝ) ≤ β * Nat.card V := by
    simp only [Multigraph.edgeCut_univ, ncard_empty, Nat.cast_zero]
    positivity
  have htop_spec := joinOpt_isPartition_cut hAR.disjoint hAR.union_eq_univ hcut_univ hoA hoR
  cases htop : BinTree.joinOpt oA oR with
  | none =>
    rw [htop, hasBoundedBinTree_none_iff] at htop_spec
    exact absurd htop_spec Set.univ_nonempty.ne_empty
  | some t_all =>
    rw [htop, hasBoundedBinTree_some_iff] at htop_spec
    set k_cap : ℕ := ⌊β * Nat.card V⌋₊
    have hcw_nat : G.carvingWidth ≤ k_cap :=
      G.carvingWidth_le_of_binTree htop_spec.1 fun S hS => Nat.le_floor (htop_spec.2 S hS)
    calc (G.carvingWidth : ℝ) ≤ (k_cap : ℝ) := Nat.cast_le.mpr hcw_nat
      _ ≤ β * Nat.card V := Nat.floor_le (by positivity)
      _ ≤ (carvingAt t₀ + ξ) * Nat.card V :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ_le_ξ) (Nat.cast_nonneg _)

/-- **Carving-width of cubic multigraphs.** For every `ξ > 0`, all sufficiently large finite
loopless cubic multigraphs `G` (parallel edges allowed) satisfy
`(G.carvingWidth : ℝ) ≤ (carvingCoefficient + ξ) * Nat.card V`. -/
theorem exists_carvingWidth_le_carvingCoefficient {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (V E : Type*) [Finite V] [Finite E] (G : Multigraph V E), G.Loopless →
      (∀ v, (G.incidenceSet v).ncard = 3) → N₀ < Nat.card V →
        (G.carvingWidth : ℝ) ≤ (carvingCoefficient + ξ) * Nat.card V := by
  obtain ⟨t₀, ht₀, hlt⟩ := exists_mem_Icc_carvingAt_lt (half_pos hξ)
  obtain ⟨N₀, hN₀⟩ := exists_carvingWidth_le_carvingAt ht₀ (half_pos hξ)
  refine ⟨N₀, fun V E _ _ G hloop h3 hN => (hN₀ V E G hloop h3 hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **Explicit rational carving-width bound (`0.137432 < c₃`).** For every `ξ > 0`, all
sufficiently large finite loopless cubic multigraphs `G` satisfy
`(G.carvingWidth : ℝ) ≤ (137432 / 1000000 + ξ) * Nat.card V`. -/
theorem exists_carvingWidth_le_137432 {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (V E : Type*) [Finite V] [Finite E] (G : Multigraph V E), G.Loopless →
      (∀ v, (G.incidenceSet v).ncard = 3) → N₀ < Nat.card V →
        (G.carvingWidth : ℝ) ≤ (137432 / 1000000 + ξ) * Nat.card V := by
  obtain ⟨N₀, hN₀⟩ := exists_carvingWidth_le_carvingCoefficient hξ
  refine ⟨N₀, fun V E _ _ G hloop h3 hN => (hN₀ V E G hloop h3 hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [carvingCoefficient_le_137432]) (Nat.cast_nonneg _)

/-- **Branchwidth of cubic multigraphs.** For every `ξ > 0`, all sufficiently large finite loopless
cubic multigraphs `G` satisfy `(G.branchwidth : ℝ) ≤ (carvingCoefficient + ξ) * Nat.card V`. -/
theorem exists_branchwidth_le_carvingCoefficient {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (V E : Type*) [Finite V] [Finite E] (G : Multigraph V E), G.Loopless →
      (∀ v, (G.incidenceSet v).ncard = 3) → N₀ < Nat.card V →
        (G.branchwidth : ℝ) ≤ (carvingCoefficient + ξ) * Nat.card V := by
  obtain ⟨N₀, hN₀⟩ := exists_carvingWidth_le_carvingCoefficient hξ
  exact ⟨N₀, fun V E _ _ G hloop h3 hN =>
    (Nat.cast_le.mpr (G.branchwidth_le_carvingWidth hloop h3)).trans (hN₀ V E G hloop h3 hN)⟩

/-- **Explicit rational branchwidth bound (`0.137432 < c₃`).** For every `ξ > 0`, all sufficiently
large finite loopless cubic multigraphs `G` satisfy
`(G.branchwidth : ℝ) ≤ (137432 / 1000000 + ξ) * Nat.card V`. -/
theorem exists_branchwidth_le_137432 {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ N₀ : ℕ, ∀ (V E : Type*) [Finite V] [Finite E] (G : Multigraph V E), G.Loopless →
      (∀ v, (G.incidenceSet v).ncard = 3) → N₀ < Nat.card V →
        (G.branchwidth : ℝ) ≤ (137432 / 1000000 + ξ) * Nat.card V := by
  obtain ⟨N₀, hN₀⟩ := exists_carvingWidth_le_137432 hξ
  exact ⟨N₀, fun V E _ _ G hloop h3 hN =>
    (Nat.cast_le.mpr (G.branchwidth_le_carvingWidth hloop h3)).trans (hN₀ V E G hloop h3 hN)⟩

end Cslib.Circuits.Frontier.Carving
