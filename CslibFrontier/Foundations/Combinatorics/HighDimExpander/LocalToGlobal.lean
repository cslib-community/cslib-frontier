/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Cochain
public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.SwapWalk
public import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local-to-global non-abelian 1-cosystolic and 1-coboundary expansion

On any finite pure `d`-uniform weighted simplicial complex
(`d ≥ 4`) that is a two-sided `λ`-local spectral expander (`IsTwoSidedHDX`) whose vertex links
satisfy `1`-coboundary expansion `h¹(X_v; Γ) ≥ β₀` (for an arbitrary, possibly non-abelian and
possibly infinite group `Γ`), every `1`-cochain `φ ∈ C¹(X; Γ)` with small triangle defect
`wt_X(δφ) ≤ δ₀` lies within distance `C₀ * wt_X(δφ)` of a genuine `1`-cocycle `φ* ∈ Z¹(X; Γ)`.
In particular, when `Z¹(X; Γ) = B¹(X; Γ)`, `dist_X(φ, B¹(X; Γ)) ≤ C₀ * wt_X(δφ)`.

## Main definitions

* `Cslib.HighDimExpander.cosysAlpha`, `cosysDistFactor`, `cosysThreshold`, `cosysSpectralBound`:
  explicit numerical constants `α = 1 / (4 × 10⁷)`, `C₀ = 4 / (3 α)`, `δ₀ = β₀ α / 80`, and
  `λ_cosys = min(10⁻¹¹, β₀ √α / (80 √3))`.
* `Cslib.HighDimExpander.WeightedPureComplex.edgeVoteWeight`: probability weight of the local
  edge vote `φ(u, z) * φ(z, w) = γ`.
* `Cslib.HighDimExpander.WeightedPureComplex.IsLocallyMinimal`: slack local-optimality condition
  (no single-edge flip with slack `1/10`, and no heavy-vertex star decoding halving `μ_v ≥ α`).

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.exists_locallyMinimal`: slack greedy descent produces
  a locally minimal `φ*` within distance `C₀ * (wt(δφ) - wt(δφ*))`.
* `Cslib.HighDimExpander.WeightedPureComplex.bianchi_edge_link_bound`: non-abelian Bianchi
  identity and edge-link expansion lower bound `p_bad + p_{B_v} ≥ (4/5)(1 - λ) ρ({v, u})`.
* `Cslib.HighDimExpander.WeightedPureComplex.light_vertex_amplification`: `ν_v ≥ (11/10) μ_v` for
  every light vertex (`μ_v < α`).
* `Cslib.HighDimExpander.WeightedPureComplex.exists_cocycle_close_of_local_coboundary_expansion`:
  the full small-defect non-abelian local-to-global `1`-cosystolic expansion theorem.
* `Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist_le_of_h1_trivial`: specialization to
  `1`-coboundary expansion when `Z¹(X; Γ) = B¹(X; Γ)`.
-/

@[expose] public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

/-- Heavy-vertex threshold `α = 1 / (4 × 10⁷)` for non-abelian local-to-global decoding. -/
noncomputable def cosysAlpha : ℝ := 1 / 40000000

/-- Explicit distance-to-cocycle constant `C₀ = 4 / (3 α) = 16 × 10⁷ / 3`. -/
noncomputable def cosysDistFactor : ℝ := 4 / (3 * cosysAlpha)

/-- Defect-weight threshold `δ₀(β₀) = β₀ * α / 80`. -/
noncomputable def cosysThreshold (β₀ : ℝ) : ℝ := β₀ * cosysAlpha / 80

/-- Local spectral expansion threshold `λ_cosys(β₀) = min(10⁻¹¹, β₀ √α / (80 √3))`. -/
noncomputable def cosysSpectralBound (β₀ : ℝ) : ℝ :=
  min (1 / 100000000000) (β₀ * Real.sqrt cosysAlpha / (80 * Real.sqrt 3))

/-- Positivity of `cosysAlpha`. -/
theorem cosysAlpha_pos : 0 < cosysAlpha := by unfold cosysAlpha; norm_num

/-- Positivity of `cosysDistFactor`. -/
theorem cosysDistFactor_pos : 0 < cosysDistFactor := by
  unfold cosysDistFactor cosysAlpha; norm_num

/-- Numeric comparison `10 / 3 ≤ cosysDistFactor`. -/
theorem ten_div_three_le_cosysDistFactor : (10 : ℝ) / 3 ≤ cosysDistFactor := by
  unfold cosysDistFactor cosysAlpha; norm_num

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ} {Γ : Type*} [Group Γ]

/-- Local vote weight `Pr_{z ∼ μ_{e, 1}}[φ(u, z) * φ(z, w) = γ]` for oriented edge `(u, w)`. -/
noncomputable def edgeVoteWeight (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (u w : α) (γ : Γ) : ℝ := by
  classical
  exact ∑ s ∈ W.complex.linkLevel {u, w} 1,
    W.condWeight 2 {u, w} 1 s * (if ∃ z, s = {z} ∧ φ.val u z * φ.val z w = γ then 1 else 0)

/-- At `γ = φ(u, w)`, a triangle `{u, w, z}` is flat iff the vote `φ(u, z) * φ(z, w)` equals
`φ(u, w)`. -/
private theorem vote_eq_iff_not_bad (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {u w z : α} (ht : ({u, w, z} : Finset α) ∈ W.complex.level 3) :
    φ.val u z * φ.val z w = φ.val u w ↔ ({u, w, z} : Finset α) ∉ φ.badTriangles := by
  rw [Cochain1.mem_badTriangles]
  simp only [ht, true_and, not_not, Cochain1.isFlatTriangle_iff_triple φ ht]
  obtain ⟨_, _, _, _, hwz, hzu⟩ := Cochain1.edges_of_mem_level_three ht
  have hz1 : φ.val w z = (φ.val z w)⁻¹ := φ.inv_symm (by rwa [pair_comm])
  have hz2 : φ.val z u = (φ.val u z)⁻¹ := φ.inv_symm (by rwa [pair_comm])
  rw [hz1, hz2]
  constructor
  · intro h
    rw [← h]
    calc φ.val u z * φ.val z w * (φ.val z w)⁻¹ * (φ.val u z)⁻¹
        = φ.val u z * (φ.val z w * (φ.val z w)⁻¹) * (φ.val u z)⁻¹ := by simp only [mul_assoc]
      _ = 1 := by simp only [mul_inv_cancel, mul_one, mul_inv_cancel]
  · intro h
    have h1 : φ.val u w * (φ.val z w)⁻¹ * (φ.val u z)⁻¹ * (φ.val u z * φ.val z w) =
        1 * (φ.val u z * φ.val z w) := congrArg (· * (φ.val u z * φ.val z w)) h
    have hl : φ.val u w * (φ.val z w)⁻¹ * (φ.val u z)⁻¹ * (φ.val u z * φ.val z w) =
        φ.val u w := by
      calc φ.val u w * (φ.val z w)⁻¹ * (φ.val u z)⁻¹ * (φ.val u z * φ.val z w)
          = φ.val u w * ((φ.val z w)⁻¹ * ((φ.val u z)⁻¹ * φ.val u z) * φ.val z w) := by
              simp only [mul_assoc]
        _ = φ.val u w := by simp only [inv_mul_cancel, mul_one, inv_mul_cancel]
    rw [hl, one_mul] at h1
    exact h1.symm

/-- For `e = {u, w} ∈ X(2)` (`3 ≤ d`), the vote weight of `φ(u, w)` equals `1 - ρ_φ(e)`. -/
theorem edgeVoteWeight_self (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {u w : α} (he : ({u, w} : Finset α) ∈ W.complex.level 2) :
    W.edgeVoteWeight φ u w (φ.val u w) = 1 - W.edgeDefect φ {u, w} := by
  classical
  have h1 : W.edgeVoteWeight φ u w (φ.val u w) + W.edgeDefect φ {u, w} =
      ∑ s ∈ W.complex.linkLevel {u, w} 1, W.condWeight 2 {u, w} 1 s := by
    unfold edgeVoteWeight edgeDefect
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨z, rfl⟩ := card_eq_one.mp (PureComplex.mem_linkLevel.mp hs).2.2.2
    have hdisj := (PureComplex.mem_linkLevel.mp hs).2.1
    have htri_eq : ({u, w} : Finset α) ∪ {z} = {u, w, z} := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have htf : ({u, w, z} : Finset α) ∈ W.complex.faces := by
      rw [← htri_eq, union_comm]; exact (PureComplex.mem_linkLevel.mp hs).2.2.1
    have htc : ({u, w, z} : Finset α).card = 3 := by
      rw [← htri_eq, union_comm, card_union_of_disjoint hdisj, card_singleton,
        (PureComplex.mem_level.mp he).2]
    have ht : ({u, w, z} : Finset α) ∈ W.complex.level 3 := PureComplex.mem_level.mpr ⟨htf, htc⟩
    have hiff : (∃ z', ({z} : Finset α) = {z'} ∧ φ.val u z' * φ.val z' w = φ.val u w) ↔
        ({u, w} : Finset α) ∪ {z} ∉ φ.badTriangles := by
      rw [htri_eq, ← vote_eq_iff_not_bad W φ ht]
      exact ⟨fun ⟨z', hz', hv⟩ => singleton_injective hz' ▸ hv, fun hv => ⟨z, rfl, hv⟩⟩
    by_cases hbad : ({u, w} : Finset α) ∪ {z} ∈ φ.badTriangles
    · have hneg : ¬ ∃ z', ({z} : Finset α) = {z'} ∧ φ.val u z' * φ.val z' w = φ.val u w :=
        fun h => (hiff.mp h) hbad
      simp only [hbad, hneg, ↓reduceIte, mul_zero, mul_one, zero_add]
    · have hpos : ∃ z', ({z} : Finset α) = {z'} ∧ φ.val u z' * φ.val z' w = φ.val u w :=
        hiff.mpr hbad
      simp only [hbad, hpos, ↓reduceIte, mul_one, mul_zero, add_zero]
  rw [W.sum_condWeight_eq_one (r := 2) (t := 1) hd he] at h1
  linarith

/-- Slack local minimality (`IsLocallyMinimal`): neither Move 1 (single-edge flip with slack
`τ = 1/10`) nor Move 2 (heavy-vertex star decoding with `μ_v ≥ α` halving `μ_v`) applies to `φ`. -/
def IsLocallyMinimal (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) : Prop :=
  (∀ {u w : α}, ({u, w} : Finset α) ∈ W.complex.level 2 →
    ∀ γ : Γ, W.edgeVoteWeight φ u w γ ≤ 1 - W.edgeDefect φ {u, w} + 1 / 10) ∧
  (∀ {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1),
    cosysAlpha ≤ W.vertexStarDefect φ v →
    ∀ g' : α → Γ, (1 / 2 : ℝ) * W.vertexStarDefect φ v <
      (W.link 1 {v} hv).cochainDist (φ.restrictLink hv)
        (Cochain1.coboundary (W.complex.link 1 {v} hv) g'))

section Step1GreedyDescent

/-- Expressing a weighted difference over triangles containing a face `s ∈ X(r)` via `linkLevel`. -/
private theorem sum_filter_superset_level3_diff (W : WeightedPureComplex α d) {r t : ℕ}
    (hrt : r + t = 3) (hch : (3 : ℕ).choose t = 3) {s : Finset α}
    (hs : s ∈ W.complex.level r) (φ φ' : Cochain1 W.complex Γ) :
    ∑ τ ∈ (W.complex.level 3).filter (fun τ => s ⊆ τ),
        W.weight 3 τ * ((if τ ∈ φ.badTriangles then (1 : ℝ) else 0) -
          (if τ ∈ φ'.badTriangles then (1 : ℝ) else 0)) =
      3 * W.weight r s *
        ((∑ σ ∈ W.complex.linkLevel s t,
            W.condWeight r s t σ * (if s ∪ σ ∈ φ.badTriangles then (1 : ℝ) else 0)) -
          (∑ σ ∈ W.complex.linkLevel s t,
            W.condWeight r s t σ * (if s ∪ σ ∈ φ'.badTriangles then (1 : ℝ) else 0))) := by
  rw [← hrt]
  rw [← sum_linkLevel_eq_superset W.complex hs (r := r) (t := t)
    (fun τ => W.weight (r + t) τ * ((if τ ∈ φ.badTriangles then (1 : ℝ) else 0) -
      (if τ ∈ φ'.badTriangles then (1 : ℝ) else 0))), ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hwm := W.weight_mul_condWeight hs hσ
  have hchR : ((r + t).choose t : ℝ) = 3 := by rw [hrt]; exact_mod_cast hch
  rw [hchR] at hwm
  have heq : W.weight (r + t) (σ ∪ s) = 3 * W.weight r s * W.condWeight r s t σ := by linarith
  rw [heq, union_comm σ s]; ring

/-- Single-edge flip preserves flatness of every triangle not containing `{u, w}`. -/
private theorem flipEdge_bad_diff_subset (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {u w : α} (huw : u ≠ w) (γ : Γ) {t : Finset α} (ht : t ∈ W.complex.level 3)
    (hnot : ¬ ({u, w} : Finset α) ⊆ t) :
    t ∈ (φ.flipEdge u w huw γ).badTriangles ↔ t ∈ φ.badTriangles := by
  have heq : ∀ a b : α, a ∈ t → b ∈ t → (φ.flipEdge u w huw γ).val a b = φ.val a b := by
    intro a b ha hb
    have h1 : ¬ (a = u ∧ b = w) := fun ⟨rau, rbw⟩ => hnot (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact rau ▸ ha; exact rbw ▸ hb])
    have h2 : ¬ (a = w ∧ b = u) := fun ⟨raw, rbu⟩ => hnot (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact rbu ▸ hb; exact raw ▸ ha])
    simp only [Cochain1.flipEdge, h1, h2, ↓reduceIte]
  rw [Cochain1.mem_badTriangles, Cochain1.mem_badTriangles]
  simp only [ht, true_and, not_iff_not]
  constructor <;> intro h a b c htri hab hbc hac
  · have := h a b c htri hab hbc hac
    rwa [heq a b (htri ▸ by simp) (htri ▸ by simp),
      heq b c (htri ▸ by simp) (htri ▸ by simp),
      heq c a (htri ▸ by simp) (htri ▸ by simp)] at this
  · rw [heq a b (htri ▸ by simp) (htri ▸ by simp),
      heq b c (htri ▸ by simp) (htri ▸ by simp),
      heq c a (htri ▸ by simp) (htri ▸ by simp)]
    exact h a b c htri hab hbc hac

/-- Flipping `(u, w)` leaves all votes `c_{(u,w)}(z)` unchanged. -/
private theorem edgeVoteWeight_flipEdge (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {u w : α} (he : ({u, w} : Finset α) ∈ W.complex.level 2) (γ : Γ) :
    W.edgeVoteWeight φ u w γ =
      1 - W.edgeDefect (φ.flipEdge u w (Cochain1.ne_of_mem_level_two he) γ) {u, w} := by
  classical
  set huw := Cochain1.ne_of_mem_level_two he
  set φ' := φ.flipEdge u w huw γ
  have hval : φ'.val u w = γ := by simp only [φ', Cochain1.flipEdge, and_self, ↓reduceIte]
  have hsame : W.edgeVoteWeight φ u w γ = W.edgeVoteWeight φ' u w (φ'.val u w) := by
    rw [hval]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨z, rfl⟩ := card_eq_one.mp (PureComplex.mem_linkLevel.mp hs).2.2.2
    have hdj := (PureComplex.mem_linkLevel.mp hs).2.1
    have hzu : z ≠ u := fun h => disjoint_left.mp hdj (mem_singleton_self z) (by simp [h])
    have hzw : z ≠ w := fun h => disjoint_left.mp hdj (mem_singleton_self z) (by simp [h])
    have ha1 : φ'.val u z = φ.val u z := by
      simp only [φ', Cochain1.flipEdge, hzw, hzu, huw, and_false, ↓reduceIte]
    have ha2 : φ'.val z w = φ.val z w := by
      simp only [φ', Cochain1.flipEdge, hzu, hzw, false_and, ↓reduceIte]
    have heq : (∃ z', ({z} : Finset α) = {z'} ∧ φ.val u z' * φ.val z' w = γ) ↔
        (∃ z', ({z} : Finset α) = {z'} ∧ φ'.val u z' * φ'.val z' w = γ) :=
      ⟨fun ⟨a, hza, hv⟩ => ⟨a, hza, by
          have r := singleton_injective hza; subst r; rwa [ha1, ha2]⟩,
        fun ⟨a, hza, hv⟩ => ⟨a, hza, by
          have r := singleton_injective hza; subst r; rwa [ha1, ha2] at hv⟩⟩
    congr 1; exact if_congr heq rfl rfl
  rw [hsame, W.edgeVoteWeight_self hd φ' he]

/-- Exact drop in `defectWeight` and distance bound for a single-edge flip on `{u, w}`. -/
private theorem defectWeight_sub_flipEdge (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {u w : α} (he : ({u, w} : Finset α) ∈ W.complex.level 2) (γ : Γ) :
    let huw := Cochain1.ne_of_mem_level_two he
    let φ' := φ.flipEdge u w huw γ
    W.defectWeight φ - W.defectWeight φ' =
      3 * W.weight 2 {u, w} * (W.edgeVoteWeight φ u w γ - (1 - W.edgeDefect φ {u, w})) ∧
    W.cochainDist φ φ' ≤ W.weight 2 {u, w} := by
  intro huw φ'
  have hvote := W.edgeVoteWeight_flipEdge hd φ he γ
  have hdiff : W.defectWeight φ - W.defectWeight φ' =
      ∑ t ∈ (W.complex.level 3).filter (fun t => ({u, w} : Finset α) ⊆ t),
        W.weight 3 t * ((if t ∈ φ.badTriangles then (1 : ℝ) else 0) -
          (if t ∈ φ'.badTriangles then (1 : ℝ) else 0)) := by
    rw [W.defectWeight_eq_sum_ind φ, W.defectWeight_eq_sum_ind φ', ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun t ht => ?_
    by_cases hsub : ({u, w} : Finset α) ⊆ t
    · simp only [hsub, ↓reduceIte, mul_sub]
    · simp only [hsub, ↓reduceIte]
      have hf := flipEdge_bad_diff_subset W φ huw γ ht hsub
      by_cases hb : t ∈ φ.badTriangles
      · have hb' : t ∈ φ'.badTriangles := hf.mpr hb
        simp only [hb, hb', ↓reduceIte, sub_self]
      · have hb' : t ∉ φ'.badTriangles := fun hh => hb (hf.mp hh)
        simp only [hb, hb', ↓reduceIte, sub_self]
  have hbij : ∑ t ∈ (W.complex.level 3).filter (fun t => ({u, w} : Finset α) ⊆ t),
        W.weight 3 t * ((if t ∈ φ.badTriangles then (1 : ℝ) else 0) -
          (if t ∈ φ'.badTriangles then (1 : ℝ) else 0)) =
      3 * W.weight 2 {u, w} * (W.edgeDefect φ {u, w} - W.edgeDefect φ' {u, w}) :=
    W.sum_filter_superset_level3_diff (r := 2) (t := 1) rfl (by decide) he φ φ'
  refine ⟨?_, ?_⟩
  · rw [hdiff, hbij]
    have : W.edgeVoteWeight φ u w γ = 1 - W.edgeDefect φ' {u, w} := hvote
    rw [this]; ring
  have hsub : φ.diffEdges φ' ⊆ {{u, w}} := by
    intro e hm; classical
    obtain ⟨_, a, b, rfl, hne⟩ := mem_filter.mp hm
    by_cases h1 : (a = u ∧ b = w) ∨ (a = w ∧ b = u)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_singleton_self _
      · rw [pair_comm]; exact mem_singleton_self _
    · exfalso; apply hne
      simp only [φ', Cochain1.flipEdge, (not_or.mp h1).1, (not_or.mp h1).2, ↓reduceIte]
  exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => W.weight_nonneg 2 e).trans_eq
    (sum_singleton _ _)

/-- Updating the star at `v` matches `dist_{X_v}(φ_v, δ g')`. -/
private theorem updateStar_starDefect_eq (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (g' : α → Γ) :
    W.vertexStarDefect (φ.updateStar v g') v =
      (W.link 1 {v} hv).cochainDist (φ.restrictLink hv)
        (Cochain1.coboundary (W.complex.link 1 {v} hv) g') := by
  set φ' := φ.updateStar v g'
  rw [W.vertexStarDefect_eq_link_cochainDist hd φ' hv]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  by_cases he : e ∈ W.complex.linkLevel {v} 2
  · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (PureComplex.mem_linkLevel.mp he).2.2.2
    have hdj := (PureComplex.mem_linkLevel.mp he).2.1
    have ha : a ≠ v := fun h => disjoint_left.mp hdj (mem_insert_self a {b})
      (by rw [h]; exact mem_singleton_self v)
    have hb : b ≠ v := fun h => disjoint_left.mp hdj
      (mem_insert_of_mem (mem_singleton_self b)) (by rw [h]; exact mem_singleton_self v)
    have hab' : φ'.val a b = φ.val a b := by
      simp only [φ', Cochain1.updateStar, ha, hb, false_and, ↓reduceIte]
    have ha' : φ'.val v a = g' a := by simp only [φ', Cochain1.updateStar, ha, ne_eq,
      not_false_eq_true, and_self, ↓reduceIte]
    have hb' : φ'.val v b = g' b := by simp only [φ', Cochain1.updateStar, hb, ne_eq,
      not_false_eq_true, and_self, ↓reduceIte]
    have hL : ({a, b} : Finset α) ∈ (φ'.restrictLink hv).diffEdges
          (Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ'.val v u)) ↔
        φ'.val a b ≠ (φ'.val v a)⁻¹ * φ'.val v b :=
      Cochain1.mem_diffEdges_pair (X := W.complex.link 1 {v} hv) he
    have hR : ({a, b} : Finset α) ∈ (φ.restrictLink hv).diffEdges
          (Cochain1.coboundary (W.complex.link 1 {v} hv) g') ↔
        φ.val a b ≠ (g' a)⁻¹ * g' b :=
      Cochain1.mem_diffEdges_pair (X := W.complex.link 1 {v} hv) he
    have he1 : ({a, b} : Finset α) ∈ (φ'.restrictLink hv).diffEdges
          (Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ'.val v u)) ↔
        φ.val a b ≠ (g' a)⁻¹ * g' b := by
      simpa only [Cochain1.restrictLink, Cochain1.coboundary, hab', ha', hb'] using hL
    exact he1.trans hR.symm
  · classical
    have hL : e ∉ (φ'.restrictLink hv).diffEdges
        (Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ'.val v u)) := fun hm =>
      he (mem_filter.mp hm).1
    have hR : e ∉ (φ.restrictLink hv).diffEdges
        (Cochain1.coboundary (W.complex.link 1 {v} hv) g') := fun hm => he (mem_filter.mp hm).1
    exact iff_of_false hL hR

/-- Exact drop in `defectWeight` and edge distance bound after star decoding at vertex `v`. -/
private theorem defectWeight_sub_updateStar (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (g' : α → Γ) :
    let φ' := φ.updateStar v g'
    W.defectWeight φ - W.defectWeight φ' =
      3 * W.weight 1 {v} * (W.vertexStarDefect φ v - W.vertexStarDefect φ' v) ∧
    W.cochainDist φ φ' ≤ 2 * W.weight 1 {v} := by
  intro φ'
  have hsame : ∀ {a b : α}, a ≠ v → b ≠ v → φ'.val a b = φ.val a b := fun ha hb => by
    simp only [φ', Cochain1.updateStar, ha, hb, false_and, ↓reduceIte]
  have htri_nv : ∀ t ∈ W.complex.level 3, v ∉ t →
      (t ∈ φ'.badTriangles ↔ t ∈ φ.badTriangles) := fun t ht hvt => by
    rw [Cochain1.mem_badTriangles, Cochain1.mem_badTriangles]
    simp only [ht, true_and, not_iff_not]
    constructor <;> intro h a b c heq hab hbc hac
    · have ha : a ≠ v := fun r => hvt (heq ▸ r ▸ by simp)
      have hb : b ≠ v := fun r => hvt (heq ▸ r ▸ by simp)
      have hc : c ≠ v := fun r => hvt (heq ▸ r ▸ by simp)
      simpa only [hsame ha hb, hsame hb hc, hsame hc ha] using h a b c heq hab hbc hac
    · have ha : a ≠ v := fun r => hvt (heq ▸ r ▸ by simp)
      have hb : b ≠ v := fun r => hvt (heq ▸ r ▸ by simp)
      have hc : c ≠ v := fun r => hvt (heq ▸ r ▸ by simp)
      rw [hsame ha hb, hsame hb hc, hsame hc ha]; exact h a b c heq hab hbc hac
  have hdrop : W.defectWeight φ - W.defectWeight φ' =
      3 * W.weight 1 {v} * (W.vertexStarDefect φ v - W.vertexStarDefect φ' v) := by
    rw [W.defectWeight_eq_sum_ind φ, W.defectWeight_eq_sum_ind φ', ← sum_sub_distrib]
    trans ∑ t ∈ (W.complex.level 3).filter (fun t => ({v} : Finset α) ⊆ t),
        W.weight 3 t * ((if t ∈ φ.badTriangles then (1 : ℝ) else 0) -
          (if t ∈ φ'.badTriangles then (1 : ℝ) else 0))
    · rw [sum_filter]; refine sum_congr rfl fun t ht => ?_
      by_cases hvt : v ∈ t
      · simp only [singleton_subset_iff, hvt, ↓reduceIte, mul_sub]
      · simp only [singleton_subset_iff, hvt, ↓reduceIte, htri_nv t ht hvt, sub_self]
    · exact W.sum_filter_superset_level3_diff (r := 1) (t := 2) rfl (by decide) hv φ φ'
  have hdist : W.cochainDist φ φ' ≤ 2 * W.weight 1 {v} := by
    have hsub : φ.diffEdges φ' ⊆ (W.complex.level 2).filter (fun e => ({v} : Finset α) ⊆ e) := by
      intro e hm; classical
      obtain ⟨heL, a, b, rfl, hne⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨heL, ?_⟩
      by_contra hnv
      exact hne (hsame (fun h => hnv (singleton_subset_iff.mpr (by simp [h])))
        (fun h => hnv (singleton_subset_iff.mpr (by simp [h])))).symm
    have hsup := W.sum_weight_superset (r := 1) (m := 2) (by omega) (by omega) hv
    rw [show (2 : ℕ).choose 1 = 2 by decide, Nat.cast_ofNat] at hsup
    exact (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => W.weight_nonneg 2 e).trans_eq hsup
  exact ⟨hdrop, hdist⟩

/-- Positive minimum step size `m₀ > 0` for terminating slack greedy descent. -/
private theorem exists_min_step_pos (W : WeightedPureComplex α d) (hd : 3 ≤ d) :
    ∃ m₀ : ℝ, 0 < m₀ ∧
      (∀ e ∈ W.complex.level 2, m₀ ≤ (3 / 10 : ℝ) * W.weight 2 e) ∧
      (∀ s ∈ W.complex.level 1, m₀ ≤ (3 * cosysAlpha / 2) * W.weight 1 s) := by
  have hne2 := W.complex.level_nonempty (r := 2) (by omega)
  have hne1 := W.complex.level_nonempty (r := 1) (by omega)
  let S2 := (W.complex.level 2).image (fun e => (3 / 10 : ℝ) * W.weight 2 e)
  let S1 := (W.complex.level 1).image (fun s => (3 * cosysAlpha / 2) * W.weight 1 s)
  have hm2 : 0 < S2.min' (hne2.image _) := by
    obtain ⟨e, he, heq⟩ := mem_image.mp (S2.min'_mem (hne2.image _))
    exact heq ▸ mul_pos (by norm_num) (W.weight_pos he)
  have hm1 : 0 < S1.min' (hne1.image _) := by
    obtain ⟨s, hs, heq⟩ := mem_image.mp (S1.min'_mem (hne1.image _))
    exact heq ▸ mul_pos (by unfold cosysAlpha; norm_num) (W.weight_pos hs)
  refine ⟨min (S2.min' (hne2.image _)) (S1.min' (hne1.image _)), lt_min hm2 hm1,
    fun e he => (min_le_left _ _).trans (S2.min'_le _ (mem_image.mpr ⟨e, he, rfl⟩)),
    fun s hs => (min_le_right _ _).trans (S1.min'_le _ (mem_image.mpr ⟨s, hs, rfl⟩))⟩

/-- A `0`-defect cochain is automatically locally minimal. -/
private theorem isLocallyMinimal_of_defect_zero (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    {φ : Cochain1 W.complex Γ} (h0 : W.defectWeight φ = 0) : W.IsLocallyMinimal φ := by
  refine ⟨fun {u w} he γ => ?_, fun {v} hv hα => ?_⟩
  · have hed : W.edgeDefect φ {u, w} = 0 := by
      have hle : W.weight 2 {u, w} * W.edgeDefect φ {u, w} ≤ 0 := by
        rw [← h0, ← W.sum_edgeDefect_eq φ]
        exact single_le_sum (fun e _ => mul_nonneg (W.weight_nonneg 2 e)
          (W.edgeDefect_nonneg φ e)) he
      nlinarith [W.weight_pos he, W.edgeDefect_nonneg φ {u, w}]
    have hve : W.edgeVoteWeight φ u w γ ≤ 1 := by
      classical
      calc W.edgeVoteWeight φ u w γ
          ≤ ∑ s ∈ W.complex.linkLevel {u, w} 1, W.condWeight 2 {u, w} 1 s :=
            sum_le_sum fun s _ => mul_le_of_le_one_right (W.condWeight_nonneg 2 _ 1 s)
              (by split_ifs <;> norm_num)
        _ = 1 := W.sum_condWeight_eq_one (r := 2) (t := 1) hd he
    linarith
  · exfalso
    have hle : W.weight 1 {v} * W.vertexStarDefect φ v ≤ 0 := by
      have hs := W.sum_vertexStarDefect_eq φ
      rw [← h0, ← hs]
      exact single_le_sum
        (f := fun s => W.weight 1 s * ∑ e ∈ W.complex.linkLevel s 2,
          W.condWeight 1 s 2 e * (if s ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0))
        (fun s _ => mul_nonneg (W.weight_nonneg 1 s) (sum_nonneg fun e _ =>
          mul_nonneg (W.condWeight_nonneg 1 s 2 e) (by split_ifs <;> norm_num))) hv
    nlinarith [W.weight_pos hv, cosysAlpha_pos]

/-- **Step 1 (Slack Greedy Descent):** starting from any `φ₀ ∈ C¹(X; Γ)`, iteratively apply
Move 1 or Move 2 to reach a locally minimal `φ* ∈ C¹(X; Γ)` with
`wt(δφ*) ≤ wt(δφ₀)` and `dist(φ₀, φ*) ≤ C₀ * (wt(δφ₀) - wt(δφ*))`. -/
theorem exists_locallyMinimal (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ₀ : Cochain1 W.complex Γ) :
    ∃ φ : Cochain1 W.complex Γ, W.IsLocallyMinimal φ ∧
      W.defectWeight φ ≤ W.defectWeight φ₀ ∧
      W.cochainDist φ₀ φ ≤ cosysDistFactor * (W.defectWeight φ₀ - W.defectWeight φ) := by
  obtain ⟨m₀, hm₀, hm2, hm1⟩ := exists_min_step_pos W hd
  have hclaim : ∀ n : ℕ, ∀ φ : Cochain1 W.complex Γ, W.defectWeight φ ≤ (n : ℝ) * m₀ →
      ∃ φs : Cochain1 W.complex Γ, W.IsLocallyMinimal φs ∧
        W.defectWeight φs ≤ W.defectWeight φ ∧
        W.cochainDist φ φs ≤ cosysDistFactor * (W.defectWeight φ - W.defectWeight φs) := by
    intro n; induction n with
    | zero =>
      intro φ hle
      have h0 := le_antisymm (by simpa only [Nat.cast_zero, zero_mul] using hle)
        (W.defectWeight_nonneg φ)
      exact ⟨φ, isLocallyMinimal_of_defect_zero W hd h0, le_rfl,
        by rw [W.cochainDist_self, sub_self, mul_zero]⟩
    | succ k ih =>
      intro φ hle
      by_cases hmin : W.IsLocallyMinimal φ
      · exact ⟨φ, hmin, le_rfl, by rw [W.cochainDist_self, sub_self, mul_zero]⟩
      · simp only [IsLocallyMinimal, not_and_or, not_forall, not_le, not_lt] at hmin
        rcases hmin with ⟨u, w, he, γ, hgain⟩ | ⟨v, hv, hα, g', hhalf⟩
        · obtain ⟨hdrop, hdist⟩ := W.defectWeight_sub_flipEdge hd φ he γ
          set φ' := φ.flipEdge u w (Cochain1.ne_of_mem_level_two he) γ
          have hwt := W.weight_pos he
          have hdec : (3 / 10 : ℝ) * W.weight 2 {u, w} ≤ W.defectWeight φ - W.defectWeight φ' := by
            nlinarith [hdrop, hgain]
          have hm := hm2 {u, w} he
          obtain ⟨φs, hms, hsle, hsd⟩ := ih φ' (by push_cast at hle; linarith)
          have h10 : W.cochainDist φ φ' ≤
              cosysDistFactor * (W.defectWeight φ - W.defectWeight φ') := by
            have hd0 : 0 ≤ W.defectWeight φ - W.defectWeight φ' := by linarith
            exact hdist.trans ((by linarith : W.weight 2 {u, w} ≤ (10 / 3 : ℝ) *
              (W.defectWeight φ - W.defectWeight φ')).trans
                (mul_le_mul_of_nonneg_right ten_div_three_le_cosysDistFactor hd0))
          exact ⟨φs, hms, hsle.trans (by linarith),
            (W.cochainDist_triangle φ φ' φs).trans (by linarith)⟩
        · obtain ⟨hdrop, hdist⟩ := W.defectWeight_sub_updateStar hd φ hv g'
          have hstar := W.updateStar_starDefect_eq hd φ hv g'
          set φ' := φ.updateStar v g'
          have hwt := W.weight_pos hv
          have hdec : (3 * cosysAlpha / 2) * W.weight 1 {v} ≤
              W.defectWeight φ - W.defectWeight φ' := by
            nlinarith [hdrop, hstar, hhalf, hα]
          have hm := hm1 {v} hv
          obtain ⟨φs, hms, hsle, hsd⟩ := ih φ' (by push_cast at hle; linarith)
          have hinv : 2 * W.weight 1 {v} =
              cosysDistFactor * ((3 * cosysAlpha / 2) * W.weight 1 {v}) := by
            unfold cosysDistFactor cosysAlpha; ring
          have hcd : W.cochainDist φ φ' ≤
              cosysDistFactor * (W.defectWeight φ - W.defectWeight φ') :=
            hdist.trans (hinv ▸ mul_le_mul_of_nonneg_left hdec cosysDistFactor_pos.le)
          exact ⟨φs, hms, hsle.trans (by linarith),
            (W.cochainDist_triangle φ φ' φs).trans (by linarith)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (W.defectWeight φ₀ / m₀)
  exact hclaim n φ₀ ((div_lt_iff₀ hm₀).mp hn).le

end Step1GreedyDescent

section Step2Bianchi

/-- Non-abelian Bianchi identity on a `4`-face `{v, u, w, z}`: if both `{v, w, z}` and
`{u, w, z}` are flat, then the local votes on `(v, u)` at `w` and `z` coincide. -/
theorem bianchi_vote_eq (W : WeightedPureComplex α d) {φ : Cochain1 W.complex Γ}
    {v u w z : α}
    (hv_flat : ({v, w, z} : Finset α) ∈ W.complex.level 3)
    (hu_flat : ({u, w, z} : Finset α) ∈ W.complex.level 3)
    (hfv : φ.IsFlatTriangle {v, w, z})
    (hfu : φ.IsFlatTriangle {u, w, z}) :
    φ.val v w * φ.val w u = φ.val v z * φ.val z u := by
  have h1 := (Cochain1.isFlatTriangle_iff_triple φ hv_flat).mp hfv
  have h2 := (Cochain1.isFlatTriangle_iff_triple φ hu_flat).mp hfu
  obtain ⟨_, _, _, _, hwz, hzv⟩ := Cochain1.edges_of_mem_level_three hv_flat
  obtain ⟨_, _, _, huw, _, _⟩ := Cochain1.edges_of_mem_level_three hu_flat
  have hvz_inv : φ.val z v = (φ.val v z)⁻¹ := φ.inv_symm (by rwa [pair_comm])
  have hwz_inv : φ.val z w = (φ.val w z)⁻¹ := φ.inv_symm hwz
  have hwu_inv : φ.val w u = (φ.val u w)⁻¹ := φ.inv_symm huw
  have hvp : φ.val v z = φ.val v w * φ.val w z := by
    rw [hvz_inv] at h1
    have ht := congrArg (· * φ.val v z) h1
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using ht.symm
  have hup : φ.val z u = φ.val z w * φ.val w u := by
    have hz := mul_mul_eq_one_cyc (mul_mul_eq_one_cyc h2)
    calc φ.val z u = (φ.val z u * φ.val u w * φ.val w z) *
          (φ.val w z)⁻¹ * (φ.val u w)⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = (φ.val w z)⁻¹ * (φ.val u w)⁻¹ := by rw [hz, one_mul]
      _ = φ.val z w * φ.val w u := by rw [hwz_inv, hwu_inv]
  rw [hvp, hup, hwz_inv]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Elementary variance inequality for the edge-vote distribution with no slack `1/10` flip. -/
private theorem one_sub_sum_sq_ge {ι : Type*} {s : Finset ι} {p : ι → ℝ}
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hnn : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {ρ : ℝ} (hρ : p i₀ = 1 - ρ) (hmax : ∀ i ∈ s, p i ≤ 1 - ρ + 1 / 10) :
    (4 / 5 : ℝ) * ρ ≤ 1 - ∑ i ∈ s, p i ^ 2 := by
  classical
  have hρ0 : 0 ≤ ρ := by
    have hle : p i₀ ≤ 1 := hsum ▸ single_le_sum hnn hi₀
    linarith
  by_cases hhalf : ρ ≤ 1 / 2
  · have hrem : ∑ i ∈ s.erase i₀, p i = ρ := by
      have := add_sum_erase s p hi₀; linarith
    have hsq_le : ∑ i ∈ s.erase i₀, p i ^ 2 ≤ ρ ^ 2 := by
      rw [← hrem, sq]
      calc ∑ i ∈ s.erase i₀, p i ^ 2
          = ∑ i ∈ s.erase i₀, p i * p i := sum_congr rfl fun i _ => sq _
        _ ≤ ∑ i ∈ s.erase i₀, p i * (∑ j ∈ s.erase i₀, p j) :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (single_le_sum (fun j hj => hnn j (mem_of_mem_erase hj)) hi)
              (hnn i (mem_of_mem_erase hi))
        _ = _ := (sum_mul _ _ _).symm
    have htot := (add_sum_erase s (fun i => p i ^ 2) hi₀).symm
    nlinarith
  · have hbound : ∑ i ∈ s, p i ^ 2 ≤ (1 - ρ + 1 / 10) * ∑ i ∈ s, p i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => by
        rw [sq]; have := hmax i hi; nlinarith [hnn i hi]
    rw [hsum, mul_one] at hbound; linarith

omit [Group Γ] in
/-- Partition bound for vertices of the edge link `X_{v, u}` sharing the same vote `c`. -/
private theorem edge_link_same_vote_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (c : α → Γ) [DecidableEq Γ] {v u : α}
    (he : ({v, u} : Finset α) ∈ W.complex.level 2) (gammas : Finset Γ) :
    let L := W.link 2 {v, u} he
    let vs := L.complex.verts
    let fiber : Γ → Finset α := fun γ => vs.filter (fun z => c z = γ)
    (∀ z ∈ vs, c z ∈ gammas) →
    ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ), L.weight 2 f ≤
      lam + (1 - lam) * ∑ γ ∈ gammas, (∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 := by
  intro L vs fiber hcov_g
  have hmem_vs : ∀ z : α, z ∈ vs ↔ ({z} : Finset α) ∈ L.complex.level 1 := fun z => by
    rw [L.complex.mem_verts_iff, PureComplex.mem_level]
    simp only [card_singleton, and_true]
  have hfiber_sum : ∑ γ ∈ gammas, ∑ z ∈ fiber γ, L.weight 1 {z} = 1 := by
    have hdj : Set.PairwiseDisjoint (gammas : Set Γ) fiber := fun γ₁ _ γ₂ _ hne =>
      disjoint_left.mpr fun z h1 h2 => hne (by
        have h1' : c z = γ₁ := (mem_filter.mp h1).2
        have h2' : c z = γ₂ := (mem_filter.mp h2).2
        rw [← h1', ← h2'])
    rw [← sum_biUnion hdj, show gammas.biUnion fiber = vs by
      ext z; simp only [mem_biUnion, fiber, mem_filter]
      exact ⟨fun ⟨_, _, hz, _⟩ => hz, fun hz => ⟨c z, hcov_g z hz, hz, rfl⟩⟩]
    trans ∑ s ∈ L.complex.level 1, L.weight 1 s
    · refine sum_bij (fun z _ => {z}) (fun z hz => (hmem_vs z).mp hz)
        (fun _ _ _ _ h => singleton_injective h) ?_ fun _ _ => rfl
      intro s hs; obtain ⟨z, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hs).2
      exact ⟨z, (hmem_vs z).mpr hs, rfl⟩
    · exact L.sum_weight_eq_one (by omega)
  have hsplit : ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ),
        L.weight 2 f ≤
      ∑ γ ∈ gammas, ∑ f ∈ (L.complex.level 2).filter (fun f => f ⊆ fiber γ), L.weight 2 f := by
    rw [sum_filter]
    calc ∑ f ∈ L.complex.level 2, (if ∃ γ ∈ gammas, f ⊆ fiber γ then L.weight 2 f else 0)
        ≤ ∑ f ∈ L.complex.level 2, ∑ γ ∈ gammas, (if f ⊆ fiber γ then L.weight 2 f else 0) :=
          sum_le_sum fun f _ => by
            by_cases hex : ∃ γ ∈ gammas, f ⊆ fiber γ
            · obtain ⟨γ, hγ, hfγ⟩ := hex
              simp only [show ∃ γ ∈ gammas, f ⊆ fiber γ from ⟨γ, hγ, hfγ⟩, ↓reduceIte]
              have hs := single_le_sum (f := fun γ' => if f ⊆ fiber γ' then L.weight 2 f else 0)
                (fun γ' _ => by by_cases hf : f ⊆ fiber γ' <;>
                  simp only [hf, ↓reduceIte, le_refl, L.weight_nonneg 2 f]) hγ
              simpa only [hfγ, ↓reduceIte] using hs
            · simp only [hex, ↓reduceIte]
              exact sum_nonneg fun γ' _ => by by_cases hf : f ⊆ fiber γ' <;>
                simp only [hf, ↓reduceIte, le_refl, L.weight_nonneg 2 f]
      _ = ∑ γ ∈ gammas, ∑ f ∈ (L.complex.level 2).filter (fun f => f ⊆ fiber γ), L.weight 2 f := by
          rw [sum_comm]
          exact sum_congr rfl fun γ _ => by rw [sum_filter]
  have heach : ∑ γ ∈ gammas, ∑ f ∈ (L.complex.level 2).filter (fun f => f ⊆ fiber γ), L.weight 2 f ≤
      ∑ γ ∈ gammas, ((∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 +
        lam * (∑ z ∈ fiber γ, L.weight 1 {z}) * (1 - ∑ z ∈ fiber γ, L.weight 1 {z})) :=
    sum_le_sum fun γ _ => L.weight_edges_within_le (by omega) (hW.link he)
      (fun z hz => (hmem_vs z).mp (mem_filter.mp hz).1)
  calc ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ), L.weight 2 f
      ≤ ∑ γ ∈ gammas, ((∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 +
          lam * (∑ z ∈ fiber γ, L.weight 1 {z}) * (1 - ∑ z ∈ fiber γ, L.weight 1 {z})) :=
        hsplit.trans heach
    _ = lam * (∑ γ ∈ gammas, ∑ z ∈ fiber γ, L.weight 1 {z}) +
          (1 - lam) * ∑ γ ∈ gammas, (∑ z ∈ fiber γ, L.weight 1 {z}) ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun γ _ => by ring
    _ = _ := by rw [hfiber_sum, mul_one]

/-- In the edge link `L = W.link 2 {v, u} he`, if both `{v} ∪ f` and `{u} ∪ f` are flat triangles,
then the two vertices of `f` cast the same edge vote `c z = φ(v, z) * φ(z, u)`. -/
private theorem bianchi_pair_in_fiber (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    [DecidableEq Γ] {v u : α} {he : ({v, u} : Finset α) ∈ W.complex.level 2}
    {f : Finset α} (hf : f ∈ W.complex.linkLevel {v, u} 2)
    (hbu : {u} ∪ f ∉ φ.badTriangles) (hbv : {v} ∪ f ∉ φ.badTriangles) :
    ∃ γ ∈ insert (φ.val v u)
        ((W.link 2 {v, u} he).complex.verts.image (fun z => φ.val v z * φ.val z u)),
      f ⊆ (W.link 2 {v, u} he).complex.verts.filter (fun z => φ.val v z * φ.val z u = γ) := by
  let L := W.link 2 {v, u} he
  have hfm := PureComplex.mem_linkLevel.mp hf
  obtain ⟨w, z, hwz, rfl⟩ := card_eq_two.mp hfm.2.2.2
  have hmem_vs : ∀ x : α, x ∈ L.complex.verts ↔ ({x} : Finset α) ∈ L.complex.level 1 := by
    intro x; rw [L.complex.mem_verts_iff, PureComplex.mem_level]
    simp only [card_singleton, and_true]
  have mk1 : ∀ x ∈ ({w, z} : Finset α), x ∈ L.complex.verts := fun x hx => (hmem_vs x).mpr
    (PureComplex.mem_linkLevel.mpr ⟨W.complex.down_closed hfm.1 (singleton_subset_iff.mpr hx),
      hfm.2.1.mono_left (singleton_subset_iff.mpr hx),
      W.complex.down_closed hfm.2.2.1 (union_subset_union_left (singleton_subset_iff.mpr hx)),
      card_singleton x⟩)
  have mk3 : ∀ a ∈ ({v, u} : Finset α), ({a, w, z} : Finset α) ∈ W.complex.level 3 :=
    fun a ha => PureComplex.mem_level.mpr
      ⟨W.complex.down_closed hfm.2.2.1 (fun y hy => by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with hy1 | hy2 | hy3
        · rw [hy1]; exact mem_union_right _ ha
        · rw [hy2]; exact mem_union_left _ (mem_insert_self w {z})
        · rw [hy3]; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self z))),
        by rw [show ({a, w, z} : Finset α) = {a} ∪ {w, z} by
              ext y; simp only [mem_union, mem_insert, mem_singleton],
            card_union_of_disjoint (hfm.2.1.symm.mono_left (singleton_subset_iff.mpr ha)),
            card_singleton, card_pair hwz]⟩
  have hv_l := mk3 v (mem_insert_self v {u})
  have hu_l := mk3 u (mem_insert_of_mem (mem_singleton_self u))
  have hfv : φ.IsFlatTriangle {v, w, z} := by
    by_contra hnf
    exact hbv ((show ({v} : Finset α) ∪ {w, z} = {v, w, z} by
      ext y; simp only [mem_union, mem_insert, mem_singleton]).symm ▸
      Cochain1.mem_badTriangles.mpr ⟨hv_l, hnf⟩)
  have hfu : φ.IsFlatTriangle {u, w, z} := by
    by_contra hnf
    exact hbu ((show ({u} : Finset α) ∪ {w, z} = {u, w, z} by
      ext y; simp only [mem_union, mem_insert, mem_singleton]).symm ▸
      Cochain1.mem_badTriangles.mpr ⟨hu_l, hnf⟩)
  have heq_c := W.bianchi_vote_eq hv_l hu_l hfv hfu
  refine ⟨φ.val v w * φ.val w u,
    mem_insert_of_mem (mem_image.mpr ⟨w, mk1 w (mem_insert_self w {z}), rfl⟩), fun y hy => ?_⟩
  rcases mem_insert.mp hy with hyw | hyz
  · rw [hyw]; exact mem_filter.mpr ⟨mk1 w (mem_insert_self w {z}), rfl⟩
  · rw [mem_singleton.mp hyz]
    exact mem_filter.mpr ⟨mk1 z (mem_insert_of_mem (mem_singleton_self z)), heq_c.symm⟩

/-- **Step 2 (Non-Abelian Bianchi Edge-Link Lower Bound):** for any locally minimal `φ` on a
two-sided `λ`-HDX (`4 ≤ d`, `λ ≤ 1`), at every oriented edge `(v, u)` with `{v, u} ∈ X(2)`,
`Pr[{u} ∪ f bad] + Pr[{v} ∪ f bad] ≥ (4/5)(1 - λ) ρ({v, u})`. -/
theorem bianchi_edge_link_bound (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam1 : lam ≤ 1)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    {v u : α} (he : ({v, u} : Finset α) ∈ W.complex.level 2) :
    (∑ f ∈ W.complex.linkLevel {v, u} 2, W.condWeight 2 {v, u} 2 f *
        (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)) +
      (∑ f ∈ W.complex.linkLevel {v, u} 2, W.condWeight 2 {v, u} 2 f *
        (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)) ≥
      (4 / 5 : ℝ) * (1 - lam) * W.edgeDefect φ {v, u} := by
  classical
  let L := W.link 2 {v, u} he
  let vs := L.complex.verts
  let c : α → Γ := fun z => φ.val v z * φ.val z u
  let gammas := insert (φ.val v u) (vs.image c); let fiber := fun γ => vs.filter (fun z => c z = γ)
  have hwt1 : ∀ s, L.weight 1 s = W.condWeight 2 {v, u} 1 s := fun _ =>
    W.link_weight_eq he (by omega)
  have hwt2 : ∀ f, L.weight 2 f = W.condWeight 2 {v, u} 2 f := fun _ =>
    W.link_weight_eq he (by omega)
  have hmem_vs : ∀ z : α, z ∈ vs ↔ ({z} : Finset α) ∈ L.complex.level 1 := fun z => by
    rw [L.complex.mem_verts_iff, PureComplex.mem_level]; simp only [card_singleton, and_true]
  have hsame := W.edge_link_same_vote_le hd hW c he gammas
    fun z hz => mem_insert_of_mem (mem_image.mpr ⟨z, hz, rfl⟩)
  have hvote_eq : ∀ γ, ∑ z ∈ fiber γ, L.weight 1 {z} = W.edgeVoteWeight φ v u γ := fun γ => by
    unfold edgeVoteWeight; rw [sum_filter]
    refine sum_bij (fun z _ => {z}) (fun z hz => (hmem_vs z).mp hz)
      (fun _ _ _ _ h => singleton_injective h)
      (fun s hs => by obtain ⟨z, rfl⟩ := card_eq_one.mp (PureComplex.mem_linkLevel.mp hs).2.2.2
                      exact ⟨z, (hmem_vs z).mpr hs, rfl⟩) fun z _ => ?_
    rw [hwt1 {z}]
    by_cases hc : c z = γ
    · have : ∃ z', ({z} : Finset α) = {z'} ∧ φ.val v z' * φ.val z' u = γ := ⟨z, rfl, hc⟩
      simp only [hc, this, ↓reduceIte, mul_one]
    · have : ¬ ∃ z', ({z} : Finset α) = {z'} ∧ φ.val v z' * φ.val z' u = γ := fun ⟨_, hz', hv⟩ =>
        hc (singleton_injective hz' ▸ hv)
      simp only [hc, this, ↓reduceIte, mul_zero]
  have hfiber_sum : ∑ γ ∈ gammas, ∑ z ∈ fiber γ, L.weight 1 {z} = 1 := by
    have hdj : Set.PairwiseDisjoint (gammas : Set Γ) fiber := fun _ _ _ _ hne =>
      disjoint_left.mpr fun z h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← sum_biUnion hdj, show gammas.biUnion fiber = vs by
      ext z; simp only [mem_biUnion, fiber, mem_filter, gammas, mem_insert, mem_image]
      exact ⟨fun ⟨_, _, hz, _⟩ => hz, fun hz => ⟨c z, Or.inr ⟨z, hz, rfl⟩, hz, rfl⟩⟩]
    exact (sum_bij (fun z _ => {z}) (fun z hz => (hmem_vs z).mp hz)
      (fun _ _ _ _ h => singleton_injective h)
      (fun s hs => ⟨(card_eq_one.mp (PureComplex.mem_linkLevel.mp hs).2.2.2).choose,
        (hmem_vs _).mpr ((card_eq_one.mp (PureComplex.mem_linkLevel.mp hs).2.2.2).choose_spec ▸ hs),
        (card_eq_one.mp (PureComplex.mem_linkLevel.mp hs).2.2.2).choose_spec.symm⟩)
      fun _ _ => rfl).trans (L.sum_weight_eq_one (by omega))
  have hvar := one_sub_sum_sq_ge (mem_insert_self (φ.val v u) (vs.image c))
    (fun γ _ => sum_nonneg fun z _ => L.weight_nonneg 1 {z}) hfiber_sum
    (by rw [hvote_eq, W.edgeVoteWeight_self (by omega) φ he])
    (fun γ _ => by rw [hvote_eq]; exact hmin.1 he γ)
  let sumBad := fun a : α => ∑ f ∈ W.complex.linkLevel {v, u} 2,
    W.condWeight 2 {v, u} 2 f * (if {a} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)
  have hcov : 1 - ∑ f ∈ (L.complex.level 2).filter (fun f => ∃ γ ∈ gammas, f ⊆ fiber γ),
      L.weight 2 f ≤ sumBad u + sumBad v := by
    conv_lhs => rw [← L.sum_weight_eq_one (r := 2) (by omega), sum_filter, ← sum_sub_distrib]
    rw [← sum_add_distrib]; refine sum_le_sum fun f hf => ?_; rw [hwt2 f]
    have hnnf := W.condWeight_nonneg 2 {v, u} 2 f
    by_cases hgood : ∃ γ ∈ gammas, f ⊆ fiber γ
    · simp only [hgood, ↓reduceIte, sub_self]; positivity
    · simp only [hgood, ↓reduceIte, sub_zero]
      by_cases hu_b : {u} ∪ f ∈ φ.badTriangles
      · simp only [hu_b, ↓reduceIte, mul_one]; exact le_add_of_nonneg_right (by positivity)
      · by_cases hv_b : {v} ∪ f ∈ φ.badTriangles
        · simp only [hu_b, hv_b, ↓reduceIte, mul_zero, mul_one, zero_add, le_refl]
        · exact (hgood (W.bianchi_pair_in_fiber φ hf hu_b hv_b)).elim
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1; nlinarith [hsame, hvar, hcov]

end Step2Bianchi

section Step3LightVertex

/-- **Unique-bad-edge conjugation rule:** if `t = {u, w, z} ∈ X_v(3)` contains `{v, u, w}` bad
and both `{v, w, z}`, `{v, z, u}` flat, then `t` itself is bad. -/
theorem bad_triangle_of_unique_bad_edge (W : WeightedPureComplex α d) {φ : Cochain1 W.complex Γ}
    {v u w z : α}
    (ht : ({u, w, z} : Finset α) ∈ W.complex.level 3)
    (hvuw : ({v, u, w} : Finset α) ∈ W.complex.level 3)
    (hvwz : ({v, w, z} : Finset α) ∈ W.complex.level 3)
    (hvzu : ({v, z, u} : Finset α) ∈ W.complex.level 3)
    (hbad_uw : ({v, u, w} : Finset α) ∈ φ.badTriangles)
    (hgood_wz : ({v, w, z} : Finset α) ∉ φ.badTriangles)
    (hgood_zu : ({v, z, u} : Finset α) ∉ φ.badTriangles) :
    ({u, w, z} : Finset α) ∈ φ.badTriangles := by
  have hfwz : φ.val v w * φ.val w z * φ.val z v = 1 :=
    (Cochain1.isFlatTriangle_iff_triple φ hvwz).mp (by
      by_contra h; exact hgood_wz (Cochain1.mem_badTriangles.mpr ⟨hvwz, h⟩))
  have hfzu : φ.val v z * φ.val z u * φ.val u v = 1 :=
    (Cochain1.isFlatTriangle_iff_triple φ hvzu).mp (by
      by_contra h; exact hgood_zu (Cochain1.mem_badTriangles.mpr ⟨hvzu, h⟩))
  obtain ⟨_, _, _, h1, _, _⟩ := Cochain1.edges_of_mem_level_three hvwz
  obtain ⟨_, _, _, h2, _, _⟩ := Cochain1.edges_of_mem_level_three hvzu
  obtain ⟨_, _, _, h3, _, _⟩ := Cochain1.edges_of_mem_level_three hvuw
  have hwv_inv : φ.val w v = (φ.val v w)⁻¹ := φ.inv_symm h1
  have hzv_inv : φ.val z v = (φ.val v z)⁻¹ := φ.inv_symm h2
  have huv_inv : φ.val u v = (φ.val v u)⁻¹ := φ.inv_symm h3
  refine Cochain1.mem_badTriangles.mpr ⟨ht, fun hf => ?_⟩
  have hf_t := (Cochain1.isFlatTriangle_iff_triple φ ht).mp hf
  have hprod : (φ.val v u * φ.val u w * φ.val w v) *
      (φ.val v w * φ.val w z * φ.val z v) * (φ.val v z * φ.val z u * φ.val u v) =
      φ.val v u * (φ.val u w * φ.val w z * φ.val z u) * (φ.val v u)⁻¹ := by
    rw [hwv_inv, hzv_inv, huv_inv]
    calc φ.val v u * φ.val u w * (φ.val v w)⁻¹ *
          (φ.val v w * φ.val w z * (φ.val v z)⁻¹) *
          (φ.val v z * φ.val z u * (φ.val v u)⁻¹)
        = φ.val v u * φ.val u w * ((φ.val v w)⁻¹ * φ.val v w) * φ.val w z *
            ((φ.val v z)⁻¹ * φ.val v z) * φ.val z u * (φ.val v u)⁻¹ := by
          simp only [mul_assoc]
      _ = φ.val v u * (φ.val u w * φ.val w z * φ.val z u) * (φ.val v u)⁻¹ := by
          simp only [inv_mul_cancel, mul_one, mul_assoc]
  rw [hfwz, hfzu, hf_t] at hprod
  simp only [mul_one, mul_inv_cancel] at hprod
  exact (Cochain1.mem_badTriangles.mp hbad_uw).2
    ((Cochain1.isFlatTriangle_iff_triple φ hvuw).mpr hprod)

/-- Numerical error certificate for Step 3: with `θ = 1/200`, `α = 1/(4×10⁷)`,
and `0 ≤ λ ≤ 10⁻¹¹`, the accumulated error `ε₀ ≤ 1/10`, so `6/5 - ε₀ ≥ 11/10`. -/
private theorem light_vertex_eps_le {lam : ℝ} (h1 : lam ≤ 1 / 100000000000) :
    (36 / 5 : ℝ) * lam + 6 * (1 / 200) + 6 * cosysAlpha / (1 / 200) +
      6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200) +
      9 * cosysAlpha / (1 / 200) ^ 2 + 9 * lam / (1 / 200) ≤ 1 / 10 := by
  have hrt : Real.sqrt 2 / Real.sqrt (1 / 200 : ℝ) = 20 := by
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (2 : ℝ) / (1 / 200) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h6 : 6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200 : ℝ) = 120 * lam := by
    calc 6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200 : ℝ)
        = 6 * (Real.sqrt 2 / Real.sqrt (1 / 200 : ℝ)) * lam := by ring
      _ = 6 * 20 * lam := by rw [hrt]
      _ = 120 * lam := by ring
  unfold cosysAlpha
  rw [h6]
  linarith

omit [Group Γ] in
/-- Generic `S_{1, s}` expander-mixing upper bound for indicator sets. -/
private theorem swapWalk_one_s_indicator_le {k : ℕ} (L : WeightedPureComplex α k)
    {s : ℕ} (hs : 1 ≤ s) (hsk : 1 + s ≤ k) {lam : ℝ} (hL : L.IsTwoSidedHDX lam)
    {A B : Finset (Finset α)} (hA : A ⊆ L.complex.level 1) (hB : B ⊆ L.complex.level s)
    {aBound bBound : ℝ} (haB : ∑ x ∈ A, L.weight 1 x ≤ aBound)
    (hbB : ∑ y ∈ B, L.weight s y ≤ bBound) (ha0 : 0 ≤ aBound) :
    wdot (L.complex.level 1) (L.weight 1) (fun x => if x ∈ A then 1 else 0)
        (L.swapWalk 1 s (fun y => if y ∈ B then 1 else 0)) ≤
      aBound * bBound + Real.sqrt s * lam * Real.sqrt (aBound * bBound) := by
  set pA := ∑ x ∈ A, L.weight 1 x
  set pB := ∑ y ∈ B, L.weight s y
  have hpA0 : 0 ≤ pA := sum_nonneg fun x _ => L.weight_nonneg 1 x
  have hpB0 : 0 ≤ pB := sum_nonneg fun y _ => L.weight_nonneg s y
  have hem := L.swapWalk_expander_mixing (a := 1) (b := s) le_rfl hs hsk hL hA hB
  have hup := (abs_le.mp hem).2
  rw [show ((1 : ℕ) : ℝ) * (s : ℝ) = (s : ℝ) by ring] at hup
  have h1pA : Real.sqrt (pA * (1 - pA)) ≤ Real.sqrt pA :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h1pB : Real.sqrt (pB * (1 - pB)) ≤ Real.sqrt pB :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hprod : Real.sqrt (pA * (1 - pA)) * Real.sqrt (pB * (1 - pB)) ≤
      Real.sqrt (aBound * bBound) := by
    calc Real.sqrt (pA * (1 - pA)) * Real.sqrt (pB * (1 - pB))
        ≤ Real.sqrt pA * Real.sqrt pB :=
          mul_le_mul h1pA h1pB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (pA * pB) := (Real.sqrt_mul hpA0 pB).symm
      _ ≤ Real.sqrt (aBound * bBound) :=
          Real.sqrt_le_sqrt (mul_le_mul haB hbB hpB0 ha0)
  have hmul_ab : pA * pB ≤ aBound * bBound := mul_le_mul haB hbB hpB0 ha0
  have hcoeff : 0 ≤ Real.sqrt s * lam := mul_nonneg (Real.sqrt_nonneg _) hL.1
  calc wdot (L.complex.level 1) (L.weight 1) (fun x => if x ∈ A then 1 else 0)
        (L.swapWalk 1 s (fun y => if y ∈ B then 1 else 0))
      ≤ pA * pB + Real.sqrt s * lam *
          (Real.sqrt (pA * (1 - pA)) * Real.sqrt (pB * (1 - pB))) := by linarith
    _ ≤ aBound * bBound + Real.sqrt s * lam * Real.sqrt (aBound * bBound) := by
        linarith [mul_le_mul_of_nonneg_left hprod hcoeff]

omit [Group Γ] in
/-- Counting edges across triangles via the swap walk `S_{1,2}`. -/
private theorem three_mul_wdot_swapWalk_one_two {k : ℕ} (L : WeightedPureComplex α k)
    (SA : Finset (Finset α)) (B : Finset (Finset α)) :
    3 * wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) =
      ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B ∧ t \ e ∈ SA then (1 : ℝ) else 0) := by
  have hL : 3 * wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) =
      ∑ s ∈ L.complex.level 1, ∑ e ∈ L.complex.linkLevel s 2,
        L.weight 3 (s ∪ e) * (if e ∈ B ∧ s ∈ SA then (1 : ℝ) else 0) := by
    unfold wdot swapWalk; rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hwm := L.weight_mul_condWeight hs he
    have hch : ((1 + 2 : ℕ).choose 2 : ℝ) = 3 := by norm_num
    rw [hch, union_comm e s] at hwm
    by_cases h1 : s ∈ SA <;> by_cases h2 : e ∈ B
    · simp only [h1, h2, and_self, ↓reduceIte, mul_one]; linarith
    · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
  have hR : ∑ s ∈ L.complex.level 1, ∑ e ∈ L.complex.linkLevel s 2,
        L.weight 3 (s ∪ e) * (if e ∈ B ∧ s ∈ SA then (1 : ℝ) else 0) =
      ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B ∧ t \ e ∈ SA then (1 : ℝ) else 0) := by
    trans ∑ s ∈ L.complex.level 1, ∑ t ∈ (L.complex.level 3).filter (fun t => s ⊆ t),
        L.weight 3 t * (if t \ s ∈ B ∧ s ∈ SA then (1 : ℝ) else 0)
    · refine sum_congr rfl fun s hs => sum_bij (fun e _ => s ∪ e)
        (fun e he => by
          have hm := PureComplex.mem_linkLevel.mp he
          exact mem_filter.mpr ⟨PureComplex.mem_level.mpr ⟨by rw [union_comm]; exact hm.2.2.1,
            by rw [card_union_of_disjoint hm.2.1.symm, (PureComplex.mem_level.mp hs).2,
              hm.2.2.2]⟩, subset_union_left⟩)
        (fun e₁ h1 e₂ h2 heq => by
          rw [← union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp h1).2.1.symm,
            ← union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp h2).2.1.symm, heq])
        (fun t ht => by
          obtain ⟨htL, hst⟩ := mem_filter.mp ht
          exact ⟨t \ s, PureComplex.mem_linkLevel.mpr
            ⟨L.complex.down_closed (PureComplex.mem_level.mp htL).1 sdiff_subset,
              disjoint_sdiff_self_left,
              by rw [sdiff_union_of_subset hst]; exact (PureComplex.mem_level.mp htL).1,
              by rw [card_sdiff_of_subset hst, (PureComplex.mem_level.mp htL).2,
                (PureComplex.mem_level.mp hs).2]⟩, union_sdiff_of_subset hst⟩)
        fun e he => by rw [union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp he).2.1.symm]
    · simp only [sum_filter]; rw [sum_comm]; refine sum_congr rfl fun t ht => ?_; rw [mul_sum]
      have hpow : (L.complex.level 1).filter (fun s => s ⊆ t) = t.powersetCard 1 := by
        ext s; simp only [mem_filter, PureComplex.mem_level, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, hst⟩ => ⟨hst, hc⟩,
          fun ⟨hst, hc⟩ => ⟨⟨L.complex.down_closed (PureComplex.mem_level.mp ht).1 hst, hc⟩, hst⟩⟩
      rw [← sum_filter, hpow]
      refine sum_bij (fun s _ => t \ s)
        (fun s hs => by rw [mem_powersetCard] at hs ⊢
                        exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hs.1,
                          (PureComplex.mem_level.mp ht).2, hs.2]⟩)
        (fun s₁ h1 s₂ h2 heq => by
          rw [← Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h1).1,
            ← Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h2).1, heq])
        (fun e he => by rw [mem_powersetCard] at he
                        exact ⟨t \ e, mem_powersetCard.mpr ⟨sdiff_subset,
                          by rw [card_sdiff_of_subset he.1, (PureComplex.mem_level.mp ht).2, he.2]⟩,
                          Finset.sdiff_sdiff_eq_self he.1⟩)
        fun s hs => by rw [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1]
  exact hL.trans hR

omit [Group Γ] in
/-- An edge `e ∈ L.complex.level 2` intersects any vertex set `S` in `0`, `1`, or `2` elements. -/
private theorem card_inter_eq_zero_or_one_or_two {k : ℕ} {L : WeightedPureComplex α k}
    {e S : Finset α} (he : e ∈ L.complex.level 2) :
    (e ∩ S).card = 0 ∨ (e ∩ S).card = 1 ∨ (e ∩ S).card = 2 := by
  have hc : (e ∩ S).card ≤ 2 :=
    (card_le_card inter_subset_left).trans_eq (PureComplex.mem_level.mp he).2
  omega

omit [Group Γ] in
/-- Partition sum for `B = B⁰ ⊔ B¹ ⊔ B²` indexed by `|e ∩ S|`. -/
private theorem bad_edge_partition_sum {k : ℕ} (L : WeightedPureComplex α k)
    (B : Finset (Finset α)) (hBL : B ⊆ L.complex.level 2) (S : Finset α) :
    (∑ e ∈ B.filter (fun e => (e ∩ S).card = 0), L.weight 2 e) +
      (∑ e ∈ B.filter (fun e => (e ∩ S).card = 1), L.weight 2 e) +
      (∑ e ∈ B.filter (fun e => (e ∩ S).card = 2), L.weight 2 e) =
      ∑ e ∈ B, L.weight 2 e := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rcases card_inter_eq_zero_or_one_or_two (hBL he) (S := S) with h0 | h1 | h2
  · simp only [h0, ↓reduceIte, zero_ne_one, add_zero, show (0 : ℕ) ≠ 2 by omega]
  · simp only [h1, ↓reduceIte, one_ne_zero, zero_add, add_zero, show (1 : ℕ) ≠ 2 by omega]
  · simp only [h2, ↓reduceIte, zero_add, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]

omit [Group Γ] in
/-- Link degree sum over heavy subset `S`: `∑_{u ∈ S} L.weight 1 {u} * deg_B(u) = (1/2) a₁ + a₂`. -/
private theorem heavy_deg_sum_eq {k : ℕ} (L : WeightedPureComplex α k)
    (B : Finset (Finset α)) (hBL : B ⊆ L.complex.level 2) (S : Finset α)
    (hS : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1) :
    ∑ u ∈ S, L.weight 1 {u} * ∑ w ∈ L.complex.linkLevel {u} 1,
        L.condWeight 1 {u} 1 w * (if {u} ∪ w ∈ B then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * (∑ e ∈ B.filter (fun e => (e ∩ S).card = 1), L.weight 2 e) +
        (∑ e ∈ B.filter (fun e => (e ∩ S).card = 2), L.weight 2 e) := by
  have h1 : ∑ u ∈ S, L.weight 1 {u} * ∑ w ∈ L.complex.linkLevel {u} 1,
        L.condWeight 1 {u} 1 w * (if {u} ∪ w ∈ B then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * ∑ u ∈ S, ∑ e ∈ B, if u ∈ e then L.weight 2 e else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have huL := hS u hu
    rw [mul_sum]
    trans (1 / 2 : ℝ) * ∑ e ∈ L.complex.linkLevel {u} 1,
        if {u} ∪ e ∈ B then L.weight 2 ({u} ∪ e) else 0
    · rw [mul_sum]
      refine sum_congr rfl fun w hw => ?_
      have hwm := L.weight_mul_condWeight huL hw
      have hch : ((1 + 1 : ℕ).choose 1 : ℝ) = 2 := by norm_num
      rw [hch, union_comm w {u}] at hwm
      by_cases hb : {u} ∪ w ∈ B
      · simp only [hb, ↓reduceIte, mul_one]; linarith
      · simp only [hb, ↓reduceIte, mul_zero]
    · congr 1
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun w _ => {u} ∪ w) ?_ ?_ ?_ fun _ _ => rfl
      · intro w hw; simp only [mem_filter] at hw ⊢
        exact ⟨hw.2, mem_union_left _ (mem_singleton_self u)⟩
      · intro w₁ h1 w₂ h2 heq
        rw [← union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp (mem_filter.mp h1).1).2.1.symm,
          ← union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp (mem_filter.mp h2).1).2.1.symm,
          heq]
      · intro e he; obtain ⟨heB, hue⟩ := mem_filter.mp he
        have heL := hBL heB
        refine ⟨e \ {u}, mem_filter.mpr ⟨PureComplex.mem_linkLevel.mpr
          ⟨L.complex.down_closed (PureComplex.mem_level.mp heL).1 sdiff_subset,
            disjoint_sdiff_self_left,
            by rw [sdiff_union_of_subset (singleton_subset_iff.mpr hue)]
               exact (PureComplex.mem_level.mp heL).1,
            by rw [card_sdiff_of_subset (singleton_subset_iff.mpr hue),
              (PureComplex.mem_level.mp heL).2, card_singleton]⟩,
          by rwa [union_sdiff_of_subset (singleton_subset_iff.mpr hue)]⟩,
          union_sdiff_of_subset (singleton_subset_iff.mpr hue)⟩
  rw [h1, sum_comm]
  have h2 : ∑ e ∈ B, ∑ u ∈ S, (if u ∈ e then L.weight 2 e else 0) =
      ∑ e ∈ B, L.weight 2 e * ((e ∩ S).card : ℝ) := by
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, show S.filter (fun u => u ∈ e) = e ∩ S by
      ext u; simp only [mem_filter, mem_inter]; tauto]
  rw [h2, sum_filter, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rcases card_inter_eq_zero_or_one_or_two (hBL he) (S := S) with h0 | h1' | h2'
  · simp only [h0, Nat.cast_zero, mul_zero, zero_ne_one, ↓reduceIte, show (0 : ℕ) ≠ 2 by omega,
      add_zero]
  · simp only [h1', Nat.cast_one, mul_one, ↓reduceIte, show (1 : ℕ) ≠ 2 by omega, add_zero]
  · simp only [h2', Nat.cast_ofNat, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, mul_zero, zero_add]
    ring

omit [Group Γ] in
private theorem link_singleton_linkLevel_eq (W : WeightedPureComplex α d) {v u : α}
    (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hu : ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) (k : ℕ) :
    (W.link 1 {v} hv).complex.linkLevel {u} k = W.complex.linkLevel {v, u} k := by
  have h := W.complex.link_linkLevel_eq hv (mem_filter.mp hu).1 k
  rwa [show ({v} : Finset α) ∪ {u} = {v, u} by ext x; simp] at h

omit [Group Γ] in
private theorem link_singleton_condWeight_eq (W : WeightedPureComplex α d) {v u : α}
    (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hu : ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) {k : ℕ} (hk : 2 + k ≤ d)
    (σ : Finset α) :
    (W.link 1 {v} hv).condWeight 1 {u} k σ = W.condWeight 2 {v, u} k σ := by
  simpa only [show ({v} : Finset α) ∪ {u} = {v, u} by ext x; simp] using
    W.link_condWeight_eq (r := 1) (t := 1) (u := k) (σ := σ) hv hu (by omega)

/-- Link degree at `u ∈ X_v(1)` equals `W.edgeDefect φ {v, u}`. -/
private theorem link_deg_eq_edgeDefect (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {u : α} (hu : ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) :
    let L := W.link 1 {v} hv
    let B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
    ∑ w ∈ L.complex.linkLevel {u} 1,
        L.condWeight 1 {u} 1 w * (if {u} ∪ w ∈ B then (1 : ℝ) else 0) =
      W.edgeDefect φ {v, u} := by
  intro L B
  have hL : L.complex.linkLevel {u} 1 = W.complex.linkLevel {v, u} 1 :=
    W.link_singleton_linkLevel_eq hv hu 1
  rw [hL]; unfold edgeDefect
  refine sum_congr rfl fun w hw => ?_
  rw [W.link_singleton_condWeight_eq hv hu (by omega) w]; congr 1
  have hwL : w ∈ L.complex.linkLevel {u} 1 := hL ▸ hw
  have hwm := PureComplex.mem_linkLevel.mp hwL
  have huw_in : {u} ∪ w ∈ W.complex.linkLevel {v} 2 := by
    have hmf := mem_filter.mp hwm.2.2.1
    refine PureComplex.mem_linkLevel.mpr ⟨by rw [union_comm]; exact hmf.1,
      by rw [union_comm]; exact hmf.2.1, by rw [union_comm {u} w]; exact hmf.2.2, ?_⟩
    rw [card_union_of_disjoint hwm.2.1.symm, card_singleton, hwm.2.2.2]
  have heq_tri : ({v} : Finset α) ∪ ({u} ∪ w) = {v, u} ∪ w := by
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  by_cases hbad : {v, u} ∪ w ∈ φ.badTriangles
  · simp only [B, mem_filter, huw_in, true_and, heq_tri, hbad, ↓reduceIte]
  · simp only [B, mem_filter, huw_in, true_and, heq_tri, hbad, ↓reduceIte]

/-- Markov bound on the high-edge-defect subset `S_v = {u ∈ X_v(1) : ρ({v, u}) ≥ θ}`. -/
private theorem markov_heavy_link_verts (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} (hθ : 0 < θ) :
    let L := W.link 1 {v} hv
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    ∑ u ∈ S, L.weight 1 {u} ≤ W.vertexStarDefect φ v / θ := by
  intro L S
  set B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
  have hwt2 : ∀ e, L.weight 2 e = W.condWeight 1 {v} 2 e :=
    fun e => W.link_weight_eq hv (by omega)
  have htot : ∑ u ∈ L.complex.verts, L.weight 1 {u} * W.edgeDefect φ {v, u} =
      W.vertexStarDefect φ v := by
    have hbij : ∑ u ∈ L.complex.verts, L.weight 1 {u} * W.edgeDefect φ {v, u} =
        ∑ s ∈ L.complex.level 1, L.weight 1 s * ∑ w ∈ L.complex.linkLevel s 1,
          L.condWeight 1 s 1 w * (if s ∪ w ∈ B then (1 : ℝ) else 0) := by
      refine sum_bij (fun u _ => {u})
        (fun u hu => PureComplex.mem_level.mpr ⟨L.complex.mem_verts_iff.mp hu, card_singleton u⟩)
        (fun _ _ _ _ h => singleton_injective h)
        (fun s hs => by obtain ⟨u, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hs).2
                        exact ⟨u, L.complex.mem_verts_iff.mpr (PureComplex.mem_level.mp hs).1, rfl⟩)
        fun u hu => by rw [W.link_deg_eq_edgeDefect hd φ hv (PureComplex.mem_level.mpr
          ⟨L.complex.mem_verts_iff.mp hu, card_singleton u⟩)]
    rw [hbij, L.sum_chain_rule_union (r := 1) (t := 1) (fun e => if e ∈ B then (1 : ℝ) else 0)]
    unfold vertexStarDefect
    refine sum_congr rfl fun e he => ?_
    rw [hwt2 e]
    simp only [B, mem_filter, he, true_and]
  have hmark : θ * ∑ u ∈ S, L.weight 1 {u} ≤
      ∑ u ∈ L.complex.verts, L.weight 1 {u} * W.edgeDefect φ {v, u} := by
    rw [mul_sum]
    calc ∑ u ∈ S, θ * L.weight 1 {u}
        ≤ ∑ u ∈ S, L.weight 1 {u} * W.edgeDefect φ {v, u} :=
          sum_le_sum fun u hu => by
            have hρ := (mem_filter.mp hu).2; nlinarith [L.weight_nonneg 1 {u}]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
          mul_nonneg (L.weight_nonneg 1 {u}) (W.edgeDefect_nonneg φ {v, u})
  exact (le_div_iff₀' hθ).mpr (htot ▸ hmark)

/-- Helper: `{x, y, z}.powersetCard 2 = {{x, y}, {y, z}, {z, x}}` for distinct `x, y, z`. -/
private theorem triple_powersetCard_two {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).powersetCard 2 = {{x, y}, {y, z}, {z, x}} := by
  ext e; simp only [mem_powersetCard, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hes, hec⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hec
    have ha := hes (mem_insert_self a {b})
    have hb := hes (mem_insert_of_mem (mem_singleton_self b))
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (pair_comm _ _))
    · exact Or.inl (pair_comm _ _)
    · exact (hab rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exact (hab rfl).elim
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun a ha => by
        simp only [mem_insert, mem_singleton] at ha ⊢; tauto, card_pair hxy⟩
    · exact ⟨fun a ha => by
        simp only [mem_insert, mem_singleton] at ha ⊢; tauto, card_pair hyz⟩
    · exact ⟨fun a ha => by
        simp only [mem_insert, mem_singleton] at ha ⊢; tauto, card_pair hxz.symm⟩

/-- Helper: in a triangle `{u, w, z} ∈ linkLevel {v} 3`, if `{v, u, w}` is the unique bad
vertical triangle above its edges, then `{u, w, z}` itself is bad. -/
private theorem bad_tri_of_link_edge (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v u w z : α} (h : ({u, w, z} : Finset α) ∈ W.complex.linkLevel {v} 3)
    (huw : u ≠ w) (hwz : w ≠ z) (hzu : z ≠ u)
    (hbad : ({v} : Finset α) ∪ {u, w} ∈ φ.badTriangles)
    (hf1 : ({v} : Finset α) ∪ {w, z} ∉ φ.badTriangles)
    (hf2 : ({v} : Finset α) ∪ {z, u} ∉ φ.badTriangles) :
    ({u, w, z} : Finset α) ∈ φ.badTriangles := by
  have hm := PureComplex.mem_linkLevel.mp h
  have mk3 : ∀ a b : α, a ≠ b → ({a, b} : Finset α) ⊆ {u, w, z} →
      ({v, a, b} : Finset α) ∈ W.complex.level 3 := fun a b hab hsub =>
    PureComplex.mem_level.mpr
      ⟨W.complex.down_closed hm.2.2.1 (fun c hc => by
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with hcv | hca | hcb
        · rw [hcv]; exact mem_union_right _ (mem_singleton_self v)
        · rw [hca]; exact mem_union_left _ (hsub (mem_insert_self a {b}))
        · rw [hcb]; exact mem_union_left _ (hsub (mem_insert_of_mem (mem_singleton_self b)))),
        by rw [show ({v, a, b} : Finset α) = {a, b} ∪ {v} by
            ext c; simp only [mem_union, mem_insert, mem_singleton]; tauto,
          card_union_of_disjoint (hm.2.1.mono_left hsub), card_pair hab, card_singleton]⟩
  have heq : ∀ a b : α, ({v} : Finset α) ∪ {a, b} = {v, a, b} := fun a b => by
    ext c; simp only [mem_union, mem_insert, mem_singleton]
  exact W.bad_triangle_of_unique_bad_edge
    (W.complex.linkLevel_subset_level {v} 3 h)
    (mk3 u w huw (fun c hc => by simp only [mem_insert, mem_singleton] at hc ⊢; tauto))
    (mk3 w z hwz (fun c hc => by simp only [mem_insert, mem_singleton] at hc ⊢; tauto))
    (mk3 z u hzu (fun c hc => by simp only [mem_insert, mem_singleton] at hc ⊢; tauto))
    (by rwa [heq] at hbad) (by rwa [heq] at hf1) (by rwa [heq] at hf2)

/-- Helper `Finset.mem` reduction for `t.powersetCard 1 = {{x}, {y}, {z}}`. -/
private theorem triple_powersetCard_one {x y z : α} :
    ({x, y, z} : Finset α).powersetCard 1 = {{x}, {y}, {z}} := by
  ext e; simp only [mem_powersetCard, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hes, hec⟩; obtain ⟨a, rfl⟩ := card_eq_one.mp hec
    have ha := hes (mem_singleton_self a); simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [true_or, or_true]
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨singleton_subset_iff.mpr (by simp only [mem_insert, mem_singleton, true_or, or_true]),
        card_singleton _⟩

/-- Helper rewriting the wedge condition at a single corner `a` of `{a, b, c}`. -/
private theorem wedge_indicator_iff (B : Finset (Finset α)) (S : Finset α)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    (¬ ({a} : Finset α) ⊆ S ∧ ∀ u ∈ ({a, b, c} : Finset α) \ {a}, {a} ∪ {u} ∈ B) ↔
      a ∉ S ∧ {a, b} ∈ B ∧ {a, c} ∈ B := by
  rw [singleton_subset_iff]; refine and_congr Iff.rfl ⟨fun h => ?_, fun ⟨h1, h2⟩ u hu => ?_⟩
  · have h1 := h b (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self b {c}),
      by simp only [mem_singleton, hab.symm, not_false_eq_true]⟩)
    have h2 := h c (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)),
      by simp only [mem_singleton, hac.symm, not_false_eq_true]⟩)
    simp only [singleton_union] at h1 h2; exact ⟨h1, h2⟩
  · simp only [mem_sdiff, mem_insert, mem_singleton] at hu
    rcases hu.1 with rfl | rfl | rfl
    · exact (hu.2 rfl).elim
    · simpa only [singleton_union] using h1
    · simpa only [singleton_union] using h2

/-- Three-proposition wedge/unique-edge indicator inequality: `e₁+e₂+e₃ ≤ 2*(w₁+w₂+w₃) + t`. -/
private theorem three_edge_wedge_ind_le (P₁ P₂ P₃ Q : Prop)
    [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable Q]
    (h1 : P₁ → ¬ P₂ → ¬ P₃ → Q) (h2 : ¬ P₁ → P₂ → ¬ P₃ → Q) (h3 : ¬ P₁ → ¬ P₂ → P₃ → Q) :
    (if P₁ then (1 : ℝ) else 0) + (if P₂ then 1 else 0) + (if P₃ then 1 else 0) ≤
      2 * ((if P₁ ∧ P₃ then (1 : ℝ) else 0) + (if P₁ ∧ P₂ then 1 else 0) +
           (if P₂ ∧ P₃ then 1 else 0)) + (if Q then 1 else 0) := by
  have hQ0 : (0 : ℝ) ≤ if Q then 1 else 0 := by split_ifs <;> norm_num
  by_cases c1 : P₁ <;> by_cases c2 : P₂ <;> by_cases c3 : P₃
  · simp only [c1, c2, c3, and_self, ↓reduceIte]; linarith
  · simp only [c1, c2, c3, and_self, and_false, ↓reduceIte]; linarith
  · simp only [c1, c2, c3, and_self, and_false, false_and, ↓reduceIte]; linarith
  · simp only [c1, c2, c3, h1 c1 c2 c3, and_false, ↓reduceIte]; norm_num
  · simp only [c1, c2, c3, and_self, false_and, ↓reduceIte]; linarith
  · simp only [c1, c2, c3, h2 c1 c2 c3, and_false, false_and, ↓reduceIte]; norm_num
  · simp only [c1, c2, c3, h3 c1 c2 c3, and_false, false_and, ↓reduceIte]; norm_num
  · simp only [c1, c2, c3, and_false, ↓reduceIte]; linarith

/-- Helper summing over `t.powersetCard 2` and `t.powersetCard 1` for `{x, y, z}`. -/
private theorem triple_sum_powersetCard_two {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : Finset α → ℝ) :
    ∑ e ∈ ({x, y, z} : Finset α).powersetCard 2, f e = f {x, y} + f {y, z} + f {z, x} := by
  have hne1 : ({x, y} : Finset α) ≠ {y, z} := fun h => hxz (by
    have hx : x ∈ ({y, z} : Finset α) := h ▸ mem_insert_self x {y}
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> tauto)
  have hne2 : ({x, y} : Finset α) ≠ {z, x} := fun h => hyz (by
    have hy : y ∈ ({z, x} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self y)
    simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> tauto)
  have hne3 : ({y, z} : Finset α) ≠ {z, x} := fun h => hxy.symm (by
    have hy : y ∈ ({z, x} : Finset α) := h ▸ mem_insert_self y {z}
    simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> tauto)
  rw [triple_powersetCard_two hxy hxz hyz,
    sum_insert (by simp only [mem_insert, mem_singleton, hne1, hne2, or_self, not_false_eq_true]),
    sum_insert (by simp only [mem_singleton, hne3, not_false_eq_true]), sum_singleton]; ring

/-- Helper deleting a pair from a `3`-element set `{a, b, c}`. -/
private theorem triple_sdiff_pair {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α) \ {a, b} = {c} := by
  ext u; simp only [mem_sdiff, mem_insert, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · rcases h1 with rfl | rfl | rfl
    · exact (h2 (Or.inl rfl)).elim
    · exact (h2 (Or.inr rfl)).elim
    · rfl
  · subst h; exact ⟨Or.inr (Or.inr rfl), fun h => by
      rcases h with r | r <;> [exact hac r.symm; exact hbc r.symm]⟩

/-- Helper rewriting the disjoint edge/wedge case inside `triple_sum_B0_core`. -/
private theorem triple_sum_B0_disjoint (B : Finset (Finset α)) (S : Finset α)
    (T0 : Finset (Finset α)) {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (h1 : {x, y} ∈ B → {y, z} ∉ B → {z, x} ∉ B → ({x, y, z} : Finset α) ∈ T0)
    (h2 : {x, y} ∉ B → {y, z} ∈ B → {z, x} ∉ B → ({x, y, z} : Finset α) ∈ T0)
    (h3 : {x, y} ∉ B → {y, z} ∉ B → {z, x} ∈ B → ({x, y, z} : Finset α) ∈ T0) :
    let B0 := B.filter (fun e => (e ∩ S).card = 0)
    (if ({x, y} : Finset α) ∈ B0 then (1 : ℝ) else 0) +
      (if ({y, z} : Finset α) ∈ B0 then 1 else 0) +
      (if ({z, x} : Finset α) ∈ B0 then 1 else 0) ≤
      2 * ((if ¬ ({x} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {x}, {x} ∪ {u} ∈ B
              then (1 : ℝ) else 0) +
           (if ¬ ({y} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {y}, {y} ∪ {u} ∈ B
              then 1 else 0) +
           (if ¬ ({z} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {z}, {z} ∪ {u} ∈ B
              then 1 else 0)) +
      (if ({x, y, z} : Finset α) ∈ T0 then 1 else 0) := by
  intro B0
  have hB0 : ∀ a b : α, a ∉ S → b ∉ S → (({a, b} : Finset α) ∈ B0 ↔ {a, b} ∈ B) := by
    intro a b ha hb
    simp only [B0, mem_filter, card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_insert,
      mem_singleton]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, fun c ⟨hc, hcs⟩ => by
      rcases hc with rfl | rfl <;> contradiction⟩⟩
  have hy_s : ({y, x, z} : Finset α) = {x, y, z} := by
    ext a; simp only [mem_insert, mem_singleton]; exact or_left_comm
  have hz_s : ({z, y, x} : Finset α) = {x, y, z} := by
    ext a; simp only [mem_insert, mem_singleton]; tauto
  have hxW : (¬ ({x} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {x}, {x} ∪ {u} ∈ B) ↔
      x ∉ S ∧ {x, y} ∈ B ∧ {z, x} ∈ B := by
    rw [wedge_indicator_iff B S hxy hxz, pair_comm x z]
  have hyW : (¬ ({y} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {y}, {y} ∪ {u} ∈ B) ↔
      y ∉ S ∧ {x, y} ∈ B ∧ {y, z} ∈ B := by
    rw [← hy_s, wedge_indicator_iff B S hxy.symm hyz, pair_comm y x]
  have hzW : (¬ ({z} : Finset α) ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ {z}, {z} ∪ {u} ∈ B) ↔
      z ∉ S ∧ {y, z} ∈ B ∧ {z, x} ∈ B := by
    rw [← hz_s, wedge_indicator_iff B S hyz.symm hxz.symm, pair_comm z y]
  rw [if_congr (hB0 x y hx hy) rfl rfl, if_congr (hB0 y z hy hz) rfl rfl,
    if_congr (hB0 z x hz hx) rfl rfl,
    if_congr (show _ ↔ {x, y} ∈ B ∧ {z, x} ∈ B from
      ⟨fun h => (hxW.mp h).2, fun h => hxW.mpr ⟨hx, h⟩⟩) rfl rfl,
    if_congr (show _ ↔ {x, y} ∈ B ∧ {y, z} ∈ B from
      ⟨fun h => (hyW.mp h).2, fun h => hyW.mpr ⟨hy, h⟩⟩) rfl rfl,
    if_congr (show _ ↔ {y, z} ∈ B ∧ {z, x} ∈ B from
      ⟨fun h => (hzW.mp h).2, fun h => hzW.mpr ⟨hz, h⟩⟩) rfl rfl]
  exact three_edge_wedge_ind_le ({x, y} ∈ B) ({y, z} ∈ B) ({z, x} ∈ B)
    (({x, y, z} : Finset α) ∈ T0) h1 h2 h3

/-- Pointwise `3`-edge case analysis helper on distinct vertices `x, y, z`. -/
private theorem triple_sum_B0_core (B : Finset (Finset α)) (S : Finset α)
    (T0 : Finset (Finset α)) {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : {x, y} ∈ B → {y, z} ∉ B → {z, x} ∉ B → x ∉ S → y ∉ S → z ∉ S →
      ({x, y, z} : Finset α) ∈ T0)
    (h2 : {x, y} ∉ B → {y, z} ∈ B → {z, x} ∉ B → x ∉ S → y ∉ S → z ∉ S →
      ({x, y, z} : Finset α) ∈ T0)
    (h3 : {x, y} ∉ B → {y, z} ∉ B → {z, x} ∈ B → x ∉ S → y ∉ S → z ∉ S →
      ({x, y, z} : Finset α) ∈ T0) :
    let B0 := B.filter (fun e => (e ∩ S).card = 0)
    let SA := S.image (fun u => ({u} : Finset α))
    ∑ e ∈ ({x, y, z} : Finset α).powersetCard 2, (if e ∈ B0 then (1 : ℝ) else 0) ≤
      ∑ e ∈ ({x, y, z} : Finset α).powersetCard 2,
        (if e ∈ B0 ∧ ({x, y, z} : Finset α) \ e ∈ SA then (1 : ℝ) else 0) +
      2 * ∑ s ∈ ({x, y, z} : Finset α).powersetCard 1,
        (if ¬ s ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) +
      (if ({x, y, z} : Finset α) ∈ T0 then (1 : ℝ) else 0) := by
  intro B0 SA
  have hsum1 : ∀ f : Finset α → ℝ,
      ∑ s ∈ ({x, y, z} : Finset α).powersetCard 1, f s = f {x} + f {y} + f {z} := fun f => by
    rw [triple_powersetCard_one,
      sum_insert (by simp only [mem_insert, mem_singleton, singleton_inj, hxy, hxz, or_self,
        not_false_eq_true]),
      sum_insert (by simp only [mem_singleton, singleton_inj, hyz, not_false_eq_true]),
      sum_singleton]; ring
  have hd_yz : ({x, y, z} : Finset α) \ {y, z} = {x} := by
    rw [show ({x, y, z} : Finset α) = {y, z, x} by
      ext a; simp only [mem_insert, mem_singleton]; tauto]
    exact triple_sdiff_pair hyz hxy.symm hxz.symm
  have hd_zx : ({x, y, z} : Finset α) \ {z, x} = {y} := by
    rw [show ({x, y, z} : Finset α) = {z, x, y} by
      ext a; simp only [mem_insert, mem_singleton]; tauto]
    exact triple_sdiff_pair hxz.symm hyz.symm hxy
  rw [triple_sum_powersetCard_two hxy hxz hyz, triple_sum_powersetCard_two hxy hxz hyz, hsum1,
    triple_sdiff_pair hxy hxz hyz, hd_yz, hd_zx]
  have hnn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by
    split_ifs <;> norm_num
  have hkill : ∀ a b : α, (a ∈ S ∨ b ∈ S) →
      (if ({a, b} : Finset α) ∈ B0 then (1 : ℝ) else 0) = 0 := fun a b hab => by
    have hnot : ({a, b} : Finset α) ∉ B0 := fun hm => by
      have hem := card_eq_zero.mp (mem_filter.mp hm).2
      rcases hab with ha | hb
      · exact (notMem_empty a) (hem ▸ mem_inter.mpr ⟨mem_insert_self a {b}, ha⟩)
      · exact (notMem_empty b) (hem ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self b), hb⟩)
    simp only [hnot, ↓reduceIte]
  have hkeep : ∀ a b c : α, c ∈ S → (if ({a, b} : Finset α) ∈ B0 then (1 : ℝ) else 0) =
      if ({a, b} : Finset α) ∈ B0 ∧ {c} ∈ SA then 1 else 0 := fun a b c hc =>
    if_congr ⟨fun h => ⟨h, mem_image.mpr ⟨c, hc, rfl⟩⟩, fun h => h.1⟩ rfl rfl
  have hWnn : ∀ s : Finset α,
      (0 : ℝ) ≤ if ¬ s ⊆ S ∧ ∀ u ∈ ({x, y, z} : Finset α) \ s, s ∪ {u} ∈ B then 1 else 0 :=
    fun s => hnn _
  by_cases hx : x ∈ S
  · rw [hkill x y (Or.inl hx), hkill z x (Or.inr hx), hkeep y z x hx]
    linarith [hnn ({x, y} ∈ B0 ∧ {z} ∈ SA), hnn ({z, x} ∈ B0 ∧ {y} ∈ SA),
      hWnn {x}, hWnn {y}, hWnn {z}, hnn (({x, y, z} : Finset α) ∈ T0)]
  · by_cases hy : y ∈ S
    · rw [hkill x y (Or.inr hy), hkill y z (Or.inl hy), hkeep z x y hy]
      linarith [hnn ({x, y} ∈ B0 ∧ {z} ∈ SA), hnn ({y, z} ∈ B0 ∧ {x} ∈ SA),
        hWnn {x}, hWnn {y}, hWnn {z}, hnn (({x, y, z} : Finset α) ∈ T0)]
    · by_cases hz : z ∈ S
      · rw [hkill y z (Or.inr hz), hkill z x (Or.inl hz), hkeep x y z hz]
        linarith [hnn ({y, z} ∈ B0 ∧ {x} ∈ SA), hnn ({z, x} ∈ B0 ∧ {y} ∈ SA),
          hWnn {x}, hWnn {y}, hWnn {z}, hnn (({x, y, z} : Finset α) ∈ T0)]
      · have hcore := triple_sum_B0_disjoint B S T0 hxy hxz hyz hx hy hz
          (fun a b c => h1 a b c hx hy hz) (fun a b c => h2 a b c hx hy hz)
          (fun a b c => h3 a b c hx hy hz)
        linarith [hcore, hnn ({x, y} ∈ B0 ∧ {z} ∈ SA), hnn ({y, z} ∈ B0 ∧ {x} ∈ SA),
          hnn ({z, x} ∈ B0 ∧ {y} ∈ SA)]

/-- Instantiating `triple_sum_B0_core` on `t ∈ X_v(3)` inside `L = W.link 1 {v} hv`. -/
private theorem triangle_sum_B0_le (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    {v : α} (_ : ({v} : Finset α) ∈ W.complex.level 1) (S : Finset α)
    {t : Finset α} (ht : t ∈ W.complex.linkLevel {v} 3) :
    let B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
    let B0 := B.filter (fun e => (e ∩ S).card = 0)
    let SA := S.image (fun u => ({u} : Finset α))
    let T0 := (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles ∧ Disjoint t S)
    ∑ e ∈ t.powersetCard 2, (if e ∈ B0 then (1 : ℝ) else 0) ≤
      ∑ e ∈ t.powersetCard 2, (if e ∈ B0 ∧ t \ e ∈ SA then (1 : ℝ) else 0) +
      2 * ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) +
      (if t ∈ T0 then (1 : ℝ) else 0) := by
  intro B B0 SA T0
  have htm := PureComplex.mem_linkLevel.mp ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp htm.2.2.2
  have heL : ∀ a b : α, a ≠ b → ({a, b} : Finset α) ⊆ {x, y, z} →
      ({a, b} : Finset α) ∈ W.complex.linkLevel {v} 2 := fun a b hab hsub =>
    PureComplex.mem_linkLevel.mpr ⟨W.complex.down_closed htm.1 hsub, htm.2.1.mono_left hsub,
      W.complex.down_closed htm.2.2.1 (union_subset_union_left hsub), card_pair hab⟩
  have hxyL := heL x y hxy (fun a ha => by simp only [mem_insert, mem_singleton] at ha ⊢; tauto)
  have hyzL := heL y z hyz (fun a ha => by simp only [mem_insert, mem_singleton] at ha ⊢; tauto)
  have hzxL := heL z x hxz.symm (fun a ha => by
    simp only [mem_insert, mem_singleton] at ha ⊢; tauto)
  have hdisj : x ∉ S → y ∉ S → z ∉ S → Disjoint ({x, y, z} : Finset α) S := fun hx hy hz =>
    disjoint_left.mpr fun a ha => by
      simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption
  have hperm1 : ({y, z, x} : Finset α) = {x, y, z} := by
    ext a; simp only [mem_insert, mem_singleton]; tauto
  have hperm2 : ({z, x, y} : Finset α) = {x, y, z} := by
    ext a; simp only [mem_insert, mem_singleton]; tauto
  refine triple_sum_B0_core B S T0 hxy hxz hyz ?_ ?_ ?_
  · intro h1 h2 h3 hx hy hz
    exact mem_filter.mpr ⟨ht, W.bad_tri_of_link_edge φ ht hxy hyz hxz.symm
      (mem_filter.mp h1).2 (fun hb => h2 (mem_filter.mpr ⟨hyzL, hb⟩))
      (fun hb => h3 (mem_filter.mpr ⟨hzxL, hb⟩)), hdisj hx hy hz⟩
  · intro h1 h2 h3 hx hy hz
    refine mem_filter.mpr ⟨ht, ?_, hdisj hx hy hz⟩
    rw [← hperm1]
    exact W.bad_tri_of_link_edge φ (hperm1.symm ▸ ht) hyz hxz.symm hxy
      (mem_filter.mp h2).2 (fun hb => h3 (mem_filter.mpr ⟨hzxL, hb⟩))
      (fun hb => h1 (mem_filter.mpr ⟨hxyL, hb⟩))
  · intro h1 h2 h3 hx hy hz
    refine mem_filter.mpr ⟨ht, ?_, hdisj hx hy hz⟩
    rw [← hperm2]
    exact W.bad_tri_of_link_edge φ (hperm2.symm ▸ ht) hxz.symm hxy hyz
      (mem_filter.mp h3).2 (fun hb => h1 (mem_filter.mpr ⟨hxyL, hb⟩))
      (fun hb => h2 (mem_filter.mpr ⟨hyzL, hb⟩))

omit [Group Γ] in
/-- Double-counting rewrite for light-vertex wedges inside `L = W.link 1 {v} hv`. -/
private theorem light_vertex_wedge_sum_eq {k : ℕ} (L : WeightedPureComplex α k)
    (S : Finset α) (B : Finset (Finset α)) :
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) =
      3 * ∑ s ∈ L.complex.level 1, L.weight 1 s *
        (if s ⊆ S then (0 : ℝ) else ∑ e ∈ (L.complex.linkLevel s 2).filter
          (fun e => ∀ u ∈ e, s ∪ {u} ∈ B), L.condWeight 1 s 2 e) := by
  rw [mul_sum]
  trans ∑ s ∈ L.complex.level 1, ∑ e ∈ L.complex.linkLevel s 2,
      L.weight 3 (s ∪ e) * (if ¬ s ⊆ S ∧ ∀ u ∈ e, s ∪ {u} ∈ B then (1 : ℝ) else 0)
  · trans ∑ s ∈ L.complex.level 1, ∑ t ∈ (L.complex.level 3).filter (fun t => s ⊆ t),
        L.weight 3 t * (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0)
    · simp only [sum_filter]; rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      have hpow : (L.complex.level 1).filter (fun s => s ⊆ t) = t.powersetCard 1 := by
        ext s; simp only [mem_filter, PureComplex.mem_level, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, hst⟩ => ⟨hst, hc⟩,
          fun ⟨hst, hc⟩ => ⟨⟨L.complex.down_closed (PureComplex.mem_level.mp ht).1 hst, hc⟩, hst⟩⟩
      rw [mul_sum, ← hpow, sum_filter]
    · refine sum_congr rfl fun s hs => (sum_bij (fun e _ => s ∪ e)
        (fun e he => by
          have hm := PureComplex.mem_linkLevel.mp he
          exact mem_filter.mpr ⟨PureComplex.mem_level.mpr ⟨by rw [union_comm]; exact hm.2.2.1,
            by rw [card_union_of_disjoint hm.2.1.symm, (PureComplex.mem_level.mp hs).2,
              hm.2.2.2]⟩, subset_union_left⟩)
        (fun e₁ h1 e₂ h2 heq => by
          rw [← union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp h1).2.1.symm,
            ← union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp h2).2.1.symm, heq])
        (fun t ht => by
          obtain ⟨htL, hst⟩ := mem_filter.mp ht
          exact ⟨t \ s, PureComplex.mem_linkLevel.mpr
            ⟨L.complex.down_closed (PureComplex.mem_level.mp htL).1 sdiff_subset,
              disjoint_sdiff_self_left,
              by rw [sdiff_union_of_subset hst]; exact (PureComplex.mem_level.mp htL).1,
              by rw [card_sdiff_of_subset hst, (PureComplex.mem_level.mp htL).2,
                (PureComplex.mem_level.mp hs).2]⟩, union_sdiff_of_subset hst⟩)
        fun e he => by rw [union_sdiff_cancel_left (PureComplex.mem_linkLevel.mp he).2.1.symm]).symm
  · refine sum_congr rfl fun s hs => ?_
    by_cases hsub : s ⊆ S
    · simp only [hsub, not_true_eq_false, false_and, ↓reduceIte, mul_zero, sum_const_zero]
    · simp only [hsub, not_false_eq_true, true_and, ↓reduceIte, sum_filter, mul_sum]
      refine sum_congr rfl fun e he => ?_
      have hwm := L.weight_mul_condWeight hs he
      rw [show ((1 + 2 : ℕ).choose 2 : ℝ) = 3 by norm_num, union_comm e s] at hwm
      split_ifs with hall
      · linarith
      · simp only [mul_zero]

/-- Pointwise spectral edge-density bound for the link of a single light vertex `x ∈ X_v(1)`. -/
private theorem light_vertex_wedge_point_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 ≤ θ)
    {s : Finset α} (hs : s ∈ (W.link 1 {v} hv).complex.level 1) :
    let L := W.link 1 {v} hv
    let B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    (if s ⊆ S then (0 : ℝ) else ∑ e ∈ (L.complex.linkLevel s 2).filter
        (fun e => ∀ u ∈ e, s ∪ {u} ∈ B), L.condWeight 1 s 2 e) ≤
      (θ + lam) * ∑ w ∈ L.complex.linkLevel s 1,
        L.condWeight 1 s 1 w * (if s ∪ w ∈ B then (1 : ℝ) else 0) := by
  intro L B S
  obtain ⟨x, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hs).2
  by_cases hxS : ({x} : Finset α) ⊆ S
  · simp only [hxS, ↓reduceIte]; rw [W.link_deg_eq_edgeDefect hd φ hv hs]
    exact mul_nonneg (add_nonneg hθ hW.1) (W.edgeDefect_nonneg φ _)
  · simp only [hxS, ↓reduceIte]
    have hx_lt : W.edgeDefect φ {v, x} < θ := by
      by_contra hge
      exact hxS (singleton_subset_iff.mpr (mem_filter.mpr
        ⟨L.complex.mem_verts_iff.mpr (PureComplex.mem_level.mp hs).1, not_lt.mp hge⟩))
    let Ls := L.link 1 {x} hs
    let N : Finset α := Ls.complex.verts.filter (fun u => {x, u} ∈ B)
    have hLs1 : ∀ w, Ls.weight 1 w = L.condWeight 1 {x} 1 w :=
      fun _ => L.link_weight_eq hs (by omega)
    have hLs2 : ∀ e, Ls.weight 2 e = L.condWeight 1 {x} 2 e :=
      fun _ => L.link_weight_eq hs (by omega)
    have hN_mass : ∑ u ∈ N, Ls.weight 1 {u} = W.edgeDefect φ {v, x} := by
      rw [← W.link_deg_eq_edgeDefect hd φ hv hs, show ∑ u ∈ N, Ls.weight 1 {u} =
        ∑ w ∈ L.complex.linkLevel {x} 1,
          L.condWeight 1 {x} 1 w * (if {x} ∪ w ∈ B then (1 : ℝ) else 0) by
        rw [sum_filter]
        refine sum_bij (fun u _ => {u})
          (fun u hu => PureComplex.mem_level.mpr
            ⟨Ls.complex.mem_verts_iff.mp hu, card_singleton u⟩)
          (fun _ _ _ _ h => singleton_injective h)
          (fun w hw => by
            obtain ⟨u, rfl⟩ := card_eq_one.mp (PureComplex.mem_linkLevel.mp hw).2.2.2
            exact ⟨u, Ls.complex.mem_verts_iff.mpr (PureComplex.mem_level.mp hw).1, rfl⟩)
          fun u _ => by rw [hLs1 {u}, show ({x} : Finset α) ∪ {u} = {x, u} by ext a; simp]
                        by_cases h : {x, u} ∈ B <;> simp [h]]
    have hsub_eq : (L.complex.linkLevel {x} 2).filter (fun e => ∀ u ∈ e, {x} ∪ {u} ∈ B) =
        (Ls.complex.level 2).filter (fun e => e ⊆ N) := by
      ext e; simp only [mem_filter, subset_iff]
      exact ⟨fun ⟨he, hu⟩ => ⟨he, fun u hue => mem_filter.mpr
        ⟨Ls.complex.mem_verts_iff.mpr (Ls.complex.down_closed (PureComplex.mem_level.mp he).1
          (singleton_subset_iff.mpr hue)), by simpa only [singleton_union] using hu u hue⟩⟩,
        fun ⟨he, hu⟩ => ⟨he, fun u hue => by
          simpa only [singleton_union] using (mem_filter.mp (hu hue)).2⟩⟩
    have he_le := Ls.weight_edges_within_le (by omega) ((hW.link hv).link hs) (S := N)
      (fun u hu => PureComplex.mem_level.mpr
        ⟨Ls.complex.mem_verts_iff.mp (mem_filter.mp hu).1, card_singleton u⟩)
    rw [hsub_eq, show ∑ e ∈ (Ls.complex.level 2).filter (fun e => e ⊆ N), L.condWeight 1 {x} 2 e =
      ∑ e ∈ (Ls.complex.level 2).filter (fun e => e ⊆ N), Ls.weight 2 e from
        sum_congr rfl fun _ _ => (hLs2 _).symm, W.link_deg_eq_edgeDefect hd φ hv hs]
    rw [hN_mass] at he_le
    set ρ := W.edgeDefect φ {v, x}; have hρ0 : 0 ≤ ρ := W.edgeDefect_nonneg φ {v, x}
    calc _ ≤ ρ ^ 2 + lam * ρ * (1 - ρ) := he_le
      _ ≤ (θ + lam) * ρ := by nlinarith [hW.1]

/-- Term (ii) upper bound: light-vertex wedge sum `≤ 3 * (θ + λ) * μ_v`. -/
private theorem light_vertex_wedge_sum_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    let L := W.link 1 {v} hv
    let B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) ≤
      3 * (θ + lam) * W.vertexStarDefect φ v := by
  intro L B S
  have hwt2 : ∀ e, L.weight 2 e = W.condWeight 1 {v} 2 e := fun _ => W.link_weight_eq hv (by omega)
  rw [light_vertex_wedge_sum_eq L S B]
  have hsum := sum_le_sum fun s (hs : s ∈ L.complex.level 1) =>
    mul_le_mul_of_nonneg_left (W.light_vertex_wedge_point_le hd hW φ hv hθ hs)
      (L.weight_nonneg 1 s)
  have hRHS : ∑ s ∈ L.complex.level 1, L.weight 1 s *
        ((θ + lam) * ∑ w ∈ L.complex.linkLevel s 1,
          L.condWeight 1 s 1 w * (if s ∪ w ∈ B then (1 : ℝ) else 0)) =
      (θ + lam) * W.vertexStarDefect φ v := by
    have hm : ∑ s ∈ L.complex.level 1, L.weight 1 s * ∑ w ∈ L.complex.linkLevel s 1,
          L.condWeight 1 s 1 w * (if s ∪ w ∈ B then (1 : ℝ) else 0) =
        W.vertexStarDefect φ v := by
      rw [L.sum_chain_rule_union (r := 1) (t := 1) (fun e => if e ∈ B then (1 : ℝ) else 0)]
      unfold vertexStarDefect
      exact sum_congr rfl fun e he => by rw [hwt2 e]; simp only [B, mem_filter, he, true_and]
    rw [← hm, mul_sum]; exact sum_congr rfl fun s _ => by ring
  linarith [hsum.trans_eq hRHS]

omit [Group Γ] in
/-- Triangle count with `|t ∩ S| ≥ 2` is bounded by `3 * Pr[e ⊆ S]`. -/
private theorem prob_two_in_S_le_three_edges {k : ℕ} (L : WeightedPureComplex α k)
    (hk : 3 ≤ k) (S : Finset α) :
    ∑ t ∈ (L.complex.level 3).filter (fun t => 2 ≤ (t ∩ S).card), L.weight 3 t ≤
      3 * ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e := by
  have h1 : ∀ t ∈ L.complex.level 3, (if 2 ≤ (t ∩ S).card then (1 : ℝ) else 0) ≤
      ((t.powersetCard 2).filter (fun e => e ⊆ S)).card := fun t _ => by
    split_ifs with h
    · obtain ⟨e, heS, hec⟩ := exists_subset_card_eq h
      have hm : e ∈ (t.powersetCard 2).filter (fun e => e ⊆ S) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heS.trans inter_subset_left, hec⟩,
          heS.trans inter_subset_right⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨e, hm⟩ : 1 ≤ _)
    · exact Nat.cast_nonneg _
  calc ∑ t ∈ (L.complex.level 3).filter (fun t => 2 ≤ (t ∩ S).card), L.weight 3 t
      = ∑ t ∈ L.complex.level 3, L.weight 3 t * (if 2 ≤ (t ∩ S).card then 1 else 0) := by
        rw [sum_filter]; exact sum_congr rfl fun t _ => by split_ifs <;> simp
    _ ≤ ∑ t ∈ L.complex.level 3, L.weight 3 t *
          (((t.powersetCard 2).filter (fun e => e ⊆ S)).card : ℝ) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h1 t ht) (L.weight_nonneg 3 t)
    _ = ∑ t ∈ L.complex.level 3, ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S),
          if e ⊆ t then L.weight 3 t else 0 := by
        refine sum_congr rfl fun t ht => ?_
        have hsub : (t.powersetCard 2).filter (fun e => e ⊆ S) =
            ((L.complex.level 2).filter (fun e => e ⊆ S)).filter (fun e => e ⊆ t) := by
          ext e; simp only [mem_filter, mem_powersetCard, PureComplex.mem_level]
          exact ⟨fun ⟨⟨het, hc⟩, heS⟩ => ⟨⟨⟨L.complex.down_closed
            (PureComplex.mem_level.mp ht).1 het, hc⟩, heS⟩, het⟩,
            fun ⟨⟨⟨_, hc⟩, heS⟩, het⟩ => ⟨⟨het, hc⟩, heS⟩⟩
        rw [hsub, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = 3 * ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun e he => ?_
        rw [← sum_filter]
        have hsup := L.sum_weight_superset (r := 2) (m := 3) (by omega) hk (mem_filter.mp he).1
        simpa only [show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat] using hsup

/-- Cross-term swap-walk bound `∑_{u ∈ S} w(u) Pr_f[{v} ∪ f bad]` inside `L = W.link 1 {v} hv`. -/
private theorem light_vertex_T1_cross_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 < θ)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    let L := W.link 1 {v} hv
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) ≤
      (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * W.vertexStarDefect φ v := by
  intro L S; set μ := W.vertexStarDefect φ v
  set B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
  set SA := S.image (fun u => ({u} : Finset α))
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1 := fun u hu =>
    PureComplex.mem_level.mpr ⟨L.complex.mem_verts_iff.mp (mem_filter.mp hu).1, card_singleton u⟩
  have hSA_sub : SA ⊆ L.complex.level 1 := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs; exact hS_lvl u hu
  have hS_mass : ∑ s ∈ SA, L.weight 1 s ≤ μ / θ := by
    rw [sum_image fun _ _ _ _ h => singleton_injective h]
    exact W.markov_heavy_link_verts hd φ hv hθ
  have hB_wt : ∑ e ∈ B, L.weight 2 e = μ := by
    rw [sum_filter]; unfold μ vertexStarDefect
    exact sum_congr rfl fun e _ => by rw [W.link_weight_eq hv (by omega)]; split_ifs <;> simp
  have hrel : ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) =
      wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
        (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) := by
    have hw_filt : wdot (L.complex.level 1) (L.weight 1) (fun s => if s ∈ SA then 1 else 0)
          (L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0)) =
        ∑ s ∈ SA, L.weight 1 s * L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0) s := by
      unfold wdot
      trans ∑ s ∈ L.complex.level 1,
          if s ∈ SA then L.weight 1 s * L.swapWalk 1 2 (fun e => if e ∈ B then 1 else 0) s else 0
      · exact sum_congr rfl fun s _ => by
          by_cases h : s ∈ SA <;> simp only [h, ↓reduceIte, one_mul, zero_mul, mul_zero]
      · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSA_sub]
    rw [hw_filt]
    refine sum_bij (fun u _ => {u}) (fun u hu => mem_image.mpr ⟨u, hu, rfl⟩)
      (fun _ _ _ _ h => singleton_injective h)
      (fun s hs => by obtain ⟨u, hu, rfl⟩ := mem_image.mp hs; exact ⟨u, hu, rfl⟩) fun u hu => ?_
    have huL := hS_lvl u hu
    have hLk : L.complex.linkLevel {u} 2 = W.complex.linkLevel {v, u} 2 :=
      W.link_singleton_linkLevel_eq hv huL 2
    unfold swapWalk; rw [hLk]; congr 1
    refine sum_congr rfl fun f hf => ?_
    have hfB : f ∈ W.complex.linkLevel {v} 2 := L.complex.linkLevel_subset_level {u} 2 (hLk ▸ hf)
    rw [W.link_singleton_condWeight_eq hv huL hd f]
    by_cases hb : {v} ∪ f ∈ φ.badTriangles <;>
      simp only [B, mem_filter, hfB, true_and, hb, ↓reduceIte]
  have hem := swapWalk_one_s_indicator_le L (s := 2) (by omega) (by omega) (hW.link hv)
    (A := SA) (B := B) hSA_sub (fun e he => (mem_filter.mp he).1) hS_mass hB_wt.le
    (div_nonneg hμ0 hθ.le)
  have hsqrt : Real.sqrt (μ / θ * μ) = μ / Real.sqrt θ := by
    rw [show μ / θ * μ = μ ^ 2 / θ by ring, Real.sqrt_div (sq_nonneg μ), Real.sqrt_sq hμ0]
  have h1 : μ / θ * μ ≤ cosysAlpha / θ * μ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlight.le hθ.le) hμ0
  rw [hrel]; rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hsqrt] at hem
  linarith [hem, h1, show Real.sqrt 2 * lam * (μ / Real.sqrt θ) =
    (Real.sqrt 2 * lam / Real.sqrt θ) * μ by ring]

/-- Double-counting identity for triangles containing a vertex `u ∈ S`. -/
private theorem light_vertex_T1_double_count (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (S : Finset α) (hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ (W.link 1 {v} hv).complex.level 1) :
    let L := W.link 1 {v} hv
    3 * ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) =
      ∑ t ∈ L.complex.level 3, L.weight 3 t *
        (if t ∈ φ.badTriangles then ((t ∩ S).card : ℝ) else 0) := by
  intro L
  have hm : ∀ u ∈ S, 3 * (L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0)) =
      ∑ t ∈ (L.complex.level 3).filter (fun t => u ∈ t),
        if t ∈ φ.badTriangles then L.weight 3 t else 0 := fun u hu => by
    have huL := hS_lvl u hu
    rw [← W.link_singleton_linkLevel_eq hv huL 2, mul_sum, mul_sum,
      show (L.complex.level 3).filter (fun t => u ∈ t) =
        (L.complex.level 3).filter (fun t => ({u} : Finset α) ⊆ t) by
          ext t; simp only [mem_filter, singleton_subset_iff],
      ← sum_linkLevel_eq_superset L.complex huL (r := 1) (t := 2)
        (fun t => if t ∈ φ.badTriangles then L.weight 3 t else 0)]
    refine sum_congr rfl fun f hf => ?_
    have hwm := L.weight_mul_condWeight huL hf
    rw [show ((1 + 2 : ℕ).choose 2 : ℝ) = 3 by norm_num] at hwm
    rw [← W.link_singleton_condWeight_eq hv huL hd f, union_comm f {u}]
    by_cases hb : {u} ∪ f ∈ φ.badTriangles
    · simp only [hb, ↓reduceIte, mul_one]; rw [← union_comm f {u}]; linarith [hwm]
    · simp only [hb, ↓reduceIte, mul_zero]
  rw [mul_sum, sum_congr rfl hm]
  have hsw : ∑ u ∈ S, ∑ t ∈ (L.complex.level 3).filter (fun t => u ∈ t),
        (if t ∈ φ.badTriangles then L.weight 3 t else 0) =
      ∑ t ∈ L.complex.level 3, ∑ u ∈ S,
        if u ∈ t then (if t ∈ φ.badTriangles then L.weight 3 t else 0) else 0 :=
    (sum_congr rfl fun u (_ : u ∈ S) => sum_filter _ _).trans sum_comm
  rw [hsw]; refine sum_congr rfl fun t _ => ?_
  by_cases hb : t ∈ φ.badTriangles
  · simp only [hb, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
      show S.filter (fun u => u ∈ t) = t ∩ S by ext u; simp [mem_inter]; tauto]
  · simp only [hb, ↓reduceIte, ite_self, sum_const_zero, mul_zero]

/-- Heavy-vertex edge density bound inside `W.link 1 {v} hv`. -/
private theorem light_vertex_S_edges_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 < θ)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    let L := W.link 1 {v} hv
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e ≤
      (cosysAlpha / θ ^ 2 + lam / θ) * W.vertexStarDefect φ v := by
  intro L S; set μ := W.vertexStarDefect φ v; set p := ∑ u ∈ S, L.weight 1 {u}
  have hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1 := fun u hu =>
    PureComplex.mem_level.mpr ⟨L.complex.mem_verts_iff.mp (mem_filter.mp hu).1, card_singleton u⟩
  have hp0 : 0 ≤ p := sum_nonneg fun u _ => L.weight_nonneg 1 {u}
  have hp1 : p ≤ μ / θ := W.markov_heavy_link_verts hd φ hv hθ
  have hwe := L.weight_edges_within_le (by omega) (hW.link hv) hS_lvl
  have hsq : (μ / θ) ^ 2 ≤ (cosysAlpha / θ ^ 2) * μ := by
    rw [show (μ / θ) ^ 2 = (μ / θ ^ 2) * μ by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlight.le (sq_nonneg θ))
      (W.vertexStarDefect_nonneg φ v)
  have hs : p ^ 2 ≤ (μ / θ) ^ 2 := by
    have hq0 : 0 ≤ μ / θ := div_nonneg (W.vertexStarDefect_nonneg φ v) hθ.le
    nlinarith
  have hlam_p : lam * p ≤ lam * (μ / θ) := mul_le_mul_of_nonneg_left hp1 hW.1
  have hwe' : ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e ≤
      p ^ 2 + lam * p := by
    have hnn : 0 ≤ lam * p ^ 2 := mul_nonneg hW.1 (sq_nonneg p)
    change _ ≤ p ^ 2 + lam * p * (1 - p) at hwe
    linarith
  calc ∑ e ∈ (L.complex.level 2).filter (fun e => e ⊆ S), L.weight 2 e
      ≤ p ^ 2 + lam * p := hwe'
    _ ≤ (μ / θ) ^ 2 + lam * (μ / θ) := add_le_add hs hlam_p
    _ ≤ (cosysAlpha / θ ^ 2) * μ + (lam / θ) * μ := by
        rw [show lam * (μ / θ) = (lam / θ) * μ by ring]; exact add_le_add hsq le_rfl
    _ = _ := by ring

/-- **Step 3 (`T₁` lower bound):** integrates Bianchi's inequality over `u ∈ S_v`. -/
private theorem light_vertex_T1_lower (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam1 : lam ≤ 1)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    let L := W.link 1 {v} hv
    let θ : ℝ := 1 / 200
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    let B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
    let a1 := ∑ e ∈ B.filter (fun e => (e ∩ S).card = 1), L.weight 2 e
    let a2 := ∑ e ∈ B.filter (fun e => (e ∩ S).card = 2), L.weight 2 e
    let T1 := (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles ∧ (t ∩ S).card = 1)
    (6 / 5 : ℝ) * (1 - lam) * a1 + (12 / 5 : ℝ) * (1 - lam) * a2 -
      3 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * W.vertexStarDefect φ v -
      9 * (cosysAlpha / θ ^ 2 + lam / θ) * W.vertexStarDefect φ v ≤
      ∑ t ∈ T1, L.weight 3 t := by
  intro L θ S B a1 a2 T1; set μ := W.vertexStarDefect φ v
  have hθ : (0 : ℝ) < θ := by norm_num [θ]
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hS_lvl : ∀ u ∈ S, ({u} : Finset α) ∈ L.complex.level 1 := fun u hu =>
    PureComplex.mem_level.mpr ⟨L.complex.mem_verts_iff.mp (mem_filter.mp hu).1, card_singleton u⟩
  have hcross := W.light_vertex_T1_cross_le hd hW φ hv hθ hlight
  have hbi : ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) +
      ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {v} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) ≥
      (4 / 5 : ℝ) * (1 - lam) * ((1 / 2 : ℝ) * a1 + a2) := by
    have hdeg_s : ∑ u ∈ S, L.weight 1 {u} * W.edgeDefect φ {v, u} = (1 / 2 : ℝ) * a1 + a2 := by
      rw [← heavy_deg_sum_eq L B (filter_subset _ _) S hS_lvl]
      exact sum_congr rfl fun u hu => by rw [W.link_deg_eq_edgeDefect hd φ hv (hS_lvl u hu)]
    have hmul := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
      (W.bianchi_edge_link_bound hd hW hlam1 hmin (PureComplex.mem_level.mpr
        ⟨by rw [show ({v, u} : Finset α) = {u} ∪ {v} by ext a; simp; tauto]
            exact (PureComplex.mem_linkLevel.mp (hS_lvl u hu)).2.2.1,
          by rw [show ({v, u} : Finset α) = {u} ∪ {v} by ext a; simp; tauto,
            card_union_of_disjoint (PureComplex.mem_linkLevel.mp (hS_lvl u hu)).2.1,
            card_singleton, card_singleton]⟩)) (L.weight_nonneg 1 {u})
    rw [← sum_add_distrib]
    have hL' : ∑ u ∈ S, L.weight 1 {u} * ((4 / 5 : ℝ) * (1 - lam) * W.edgeDefect φ {v, u}) =
        (4 / 5 : ℝ) * (1 - lam) * ((1 / 2 : ℝ) * a1 + a2) := by
      rw [← hdeg_s, mul_sum]; exact sum_congr rfl fun u _ => by ring
    exact (hL' ▸ hmul).trans_eq (sum_congr rfl fun u _ => mul_add _ _ _)
  have hup : 3 * ∑ u ∈ S, L.weight 1 {u} * ∑ f ∈ W.complex.linkLevel {v, u} 2,
        W.condWeight 2 {v, u} 2 f * (if {u} ∪ f ∈ φ.badTriangles then (1 : ℝ) else 0) ≤
      (∑ t ∈ T1, L.weight 3 t) +
        3 * ∑ t ∈ (L.complex.level 3).filter (fun t => 2 ≤ (t ∩ S).card), L.weight 3 t := by
    rw [W.light_vertex_T1_double_count hd φ hv S hS_lvl, mul_sum,
      sum_filter (s := L.complex.level 3) (p := fun t => 2 ≤ (t ∩ S).card),
      show ∑ t ∈ T1, L.weight 3 t = ∑ t ∈ L.complex.level 3,
        if t ∈ φ.badTriangles ∧ (t ∩ S).card = 1 then L.weight 3 t else 0 from sum_filter _ _,
      ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hc : (t ∩ S).card ≤ 3 := (card_le_card inter_subset_left).trans_eq
      (PureComplex.mem_level.mp ht).2
    have hwn := L.weight_nonneg 3 t
    by_cases hb : t ∈ φ.badTriangles
    · rcases Nat.lt_trichotomy (t ∩ S).card 1 with h0 | h1 | hgt
      · have h0' : (t ∩ S).card = 0 := by omega
        simp only [hb, h0', Nat.cast_zero, mul_zero, ↓reduceIte, zero_ne_one, and_false,
          show ¬ (2 ≤ 0) by omega, add_zero, le_refl]
      · simp only [hb, h1, Nat.cast_one, mul_one, ↓reduceIte, and_self,
          show ¬ (2 ≤ 1) by omega, add_zero]
        exact le_rfl
      · have hge2 : 2 ≤ (t ∩ S).card := by omega
        have hcr : ((t ∩ S).card : ℝ) ≤ 3 := by exact_mod_cast hc
        simp only [hb, show (t ∩ S).card ≠ 1 by omega, hge2, and_false, ↓reduceIte, zero_add]
        nlinarith
    · simp only [hb, false_and, ↓reduceIte, zero_add]
      by_cases h2 : 2 ≤ (t ∩ S).card <;> simp only [h2, ↓reduceIte, mul_zero, le_refl]; linarith
  have hp2 := (prob_two_in_S_le_three_edges L (by omega) S).trans
    (mul_le_mul_of_nonneg_left (W.light_vertex_S_edges_le hd hW φ hv hθ hlight) (by norm_num))
  linarith [hbi, hcross, hup, hp2]

omit [Group Γ] in
/-- Double-counting the sum of edge-indicators over triangles in `L = W.link 1 {v} hv`. -/
private theorem sum_powersetCard_two_mem_eq {k : ℕ} (L : WeightedPureComplex α k) (hk : 3 ≤ k)
    {E : Finset (Finset α)} (hE : E ⊆ L.complex.level 2) :
    ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ E then (1 : ℝ) else 0) =
      3 * ∑ e ∈ E, L.weight 2 e := by
  trans ∑ t ∈ L.complex.level 3, ∑ e ∈ E, if e ⊆ t then L.weight 3 t else 0
  · refine sum_congr rfl fun t _ => ?_
    have hsub : (t.powersetCard 2).filter (fun e => e ∈ E) = E.filter (fun e => e ⊆ t) := by
      ext e; simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨het, _⟩, he⟩ => ⟨he, het⟩,
        fun ⟨he, het⟩ => ⟨⟨het, (PureComplex.mem_level.mp (hE he)).2⟩, he⟩⟩
    rw [← sum_filter, ← sum_filter, hsub, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  · rw [sum_comm, mul_sum]; refine sum_congr rfl fun e he => ?_
    rw [← sum_filter]
    simpa only [show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat] using
      L.sum_weight_superset (r := 2) (m := 3) (by omega) hk (hE he)

/-- **Step 3 (`T₀` lower bound):** triangle-sum inequality integrating `triangle_sum_B0_le`. -/
private theorem light_vertex_T0_lower (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (φ : Cochain1 W.complex Γ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) {θ : ℝ} (hθ : 0 < θ)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    let L := W.link 1 {v} hv
    let S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
    let B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
    let B0 := B.filter (fun e => (e ∩ S).card = 0)
    let T0 := (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles ∧ Disjoint t S)
    3 * (∑ e ∈ B0, L.weight 2 e) - 6 * (θ + lam) * W.vertexStarDefect φ v -
      3 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * W.vertexStarDefect φ v ≤
      ∑ t ∈ T0, L.weight 3 t := by
  intro L S B B0 T0
  set SA := S.image (fun u => ({u} : Finset α)); set μ := W.vertexStarDefect φ v
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hSA_sub : SA ⊆ L.complex.level 1 := fun s hs => by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact PureComplex.mem_level.mpr ⟨L.complex.mem_verts_iff.mp (mem_filter.mp hu).1,
      card_singleton u⟩
  have hS_mass : ∑ s ∈ SA, L.weight 1 s ≤ μ / θ := by
    rw [sum_image fun _ _ _ _ h => singleton_injective h]
    exact W.markov_heavy_link_verts hd φ hv hθ
  have hB0_le : ∑ e ∈ B0, L.weight 2 e ≤ μ := by
    have hB_eq : ∑ e ∈ B, L.weight 2 e = μ := by
      rw [sum_filter]; unfold μ vertexStarDefect
      exact sum_congr rfl fun e _ => by rw [W.link_weight_eq hv (by omega)]; split_ifs <;> simp
    rw [← hB_eq]; exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun e _ _ => L.weight_nonneg 2 e
  have hLHS : ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B0 then (1 : ℝ) else 0) =
      3 * ∑ e ∈ B0, L.weight 2 e :=
    sum_powersetCard_two_mem_eq L (by omega) (fun e he => (mem_filter.mp (mem_filter.mp he).1).1)
  have hcr3 : ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B0 ∧ t \ e ∈ SA then (1 : ℝ) else 0) ≤
      3 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * μ := by
    rw [← three_mul_wdot_swapWalk_one_two L SA B0]
    have hcr := swapWalk_one_s_indicator_le L (s := 2) (by omega) (by omega) (hW.link hv)
      (A := SA) (B := B0) hSA_sub (fun e he => (mem_filter.mp (mem_filter.mp he).1).1)
      hS_mass hB0_le (div_nonneg hμ0 hθ.le)
    have hsqrt : Real.sqrt (μ / θ * μ) = μ / Real.sqrt θ := by
      rw [show μ / θ * μ = μ ^ 2 / θ by ring, Real.sqrt_div (sq_nonneg μ), Real.sqrt_sq hμ0]
    have hmul_le : μ / θ * μ ≤ cosysAlpha / θ * μ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlight.le hθ.le) hμ0
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hsqrt] at hcr
    linarith [hcr, hmul_le, show Real.sqrt 2 * lam * (μ / Real.sqrt θ) =
      (Real.sqrt 2 * lam / Real.sqrt θ) * μ by ring]
  have hT0_eq : ∑ t ∈ L.complex.level 3, L.weight 3 t * (if t ∈ T0 then (1 : ℝ) else 0) =
      ∑ t ∈ T0, L.weight 3 t := by
    rw [show ∑ t ∈ T0, L.weight 3 t = ∑ t ∈ W.complex.linkLevel {v} 3,
      if t ∈ φ.badTriangles ∧ Disjoint t S then L.weight 3 t else 0 from sum_filter _ _]
    exact sum_congr rfl fun t ht => by
      by_cases h : t ∈ φ.badTriangles ∧ Disjoint t S <;>
        simp only [T0, mem_filter, ht, h, true_and, ↓reduceIte, mul_one, mul_zero]
  have hpt := sum_le_sum fun t (ht : t ∈ L.complex.level 3) =>
    mul_le_mul_of_nonneg_left (W.triangle_sum_B0_le φ hv S ht) (L.weight_nonneg 3 t)
  have hsum_dist : ∑ t ∈ L.complex.level 3, L.weight 3 t *
        ((∑ e ∈ t.powersetCard 2, (if e ∈ B0 ∧ t \ e ∈ SA then (1 : ℝ) else 0)) +
          2 * ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0) +
          (if t ∈ T0 then (1 : ℝ) else 0)) =
      (∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ e ∈ t.powersetCard 2, (if e ∈ B0 ∧ t \ e ∈ SA then (1 : ℝ) else 0)) +
      2 * (∑ t ∈ L.complex.level 3, L.weight 3 t *
        ∑ s ∈ t.powersetCard 1, (if ¬ s ⊆ S ∧ ∀ u ∈ t \ s, s ∪ {u} ∈ B then (1 : ℝ) else 0)) +
      ∑ t ∈ T0, L.weight 3 t := by
    rw [← hT0_eq, mul_sum]; simp only [mul_add, sum_add_distrib]
    congr 1; congr 1; exact sum_congr rfl fun t _ => by ring
  have h12 := add_le_add hcr3 (mul_le_mul_of_nonneg_left
    (W.light_vertex_wedge_sum_le hd hW φ hv hθ.le) (by norm_num : (0 : ℝ) ≤ 2))
  have hpt_rw : _ := (hsum_dist ▸ hLHS ▸ hpt : 3 * ∑ e ∈ B0, L.weight 2 e ≤ _)
  linarith [hpt_rw.trans ((add_le_add h12 le_rfl).trans_eq
    (by rw [show 2 * (3 * (θ + lam) * μ) = 6 * (θ + lam) * μ by ring]))]

/-- **Step 3 (Light-vertex amplification):** for any light vertex `v` (`μ_v < cosysAlpha`) in a
locally minimal `φ` on a two-sided `λ`-HDX with `d ≥ 4` and `λ ≤ 10⁻¹¹`, `ν_v ≥ (11/10) μ_v`. -/
theorem light_vertex_amplification (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam : ℝ} (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ 1 / 100000000000)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (hlight : W.vertexStarDefect φ v < cosysAlpha) :
    (11 / 10 : ℝ) * W.vertexStarDefect φ v ≤ W.vertexLinkDefect φ v := by
  set L := W.link 1 {v} hv; set θ : ℝ := 1 / 200; set μ := W.vertexStarDefect φ v
  set S := L.complex.verts.filter (fun u => θ ≤ W.edgeDefect φ {v, u})
  set B := (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles)
  set T0 := (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles ∧ Disjoint t S)
  set T1 := (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles ∧ (t ∩ S).card = 1)
  have hμ0 : 0 ≤ μ := W.vertexStarDefect_nonneg φ v
  have hB_eq : ∑ e ∈ B, L.weight 2 e = μ := by
    rw [sum_filter]; unfold μ vertexStarDefect
    exact sum_congr rfl fun e _ => by rw [W.link_weight_eq hv (by omega)]; split_ifs <;> simp
  have hT0 := W.light_vertex_T0_lower hd hW φ hv (show (0 : ℝ) < θ by norm_num [θ]) hlight
  have hT1 := W.light_vertex_T1_lower hd hW (by linarith : lam ≤ 1) hmin hv hlight
  have hdisj : Disjoint T0 T1 := disjoint_left.mpr fun t h0 h1 => by
    have hd0 := disjoint_iff_inter_eq_empty.mp (mem_filter.mp h0).2.2
    have hc1 := (mem_filter.mp h1).2.2; rw [hd0, card_empty] at hc1; omega
  have hν_ge : (∑ t ∈ T0, L.weight 3 t) + (∑ t ∈ T1, L.weight 3 t) ≤ W.vertexLinkDefect φ v := by
    rw [← sum_union hdisj]
    refine (sum_le_sum_of_subset_of_nonneg (fun t ht => by
      rcases mem_union.mp ht with h0 | h1
      · exact mem_filter.mpr ⟨(mem_filter.mp h0).1, (mem_filter.mp h0).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2.1⟩)
      fun t _ _ => L.weight_nonneg 3 t).trans_eq ?_
    rw [sum_filter]; unfold vertexLinkDefect
    exact sum_congr rfl fun t _ => by rw [W.link_weight_eq hv (by omega)]; split_ifs <;> simp
  set a0 := ∑ e ∈ B.filter (fun e => (e ∩ S).card = 0), L.weight 2 e
  set a1 := ∑ e ∈ B.filter (fun e => (e ∩ S).card = 1), L.weight 2 e
  set a2 := ∑ e ∈ B.filter (fun e => (e ∩ S).card = 2), L.weight 2 e
  have hpart : a0 + a1 + a2 = μ := (bad_edge_partition_sum L B (filter_subset _ _) S).trans hB_eq
  have hcomb : (6 / 5 : ℝ) * (1 - lam) * μ ≤
      3 * a0 + (6 / 5 : ℝ) * (1 - lam) * a1 + (12 / 5 : ℝ) * (1 - lam) * a2 := by
    have ha0 : 0 ≤ a0 := sum_nonneg fun e _ => L.weight_nonneg 2 e
    have ha2 : 0 ≤ a2 := sum_nonneg fun e _ => L.weight_nonneg 2 e
    have h0 : 0 ≤ lam := hW.1
    rw [← hpart]; nlinarith
  have hcoeff : ((36 / 5 : ℝ) * lam + 6 * (1 / 200) + 6 * cosysAlpha / (1 / 200) +
      6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200) +
      9 * cosysAlpha / (1 / 200) ^ 2 + 9 * lam / (1 / 200)) * μ ≤ (1 / 10 : ℝ) * μ :=
    mul_le_mul_of_nonneg_right (light_vertex_eps_le hlam) hμ0
  have hlb : (11 / 10 : ℝ) * μ ≤ (6 / 5 : ℝ) * (1 - lam) * μ - (6 * (θ + lam) * μ +
      6 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * μ +
      9 * (cosysAlpha / θ ^ 2 + lam / θ) * μ) := by
    have hident : (6 / 5 : ℝ) * (1 - lam) * μ - (6 * (1 / 200 + lam) * μ +
        6 * (cosysAlpha / (1 / 200) + Real.sqrt 2 * lam / Real.sqrt (1 / 200)) * μ +
        9 * (cosysAlpha / (1 / 200) ^ 2 + lam / (1 / 200)) * μ) =
      (6 / 5 : ℝ) * μ - ((36 / 5 : ℝ) * lam + 6 * (1 / 200) + 6 * cosysAlpha / (1 / 200) +
        6 * Real.sqrt 2 * lam / Real.sqrt (1 / 200) +
        9 * cosysAlpha / (1 / 200) ^ 2 + 9 * lam / (1 / 200)) * μ := by ring
    change _ ≤ (6 / 5 : ℝ) * (1 - lam) * μ - (6 * (1 / 200 + lam) * μ +
      6 * (cosysAlpha / (1 / 200) + Real.sqrt 2 * lam / Real.sqrt (1 / 200)) * μ +
      9 * (cosysAlpha / (1 / 200) ^ 2 + lam / (1 / 200)) * μ)
    rw [hident]; linarith
  have hsum : (3 * a0 + (6 / 5 : ℝ) * (1 - lam) * a1 + (12 / 5 : ℝ) * (1 - lam) * a2) -
      (6 * (θ + lam) * μ + 6 * (cosysAlpha / θ + Real.sqrt 2 * lam / Real.sqrt θ) * μ +
        9 * (cosysAlpha / θ ^ 2 + lam / θ) * μ) ≤
      (∑ t ∈ T0, L.weight 3 t) + ∑ t ∈ T1, L.weight 3 t :=
    (le_of_eq (by ring)).trans (add_le_add (hT0 : _ ≤ _) (hT1 : _ ≤ _))
  exact hlb.trans ((sub_le_sub_right hcomb _).trans (hsum.trans hν_ge))

end Step3LightVertex

section Step4MainTheorem

/-- Lower bound on `⟨1_H, S_{1,3} 1_bad⟩` using local coboundary expansion. -/
private theorem heavy_vertex_swap_lower (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ) :
    let μs : Finset α → ℝ := fun s => ∑ e ∈ W.complex.linkLevel s 2,
      W.condWeight 1 s 2 e * (if s ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0)
    let Hset := (W.complex.level 1).filter (fun s => cosysAlpha ≤ μs s)
    (β₀ / 2) * ∑ s ∈ Hset, W.weight 1 s * μs s ≤
      wdot (W.complex.level 1) (W.weight 1) (fun s => if s ∈ Hset then 1 else 0)
        (W.swapWalk 1 3 (fun t => if t ∈ φ.badTriangles then 1 else 0)) := by
  intro μs Hset; unfold wdot swapWalk
  have heq : ∑ s ∈ W.complex.level 1, W.weight 1 s * ((if s ∈ Hset then (1 : ℝ) else 0) *
        ∑ t ∈ W.complex.linkLevel s 3,
          W.condWeight 1 s 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0)) =
      ∑ s ∈ Hset, W.weight 1 s * ∑ t ∈ W.complex.linkLevel s 3,
        W.condWeight 1 s 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0) := by
    trans ∑ s ∈ W.complex.level 1, if s ∈ Hset then W.weight 1 s *
        ∑ t ∈ W.complex.linkLevel s 3,
          W.condWeight 1 s 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0) else 0
    · exact sum_congr rfl fun s _ => by
        by_cases hs : s ∈ Hset <;> simp only [hs, ↓reduceIte, one_mul, zero_mul, mul_zero]
    · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
  rw [heq, mul_sum]; refine sum_le_sum fun s hs => ?_
  have hsL : s ∈ W.complex.level 1 := (mem_filter.mp hs).1
  obtain ⟨v, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hsL).2
  have hα : cosysAlpha ≤ W.vertexStarDefect φ v := (mem_filter.mp hs).2
  obtain ⟨g, hg⟩ := (W.link 1 {v} hsL).coboundaryDist_attained (φ.restrictLink hsL)
  have hgt : (1 / 2 : ℝ) * W.vertexStarDefect φ v <
      (W.link 1 {v} hsL).coboundaryDist (φ.restrictLink hsL) := by rw [hg]; exact hmin.2 hsL hα g
  have hν := hlocal v hsL (φ.restrictLink hsL)
  rw [← W.vertexLinkDefect_eq_link_defectWeight hd φ hsL] at hν
  have hmul : (β₀ / 2) * W.vertexStarDefect φ v ≤ W.vertexLinkDefect φ v := by nlinarith
  have hnn := W.weight_nonneg 1 {v}
  change (β₀ / 2) * (W.weight 1 {v} * W.vertexStarDefect φ v) ≤
    W.weight 1 {v} * W.vertexLinkDefect φ v
  nlinarith

/-- **Step 4 (Heavy-vertex mass suppression):** on a locally minimal `φ*` with
`wt(δφ*) ≤ δ₀(β₀)` and `λ ≤ λ_cosys(β₀)`, heavy vertices (`μ_v ≥ α`) contribute at most
`η* / 20` of the total vertex-star defect. -/
private theorem heavy_vertex_mass_le (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam β₀ : ℝ} (hβ₀ : 0 < β₀) (hW : W.IsTwoSidedHDX lam)
    (hlam_bd : lam ≤ β₀ * Real.sqrt cosysAlpha / (80 * Real.sqrt 3))
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    {φ : Cochain1 W.complex Γ} (hmin : W.IsLocallyMinimal φ)
    (hsmall : W.defectWeight φ ≤ cosysThreshold β₀) :
    let μs : Finset α → ℝ := fun s => ∑ e ∈ W.complex.linkLevel s 2,
      W.condWeight 1 s 2 e * (if s ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0)
    let Hset := (W.complex.level 1).filter (fun s => cosysAlpha ≤ μs s)
    ∑ s ∈ Hset, W.weight 1 s * μs s ≤ (1 / 20 : ℝ) * W.defectWeight φ := by
  intro μs Hset
  set η := W.defectWeight φ
  have hη0 : 0 ≤ η := W.defectWeight_nonneg φ
  have hsum_eq : ∑ s ∈ W.complex.level 1, W.weight 1 s * μs s = η :=
    W.sum_vertexStarDefect_eq φ
  have hH_mass : ∑ s ∈ Hset, W.weight 1 s ≤ η / cosysAlpha := by
    refine (le_div_iff₀' cosysAlpha_pos).mpr ?_
    rw [mul_sum, ← hsum_eq]
    calc ∑ s ∈ Hset, cosysAlpha * W.weight 1 s
        ≤ ∑ s ∈ Hset, W.weight 1 s * μs s := sum_le_sum fun s hs =>
            (mul_comm cosysAlpha _).symm ▸
              mul_le_mul_of_nonneg_left (mem_filter.mp hs).2 (W.weight_nonneg 1 s)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
          mul_nonneg (W.weight_nonneg 1 s) (sum_nonneg fun e _ =>
            mul_nonneg (W.condWeight_nonneg 1 s 2 e) (by split_ifs <;> norm_num))
  have hlower := W.heavy_vertex_swap_lower hd hβ₀ hlocal hmin
  have hT_sub : φ.badTriangles ⊆ W.complex.level 3 := by classical exact filter_subset _ _
  have hem := swapWalk_one_s_indicator_le W (s := 3) (by omega) hd hW
    (filter_subset _ _) hT_sub hH_mass (le_refl η) (div_nonneg hη0 cosysAlpha_pos.le)
  have hrt : Real.sqrt (η / cosysAlpha * η) = η / Real.sqrt cosysAlpha := by
    rw [show η / cosysAlpha * η = η ^ 2 / cosysAlpha by ring,
      Real.sqrt_div (sq_nonneg η), Real.sqrt_sq hη0]
  have hterm1 : η / cosysAlpha * η ≤ (β₀ / 80) * η :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ cosysAlpha_pos).mpr
      (by unfold cosysThreshold at hsmall; linarith)) hη0
  have hterm2 : Real.sqrt 3 * lam * (η / Real.sqrt cosysAlpha) ≤ (β₀ / 80) * η := by
    have h1 : Real.sqrt 3 * lam / Real.sqrt cosysAlpha ≤ β₀ / 80 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr cosysAlpha_pos)]
      linarith [(le_div_iff₀ (show (0 : ℝ) < 80 * Real.sqrt 3 by positivity)).mp hlam_bd]
    rw [show Real.sqrt 3 * lam * (η / Real.sqrt cosysAlpha) =
      (Real.sqrt 3 * lam / Real.sqrt cosysAlpha) * η by ring]
    exact mul_le_mul_of_nonneg_right h1 hη0
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hrt] at hem
  exact (mul_le_mul_iff_right₀ hβ₀).mp (by linarith [hlower, hem, hterm1, hterm2])

/-- **Local-to-global non-abelian small-defect `1`-cosystolic expansion:**
On any nonempty finite pure `d`-uniform (`d ≥ 4`) two-sided `λ`-local spectral expander with
vertex-link `1`-coboundary expansion `h¹(X_v; Γ) ≥ β₀ > 0` (for an arbitrary, possibly
non-abelian group `Γ`) and `λ ≤ λ_cosys(β₀)`, every `1`-cochain `φ ∈ C¹(X; Γ)` with
`wt_X(δφ) ≤ δ₀(β₀)` admits a genuine `1`-cocycle `φ* ∈ Z¹(X; Γ)` at distance
`dist_X(φ, φ*) ≤ C₀ * wt_X(δφ)`. -/
theorem exists_cocycle_close_of_local_coboundary_expansion (W : WeightedPureComplex α d)
    (hd : 4 ≤ d) {lam β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hW : W.IsTwoSidedHDX lam) (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    {φ : Cochain1 W.complex Γ} (hsmall : W.defectWeight φ ≤ cosysThreshold β₀) :
    ∃ φs : Cochain1 W.complex Γ, φs.IsCocycle ∧
      W.cochainDist φ φs ≤ cosysDistFactor * W.defectWeight φ := by
  obtain ⟨φs, hmin, hle, hdist⟩ := W.exists_locallyMinimal (by omega) φ
  have hlam_abs : lam ≤ 1 / 100000000000 := hlam.trans (min_le_left _ _)
  have hlam_rel : lam ≤ β₀ * Real.sqrt cosysAlpha / (80 * Real.sqrt 3) :=
    hlam.trans (min_le_right _ _)
  let μs : Finset α → ℝ := fun s => ∑ e ∈ W.complex.linkLevel s 2,
    W.condWeight 1 s 2 e * (if s ∪ e ∈ φs.badTriangles then (1 : ℝ) else 0)
  let νs : Finset α → ℝ := fun s => ∑ t ∈ W.complex.linkLevel s 3,
    W.condWeight 1 s 3 t * (if t ∈ φs.badTriangles then (1 : ℝ) else 0)
  let Hset := (W.complex.level 1).filter (fun s => cosysAlpha ≤ μs s)
  have hH_le := W.heavy_vertex_mass_le hd hβ₀ hW hlam_rel hlocal hmin (hle.trans hsmall)
  have htot_μ : ∑ s ∈ W.complex.level 1, W.weight 1 s * μs s = W.defectWeight φs :=
    W.sum_vertexStarDefect_eq φs
  have htot_ν : ∑ s ∈ W.complex.level 1, W.weight 1 s * νs s = W.defectWeight φs := by
    have h := W.sum_vertexLinkDefect_eq hd φs
    exact h
  have hsplit := sum_filter_add_sum_filter_not (W.complex.level 1)
    (fun s => cosysAlpha ≤ μs s) (fun s => W.weight 1 s * μs s)
  have hL_ge : (19 / 20 : ℝ) * W.defectWeight φs ≤
      ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ μs s),
        W.weight 1 s * μs s := by
    linarith [hH_le, hsplit, htot_μ]
  have hamp : (11 / 10 : ℝ) * ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ μs s),
        W.weight 1 s * μs s ≤ W.defectWeight φs := by
    rw [mul_sum, ← htot_ν]
    calc ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ μs s),
            (11 / 10 : ℝ) * (W.weight 1 s * μs s)
        ≤ ∑ s ∈ (W.complex.level 1).filter (fun s => ¬ cosysAlpha ≤ μs s),
            W.weight 1 s * νs s := by
          refine sum_le_sum fun s hs => ?_
          have hsL := (mem_filter.mp hs).1
          obtain ⟨v, rfl⟩ := card_eq_one.mp (PureComplex.mem_level.mp hsL).2
          have hlt : W.vertexStarDefect φs v < cosysAlpha :=
            lt_of_not_ge (mem_filter.mp hs).2
          have hlv := W.light_vertex_amplification hd hW hlam_abs hmin hsL hlt
          have hwn := W.weight_nonneg 1 {v}
          change (11 / 10 : ℝ) * (W.weight 1 {v} * W.vertexStarDefect φs v) ≤
            W.weight 1 {v} * W.vertexLinkDefect φs v
          nlinarith
      _ ≤ ∑ s ∈ W.complex.level 1, W.weight 1 s * νs s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
            mul_nonneg (W.weight_nonneg 1 s) (sum_nonneg fun t _ =>
              mul_nonneg (W.condWeight_nonneg 1 s 3 t) (by split_ifs <;> norm_num))
  have hη0 : W.defectWeight φs = 0 := by linarith [W.defectWeight_nonneg φs, hL_ge, hamp]
  refine ⟨φs, (W.defectWeight_eq_zero_iff φs).mp hη0, ?_⟩
  simpa only [hη0, sub_zero] using hdist

/-- **Corollary (`1`-coboundary expansion under trivial `H¹`):**
if `Z¹(X; Γ) = B¹(X; Γ)` on the complex `W`, then under the hypotheses of
`exists_cocycle_close_of_local_coboundary_expansion`, every `φ` with `wt_X(δφ) ≤ δ₀(β₀)` satisfies
`dist_X(φ, B¹(X; Γ)) ≤ C₀ * wt_X(δφ)`. -/
theorem coboundaryDist_le_of_h1_trivial (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    {lam β₀ : ℝ} (hβ₀ : 0 < β₀) (hW : W.IsTwoSidedHDX lam)
    (hlam : lam ≤ cosysSpectralBound β₀)
    (hlocal : ∀ (v : α) (hv : ({v} : Finset α) ∈ W.complex.level 1),
      (W.link 1 {v} hv).HasCoboundaryExpansion Γ β₀)
    (hH1 : ∀ ψ : Cochain1 W.complex Γ, ψ.IsCocycle → ψ.IsCoboundary)
    {φ : Cochain1 W.complex Γ} (hsmall : W.defectWeight φ ≤ cosysThreshold β₀) :
    W.coboundaryDist φ ≤ cosysDistFactor * W.defectWeight φ := by
  obtain ⟨φs, hcoc, hdist⟩ :=
    W.exists_cocycle_close_of_local_coboundary_expansion hd hβ₀ hW hlam hlocal hsmall
  obtain ⟨g, hg⟩ := hH1 φs hcoc
  have hzero : W.cochainDist φs (Cochain1.coboundary W.complex g) = 0 :=
    (W.cochainDist_eq_zero_iff φs _).mpr hg
  exact (W.coboundaryDist_le φ g).trans
    ((W.cochainDist_triangle φ φs (Cochain1.coboundary W.complex g)).trans (by linarith))

end Step4MainTheorem

end WeightedPureComplex

end Cslib.HighDimExpander
