/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Drawing
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlanarEuler
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Straight-Line Crossing Number Inequality

Proves the straight-line Crossing Number Inequality via the probabilistic-method sampling argument
applied to the linear Euler lower bound `PlanarEuler`, together with the resulting rectilinear
crossing-number lower bound for complete bipartite graphs `K_{m, m}`
([AjtaiChvatalNewbornSzemeredi1982]; [Leighton1983]; [Szekely1997]).

## Main results

* `Cslib.Incidence.StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount`: for every
  straight-line drawing `D` of `G` with `4 * n ≤ e`, `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount`.
* `Cslib.Incidence.crossingCount_completeBipartite_ge`: every straight-line drawing of `K_{m, m}`
  with `8 ≤ m` has at least `m ^ 4 / 256` crossings.

## Implementation notes

* Independent vertex sampling with probability `p ∈ [0, 1]` is modeled directly as a finite
  weighted sum over `f : V → Bool` with `sampleWeight p f = ∏ v, if f v then p else 1 - p`,
  avoiding measure-theoretic overhead.
-/

namespace Cslib.Incidence

/-! ### Probabilistic vertex-sampling helpers -/

private def sampleWeight {V : Type*} [Fintype V] (p : ℝ) (f : V → Bool) : ℝ :=
  ∏ v : V, if f v then p else 1 - p

private theorem sampleWeight_nonneg {V : Type*} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : V → Bool) : 0 ≤ sampleWeight p f := by
  refine Finset.prod_nonneg fun v _ => ?_
  split_ifs <;> linarith

private theorem sum_sampleWeight_filter {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset V) :
    (∑ f : V → Bool, if ∀ v ∈ S, f v = true then sampleWeight p f else 0) = p ^ S.card := by
  let g : V → Bool → ℝ := fun v b =>
    if v ∈ S then (if b then p else 0) else (if b then p else 1 - p)
  have hprod : ∀ f : V → Bool,
      (if ∀ v ∈ S, f v = true then sampleWeight p f else 0) = ∏ v : V, g v (f v) := by
    intro f
    split_ifs with hf
    · dsimp only [sampleWeight]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [g]
      by_cases hvS : v ∈ S <;> cases hfv : f v <;> simp_all
    · push Not at hf
      rcases hf with ⟨v₀, hv₀, hfv₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      dsimp only [g]
      simp [hv₀, hfv₀]
  have hfac : ∀ v : V, ∑ b : Bool, g v b = if v ∈ S then p else 1 := by
    intro v
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ S
    · simp [g, hv]
    · simp [g, hv]
  calc
    (∑ f : V → Bool, if ∀ v ∈ S, f v = true then sampleWeight p f else 0)
        = ∑ f : V → Bool, ∏ v : V, g v (f v) := Finset.sum_congr rfl fun f _ => hprod f
    _ = ∏ v : V, ∑ b : Bool, g v b := (Fintype.prod_sum g).symm
    _ = ∏ v : V, (if v ∈ S then p else 1) := Finset.prod_congr rfl fun v _ => hfac v
    _ = ∏ _v ∈ S, p := by simp [Finset.prod_ite_mem]
    _ = p ^ S.card := Finset.prod_const p

private theorem edgeFinset_induce_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card := by
  refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b
    have hadj : G.Adj a.val b.val :=
      SimpleGraph.induce_adj.mp ((G.induce (S : Set V)).mem_edgeFinset.mp he)
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp (by simpa [Sym2.map_mk] using hv) with rfl | rfl
    · exact a.property
    · exact b.property
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.coe_injective h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_mem, hsub⟩
    induction e using Sym2.ind with | _ u v
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he_mem
    have hu : u ∈ S := hsub u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hsub v (Sym2.mem_mk_right u v)
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
    exact (G.induce (S : Set V)).mem_edgeFinset.mpr (SimpleGraph.induce_adj.mpr hadj)

private def pairVerts {V : Type*} [DecidableEq V] (q : Sym2 (Sym2 V)) : Finset V :=
  q.toFinset.biUnion Sym2.toFinset

private theorem crossingPairs_induce_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (D.induce S).crossingPairs.card ≤
      (D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S).card := by
  let liftEdge : Sym2 S → Sym2 V := Sym2.map Subtype.val
  let liftPair : Sym2 (Sym2 S) → Sym2 (Sym2 V) := Sym2.map liftEdge
  have hliftEdge_inj : Function.Injective liftEdge := Sym2.map.injective Subtype.coe_injective
  have hliftPair_inj : Function.Injective liftPair := Sym2.map.injective hliftEdge_inj
  have himg : (D.induce S).crossingPairs.image liftPair ⊆
      D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    induction q' using Sym2.ind with | _ e₁ e₂
    obtain ⟨he₁_mem, he₂_mem, hne', hx'⟩ :=
      (StraightLineDrawing.mem_crossingPairs_mk (D.induce S) e₁ e₂).mp hq'
    induction e₁ using Sym2.ind with | _ a b
    induction e₂ using Sym2.ind with | _ c d
    have hab : G.Adj a.val b.val :=
      SimpleGraph.induce_adj.mp ((G.induce (S : Set V)).mem_edgeFinset.mp he₁_mem)
    have hcd : G.Adj c.val d.val :=
      SimpleGraph.induce_adj.mp ((G.induce (S : Set V)).mem_edgeFinset.mp he₂_mem)
    have hne : liftEdge s(a, b) ≠ liftEdge s(c, d) := fun h => hne' (hliftEdge_inj h)
    have hx : D.Crosses (liftEdge s(a, b)) (liftEdge s(c, d)) := by
      dsimp only [liftEdge]
      rw [Sym2.map_mk, Sym2.map_mk, StraightLineDrawing.crosses_mk]
      simpa only [StraightLineDrawing.induce_pos] using
        (StraightLineDrawing.crosses_mk (D.induce S) a b c d).mp hx'
    refine Finset.mem_filter.mpr ⟨?_, fun v hv => ?_⟩
    · simp only [liftPair, liftEdge, Sym2.map_mk]
      exact (StraightLineDrawing.mem_crossingPairs_mk D _ _).mpr
        ⟨G.mem_edgeFinset.mpr hab, G.mem_edgeFinset.mpr hcd, hne, hx⟩
    · simp only [pairVerts, liftPair, liftEdge, Sym2.map_mk, Finset.mem_biUnion,
        Sym2.mem_toFinset] at hv
      rcases hv with ⟨e, he, hve⟩
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · rcases Sym2.mem_iff.mp hve with rfl | rfl <;> exact Subtype.coe_prop _
      · rcases Sym2.mem_iff.mp hve with rfl | rfl <;> exact Subtype.coe_prop _
  calc
    (D.induce S).crossingPairs.card
        = ((D.induce S).crossingPairs.image liftPair).card :=
          (Finset.card_image_of_injective _ hliftPair_inj).symm
    _ ≤ (D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S).card :=
          Finset.card_le_card himg

private theorem pairVerts_card_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    {q : Sym2 (Sym2 V)} (hq : q ∈ D.crossingPairs) : (pairVerts q).card = 4 := by
  induction q using Sym2.ind with | _ e₁ e₂
  obtain ⟨he₁_fin, he₂_fin, hne, hcr⟩ := (StraightLineDrawing.mem_crossingPairs_mk D e₁ e₂).mp hq
  have he₁_set : e₁ ∈ G.edgeSet := G.mem_edgeFinset.mp he₁_fin
  have he₂_set : e₂ ∈ G.edgeSet := G.mem_edgeFinset.mp he₂_fin
  have hdisj := D.disjoint_of_crosses he₁_set he₂_set hne hcr
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  have hu₁v₁ : u₁ ≠ v₁ := G.ne_of_adj he₁_set
  have hu₂v₂ : u₂ ≠ v₂ := G.ne_of_adj he₂_set
  have hu₁u₂ : u₁ ≠ u₂ := fun h =>
    hdisj u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
  have hu₁v₂ : u₁ ≠ v₂ := fun h =>
    hdisj u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
  have hv₁u₂ : v₁ ≠ u₂ := fun h =>
    hdisj v₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
  have hv₁v₂ : v₁ ≠ v₂ := fun h =>
    hdisj v₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  have heq : pairVerts s(s(u₁, v₁), s(u₂, v₂)) = {u₁, v₁, u₂, v₂} := by
    ext w
    simp only [pairVerts, Finset.mem_biUnion, Sym2.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, hw⟩
      rcases Sym2.mem_iff.mp he with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hw with h | h <;> simp [h]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨s(w, v₁), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨s(u₁, w), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      · exact ⟨s(w, v₂), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · exact ⟨s(u₂, w), Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
  rw [heq]
  have h1 : u₁ ∉ ({v₁, u₂, v₂} : Finset V) := by simp [hu₁v₁, hu₁u₂, hu₁v₂]
  have h2 : v₁ ∉ ({u₂, v₂} : Finset V) := by simp [hv₁u₂, hv₁v₂]
  have h3 : u₂ ∉ ({v₂} : Finset V) := by simp [hu₂v₂]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Expected number of elements of `S` whose `verts` all survive independent vertex sampling
with probability `p` equals `∑ x ∈ S, p ^ (verts x).card`. -/
private theorem sum_sampleWeight_mul_filter_card {V α : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset α) (verts : α → Finset V) :
    (∑ f : V → Bool, sampleWeight p f *
      ((S.filter fun x => ∀ v ∈ verts x, f v = true).card : ℝ)) =
      ∑ x ∈ S, p ^ (verts x).card := by
  have hrhs : ∑ x ∈ S, p ^ (verts x).card =
      ∑ x ∈ S, ∑ f : V → Bool, if ∀ v ∈ verts x, f v = true then sampleWeight p f else 0 := by
    simp_rw [sum_sampleWeight_filter]
  rw [hrhs]
  sum_ring [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero]

/-- Probabilistic-method bound for the crossing number inequality: for every straight-line
drawing `D` and probability `p ∈ [0, 1]`, `p ^ 2 * e - 3 * p * n ≤ p ^ 4 * cr(D)`. -/
private theorem crossingNumber_prob_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V ≤ p ^ 4 * D.crossingCount := by
  classical
  let S : (V → Bool) → Finset V := fun f => Finset.univ.filter fun v => f v = true
  -- Average the linear bound `e(S) - 3|S| ≤ cr(D[S])` over random subsets `S`.
  have hsum_le :
      (∑ f : V → Bool, sampleWeight p f * ((G.induce (S f : Set V)).edgeFinset.card : ℝ)) -
        3 * (∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ)) ≤
      ∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ) := by
    have hs :
        (∑ f : V → Bool, sampleWeight p f *
            (((G.induce (S f : Set V)).edgeFinset.card : ℝ) - 3 * ((S f).card : ℝ))) ≤
        ∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ) :=
      Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (by
        have hcast : (((G.induce (S f : Set V)).edgeFinset.card : ℤ) -
            3 * (Fintype.card ↥(S f) : ℤ) : ℝ) ≤ ((D.induce (S f)).crossingCount : ℝ) := by
          exact_mod_cast
            StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount (D.induce (S f))
        rw [Fintype.card_coe] at hcast
        push_cast at hcast
        exact hcast) (sampleWeight_nonneg hp0 hp1 f)
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hs
    have h3 : (∑ f : V → Bool, sampleWeight p f * (3 * ((S f).card : ℝ))) =
        3 * ∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ) := by
      sum_ring
    linarith
  -- Compute expected vertices `p * n`, expected edges `p ^ 2 * e`, and bound expected crossings
  -- by `p ^ 4 * cr(D)`.
  have hV_sum : (∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ)) = p * Fintype.card V := by
    have h := sum_sampleWeight_mul_filter_card p (Finset.univ : Finset V) (fun v => {v})
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at h
    exact h
  have hE_sum :
      (∑ f : V → Bool, sampleWeight p f * ((G.induce (S f : Set V)).edgeFinset.card : ℝ)) =
        p ^ 2 * G.edgeFinset.card := by
    have h := sum_sampleWeight_mul_filter_card p G.edgeFinset Sym2.toFinset
    have he2 : ∀ e ∈ G.edgeFinset, e.toFinset.card = 2 := fun e he => by
      induction e using Sym2.ind with | _ u v
      have heq : (s(u, v) : Sym2 V).toFinset = {u, v} := by
        ext w
        simp [Sym2.mem_toFinset, Sym2.mem_iff]
      rw [heq, Finset.card_pair (G.ne_of_adj (G.mem_edgeFinset.mp he))]
    have hrhs : ∑ e ∈ G.edgeFinset, p ^ e.toFinset.card = p ^ 2 * G.edgeFinset.card := by
      rw [Finset.sum_congr rfl fun e he => by rw [he2 e he], Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    rw [← hrhs, ← h]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 2
    rw [edgeFinset_induce_card (S f)]
    congr 1
    ext e
    simp [S, Sym2.mem_toFinset]
  have hCr_sum :
      (∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ)) ≤
        p ^ 4 * D.crossingCount := by
    have h := sum_sampleWeight_mul_filter_card p D.crossingPairs pairVerts
    have hrhs : ∑ q ∈ D.crossingPairs, p ^ (pairVerts q).card = p ^ 4 * D.crossingCount := by
      rw [Finset.sum_congr rfl fun q hq => by rw [pairVerts_card_eq_four D hq], Finset.sum_const,
        nsmul_eq_mul, StraightLineDrawing.crossingCount_eq_card, mul_comm]
    rw [← hrhs, ← h]
    refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (sampleWeight_nonneg hp0 hp1 f)
    have hc := crossingPairs_induce_card_le D (S f)
    rw [← StraightLineDrawing.crossingCount_eq_card] at hc
    exact_mod_cast hc.trans_eq (congrArg Finset.card (Finset.filter_congr fun q _ => by simp [S]))
  linarith only [hsum_le, hV_sum, hE_sum, hCr_sum]

private theorem crossingCount_ge_cube_div_sixtyfour_mul_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) (hn : 1 ≤ Fintype.card V)
    (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ D.crossingCount := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have he_pos : (0 : ℝ) < G.edgeFinset.card := by
    have : 4 * 1 ≤ G.edgeFinset.card := le_trans (Nat.mul_le_mul_left 4 hn) he
    exact_mod_cast (by omega : 0 < G.edgeFinset.card)
  let p : ℝ := (4 * Fintype.card V : ℝ) / (G.edgeFinset.card : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg (by norm_num) hn_pos.le) he_pos.le
  have hp1 : p ≤ 1 := by
    rw [div_le_one he_pos]
    exact_mod_cast he
  have hprob := crossingNumber_prob_bound D hp0 hp1
  have hnum : (4 * (Fintype.card V : ℝ) ^ 2) / (G.edgeFinset.card : ℝ) =
      p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V := by
    dsimp only [p]
    field_simp [he_pos.ne']
    ring
  have hrhs : p ^ 4 * D.crossingCount =
      (256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4) * D.crossingCount := by
    dsimp only [p]
    ring
  have hstep : (4 * (Fintype.card V : ℝ) ^ 2) / (G.edgeFinset.card : ℝ) ≤
      (256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4) * D.crossingCount := by
    linarith only [hprob, hnum, hrhs]
  have hc_pos : 0 < 256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4 :=
    div_pos (mul_pos (by norm_num) (pow_pos hn_pos 4)) (pow_pos he_pos 4)
  have hdiv : (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) =
      ((4 * (Fintype.card V : ℝ) ^ 2) / (G.edgeFinset.card : ℝ)) /
        (256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4) := by
    field_simp [he_pos.ne', hn_pos.ne']
    ring
  rw [hdiv]
  exact (div_le_iff₀ hc_pos).mpr (hstep.trans_eq (mul_comm _ _))

/-! ### Main crossing number theorems -/

/-- Straight-line restriction of the Crossing Number Inequality
([AjtaiChvatalNewbornSzemeredi1982], [Leighton1983], [Szekely1997]): for every straight-line
drawing `D` of `G` with `4 * n ≤ e`, `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount`. -/
public theorem StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    G.edgeFinset.card ^ 3 ≤ 64 * Fintype.card V ^ 2 * D.crossingCount := by
  by_cases hn : 1 ≤ Fintype.card V
  · have hdiv := crossingCount_ge_cube_div_sixtyfour_mul_sq D hn he
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have hd_pos : 0 < 64 * (Fintype.card V : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hn_pos)
    have hreal : (G.edgeFinset.card : ℝ) ^ 3 ≤
        64 * (Fintype.card V : ℝ) ^ 2 * D.crossingCount :=
      (div_le_iff₀ hd_pos).mp hdiv |>.trans_eq (by ring)
    exact_mod_cast hreal
  · have hn0 : Fintype.card V = 0 := by omega
    have he0 : G.edgeFinset.card = 0 := by
      by_contra hne
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨e, _⟩
      induction e using Sym2.ind with | _ u _
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    simp [hn0, he0]

private theorem edgeFinset_completeBipartiteGraph_card (W₁ W₂ : Type*)
    [Fintype W₁] [Fintype W₂]
    [DecidableRel (completeBipartiteGraph W₁ W₂).Adj] :
    (completeBipartiteGraph W₁ W₂).edgeFinset.card = Fintype.card W₁ * Fintype.card W₂ := by
  have himg :
      (completeBipartiteGraph W₁ W₂).edgeFinset.card =
        (Finset.univ : Finset (W₁ × W₂)).card := by
    symm
    refine Finset.card_bij (fun x _ => s(Sum.inl x.1, Sum.inr x.2)) ?_ ?_ ?_
    · intro x _
      exact (completeBipartiteGraph W₁ W₂).mem_edgeFinset.mpr (by simp)
    · intro x₁ _ x₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 (by simp)
    · intro e he
      induction e using Sym2.ind with | _ u v
      have hadj : (completeBipartiteGraph W₁ W₂).Adj u v :=
        (completeBipartiteGraph W₁ W₂).mem_edgeFinset.mp he
      cases u with
      | inl a =>
        cases v with
        | inl _ => simp at hadj
        | inr b => exact ⟨(a, b), Finset.mem_univ _, rfl⟩
      | inr b =>
        cases v with
        | inl a => exact ⟨(a, b), Finset.mem_univ _, Sym2.eq_swap⟩
        | inr _ => simp at hadj
  simpa [Fintype.card_prod] using himg

/-- Rectilinear (straight-line) crossing-number lower bound for complete bipartite graphs
`K_{m, m}` (`8 ≤ m`): every straight-line drawing of `K_{m, m}` has at least `m ^ 4 / 256`
crossings. -/
public theorem crossingCount_completeBipartite_ge (m : ℕ) (hm : 8 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj]
    (D : StraightLineDrawing (Fin m ⊕ Fin m) (completeBipartiteGraph (Fin m) (Fin m))) :
    (m : ℝ) ^ 4 / 256 ≤ D.crossingCount := by
  have hn : 1 ≤ Fintype.card (Fin m ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hedge : (completeBipartiteGraph (Fin m) (Fin m)).edgeFinset.card = m * m := by
    rw [edgeFinset_completeBipartiteGraph_card, Fintype.card_fin]
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have he : 4 * Fintype.card (Fin m ⊕ Fin m) ≤
      (completeBipartiteGraph (Fin m) (Fin m)).edgeFinset.card := by
    rw [hedge, hcard]
    nlinarith only [hm]
  have hcr := crossingCount_ge_cube_div_sixtyfour_mul_sq D hn he
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [hedge, hcard] at hcr
  push_cast at hcr
  have heq : (m : ℝ) ^ 4 / 256 =
      ((m : ℝ) * m) ^ 3 / (64 * (2 * (m : ℝ)) ^ 2) := by
    field_simp [hm_pos.ne']
    ring
  rwa [← heq] at hcr

end Cslib.Incidence
