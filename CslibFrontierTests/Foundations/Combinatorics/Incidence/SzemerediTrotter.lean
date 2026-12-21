/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Straight-Line Crossing Number, Szemerédi–Trotter, `k`-Rich Lines, and Elekes Sum–Product

Concrete witnesses and parametric boundary checks for
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`.
-/

set_option linter.privateModule false

open Cslib.Incidence
open scoped BigOperators Pointwise



private def k4Pos : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (3, 0)
  | 2 => (0, 3)
  | 3 => (1, 1)

private theorem k4Pos_inj : Function.Injective k4Pos := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first | rfl | (simp only [k4Pos, Prod.ext_iff] at h; norm_num at h)

private theorem k4_no_vertex_on_edge :
    ∀ u v w : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      k4Pos w ∉ openSegment ℝ (k4Pos u) (k4Pos v) := by
  intro u v w huv hw
  rcases hw with ⟨a, b, ha, hb, hab, hq⟩
  rcases Prod.ext_iff.mp hq with ⟨hx, hy⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
  have hne : u ≠ v := huv
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp only [k4Pos] at hne hx hy <;>
    first | exact absurd rfl hne | linarith

private def k4Drawing : StraightLineDrawing (Fin 4) (⊤ : SimpleGraph (Fin 4)) where
  pos := k4Pos
  inj := k4Pos_inj
  no_vertex_on_edge := k4_no_vertex_on_edge

private theorem k4_no_cross :
    ∀ a b c d : Fin 4, a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) →
      ¬ k4Drawing.Crosses s(a, b) s(c, d) := by
  intro a b c d hab hcd hne hcr
  have hdisj := k4Drawing.disjoint_of_crosses
    (show s(a, b) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet from hab)
    (show s(c, d) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet from hcd) hne hcr
  have hac : a ≠ c := fun h => hdisj a (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
  have had : a ≠ d := fun h => hdisj a (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
  have hbc : b ≠ c := fun h => hdisj b (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
  have hbd : b ≠ d := fun h => hdisj b (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  rw [k4Drawing.crosses_mk] at hcr
  rcases hcr with ⟨q, ⟨a₁, b₁, ha1, hb1, hab1, hq1_eq⟩, ⟨a₂, b₂, ha2, hb2, hab2, hq2_eq⟩⟩
  have hq_eq := hq1_eq.trans hq2_eq.symm
  rcases Prod.ext_iff.mp hq_eq with ⟨hx, hy⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    dsimp only [k4Drawing, k4Pos] at hx hy <;>
    first
      | exact absurd rfl hab | exact absurd rfl hcd
      | exact absurd rfl hac | exact absurd rfl had
      | exact absurd rfl hbc | exact absurd rfl hbd
      | linarith

-- Tight `e = 3n - 6 = 6` planar straight-line drawing witness on `K_4`.
example : k4Drawing.crossingCount = 0 ∧
    (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 3 * Fintype.card (Fin 4) - 6 := by
  have hcr : k4Drawing.crossingCount = 0 := by
    rw [k4Drawing.crossingCount_eq_zero_iff]
    intro e₁ e₂ he₁ he₂ hne hcr
    induction e₁ using Sym2.ind with | _ a b
    induction e₂ using Sym2.ind with | _ c d
    have hab : a ≠ b := (⊤ : SimpleGraph (Fin 4)).ne_of_adj
      ((⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mp he₁)
    have hcd : c ≠ d := (⊤ : SimpleGraph (Fin 4)).ne_of_adj
      ((⊤ : SimpleGraph (Fin 4)).mem_edgeFinset.mp he₂)
    exact k4_no_cross a b c d hab hcd hne hcr
  refine ⟨hcr, ?_⟩
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hedge : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have hle := k4Drawing.edgeCount_le_three_mul_sub_six (by omega) hcr
  have hbase := k4Drawing.edgeCount_sub_three_mul_le_crossingCount
  omega

private def k5Pos : Fin 5 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (2, 0)
  | 2 => (2, 2)
  | 3 => (0, 2)
  | 4 => (3, 1)

private theorem k5Pos_inj : Function.Injective k5Pos := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first | rfl | (simp only [k5Pos, Prod.ext_iff] at h; norm_num at h)

private theorem k5_no_vertex_on_edge :
    ∀ u v w : Fin 5, (⊤ : SimpleGraph (Fin 5)).Adj u v →
      k5Pos w ∉ openSegment ℝ (k5Pos u) (k5Pos v) := by
  intro u v w huv hw
  rcases hw with ⟨a, b, ha, hb, hab, hq⟩
  rcases Prod.ext_iff.mp hq with ⟨hx, hy⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
  have hne : u ≠ v := huv
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp only [k5Pos] at hne hx hy <;>
    first | exact absurd rfl hne | linarith

private def k5Drawing : StraightLineDrawing (Fin 5) (⊤ : SimpleGraph (Fin 5)) where
  pos := k5Pos
  inj := k5Pos_inj
  no_vertex_on_edge := k5_no_vertex_on_edge

-- Non-planar `K_5` drawing has at least one crossing pair, preserved under `induce` and `ofLE`.
example : 1 ≤ k5Drawing.crossingCount ∧
    1 ≤ (k5Drawing.induce ({0, 1, 2, 3} : Finset (Fin 5))).crossingCount ∧
    (k5Drawing.ofLE (le_refl _)).crossingCount = k5Drawing.crossingCount := by
  have hmid : (1, 1) ∈ openSegment ℝ (k5Drawing.pos 0) (k5Drawing.pos 2) ∩
      openSegment ℝ (k5Drawing.pos 1) (k5Drawing.pos 3) := by
    refine ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
      ext <;> simp only [k5Drawing, k5Pos, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul] <;> norm_num
  have hpair : s(s(0, 2), s(1, 3)) ∈ k5Drawing.crossingPairs :=
    (k5Drawing.mem_crossingPairs_mk _ _).mpr ⟨by decide, by decide, by decide,
      (k5Drawing.crosses_mk _ _ _ _).mpr ⟨(1, 1), hmid⟩⟩
  let S : Finset (Fin 5) := {0, 1, 2, 3}
  let D4 := k5Drawing.induce S
  have hpair4 : s(s(⟨0, by decide⟩, ⟨2, by decide⟩), s(⟨1, by decide⟩, ⟨3, by decide⟩)) ∈
      D4.crossingPairs := by
    refine (D4.mem_crossingPairs_mk _ _).mpr ⟨SimpleGraph.mem_edgeFinset.mpr (by decide),
      SimpleGraph.mem_edgeFinset.mpr (by decide), fun h => ?_,
      (D4.crosses_mk _ _ _ _).mpr ⟨(1, 1), by simpa only [D4, StraightLineDrawing.induce_pos]⟩⟩
    have hs := congrArg (Sym2.map Subtype.val) h
    rw [Sym2.map_mk, Sym2.map_mk] at hs
    exact absurd hs (by decide : (s(0, 2) : Sym2 (Fin 5)) ≠ s(1, 3))
  refine ⟨k5Drawing.crossingCount_eq_card ▸ Finset.card_pos.mpr ⟨_, hpair⟩,
    D4.crossingCount_eq_card ▸ Finset.card_pos.mpr ⟨_, hpair4⟩, ?_⟩
  rw [(k5Drawing.ofLE (le_refl _)).crossingCount_eq_card, k5Drawing.crossingCount_eq_card]
  congr 1
  ext p
  induction p using Sym2.ind with | _ e₁ e₂
  rw [(k5Drawing.ofLE (le_refl _)).mem_crossingPairs_mk, k5Drawing.mem_crossingPairs_mk]
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  simp only [StraightLineDrawing.crosses_mk, StraightLineDrawing.ofLE_pos]

section CrossingInequalityWitnesses

private def momentCurveDrawing {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    (hf : Function.Injective f) : StraightLineDrawing V G where
  pos v := (f v, (f v) ^ 2)
  inj _ _ h := hf (Prod.ext_iff.mp h).1
  no_vertex_on_edge u v w huv hw := by
    rcases hw with ⟨a, t, ha, ht0, hat, hq⟩
    rcases Prod.ext_iff.mp hq with ⟨hx, hy⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
    have ha_eq : a = 1 - t := by linarith
    rw [ha_eq] at hx hy
    have hne : f u ≠ f v := hf.ne huv.ne
    have hid : ((1 - t) * f u + t * f v) ^ 2 - ((1 - t) * (f u) ^ 2 + t * (f v) ^ 2) =
        -t * (1 - t) * (f u - f v) ^ 2 := by ring
    have hsq : 0 < (f u - f v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hprod : 0 < t * (1 - t) * (f u - f v) ^ 2 :=
      mul_pos (mul_pos ht0 (by linarith)) hsq
    rw [← hx] at hy
    linarith

private noncomputable def k10Drawing : StraightLineDrawing (Fin 10) (⊤ : SimpleGraph (Fin 10)) :=
  momentCurveDrawing (fun i : Fin 10 => (i : ℝ)) (Nat.cast_injective.comp Fin.val_injective)

private theorem k88Idx_inj :
    Function.Injective (Sum.elim (fun i : Fin 8 => i.val) (fun j : Fin 8 => j.val + 8)) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private noncomputable def k88Drawing :
    StraightLineDrawing (Fin 8 ⊕ Fin 8) (completeBipartiteGraph (Fin 8) (Fin 8)) :=
  momentCurveDrawing (fun x => ((Sum.elim (fun i : Fin 8 => i.val)
    (fun j : Fin 8 => j.val + 8) x : ℕ) : ℝ)) (Nat.cast_injective.comp k88Idx_inj)

-- Concrete moment-curve `K_10` witness (`45` edges) hitting the `4n ≤ e` Crossing Lemma regime.
example : 15 ≤ k10Drawing.crossingCount ∧ 45 ^ 3 ≤ 64 * 10 ^ 2 * k10Drawing.crossingCount := by
  have hn : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
  have he : (⊤ : SimpleGraph (Fin 10)).edgeFinset.card = 45 := by decide
  have hmul := k10Drawing.cube_le_sixtyfour_mul_sq_mul_crossingCount (by omega)
  rw [hn, he] at hmul
  exact ⟨by omega, hmul⟩

-- Concrete `K_{8, 8}` rectilinear crossing lower bound witness.
example [DecidableRel (completeBipartiteGraph (Fin 8) (Fin 8)).Adj] :
    16 ≤ k88Drawing.crossingCount := by
  have h := crossingCount_completeBipartite_ge 8 (by decide) k88Drawing
  norm_num at h
  exact_mod_cast h

end CrossingInequalityWitnesses

section IncidencesAndElekes

-- Nontrivial `2 × 7` rectangular grid (`|P| = 14`, `|L| = 51`, `I ≥ 112 > |L| + 4|P| = 107`)
-- exercising `szemerediTrotter_incidences_le_cube` with strictly positive LHS `I - |L| - 4|P| ≥ 5`,
-- plus `richLines_card_le` at richness `k = 7`.
example :
    ∃ (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2),
      P.card = 14 ∧ L.card = 51 ∧ 112 ≤ incidenceCount P L ∧
      0 < ((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3 ∧
      ((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3 ≤
        32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 ∧
      2 ≤ (richLines P L 7).card ∧
      ((richLines P L 7).card : ℝ) ≤
        256 * (P.card : ℝ) ^ 2 / ((7 : ℝ) - 1) ^ 3 + 8 * (P.card : ℝ) / ((7 : ℝ) - 1) := by
  classical
  let pt : ℕ × ℕ → ℝ × ℝ := fun a => (a.1, a.2)
  have hpt_inj : Function.Injective pt := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by
    simp only [pt, Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  let P : Finset (ℝ × ℝ) := (Finset.range 2 ×ˢ Finset.range 7).image pt
  let vertFn : ℕ → AffineLineR2 := fun x => AffineLineR2.vert x
  have hvert_inj : Function.Injective vertFn := fun x₁ x₂ h => by
    simp only [vertFn, AffineLineR2.vert.injEq, Nat.cast_inj] at h
    exact h
  let ln : ℕ × ℕ → AffineLineR2 := fun b => AffineLineR2.nonvert ((b.2 : ℝ) - b.1) (b.1 : ℝ)
  have hln_inj : Function.Injective ln := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
    simp only [ln, AffineLineR2.nonvert.injEq] at h
    rcases h with ⟨hsub, ha⟩
    have ha' : a₁ = a₂ := Nat.cast_inj.1 ha
    subst ha'
    have hb : (b₁ : ℝ) = b₂ := by linarith
    exact Prod.ext rfl (Nat.cast_inj.1 hb)
  let Lv : Finset AffineLineR2 := (Finset.range 2).image vertFn
  let Ln : Finset AffineLineR2 := (Finset.range 7 ×ˢ Finset.range 7).image ln
  let L : Finset AffineLineR2 := Lv ∪ Ln
  have hP_card : P.card = 14 := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have hLv_card : Lv.card = 2 := by
    rw [Finset.card_image_of_injective _ hvert_inj, Finset.card_range]
  have hLn_card : Ln.card = 49 := by
    rw [Finset.card_image_of_injective _ hln_inj, Finset.card_product, Finset.card_range]
  have hdisj : Disjoint Lv Ln := Finset.disjoint_left.2 fun ℓ hℓv hℓn => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hℓv
    obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hℓn
    simp [vertFn, ln] at hb
  have hL_card : L.card = 51 := by
    rw [Finset.card_union_of_disjoint hdisj, hLv_card, hLn_card]
  have hv_rich : ∀ ℓ ∈ Lv, 7 ≤ (P.filter fun p => ℓ.Contains p).card := by
    intro ℓ hℓ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hℓ
    have hsub : (Finset.range 7).image (fun y => pt (x, y)) ⊆
        P.filter fun p => (vertFn x).Contains p := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨hx, hy⟩),
          by simp [vertFn, pt, AffineLineR2.contains_vert_iff]⟩
    have hinj : Function.Injective (fun y => pt (x, y)) := fun y₁ y₂ h =>
      (Prod.mk.inj (hpt_inj h)).2
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  have hn_rich : ∀ ℓ ∈ Ln, 2 ≤ (P.filter fun p => ℓ.Contains p).card := by
    intro ℓ hℓ
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hℓ
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.1 hb
    have hne : pt (0, b.1) ≠ pt (1, b.2) := by
      simp only [pt, Nat.cast_zero, Nat.cast_one]
      intro h; have h0 := (Prod.mk.inj h).1; norm_num at h0
    have hm0 : pt (0, b.1) ∈ P.filter fun p => (ln b).Contains p := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), hb1⟩), ?_⟩
      simp [pt, ln]
    have hm1 : pt (1, b.2) ∈ P.filter fun p => (ln b).Contains p := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), hb2⟩), ?_⟩
      simp [pt, ln]
    have hsub : ({pt (0, b.1), pt (1, b.2)} : Finset (ℝ × ℝ)) ⊆
        P.filter fun p => (ln b).Contains p := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · exact hm0
      · rw [Finset.mem_singleton.1 hp']; exact hm1
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hcard
  have hinc : 112 ≤ incidenceCount P L := by
    rw [incidenceCount_eq_sum_lines, Finset.sum_union hdisj]
    have hs1 := Finset.sum_le_sum hv_rich
    have hs2 := Finset.sum_le_sum hn_rich
    simp only [Finset.sum_const, smul_eq_mul, hLv_card, hLn_card] at hs1 hs2
    omega
  have hpos : 0 < ((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3 := by
    have hdiff : (5 : ℝ) ≤ (incidenceCount P L : ℝ) - L.card - 4 * P.card := by
      have hincR : (112 : ℝ) ≤ incidenceCount P L := by exact_mod_cast hinc
      have hPR : (P.card : ℝ) = 14 := by exact_mod_cast hP_card
      have hLR : (L.card : ℝ) = 51 := by exact_mod_cast hL_card
      linarith
    exact pow_pos (lt_of_lt_of_le (by norm_num) hdiff) 3
  have hrich7 : 2 ≤ (richLines P L 7).card := by
    have hsub : Lv ⊆ richLines P L 7 := fun ℓ hℓ =>
      (mem_richLines_iff P L 7 ℓ).2 ⟨Finset.mem_union_left _ hℓ, hv_rich ℓ hℓ⟩
    have := Finset.card_le_card hsub
    rwa [hLv_card] at this
  exact ⟨P, L, hP_card, hL_card, hinc, hpos, szemerediTrotter_incidences_le_cube P L, hrich7,
    richLines_card_le P L (by decide)⟩

-- Concrete `2 × 2` point grid with `6` lines (`4` axis-parallel + `2` diagonals): `12` incidences
-- (negative LHS regime `I - |L| - 4|P| = -10 < 0` on `szemerediTrotter_incidences_le_cube`).
example :
    ∃ (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2),
      P.card = 4 ∧ L.card = 6 ∧ incidenceCount P L = 12 ∧
      ((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3 ≤
        32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 ∧
      ((richLines P L 2).card : ℝ) ≤
        256 * (P.card : ℝ) ^ 2 / ((2 : ℝ) - 1) ^ 3 + 8 * (P.card : ℝ) / ((2 : ℝ) - 1) := by
  classical
  let p00 : ℝ × ℝ := (0, 0)
  let p10 : ℝ × ℝ := (1, 0)
  let p01 : ℝ × ℝ := (0, 1)
  let p11 : ℝ × ℝ := (1, 1)
  let P : Finset (ℝ × ℝ) := {p00, p10, p01, p11}
  let lv0 : AffineLineR2 := AffineLineR2.vert 0
  let lv1 : AffineLineR2 := AffineLineR2.vert 1
  let lh0 : AffineLineR2 := AffineLineR2.nonvert 0 0
  let lh1 : AffineLineR2 := AffineLineR2.nonvert 0 1
  let ld1 : AffineLineR2 := AffineLineR2.nonvert 1 0
  let ld2 : AffineLineR2 := AffineLineR2.nonvert (-1) 1
  let L : Finset AffineLineR2 := {lv0, lv1, lh0, lh1, ld1, ld2}
  have hp1 : p00 ∉ ({p10, p01, p11} : Finset (ℝ × ℝ)) := by
    simp only [p00, p10, p01, p11, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    norm_num
  have hp2 : p10 ∉ ({p01, p11} : Finset (ℝ × ℝ)) := by
    simp only [p10, p01, p11, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    norm_num
  have hp3 : p01 ∉ ({p11} : Finset (ℝ × ℝ)) := by
    simp only [p01, p11, Finset.mem_singleton, Prod.ext_iff]
    norm_num
  have hl1 : lv0 ∉ ({lv1, lh0, lh1, ld1, ld2} : Finset AffineLineR2) := by
    simp [lv0, lv1, lh0, lh1, ld1, ld2]
  have hl2 : lv1 ∉ ({lh0, lh1, ld1, ld2} : Finset AffineLineR2) := by
    simp [lv1, lh0, lh1, ld1, ld2]
  have hl3 : lh0 ∉ ({lh1, ld1, ld2} : Finset AffineLineR2) := by
    simp [lh0, lh1, ld1, ld2]
  have hl4 : lh1 ∉ ({ld1, ld2} : Finset AffineLineR2) := by
    simp [lh1, ld1, ld2]
  have hl5 : ld1 ∉ ({ld2} : Finset AffineLineR2) := by
    simp only [ld1, ld2, Finset.mem_singleton, AffineLineR2.nonvert.injEq]
    norm_num
  have hP_card : P.card = 4 := by
    rw [Finset.card_insert_of_notMem hp1, Finset.card_insert_of_notMem hp2,
      Finset.card_insert_of_notMem hp3, Finset.card_singleton]
  have hL_card : L.card = 6 := by
    rw [Finset.card_insert_of_notMem hl1, Finset.card_insert_of_notMem hl2,
      Finset.card_insert_of_notMem hl3, Finset.card_insert_of_notMem hl4,
      Finset.card_insert_of_notMem hl5, Finset.card_singleton]
  have hinc : incidenceCount P L = 12 := by
    rw [incidenceCount_eq_sum_lines, Finset.sum_insert hl1, Finset.sum_insert hl2,
      Finset.sum_insert hl3, Finset.sum_insert hl4, Finset.sum_insert hl5, Finset.sum_singleton]
    simp only [P, Finset.card_filter, Finset.sum_insert hp1, Finset.sum_insert hp2,
      Finset.sum_insert hp3, Finset.sum_singleton, lv0, lv1, lh0, lh1, ld1, ld2,
      p00, p10, p01, p11, AffineLineR2.contains_vert_iff, AffineLineR2.contains_nonvert_iff]
    norm_num
  exact ⟨P, L, hP_card, hL_card, hinc,
    szemerediTrotter_incidences_le_cube P L, richLines_card_le P L (by decide)⟩

-- Elekes sum-product witness containing `0` in the nontrivial regime `|A| = 51` where
-- `|A| < (3 / 8) * |A| ^ (5 / 4)` strictly beats the trivial `|A| ≤ max |A + A| |A * A|` bound.
example :
    ∃ A : Finset ℝ, (0 : ℝ) ∈ A ∧ A.card = 51 ∧
      (A.card : ℝ) < (3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ∧
      (3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card := by
  let A : Finset ℝ := (Finset.range 51).image (Nat.cast : ℕ → ℝ)
  have h0 : (0 : ℝ) ∈ A := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by decide), by simp⟩
  have hA_card : A.card = 51 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hbeat : (A.card : ℝ) < (3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) := by
    rw [hA_card]
    push_cast
    have hpow4 : ((8 / 3 : ℝ) ^ 4) < (51 : ℝ) := by norm_num
    have h14 : (8 / 3 : ℝ) < (51 : ℝ) ^ (1 / 4 : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ 8 / 3 := by norm_num
      have h := Real.rpow_lt_rpow (pow_nonneg hnonneg 4) hpow4 (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast (8 / 3 : ℝ) 4, ← Real.rpow_mul hnonneg] at h
      simpa using h
    have h54 : (51 : ℝ) ^ (5 / 4 : ℝ) = (51 : ℝ) * (51 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 51), Real.rpow_one]
    rw [h54]
    nlinarith
  exact ⟨A, h0, hA_card, hbeat, elekes_sum_product_ge A⟩

-- Boundary Elekes sum-product witness containing `0` on `A = {-1, 0, 1}` (`|A| = 3`, where
-- `(3 / 8) * 3 ^ (5 / 4) < 3` is below `|A|` and `|A + A| = 5`, `|A * A| = 3` are exact).
example :
    ∃ A : Finset ℝ, (0 : ℝ) ∈ A ∧ A.card = 3 ∧
      max (A + A).card (A * A).card = 5 ∧
      (3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card := by
  classical
  let A : Finset ℝ := {-1, 0, 1}
  have hA_card : A.card = 3 := by
    have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by simp; norm_num
    have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by simp
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hadd_eq : A + A = {-2, -1, 0, 1, 2} := by
    ext x
    simp only [A, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨-1, Or.inl rfl, -1, Or.inl rfl, by norm_num⟩
      · exact ⟨-1, Or.inl rfl, 0, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨0, Or.inr (Or.inl rfl), 0, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨0, Or.inr (Or.inl rfl), 1, Or.inr (Or.inr rfl), by norm_num⟩
      · exact ⟨1, Or.inr (Or.inr rfl), 1, Or.inr (Or.inr rfl), by norm_num⟩
  have hmul_eq : A * A = {-1, 0, 1} := by
    ext x
    simp only [A, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨-1, Or.inl rfl, 1, Or.inr (Or.inr rfl), by norm_num⟩
      · exact ⟨0, Or.inr (Or.inl rfl), 0, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨1, Or.inr (Or.inr rfl), 1, Or.inr (Or.inr rfl), by norm_num⟩
  have hadd_card : (A + A).card = 5 := by
    rw [hadd_eq]
    have h1 : (-2 : ℝ) ∉ ({-1, 0, 1, 2} : Finset ℝ) := by simp; norm_num
    have h2 : (-1 : ℝ) ∉ ({0, 1, 2} : Finset ℝ) := by simp; norm_num
    have h3 : (0 : ℝ) ∉ ({1, 2} : Finset ℝ) := by simp
    have h4 : (1 : ℝ) ∉ ({2} : Finset ℝ) := by simp
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  have hmul_card : (A * A).card = 3 := by
    rw [hmul_eq]; exact hA_card
  have hmax : max (A + A).card (A * A).card = 5 := by rw [hadd_card, hmul_card]; decide
  refine ⟨A, by simp [A], hA_card, hmax, elekes_sum_product_ge A⟩

-- Edge-case witnesses for Szemerédi–Trotter (`P = ∅`, `L = ∅`, `|P| = 1`) and Elekes.
example :
    incidenceCount (∅ : Finset (ℝ × ℝ)) ({AffineLineR2.vert 0} : Finset AffineLineR2) = 0 ∧
      incidenceCount ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)) (∅ : Finset AffineLineR2) = 0 ∧
      incidenceCount ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ))
        ({AffineLineR2.vert 0} : Finset AffineLineR2) = 1 ∧
      (incidenceCount (∅ : Finset (ℝ × ℝ))
        ({AffineLineR2.vert 0} : Finset AffineLineR2) : ℝ) ≤
          (32 : ℝ) ^ (1 / 3 : ℝ) * (({AffineLineR2.vert 0} : Finset AffineLineR2).card : ℝ) ^
            (2 / 3 : ℝ) * ((∅ : Finset (ℝ × ℝ)).card : ℝ) ^ (2 / 3 : ℝ) +
            4 * (∅ : Finset (ℝ × ℝ)).card +
            ({AffineLineR2.vert 0} : Finset AffineLineR2).card ∧
      (incidenceCount ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ))
        ({AffineLineR2.vert 0} : Finset AffineLineR2) : ℝ) ≤
          (32 : ℝ) ^ (1 / 3 : ℝ) * (({AffineLineR2.vert 0} : Finset AffineLineR2).card : ℝ) ^
            (2 / 3 : ℝ) * (({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)).card : ℝ) ^ (2 / 3 : ℝ) +
            4 * ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ)).card +
            ({AffineLineR2.vert 0} : Finset AffineLineR2).card := by
  classical
  have h1 : incidenceCount (∅ : Finset (ℝ × ℝ))
      ({AffineLineR2.vert 0} : Finset AffineLineR2) = 0 := by
    rw [incidenceCount_eq_sum_lines]
    simp
  have h2 : incidenceCount ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ))
      (∅ : Finset AffineLineR2) = 0 := by
    rw [incidenceCount_eq_sum_lines]
    simp
  have h3 : incidenceCount ({((0 : ℝ), (0 : ℝ))} : Finset (ℝ × ℝ))
      ({AffineLineR2.vert 0} : Finset AffineLineR2) = 1 := by
    rw [incidenceCount_eq_sum_lines, Finset.sum_singleton]
    simp [AffineLineR2.contains_vert_iff, Finset.filter_singleton]
  exact ⟨h1, h2, h3,
    szemerediTrotter_incidences_le ∅ {AffineLineR2.vert 0},
    szemerediTrotter_incidences_le {(0, 0)} {AffineLineR2.vert 0}⟩

example :
    (3 / 8 : ℝ) * ((∅ : Finset ℝ).card : ℝ) ^ (5 / 4 : ℝ) ≤
        max ((∅ : Finset ℝ) + (∅ : Finset ℝ)).card ((∅ : Finset ℝ) * (∅ : Finset ℝ)).card ∧
      (3 / 8 : ℝ) * (({(0 : ℝ)} : Finset ℝ).card : ℝ) ^ (5 / 4 : ℝ) ≤
        max (({(0 : ℝ)} : Finset ℝ) + ({(0 : ℝ)} : Finset ℝ)).card
          (({(0 : ℝ)} : Finset ℝ) * ({(0 : ℝ)} : Finset ℝ)).card :=
  ⟨elekes_sum_product_ge ∅, elekes_sum_product_ge {0}⟩

end IncidencesAndElekes

