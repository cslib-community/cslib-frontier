/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.BlackWhite
public import CslibFrontier.Computability.Pebbling.Pyramid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Black-white pebbling of pyramids

This file determines the exact visiting and persistent black-white pebbling prices of every
vertex of the pyramid `Π_h` (`Cslib.Pebbling.pyramid h`) in Nordström's game without sliding,
following Klawe [Klawe1985] and Nordström [Nordstrom2015Survey].

For every non-source vertex `v` at level `k = v.level ≥ 1`:

* `blackWhitePebblingPrice (pyramid h) v = (v.level + 1) / 2 + 2`
  (`3, 3, 4, 4, 5, 5, …` for `k = 1, 2, 3, 4, 5, 6, …`);
* `persistentBlackWhitePebblingPrice (pyramid h) v = v.level / 2 + 3`
  (`3, 4, 4, 5, 5, 6, …` for `k = 1, 2, 3, 4, 5, 6, …`).

In particular, for every `h ≥ 1`, the sink `PyramidVertex.top h` has visiting price
`(h + 1) / 2 + 2` and persistent price `h / 2 + 3`, matching `completeBinaryTree h` and yielding
an unconditional factor-2 separation from Cook's black pebbling price `h + 2`
(`Cslib.Pebbling.blackPebblingPrice_pyramid_top`).

## Proof outline

1. **Upper bounds:** `persistentBlackWhitePebblable_of_four_grandpred` gives `P(k + 2) ≤ P(k) + 1`
   (even though the two inner grandchildren coincide in `Π_h`), and
   `blackWhitePebblable_of_two_pred_persistent` gives `V(k + 1) ≤ max(P(k), 3)`.
2. **Non-sliding to sliding compression** ([Nordstrom2015Survey], Proposition 2.5): any non-sliding
   black-white run of budget `s` between configurations of size at most `s - 1` compresses to a
   sliding run of budget `s - 1` by eliminating every size-`s` peak.
3. **Klawe's pyramid potential** ([Klawe1985]; [Nordstrom2015Survey]): using the measure
   `m(U) = max_{v ∈ U} (v.level + 2 · |{u ∈ U | v.level ≤ u.level}|)` and potential
   `pot(B, W) = min { m(U) | U ∪ W hides B }`, connected-component spreading in `Π_h` proves both
   the pyramid property (`v.level + 2 ≤ m(U)` whenever `U` blocks `v`), the limited hiding
   cardinality property, and the source-removal potential drop.
4. **Sliding invariant & dual visiting bound:** every sliding run of budget `s'` maintains
   `pot(B, W) ≤ 2 · s' - 1` whenever `|B| + |W| < s'` or `W ≠ ∅`, and either
   `pot(B, ∅) ≤ 2 · s' - 1` or `m_pos(B) ≤ 2 · s' - 1` when `|B| = s', W = ∅`. For persistent
   `h + 2 ≤ 2 · (s - 1) - 1`; for visiting pebbling, splitting at the first black placement on
   `top h` and combining the forward and time-reversed halves gives `h + 1 ≤ 2 · (s - 1) - 1`.
5. **Sub-pyramid restriction:** filtering any run for `v` to `v.below` and projecting onto
   `pyramid v.level` transfers both lower bounds from `top v.level` to every non-source `v`.

## Main results

* `Cslib.Pebbling.persistentBlackWhitePebblable_pyramid`,
  `Cslib.Pebbling.blackWhitePebblable_pyramid`: matching upper bounds.
* `Cslib.Pebbling.blackWhitePebblingPrice_pyramid`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid`: exact prices for every non-source
  vertex of `Π_h`.
* `Cslib.Pebbling.blackWhitePebblingPrice_pyramid_top`,
  `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid_top`: **Klawe's theorem** for the sink
  of `Π_h` (`h ≠ 0`).
* `Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid_top_eq_add_one`: sharp `+1`
  visiting-vs-persistent gap on even-height pyramids `Π_{2(m + 1)}`.
* `Cslib.Pebbling.two_mul_blackWhitePebblingPrice_pyramid_top_le`,
  `Cslib.Pebbling.two_mul_persistentBlackWhitePebblingPrice_pyramid_top_le`: factor-2 black vs.
  black-white separation on `Π_h`.

## References

* [S. A. Cook, *An observation on time-storage trade off*][Cook1974].
* [M. M. Klawe, *A tight bound for black and white pebbles on the pyramid*][Klawe1985].
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Proposition 2.5.
-/

public section

namespace Cslib.Pebbling

/-! ## Basic pyramid helpers and upper bounds -/

private theorem pyramid_irrefl {h : ℕ} (v : PyramidVertex h) : ¬ (pyramid h).Adj v v := by
  simp only [pyramid_adj]; omega

private theorem pyramid_asymm {h : ℕ} {u v : PyramidVertex h}
    (huv : (pyramid h).Adj u v) : ¬ (pyramid h).Adj v u := by
  simp only [pyramid_adj] at huv ⊢; omega

private theorem pyramid_not_adj_of_level_zero {h : ℕ} {u v : PyramidVertex h}
    (hv : v.level = 0) : ¬ (pyramid h).Adj u v := by
  simp only [pyramid_adj, hv]; omega

private theorem pyramid_graded_succ {h : ℕ} (v : PyramidVertex h) (k : ℕ)
    (hvk : v.level = k + 1) :
    ∃ y z, y.level = k ∧ z.level = k ∧ ∀ u, (pyramid h).Adj u v → u = y ∨ u = z :=
  ⟨⟨k, v.pos, by have := v.le; omega⟩, ⟨k, v.pos + 1, by have := v.le; omega⟩, rfl, rfl,
    fun u hu => by simp only [pyramid_adj, PyramidVertex.ext_iff] at hu ⊢; omega⟩

/-- Every non-source vertex `v` of `Π_h` is persistently black-white pebblable with
`v.level / 2 + 3` pebbles. -/
theorem persistentBlackWhitePebblable_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    PersistentBlackWhitePebblable (pyramid h) (v.level / 2 + 3) v :=
  persistentBlackWhitePebblable_of_graded_two_pred PyramidVertex.level
    (fun _ hv _ => pyramid_not_adj_of_level_zero hv) pyramid_graded_succ hv

/-- Every non-source vertex `v` of `Π_h` is (visiting) black-white pebblable with
`(v.level + 1) / 2 + 2` pebbles. -/
theorem blackWhitePebblable_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    BlackWhitePebblable (pyramid h) ((v.level + 1) / 2 + 2) v :=
  blackWhitePebblable_of_graded_two_pred PyramidVertex.level
    (fun _ hv _ => pyramid_not_adj_of_level_zero hv) pyramid_graded_succ hv

/-! ## Non-sliding to sliding compression (Nordström Proposition 2.5) -/

/-- Remove overlapping white pebbles that already carry a black pebble. -/
private def dedupConfig {V : Type*} [DecidableEq V] (C : BWConfig V) : BWConfig V :=
  ⟨C.black, C.white \ C.black⟩

private theorem dedupConfig_disjoint {V : Type*} [DecidableEq V] (C : BWConfig V) :
    Disjoint (dedupConfig C).black (dedupConfig C).white :=
  Finset.disjoint_sdiff

private theorem dedupConfig_pebbles {V : Type*} [DecidableEq V] (C : BWConfig V) :
    (dedupConfig C).pebbles = C.pebbles := by
  ext x; simp only [dedupConfig, BWConfig.pebbles, Finset.mem_union, Finset.mem_sdiff]; tauto

private theorem dedupConfig_card_le {V : Type*} [DecidableEq V] (C : BWConfig V) :
    (dedupConfig C).card ≤ C.card :=
  Nat.add_le_add_left (Finset.card_le_card Finset.sdiff_subset) _

private theorem dedupConfig_of_disjoint {V : Type*} [DecidableEq V] {C : BWConfig V}
    (h : Disjoint C.black C.white) : dedupConfig C = C := by
  ext x
  · rfl
  · simp [dedupConfig, h.symm.sdiff_eq_left]

/-- A toggling, disjoint non-sliding black-white move. -/
private inductive BWTogStep {V : Type*} [DecidableEq V] (G : Digraph V) :
    BWConfig V → BWConfig V → Prop where
  | placeBlack {B W : Finset V} {v : V} (hv : v ∉ B ∪ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWTogStep G ⟨B, W⟩ ⟨insert v B, W⟩
  | removeBlack {B W : Finset V} {v : V} (hv : v ∈ B) :
      BWTogStep G ⟨B, W⟩ ⟨B.erase v, W⟩
  | placeWhite {B W : Finset V} {v : V} (hv : v ∉ B ∪ W) :
      BWTogStep G ⟨B, W⟩ ⟨B, insert v W⟩
  | removeWhite {B W : Finset V} {v : V} (hv : v ∈ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWTogStep G ⟨B, W⟩ ⟨B, W.erase v⟩

/-- A toggling, disjoint black-white move with black and white sliding. -/
private inductive BWSlideStep {V : Type*} [DecidableEq V] (G : Digraph V) :
    BWConfig V → BWConfig V → Prop where
  | placeBlack {B W : Finset V} {v : V} (hv : v ∉ B ∪ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨insert v B, W⟩
  | removeBlack {B W : Finset V} {v : V} (hv : v ∈ B) :
      BWSlideStep G ⟨B, W⟩ ⟨B.erase v, W⟩
  | placeWhite {B W : Finset V} {v : V} (hv : v ∉ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨B, insert v W⟩
  | removeWhite {B W : Finset V} {v : V} (hv : v ∈ W)
      (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨B, W.erase v⟩
  | slideBlack {B W : Finset V} {u v : V} (huv : G.Adj u v) (hu : u ∈ B) (hv : v ∉ B ∪ W)
      (hpred : ∀ w, G.Adj w v → w ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨insert v (B.erase u), W⟩
  | slideWhite {B W : Finset V} {u v : V} (huv : G.Adj u v) (hu : u ∉ B ∪ W) (hv : v ∈ W)
      (hpred : ∀ w, G.Adj w v → w ≠ u → w ∈ B ∪ W) :
      BWSlideStep G ⟨B, W⟩ ⟨B, insert u (W.erase v)⟩

private theorem BWTogStep.toSlide {V : Type*} [DecidableEq V] {G : Digraph V} {C D : BWConfig V}
    (h : BWTogStep G C D) : BWSlideStep G C D := by
  cases h with
  | placeBlack hv hpred => exact .placeBlack hv hpred
  | removeBlack hv => exact .removeBlack hv
  | placeWhite hv => exact .placeWhite hv
  | removeWhite hv hpred => exact .removeWhite hv hpred

private theorem BWSlideStep.disjoint {V : Type*} [DecidableEq V] {G : Digraph V} {C D : BWConfig V}
    (h : BWSlideStep G C D) (hC : Disjoint C.black C.white) : Disjoint D.black D.white := by
  cases h with
  | placeBlack hv _ =>
    exact Finset.disjoint_insert_left.2 ⟨mt (Finset.mem_union_right _) hv, hC⟩
  | removeBlack _ => exact hC.mono_left (Finset.erase_subset _ _)
  | placeWhite hv =>
    exact Finset.disjoint_insert_right.2 ⟨mt (Finset.mem_union_left _) hv, hC⟩
  | removeWhite _ _ => exact hC.mono_right (Finset.erase_subset _ _)
  | slideBlack _ _ hv _ =>
    exact Finset.disjoint_insert_left.2
      ⟨mt (Finset.mem_union_right _) hv, hC.mono_left (Finset.erase_subset _ _)⟩
  | slideWhite _ hu _ _ =>
    exact Finset.disjoint_insert_right.2
      ⟨mt (Finset.mem_union_left _) hu, hC.mono_right (Finset.erase_subset _ _)⟩

private theorem BWTogStep.disjoint {V : Type*} [DecidableEq V] {G : Digraph V} {C D : BWConfig V}
    (h : BWTogStep G C D) (hC : Disjoint C.black C.white) : Disjoint D.black D.white :=
  h.toSlide.disjoint hC

private theorem BWTogStep.card_step {V : Type*} [DecidableEq V] {G : Digraph V}
    {C D : BWConfig V} (h : BWTogStep G C D) :
    D.card = C.card + 1 ∨ C.card = D.card + 1 := by
  cases h with
  | @placeBlack B W v hv _ =>
    have := Finset.card_insert_of_notMem (mt (Finset.mem_union_left W) hv)
    exact .inl (by simp only [BWConfig.card]; omega)
  | @removeBlack B W v hv =>
    have := Finset.card_erase_add_one hv
    exact .inr (by simp only [BWConfig.card]; omega)
  | @placeWhite B W v hv =>
    have := Finset.card_insert_of_notMem (mt (Finset.mem_union_right B) hv)
    exact .inl (by simp only [BWConfig.card]; omega)
  | @removeWhite B W v hv _ =>
    have := Finset.card_erase_add_one hv
    exact .inr (by simp only [BWConfig.card]; omega)

/-- Reachability by disjoint toggling non-sliding moves with budget `s`. -/
private def BWTogReach {V : Type*} [DecidableEq V] (G : Digraph V) (s : ℕ) :
    BWConfig V → BWConfig V → Prop :=
  Relation.ReflTransGen fun C D =>
    BWTogStep G C D ∧ Disjoint C.black C.white ∧ Disjoint D.black D.white ∧ D.card ≤ s

/-- Reachability by disjoint sliding moves with budget `s`. -/
private def BWSlideReach {V : Type*} [DecidableEq V] (G : Digraph V) (s : ℕ) :
    BWConfig V → BWConfig V → Prop :=
  Relation.ReflTransGen fun C D =>
    BWSlideStep G C D ∧ Disjoint C.black C.white ∧ Disjoint D.black D.white ∧ D.card ≤ s

/-- Deduplicating every configuration in a non-sliding run yields a disjoint toggling run of the
same budget. -/
private theorem mTr_to_togReach {V : Type*} [DecidableEq V] {G : Digraph V}
    (hG : ∀ v, ¬ G.Adj v v) {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G s).MTr C ms D) (hC : C.card ≤ s) :
    BWTogReach G s (dedupConfig C) (dedupConfig D) := by
  induction h with
  | refl => exact .refl
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    have ih' := ih htr.2
    have hdisj₁ : Disjoint (dedupConfig C₁).black (dedupConfig C₁).white := dedupConfig_disjoint C₁
    have hdisj₂ : Disjoint (dedupConfig C₂).black (dedupConfig C₂).white := dedupConfig_disjoint C₂
    have hcard₂ : (dedupConfig C₂).card ≤ s := (dedupConfig_card_le C₂).trans htr.2
    have hstep : BWTogReach G s (dedupConfig C₁) (dedupConfig C₂) := by
      cases htr.1 with
      | @placeBlack v hpred =>
        by_cases hvb : v ∈ C₁.black
        · have heq : dedupConfig ⟨insert v C₁.black, C₁.white⟩ = dedupConfig C₁ := by
            ext <;> simp [dedupConfig, Finset.insert_eq_of_mem hvb]
          rw [heq]; exact .refl
        · by_cases hvw : v ∈ C₁.white
          · -- First remove white `v` (shrinking card by 1), then place black `v`.
            let M : BWConfig V := ⟨C₁.black, (C₁.white \ C₁.black).erase v⟩
            have hvW : v ∈ C₁.white \ C₁.black := Finset.mem_sdiff.2 ⟨hvw, hvb⟩
            have hpred' : ∀ u, G.Adj u v → u ∈ (dedupConfig C₁).black ∪ (dedupConfig C₁).white := by
              intro u hu
              have hm := hpred u hu
              rw [← dedupConfig_pebbles] at hm
              exact hm
            have h1 : BWTogStep G (dedupConfig C₁) M := .removeWhite hvW hpred'
            have hMdisj : Disjoint M.black M.white := h1.disjoint hdisj₁
            have hMcard : M.card ≤ s := by
              have hle : M.card ≤ (dedupConfig C₁).card :=
                Nat.add_le_add_left (Finset.card_le_card (Finset.erase_subset _ _)) _
              exact hle.trans ((dedupConfig_card_le C₁).trans hC)
            have h2_eq : (⟨insert v M.black, M.white⟩ : BWConfig V) =
                dedupConfig ⟨insert v C₁.black, C₁.white⟩ := by
              ext x
              · rfl
              · simp only [M, dedupConfig, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
                tauto
            have h2 : BWTogStep G M (dedupConfig ⟨insert v C₁.black, C₁.white⟩) := by
              rw [← h2_eq]
              refine .placeBlack (by simp [hvb]) fun u hu => ?_
              have hne : u ≠ v := fun heq => hG u (heq ▸ hu)
              rcases Finset.mem_union.1 (hpred' u hu) with hmem | hmem
              · exact Finset.mem_union_left _ hmem
              · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hmem⟩)
            exact .trans (.single ⟨h1, hdisj₁, hMdisj, hMcard⟩)
              (.single ⟨h2, hMdisj, hdisj₂, hcard₂⟩)
          · have heq : (⟨insert v C₁.black, C₁.white \ C₁.black⟩ : BWConfig V) =
                dedupConfig ⟨insert v C₁.black, C₁.white⟩ := by
              ext x
              · rfl
              · simp only [dedupConfig, Finset.mem_sdiff, Finset.mem_insert]
                exact ⟨fun ⟨hxw, hxb⟩ => ⟨hxw, fun h => h.elim (fun heq => hvw (heq ▸ hxw)) hxb⟩,
                  fun ⟨hxw, hnb⟩ => ⟨hxw, fun h => hnb (.inr h)⟩⟩
            have hvnot : v ∉ (dedupConfig C₁).black ∪ (dedupConfig C₁).white := by
              simp [dedupConfig, hvb, hvw]
            have hpred' : ∀ u, G.Adj u v → u ∈ (dedupConfig C₁).black ∪ (dedupConfig C₁).white := by
              intro u hu
              have hm := hpred u hu
              rw [← dedupConfig_pebbles] at hm
              exact hm
            exact .single ⟨heq ▸ .placeBlack hvnot hpred', hdisj₁, hdisj₂, hcard₂⟩
      | @removeBlack v =>
        by_cases hvb : v ∈ C₁.black
        · by_cases hvw : v ∈ C₁.white
          · -- Remove black `v`, then place white `v`.
            let M : BWConfig V := ⟨C₁.black.erase v, C₁.white \ C₁.black⟩
            have h1 : BWTogStep G (dedupConfig C₁) M := .removeBlack hvb
            have hMdisj : Disjoint M.black M.white := h1.disjoint hdisj₁
            have hMcard : M.card ≤ s := by
              have hle : M.card ≤ (dedupConfig C₁).card :=
                Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset _ _)) _
              exact hle.trans ((dedupConfig_card_le C₁).trans hC)
            have h2_eq : (⟨M.black, insert v M.white⟩ : BWConfig V) =
                dedupConfig ⟨C₁.black.erase v, C₁.white⟩ := by
              ext x
              · rfl
              · simp only [M, dedupConfig, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
                constructor
                · rintro (rfl | ⟨hxw, hxb⟩)
                  · exact ⟨hvw, fun h => h.1 rfl⟩
                  · exact ⟨hxw, fun h => hxb h.2⟩
                · rintro ⟨hxw, hnb⟩
                  by_cases hxv : x = v
                  · exact .inl hxv
                  · exact .inr ⟨hxw, fun h => hnb ⟨hxv, h⟩⟩
            have h2 : BWTogStep G M (dedupConfig ⟨C₁.black.erase v, C₁.white⟩) := by
              rw [← h2_eq]
              exact .placeWhite (by simp [hvb])
            exact .trans (.single ⟨h1, hdisj₁, hMdisj, hMcard⟩)
              (.single ⟨h2, hMdisj, hdisj₂, hcard₂⟩)
          · have heq : (⟨C₁.black.erase v, C₁.white \ C₁.black⟩ : BWConfig V) =
                dedupConfig ⟨C₁.black.erase v, C₁.white⟩ := by
              ext x
              · rfl
              · simp only [dedupConfig, Finset.mem_sdiff, Finset.mem_erase]
                exact ⟨fun ⟨hxw, hxb⟩ => ⟨hxw, fun h => hxb h.2⟩,
                  fun ⟨hxw, hnb⟩ => ⟨hxw, fun h => hnb ⟨fun heq => hvw (heq ▸ hxw), h⟩⟩⟩
            exact .single ⟨heq ▸ .removeBlack hvb, hdisj₁, hdisj₂, hcard₂⟩
        · have heq : dedupConfig ⟨C₁.black.erase v, C₁.white⟩ = dedupConfig C₁ := by
            ext <;> simp [dedupConfig, Finset.erase_eq_of_notMem hvb]
          rw [heq]; exact .refl
      | @placeWhite v =>
        by_cases hv : v ∈ C₁.black ∪ C₁.white
        · have heq : dedupConfig ⟨C₁.black, insert v C₁.white⟩ = dedupConfig C₁ := by
            ext x
            · rfl
            · simp only [dedupConfig, Finset.mem_sdiff, Finset.mem_insert]
              rcases Finset.mem_union.1 hv with hvb | hvw
              · exact ⟨fun ⟨hx, hnb⟩ => ⟨hx.elim (fun h => absurd (h ▸ hvb) hnb) id, hnb⟩,
                  fun ⟨hx, hnb⟩ => ⟨.inr hx, hnb⟩⟩
              · exact ⟨fun ⟨hx, hnb⟩ => ⟨hx.elim (fun h => h ▸ hvw) id, hnb⟩,
                  fun ⟨hx, hnb⟩ => ⟨.inr hx, hnb⟩⟩
          rw [heq]; exact .refl
        · have hvb : v ∉ C₁.black := fun h => hv (Finset.mem_union_left _ h)
          have hvw : v ∉ C₁.white := fun h => hv (Finset.mem_union_right _ h)
          have heq : (⟨C₁.black, insert v (C₁.white \ C₁.black)⟩ : BWConfig V) =
              dedupConfig ⟨C₁.black, insert v C₁.white⟩ := by
            ext x
            · rfl
            · simp only [dedupConfig, Finset.mem_insert, Finset.mem_sdiff]
              exact ⟨fun h => h.elim (fun h => ⟨.inl h, h ▸ hvb⟩) (fun ⟨hx, hn⟩ => ⟨.inr hx, hn⟩),
                fun ⟨hx, hn⟩ => hx.elim .inl (fun h => .inr ⟨h, hn⟩)⟩
          have hvnot : v ∉ (dedupConfig C₁).black ∪ (dedupConfig C₁).white := by
            simp [dedupConfig, hvb, hvw]
          exact .single ⟨heq ▸ .placeWhite hvnot, hdisj₁, hdisj₂, hcard₂⟩
      | @removeWhite v hpred =>
        by_cases hvW : v ∈ C₁.white \ C₁.black
        · have heq : (⟨C₁.black, (C₁.white \ C₁.black).erase v⟩ : BWConfig V) =
              dedupConfig ⟨C₁.black, C₁.white.erase v⟩ := by
            ext x
            · rfl
            · simp only [dedupConfig, Finset.mem_erase, Finset.mem_sdiff]; tauto
          have hpred' : ∀ u, G.Adj u v → u ∈ (dedupConfig C₁).black ∪ (dedupConfig C₁).white := by
            intro u hu
            have hm := hpred u hu
            rw [← dedupConfig_pebbles] at hm
            exact hm
          exact .single ⟨heq ▸ .removeWhite hvW hpred', hdisj₁, hdisj₂, hcard₂⟩
        · have heq : dedupConfig ⟨C₁.black, C₁.white.erase v⟩ = dedupConfig C₁ := by
            ext x
            · rfl
            · simp only [dedupConfig, Finset.mem_sdiff, Finset.mem_erase] at hvW ⊢
              by_cases hxv : x = v <;> simp_all
          rw [heq]; exact .refl
    exact .trans hstep ih'

/-- Peak compression when `placeBlack v` is followed by `removeWhite w`. -/
private theorem compress_peak_placeBlack_removeWhite {V : Type*} [DecidableEq V] {G : Digraph V}
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {B W : Finset V} {v w : V}
    (hv : v ∉ B ∪ W) (hpred : ∀ u, G.Adj u v → u ∈ B ∪ W)
    (hw : w ∈ W) (hpredw : ∀ u, G.Adj u w → u ∈ insert v B ∪ W)
    (hdisjC : Disjoint B W) (hcardC : (⟨B, W⟩ : BWConfig V).card = s)
    (hdisjC'' : Disjoint (insert v B) (W.erase w))
    (hcardC'' : (⟨insert v B, W.erase w⟩ : BWConfig V).card ≤ s) :
    BWSlideReach G s ⟨B, W⟩ ⟨insert v B, W.erase w⟩ := by
  have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
  have hvW : v ∉ W := fun h => hv (Finset.mem_union_right _ h)
  have hwv : w ≠ v := fun heq => hvW (heq ▸ hw)
  have hwB : w ∉ B := Finset.disjoint_right.1 hdisjC hw
  by_cases hadj1 : G.Adj w v
  · -- `removeWhite w` → `placeBlack w` → `slideBlack w v`
    have hnotadj2 : ¬ G.Adj v w := hAsymm w v hadj1
    have hpredw' : ∀ u, G.Adj u w → u ∈ B ∪ W := by
      intro u hu
      have huv : u ≠ v := fun heq => hnotadj2 (heq ▸ hu)
      rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
      · exact Finset.mem_union_left _ ((Finset.mem_insert.1 hmem).resolve_left huv)
      · exact Finset.mem_union_right _ hmem
    let M₁ : BWConfig V := ⟨B, W.erase w⟩
    let M₂ : BWConfig V := ⟨insert w B, W.erase w⟩
    have hs1 : BWSlideStep G ⟨B, W⟩ M₁ := .removeWhite hw hpredw'
    have hM₁disj : Disjoint M₁.black M₁.white := hs1.disjoint hdisjC
    have hM₁card : M₁.card ≤ s := by
      have := Finset.card_le_card (Finset.erase_subset w W)
      simp only [M₁, BWConfig.card] at hcardC ⊢
      omega
    have hs2 : BWSlideStep G M₁ M₂ := by
      refine .placeBlack (by simp [hwB]) fun u hu => ?_
      have huw : u ≠ w := fun heq => hG u (heq ▸ hu)
      rcases Finset.mem_union.1 (hpredw' u hu) with hmem | hmem
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
    have hM₂disj : Disjoint M₂.black M₂.white := hs2.disjoint hM₁disj
    have hM₂card : M₂.card ≤ s := by
      have h1c := Finset.card_erase_add_one hw
      have h2c := Finset.card_insert_of_notMem hwB
      simp only [M₂, BWConfig.card] at hcardC ⊢
      omega
    have hs3_eq : (⟨insert v ((insert w B).erase w), W.erase w⟩ : BWConfig V) =
        ⟨insert v B, W.erase w⟩ := by
      ext <;> simp [Finset.erase_insert hwB]
    have hs3 : BWSlideStep G M₂ ⟨insert v B, W.erase w⟩ := by
      rw [← hs3_eq]
      refine .slideBlack hadj1 (Finset.mem_insert_self w B) ?_ fun u hu => ?_
      · simp [hvB, hvW, Ne.symm hwv]
      · rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hmem)
        · by_cases huw : u = w
          · exact Finset.mem_union_left _ (huw ▸ Finset.mem_insert_self w B)
          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
    exact .trans (.single ⟨hs1, hdisjC, hM₁disj, hM₁card⟩)
      (.trans (.single ⟨hs2, hM₁disj, hM₂disj, hM₂card⟩)
        (.single ⟨hs3, hM₂disj, hdisjC'', hcardC''⟩))
  · by_cases hadj2 : G.Adj v w
    · -- `slideWhite v w` → `removeWhite v` → `placeBlack v`
      let M₁ : BWConfig V := ⟨B, insert v (W.erase w)⟩
      let M₂ : BWConfig V := ⟨B, W.erase w⟩
      have hs1 : BWSlideStep G ⟨B, W⟩ M₁ := by
        refine .slideWhite hadj2 hv hw fun u hu huv => ?_
        rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
        · exact Finset.mem_union_left _ ((Finset.mem_insert.1 hmem).resolve_left huv)
        · exact Finset.mem_union_right _ hmem
      have hM₁disj : Disjoint M₁.black M₁.white := hs1.disjoint hdisjC
      have hM₁card : M₁.card ≤ s := by
        have h1c := Finset.card_erase_add_one hw
        have hvWe : v ∉ W.erase w := fun h => hvW (Finset.mem_of_mem_erase h)
        have h2c := Finset.card_insert_of_notMem hvWe
        simp only [M₁, BWConfig.card] at hcardC ⊢
        omega
      have hpredv' : ∀ u, G.Adj u v → u ∈ B ∪ W.erase w := by
        intro u hu
        have huw : u ≠ w := fun heq => hadj1 (heq ▸ hu)
        rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
        · exact Finset.mem_union_left _ hmem
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
      have hs2_eq : (⟨B, (insert v (W.erase w)).erase v⟩ : BWConfig V) = M₂ := by
        have hvWe : v ∉ W.erase w := fun h => hvW (Finset.mem_of_mem_erase h)
        ext <;> simp [M₂, Finset.erase_insert hvWe]
      have hs2 : BWSlideStep G M₁ M₂ := by
        rw [← hs2_eq]
        refine .removeWhite (Finset.mem_insert_self v _) fun u hu => ?_
        rcases Finset.mem_union.1 (hpredv' u hu) with hmem | hmem
        · exact Finset.mem_union_left _ hmem
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hmem)
      have hM₂disj : Disjoint M₂.black M₂.white := hs2.disjoint hM₁disj
      have hM₂card : M₂.card ≤ s := by
        have := Finset.card_le_card (Finset.erase_subset w W)
        simp only [M₂, BWConfig.card] at hcardC ⊢
        omega
      have hs3 : BWSlideStep G M₂ ⟨insert v B, W.erase w⟩ :=
        .placeBlack (by simp [hvB, hvW]) hpredv'
      exact .trans (.single ⟨hs1, hdisjC, hM₁disj, hM₁card⟩)
        (.trans (.single ⟨hs2, hM₁disj, hM₂disj, hM₂card⟩)
          (.single ⟨hs3, hM₂disj, hdisjC'', hcardC''⟩))
    · -- Neither `G.Adj w v` nor `G.Adj v w`: swap `removeWhite w` and `placeBlack v`.
      let M : BWConfig V := ⟨B, W.erase w⟩
      have hs1 : BWSlideStep G ⟨B, W⟩ M := by
        refine .removeWhite hw fun u hu => ?_
        have huv : u ≠ v := fun heq => hadj2 (heq ▸ hu)
        rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
        · exact Finset.mem_union_left _ ((Finset.mem_insert.1 hmem).resolve_left huv)
        · exact Finset.mem_union_right _ hmem
      have hMdisj : Disjoint M.black M.white := hs1.disjoint hdisjC
      have hMcard : M.card ≤ s := by
        have := Finset.card_le_card (Finset.erase_subset w W)
        simp only [M, BWConfig.card] at hcardC ⊢
        omega
      have hs2 : BWSlideStep G M ⟨insert v B, W.erase w⟩ := by
        refine .placeBlack (by simp [hvB, hvW]) fun u hu => ?_
        have huw : u ≠ w := fun heq => hadj1 (heq ▸ hu)
        rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
        · exact Finset.mem_union_left _ hmem
        · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
      exact .trans (.single ⟨hs1, hdisjC, hMdisj, hMcard⟩)
        (.single ⟨hs2, hMdisj, hdisjC'', hcardC''⟩)

/-- A single peak `C → C' → C''` reaching cardinality `s + 1` in the middle compresses to a
disjoint sliding sequence of budget `s` (on any loopless asymmetric digraph). -/
private theorem compress_peak {V : Type*} [DecidableEq V] {G : Digraph V}
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {C C' C'' : BWConfig V}
    (h1 : BWTogStep G C C') (h2 : BWTogStep G C' C'')
    (hdisjC : Disjoint C.black C.white)
    (hcardC : C.card = s) (hcardC' : C'.card = s + 1) (hcardC'' : C''.card ≤ s) :
    BWSlideReach G s C C'' := by
  have hdisjC' : Disjoint C'.black C'.white := h1.disjoint hdisjC
  have hdisjC'' : Disjoint C''.black C''.white := h2.disjoint hdisjC'
  cases h1 with
  | @placeBlack B W v hv hpred =>
    have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
    generalize hD : (⟨insert v B, W⟩ : BWConfig V) = C1 at h2 hcardC' hdisjC'
    cases h2 with
    | @placeBlack B1 W1 w hw _ | @placeWhite B1 W1 w hw =>
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_left W1) hw)
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_right B1) hw)
      simp only [BWConfig.card] at hcardC' hcardC''
      omega
    | @removeBlack B1 W1 w hw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      by_cases hwv : w = v
      · subst hwv
        have heq : (⟨(insert w B).erase w, W⟩ : BWConfig V) = ⟨B, W⟩ := by
          ext <;> simp [Finset.erase_insert hvB]
        rw [heq]
        exact .refl
      · have hwB : w ∈ B := (Finset.mem_insert.1 hw).resolve_left hwv
        have hswap : (insert v B).erase w = insert v (B.erase w) :=
          Finset.erase_insert_of_ne (Ne.symm hwv)
        rw [hswap]
        by_cases hadj : G.Adj w v
        · exact .single ⟨.slideBlack hadj hwB hv hpred, hdisjC, by rwa [← hswap], by rwa [← hswap]⟩
        · let M : BWConfig V := ⟨B.erase w, W⟩
          have hstep1 : BWSlideStep G ⟨B, W⟩ M := .removeBlack hwB
          have hMdisj : Disjoint M.black M.white := hstep1.disjoint hdisjC
          have hMcard : M.card ≤ s := by
            have := Finset.card_le_card (Finset.erase_subset w B)
            simp only [M, BWConfig.card] at hcardC ⊢
            omega
          have hstep2 : BWSlideStep G M ⟨insert v (B.erase w), W⟩ := by
            refine .placeBlack (fun h => hv ?_) fun u hu => ?_
            · rcases Finset.mem_union.1 h with hmem | hmem
              · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hmem)
              · exact Finset.mem_union_right _ hmem
            · have huw : u ≠ w := fun heq => hadj (heq ▸ hu)
              rcases Finset.mem_union.1 (hpred u hu) with hmem | hmem
              · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨huw, hmem⟩)
              · exact Finset.mem_union_right _ hmem
          exact .trans (.single ⟨hstep1, hdisjC, hMdisj, hMcard⟩)
            (.single ⟨hstep2, hMdisj, by rwa [← hswap], by rwa [← hswap]⟩)
    | @removeWhite B1 W1 w hw hpredw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      exact compress_peak_placeBlack_removeWhite hG hAsymm hv hpred hw hpredw hdisjC hcardC
        hdisjC'' hcardC''
  | @removeBlack B W v hv =>
    have := Finset.card_erase_add_one hv
    simp only [BWConfig.card] at hcardC hcardC'
    omega
  | @removeWhite B W v hv _ =>
    have := Finset.card_erase_add_one hv
    simp only [BWConfig.card] at hcardC hcardC'
    omega
  | @placeWhite B W v hv =>
    have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
    have hvW : v ∉ W := fun h => hv (Finset.mem_union_right _ h)
    generalize hD : (⟨B, insert v W⟩ : BWConfig V) = C1 at h2 hcardC' hdisjC'
    cases h2 with
    | @placeBlack B1 W1 w hw _ | @placeWhite B1 W1 w hw =>
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_left W1) hw)
      have := Finset.card_insert_of_notMem (mt (Finset.mem_union_right B1) hw)
      simp only [BWConfig.card] at hcardC' hcardC''
      omega
    | @removeBlack B1 W1 w hw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      let M : BWConfig V := ⟨B.erase w, W⟩
      have hs1 : BWSlideStep G ⟨B, W⟩ M := .removeBlack hw
      have hMdisj : Disjoint M.black M.white := hs1.disjoint hdisjC
      have hMcard : M.card ≤ s := by
        have := Finset.card_le_card (Finset.erase_subset w B)
        simp only [M, BWConfig.card] at hcardC ⊢
        omega
      have hs2 : BWSlideStep G M ⟨B.erase w, insert v W⟩ := by
        refine .placeWhite fun h => hv ?_
        rcases Finset.mem_union.1 h with hmem | hmem
        · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hmem)
        · exact Finset.mem_union_right _ hmem
      exact .trans (.single ⟨hs1, hdisjC, hMdisj, hMcard⟩)
        (.single ⟨hs2, hMdisj, hdisjC'', hcardC''⟩)
    | @removeWhite B1 W1 w hw hpredw =>
      rcases BWConfig.mk.inj hD with ⟨rfl, rfl⟩
      by_cases hwv : w = v
      · subst hwv
        have heq : (⟨B, (insert w W).erase w⟩ : BWConfig V) = ⟨B, W⟩ := by
          ext <;> simp [Finset.erase_insert hvW]
        rw [heq]
        exact .refl
      · have hwW : w ∈ W := (Finset.mem_insert.1 hw).resolve_left hwv
        have hswap : (insert v W).erase w = insert v (W.erase w) :=
          Finset.erase_insert_of_ne (Ne.symm hwv)
        rw [hswap]
        by_cases hadj : G.Adj v w
        · refine .single ⟨.slideWhite hadj hv hwW fun u hu huv => ?_,
            hdisjC, by rwa [← hswap], by rwa [← hswap]⟩
          rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
          · exact Finset.mem_union_left _ hmem
          · exact Finset.mem_union_right _ ((Finset.mem_insert.1 hmem).resolve_left huv)
        · let M : BWConfig V := ⟨B, W.erase w⟩
          have hs1 : BWSlideStep G ⟨B, W⟩ M := by
            refine .removeWhite hwW fun u hu => ?_
            have huv : u ≠ v := fun heq => hadj (heq ▸ hu)
            rcases Finset.mem_union.1 (hpredw u hu) with hmem | hmem
            · exact Finset.mem_union_left _ hmem
            · exact Finset.mem_union_right _ ((Finset.mem_insert.1 hmem).resolve_left huv)
          have hMdisj : Disjoint M.black M.white := hs1.disjoint hdisjC
          have hMcard : M.card ≤ s := by
            have := Finset.card_le_card (Finset.erase_subset w W)
            simp only [M, BWConfig.card] at hcardC ⊢
            omega
          have hs2 : BWSlideStep G M ⟨B, insert v (W.erase w)⟩ :=
            .placeWhite (by simp [hvB, hvW])
          exact .trans (.single ⟨hs1, hdisjC, hMdisj, hMcard⟩)
            (.single ⟨hs2, hMdisj, by rwa [← hswap], by rwa [← hswap]⟩)

/-- Every disjoint toggling run of budget `s + 1` whose start and end configurations have size at
most `s` compresses to a disjoint sliding run of budget `s`. -/
private theorem compress_togReach_to_slideReach {V : Type*} [DecidableEq V] {G : Digraph V}
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {C D : BWConfig V} (h : BWTogReach G (s + 1) C D)
    (hC : C.card ≤ s) (hD : D.card ≤ s) : BWSlideReach G s C D := by
  have hgen :
      ∀ {A B : BWConfig V}, BWTogReach G (s + 1) A B → B.card ≤ s →
        (A.card ≤ s → BWSlideReach G s A B) ∧
        (∀ P, BWTogStep G P A → Disjoint P.black P.white → P.card = s → A.card = s + 1 →
          BWSlideReach G s P B) := by
    intro A B hAB hB
    induction hAB using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨fun _ => .refl, fun _ _ _ _ hA => by omega⟩
    | @head X Y hXY hYB ih =>
      obtain ⟨ih_le, ih_peak⟩ := ih
      obtain ⟨hstepXY, hdisjX, hdisjY, hcardY⟩ := hXY
      constructor
      · intro hX
        by_cases hYle : Y.card ≤ s
        · exact .trans (.single ⟨hstepXY.toSlide, hdisjX, hdisjY, hYle⟩) (ih_le hYle)
        · exact ih_peak X hstepXY hdisjX (by rcases hstepXY.card_step with h | h <;> omega)
            (by omega)
      · intro P hPX hdisjP hPeq hXeq
        have hYle : Y.card ≤ s := by rcases hstepXY.card_step with h | h <;> omega
        exact .trans (compress_peak hG hAsymm hPX hstepXY hdisjP hPeq hXeq hYle) (ih_le hYle)
  exact (hgen h hD).1 hC

/-- Full non-sliding to sliding compression: any non-sliding run of budget `s + 1` between
configurations of size at most `s` compresses to a disjoint sliding run of budget `s`. -/
private theorem mTr_to_slideReach {V : Type*} [DecidableEq V] {G : Digraph V}
    (hG : ∀ v, ¬ G.Adj v v) (hAsymm : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {s : ℕ} {C D : BWConfig V} {ms : List (BWMove V)}
    (h : (blackWhitePebbleGame G (s + 1)).MTr C ms D) (hC : C.card ≤ s) (hD : D.card ≤ s) :
    BWSlideReach G s (dedupConfig C) (dedupConfig D) :=
  compress_togReach_to_slideReach hG hAsymm
    (mTr_to_togReach hG h (hC.trans (Nat.le_succ s)))
    ((dedupConfig_card_le C).trans hC) ((dedupConfig_card_le D).trans hD)

/-! ## Pyramid blocking, Klawe's measure, and connected-component spreading -/

section Klawe

/-- All vertices of `Π_h` at level `k`. -/
private def levelVerts (h k : ℕ) : Finset (PyramidVertex h) :=
  (Finset.range (h + 1 - k)).attach.image fun j =>
    ⟨k, j.val, by have := Finset.mem_range.1 j.property; omega⟩

private theorem mem_levelVerts {h k : ℕ} {v : PyramidVertex h} :
    v ∈ levelVerts h k ↔ v.level = k := by
  constructor
  · intro hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
    rfl
  · intro hvk
    refine Finset.mem_image.2 ⟨⟨v.pos, Finset.mem_range.2 (by have := v.le; omega)⟩,
      Finset.mem_attach _ _, PyramidVertex.ext hvk.symm rfl⟩

/-- All vertices of `Π_h`. -/
private def allPyramidVerts (h : ℕ) : Finset (PyramidVertex h) :=
  (Finset.range (h + 1)).biUnion (levelVerts h)

private theorem mem_allPyramidVerts {h : ℕ} (v : PyramidVertex h) : v ∈ allPyramidVerts h :=
  Finset.mem_biUnion.2 ⟨v.level, Finset.mem_range.2 (by have := v.le; omega), mem_levelVerts.2 rfl⟩

/-- Level filters on subsets of `Π_h`. -/
private def atLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    Finset (PyramidVertex h) := S.filter fun v => v.level = k

private def geLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    Finset (PyramidVertex h) := S.filter fun v => k ≤ v.level

private def gtLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    Finset (PyramidVertex h) := S.filter fun v => k < v.level

private def leLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    Finset (PyramidVertex h) := S.filter fun v => v.level ≤ k

private def ltLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    Finset (PyramidVertex h) := S.filter fun v => v.level < k

private theorem card_leLevel_add_gtLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    (leLevel S k).card + (gtLevel S k).card = S.card := by
  simpa only [leLevel, gtLevel, not_le] using
    Finset.card_filter_add_card_filter_not (s := S) fun v => v.level ≤ k

private theorem card_ltLevel_add_geLevel {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    (ltLevel S k).card + (geLevel S k).card = S.card := by
  simpa only [ltLevel, geLevel, not_lt] using
    Finset.card_filter_add_card_filter_not (s := S) fun v => v.level < k

private theorem card_leLevel_succ {h : ℕ} (S : Finset (PyramidVertex h)) (k : ℕ) :
    (leLevel S (k + 1)).card = (leLevel S k).card + (atLevel S (k + 1)).card := by
  have h1 : leLevel S k ∪ atLevel S (k + 1) = leLevel S (k + 1) := by
    ext v; by_cases hv : v ∈ S; · simp [leLevel, atLevel, hv]; omega
    · simp [leLevel, atLevel, hv]
  have h2 : Disjoint (leLevel S k) (atLevel S (k + 1)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [leLevel, atLevel, Finset.mem_filter] at hv1 hv2
    omega
  rw [← h1, Finset.card_union_of_disjoint h2]

open Classical in
/-- The set of vertices of `Π_h` blocked (hidden from all sources) by `X`. -/
private noncomputable def blockedSet {h : ℕ} (X : Finset (PyramidVertex h)) :
    Finset (PyramidVertex h) :=
  (allPyramidVerts h).filter fun v => ¬ Unblocked (pyramid h) X v

private theorem mem_blockedSet {h : ℕ} {X : Finset (PyramidVertex h)} {v : PyramidVertex h} :
    v ∈ blockedSet X ↔ ¬ Unblocked (pyramid h) X v := by
  simp [blockedSet, mem_allPyramidVerts]

private theorem subset_blockedSet {h : ℕ} (X : Finset (PyramidVertex h)) : X ⊆ blockedSet X := by
  intro v hv
  rw [mem_blockedSet]
  intro hun
  cases hun with
  | source _ hnot => exact hnot hv
  | step _ _ hnot => exact hnot hv

private theorem blockedSet_mono {h : ℕ} {X Y : Finset (PyramidVertex h)} (hXY : X ⊆ Y) :
    blockedSet X ⊆ blockedSet Y := by
  intro v hv
  rw [mem_blockedSet] at hv ⊢
  intro hun
  have hun' : Unblocked (pyramid h) X v := by
    clear hv
    induction hun with
    | @source w hsrc hnot => exact .source hsrc fun hw => hnot (hXY hw)
    | @step u w _ hadj hnot ih => exact .step ih hadj fun hw => hnot (hXY hw)
  exact hv hun'

private theorem mem_blockedSet_zero {h : ℕ} {X : Finset (PyramidVertex h)} {v : PyramidVertex h}
    (hv : v.level = 0) : v ∈ blockedSet X ↔ v ∈ X := by
  rw [mem_blockedSet]
  constructor
  · intro hnb
    by_contra hnot
    exact hnb (.source (fun _ => pyramid_not_adj_of_level_zero hv) hnot)
  · intro hmem hun
    cases hun with
    | source _ hnot => exact hnot hmem
    | step _ _ hnot => exact hnot hmem

private theorem mem_blockedSet_succ {h : ℕ} {X : Finset (PyramidVertex h)} {k j : ℕ}
    (hkj : k + 1 + j ≤ h) :
    (⟨k + 1, j, hkj⟩ : PyramidVertex h) ∈ blockedSet X ↔
      (⟨k + 1, j, hkj⟩ : PyramidVertex h) ∈ X ∨
        ((⟨k, j, by omega⟩ : PyramidVertex h) ∈ blockedSet X ∧
          (⟨k, j + 1, by omega⟩ : PyramidVertex h) ∈ blockedSet X) := by
  simp only [mem_blockedSet]
  constructor
  · intro hnb
    by_contra hcon
    push Not at hcon
    obtain ⟨hnotX, hpred⟩ := hcon
    by_cases h1 : Unblocked (pyramid h) X ⟨k, j, by omega⟩
    · exact hnb (.step h1 (pyramid_adj.2 ⟨rfl, .inl rfl⟩) hnotX)
    · exact hnb (.step (hpred h1) (pyramid_adj.2 ⟨rfl, .inr rfl⟩) hnotX)
  · rintro (hmem | ⟨h1, h2⟩) hun
    · cases hun with
      | source _ hnot => exact hnot hmem
      | step _ _ hnot => exact hnot hmem
    · cases hun with
      | source hsrc _ => exact hsrc ⟨k, j, by omega⟩ (pyramid_adj.2 ⟨rfl, .inl rfl⟩)
      | @step u _ hun_u hadj _ =>
        simp only [pyramid_adj] at hadj
        rcases hadj.2 with hp | hp
        · have hlv : u.level = k := by have h1 := hadj.1; omega
          have heq : u = ⟨k, j, by omega⟩ := PyramidVertex.ext hlv hp
          exact h1 (heq ▸ hun_u)
        · have hlv : u.level = k := by have h1 := hadj.1; omega
          have heq : u = ⟨k, j + 1, by omega⟩ := PyramidVertex.ext hlv hp
          exact h2 (heq ▸ hun_u)

/-- Blocking is idempotent: if `X ⊆ blockedSet Y` then `blockedSet X ⊆ blockedSet Y`. -/
private theorem blockedSet_subset_of_subset_blockedSet {h : ℕ} {X Y : Finset (PyramidVertex h)}
    (hXY : X ⊆ blockedSet Y) : blockedSet X ⊆ blockedSet Y := by
  intro v hv
  obtain ⟨k, j, hkj⟩ := v
  induction k generalizing j with
  | zero => exact hXY ((mem_blockedSet_zero rfl).1 hv)
  | succ k ih =>
    rcases (mem_blockedSet_succ hkj).1 hv with hmem | ⟨h1, h2⟩
    · exact hXY hmem
    · exact (mem_blockedSet_succ hkj).2 (.inr ⟨ih j (by omega) h1, ih (j + 1) (by omega) h2⟩)

/-- Below level `ℓ`, blocking only depends on elements of level `< ℓ`. -/
private theorem mem_blockedSet_iff_of_lt {h : ℕ} {X Y : Finset (PyramidVertex h)} {ℓ : ℕ}
    (hagree : ∀ u : PyramidVertex h, u.level < ℓ → (u ∈ X ↔ u ∈ Y))
    {v : PyramidVertex h} (hv : v.level < ℓ) :
    v ∈ blockedSet X ↔ v ∈ blockedSet Y := by
  obtain ⟨k, j, hkj⟩ := v
  induction k generalizing j with
  | zero =>
    rw [mem_blockedSet_zero rfl, mem_blockedSet_zero rfl]
    exact hagree ⟨0, j, hkj⟩ hv
  | succ k ih =>
    rw [mem_blockedSet_succ hkj, mem_blockedSet_succ hkj, hagree ⟨k + 1, j, hkj⟩ hv,
      ih j (by omega) (by dsimp only at hv ⊢; omega),
      ih (j + 1) (by omega) (by dsimp only at hv ⊢; omega)]

/-- One-level contraction for any self-supporting subset `K ⊆ blockedSet X` (every non-`X`
vertex of `K` at level `k + 1` has both predecessors in `K`). -/
private theorem card_atLevel_succ_le_of_supported {h : ℕ} {K X : Finset (PyramidVertex h)} {k : ℕ}
    (hsupp : ∀ v ∈ K, v.level = k + 1 → v ∉ X →
      (∃ hv1 : k + v.pos ≤ h, (⟨k, v.pos, hv1⟩ : PyramidVertex h) ∈ K) ∧
      (∃ hv2 : k + (v.pos + 1) ≤ h, (⟨k, v.pos + 1, hv2⟩ : PyramidVertex h) ∈ K)) :
    (atLevel K (k + 1)).card ≤ (atLevel (X ∩ K) (k + 1)).card + (atLevel K k).card ∧
      ((atLevel K k).Nonempty →
        (atLevel K (k + 1)).card + 1 ≤ (atLevel (X ∩ K) (k + 1)).card + (atLevel K k).card) := by
  let R := (atLevel K (k + 1)) \ (atLevel (X ∩ K) (k + 1))
  have hsub_XK : atLevel (X ∩ K) (k + 1) ⊆ atLevel K (k + 1) := by
    intro v hv
    simp only [atLevel, Finset.mem_filter, Finset.mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hsplit : (atLevel K (k + 1)).card = (atLevel (X ∩ K) (k + 1)).card + R.card := by
    have := Finset.card_sdiff_add_card_eq_card hsub_XK
    change R.card + (atLevel (X ∩ K) (k + 1)).card = (atLevel K (k + 1)).card at this
    omega
  have hinj_R : Set.InjOn PyramidVertex.pos (R : Set (PyramidVertex h)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, R, Finset.mem_sdiff, atLevel, Finset.mem_filter] at ha hb
    exact PyramidVertex.ext (ha.1.2.trans hb.1.2.symm) hab
  have hinj_A : Set.InjOn PyramidVertex.pos ((atLevel K k) : Set (PyramidVertex h)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, atLevel, Finset.mem_filter] at ha hb
    exact PyramidVertex.ext (ha.2.trans hb.2.symm) hab
  have hR_pos_sub : R.image PyramidVertex.pos ⊆ (atLevel K k).image PyramidVertex.pos := by
    intro p hp
    obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.1 hp
    simp only [R, Finset.mem_sdiff, atLevel, Finset.mem_filter, Finset.mem_inter] at hvR
    have hvnotX : v ∉ X := fun hX => hvR.2 ⟨⟨hX, hvR.1.1⟩, hvR.1.2⟩
    obtain ⟨⟨hv1, hmem1⟩, _⟩ := hsupp v hvR.1.1 hvR.1.2 hvnotX
    exact Finset.mem_image.2 ⟨⟨k, v.pos, hv1⟩, Finset.mem_filter.2 ⟨hmem1, rfl⟩, rfl⟩
  have hcardR : R.card = (R.image PyramidVertex.pos).card :=
    (Finset.card_image_of_injOn hinj_R).symm
  have hcardA : (atLevel K k).card = ((atLevel K k).image PyramidVertex.pos).card :=
    (Finset.card_image_of_injOn hinj_A).symm
  constructor
  · have hle := Finset.card_le_card hR_pos_sub
    omega
  · intro hneA
    have hneImg : ((atLevel K k).image PyramidVertex.pos).Nonempty := hneA.image _
    let m := ((atLevel K k).image PyramidVertex.pos).max' hneImg
    have hm_mem : m ∈ (atLevel K k).image PyramidVertex.pos := Finset.max'_mem _ hneImg
    have hm_not_R : m ∉ R.image PyramidVertex.pos := by
      intro hmR
      obtain ⟨v, hvR, hvm⟩ := Finset.mem_image.1 hmR
      simp only [R, Finset.mem_sdiff, atLevel, Finset.mem_filter, Finset.mem_inter] at hvR
      have hvnotX : v ∉ X := fun hX => hvR.2 ⟨⟨hX, hvR.1.1⟩, hvR.1.2⟩
      obtain ⟨_, ⟨hv2, hmem2⟩⟩ := hsupp v hvR.1.1 hvR.1.2 hvnotX
      have hm1_mem : m + 1 ∈ (atLevel K k).image PyramidVertex.pos :=
        Finset.mem_image.2 ⟨⟨k, v.pos + 1, hv2⟩, Finset.mem_filter.2 ⟨hmem2, rfl⟩, by simp [hvm]⟩
      have hle := Finset.le_max' _ (m + 1) hm1_mem
      omega
    have hsub_erase :
        R.image PyramidVertex.pos ⊆ ((atLevel K k).image PyramidVertex.pos).erase m :=
      Finset.subset_erase.2 ⟨hR_pos_sub, hm_not_R⟩
    have hle := Finset.card_le_card hsub_erase
    have her := Finset.card_erase_add_one hm_mem
    omega

/-- At every level `ℓ`, the number of vertices blocked by `X` at level `ℓ` is at most the number
of vertices of `X` at level `≤ ℓ`. -/
private theorem card_atLevel_blockedSet_le_leLevel {h : ℕ} (X : Finset (PyramidVertex h)) (ℓ : ℕ) :
    (atLevel (blockedSet X) ℓ).card ≤ (leLevel X ℓ).card := by
  induction ℓ with
  | zero =>
    have heq : atLevel (blockedSet X) 0 = leLevel X 0 := by
      ext v
      simp only [atLevel, leLevel, Finset.mem_filter, Nat.le_zero]
      constructor
      · rintro ⟨hv, h0⟩; exact ⟨(mem_blockedSet_zero h0).1 hv, h0⟩
      · rintro ⟨hv, h0⟩; exact ⟨(mem_blockedSet_zero h0).2 hv, h0⟩
    rw [heq]
  | succ k ih =>
    have hsupp : ∀ v ∈ blockedSet X, v.level = k + 1 → v ∉ X →
        (∃ hv1 : k + v.pos ≤ h, (⟨k, v.pos, hv1⟩ : PyramidVertex h) ∈ blockedSet X) ∧
        (∃ hv2 : k + (v.pos + 1) ≤ h, (⟨k, v.pos + 1, hv2⟩ : PyramidVertex h) ∈ blockedSet X) := by
      intro v hv hvk hvX
      obtain ⟨l, j, hlj⟩ := v
      dsimp only at hvk
      subst hvk
      rcases (mem_blockedSet_succ hlj).1 hv with hmem | ⟨h1, h2⟩
      · exact absurd hmem hvX
      · exact ⟨⟨by dsimp only; omega, h1⟩, ⟨by dsimp only; omega, h2⟩⟩
    have hstep := (card_atLevel_succ_le_of_supported hsupp).1
    have hinter : X ∩ blockedSet X = X := Finset.inter_eq_left.2 (subset_blockedSet X)
    rw [hinter] at hstep
    rw [card_leLevel_succ]
    omega

/-- Undirected adjacency within a subset `S` of `Π_h`. -/
private def symmAdjIn {h : ℕ} (S : Finset (PyramidVertex h)) (u v : PyramidVertex h) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ((pyramid h).Adj u v ∨ (pyramid h).Adj v u)

private theorem symmAdjIn_symm {h : ℕ} {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (huv : symmAdjIn S u v) : symmAdjIn S v u :=
  ⟨huv.2.1, huv.1, huv.2.2.symm⟩

/-- Connectedness in the undirected induced subgraph on `S`. -/
private def compRel {h : ℕ} (S : Finset (PyramidVertex h)) :
    PyramidVertex h → PyramidVertex h → Prop :=
  Relation.ReflTransGen (symmAdjIn S)

private theorem compRel_symm {h : ℕ} {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (huv : compRel S u v) : compRel S v u := by
  induction huv with
  | refl => exact .refl
  | tail _ hstep ih => exact .trans (.single (symmAdjIn_symm hstep)) ih

open Classical in
/-- The connected component of `v` in `S`. -/
private noncomputable def compOf {h : ℕ} (S : Finset (PyramidVertex h)) (v : PyramidVertex h) :
    Finset (PyramidVertex h) :=
  S.filter fun u => compRel S v u

private theorem mem_compOf {h : ℕ} {S : Finset (PyramidVertex h)} {u v : PyramidVertex h} :
    u ∈ compOf S v ↔ u ∈ S ∧ compRel S v u := by
  classical
  simp [compOf]

private theorem mem_compOf_self {h : ℕ} {S : Finset (PyramidVertex h)} {v : PyramidVertex h}
    (hv : v ∈ S) : v ∈ compOf S v :=
  mem_compOf.2 ⟨hv, .refl⟩

private theorem compOf_eq_of_mem {h : ℕ} {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (huv : u ∈ compOf S v) : compOf S u = compOf S v := by
  have hrel : compRel S v u := (mem_compOf.1 huv).2
  ext w
  simp only [mem_compOf]
  exact ⟨fun ⟨hw, hr⟩ => ⟨hw, .trans hrel hr⟩, fun ⟨hw, hr⟩ => ⟨hw, .trans (compRel_symm hrel) hr⟩⟩

private theorem compOf_disjoint_of_ne {h : ℕ} {S : Finset (PyramidVertex h)} {u v : PyramidVertex h}
    (hne : compOf S u ≠ compOf S v) : Disjoint (compOf S u) (compOf S v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact hne ((compOf_eq_of_mem hwu).symm.trans (compOf_eq_of_mem hwv))

/-- All connected components of `S`. -/
private noncomputable def compsOf {h : ℕ} (S : Finset (PyramidVertex h)) :
    Finset (Finset (PyramidVertex h)) :=
  S.image (compOf S)

private theorem card_eq_sum_compsOf {h : ℕ} {S A : Finset (PyramidVertex h)} (hAS : A ⊆ S) :
    A.card = ∑ K ∈ compsOf S, (A ∩ K).card := by
  have hdisj : Set.PairwiseDisjoint (compsOf S : Set (Finset (PyramidVertex h)))
      (fun K => A ∩ K) := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hK₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hK₂
    exact (compOf_disjoint_of_ne hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (compsOf S).biUnion (fun K => A ∩ K) = A := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, compsOf, Finset.mem_image]
    constructor
    · rintro ⟨_, _, hxA, _⟩; exact hxA
    · intro hxA
      exact ⟨compOf S x, ⟨x, hAS hxA, rfl⟩, hxA, mem_compOf_self (hAS hxA)⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_biUnion hdisj]

/-- Every connected component `K` of `S` is level-contiguous: if `u, w ∈ K` and
`u.level ≤ r ≤ w.level`, then `atLevel K r` is nonempty. -/
private theorem compOf_level_contiguous {h : ℕ} {S : Finset (PyramidVertex h)}
    {v u w : PyramidVertex h} (hu : u ∈ compOf S v) (hw : w ∈ compOf S v)
    {r : ℕ} (hr1 : u.level ≤ r) (hr2 : r ≤ w.level) :
    (atLevel (compOf S v) r).Nonempty := by
  have hrel : compRel S u w :=
    .trans (compRel_symm (mem_compOf.1 hu).2) (mem_compOf.1 hw).2
  have hstep : ∀ {a b : PyramidVertex h}, compRel S a b → a ∈ compOf S v →
      ∀ r, a.level ≤ r → r ≤ b.level → (atLevel (compOf S v) r).Nonempty := by
    intro a b hab ha
    induction hab with
    | refl =>
      intro r hr1 hr2
      exact ⟨a, Finset.mem_filter.2 ⟨ha, by omega⟩⟩
    | @tail b c hab hbc ih =>
      intro r hr1 hr2
      have hb_in : b ∈ compOf S v :=
        mem_compOf.2 ⟨hbc.1, .trans (mem_compOf.1 ha).2 hab⟩
      have hc_in : c ∈ compOf S v :=
        mem_compOf.2 ⟨hbc.2.1, .trans (mem_compOf.1 hb_in).2 (.single hbc)⟩
      have hdiff : c.level = b.level + 1 ∨ b.level = c.level + 1 := by
        rcases hbc.2.2 with hadj | hadj <;> simp only [pyramid_adj] at hadj <;> omega
      by_cases hrc : r = c.level
      · exact ⟨c, Finset.mem_filter.2 ⟨hc_in, hrc.symm⟩⟩
      · exact ih r hr1 (by omega)
  exact hstep hrel hu r hr1 hr2

/-- Every connected component `K` of `blockedSet X` is self-supporting under `X ∩ K`. -/
private theorem compOf_blockedSet_supported {h : ℕ} {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} {k : ℕ} {v : PyramidVertex h}
    (hv : v ∈ compOf (blockedSet X) v₀) (hvk : v.level = k + 1) (hvX : v ∉ X) :
    (∃ hv1 : k + v.pos ≤ h, (⟨k, v.pos, hv1⟩ : PyramidVertex h) ∈ compOf (blockedSet X) v₀) ∧
    (∃ hv2 : k + (v.pos + 1) ≤ h,
      (⟨k, v.pos + 1, hv2⟩ : PyramidVertex h) ∈ compOf (blockedSet X) v₀) := by
  obtain ⟨hvB, hrel⟩ := mem_compOf.1 hv
  obtain ⟨l, j, hlj⟩ := v
  dsimp only at hvk
  subst hvk
  rcases (mem_blockedSet_succ hlj).1 hvB with hmem | ⟨h1, h2⟩
  · exact absurd hmem hvX
  · refine ⟨⟨by dsimp only; omega,
        mem_compOf.2 ⟨h1, .tail hrel ⟨hvB, h1, .inr (pyramid_adj.2 ⟨rfl, .inl rfl⟩)⟩⟩⟩,
      ⟨by dsimp only; omega,
        mem_compOf.2 ⟨h2, .tail hrel ⟨hvB, h2, .inr (pyramid_adj.2 ⟨rfl, .inr rfl⟩)⟩⟩⟩⟩

/-- Every connected component `K` of `blockedSet X` is hidden by `X ∩ K` alone. -/
private theorem compOf_blockedSet_subset_blockedSet_inter {h : ℕ} {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} :
    compOf (blockedSet X) v₀ ⊆ blockedSet (X ∩ compOf (blockedSet X) v₀) := by
  intro v hv
  obtain ⟨k, j, hkj⟩ := v
  induction k generalizing j with
  | zero =>
    have hvB := (mem_compOf.1 hv).1
    exact (mem_blockedSet_zero rfl).2 (Finset.mem_inter.2 ⟨(mem_blockedSet_zero rfl).1 hvB, hv⟩)
  | succ k ih =>
    by_cases hvX : (⟨k + 1, j, hkj⟩ : PyramidVertex h) ∈ X
    · exact subset_blockedSet _ (Finset.mem_inter.2 ⟨hvX, hv⟩)
    · obtain ⟨⟨hv1, h1⟩, ⟨hv2, h2⟩⟩ := compOf_blockedSet_supported hv rfl hvX
      exact (mem_blockedSet_succ hkj).2 (.inr ⟨ih j hv1 h1, ih (j + 1) hv2 h2⟩)

/-- **Connected-component spreading bound.** If `K = compOf (blockedSet X) v₀` has minimum level
`ℓ_K` and is nonempty at level `j`, then `|K_{= j}| + (j - ℓ_K) ≤ |(X ∩ K)_{≤ j}|`. -/
private theorem compOf_blockedSet_level_spread {h : ℕ} {X : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} {ℓ_K j : ℕ}
    (hmin : ∀ u ∈ compOf (blockedSet X) v₀, ℓ_K ≤ u.level)
    (hmin_att : (atLevel (compOf (blockedSet X) v₀) ℓ_K).Nonempty)
    (hj : (atLevel (compOf (blockedSet X) v₀) j).Nonempty) :
    (atLevel (compOf (blockedSet X) v₀) j).card + (j - ℓ_K) ≤
      (leLevel (X ∩ compOf (blockedSet X) v₀) j).card := by
  let K := compOf (blockedSet X) v₀
  obtain ⟨w_min, hw_min⟩ := hmin_att
  obtain ⟨w_j, hw_j⟩ := hj
  have hlj : ℓ_K ≤ j := by
    have h1 := (Finset.mem_filter.1 hw_j).2
    have h2 := hmin w_j (Finset.mem_filter.1 hw_j).1
    omega
  have haux : ∀ d : ℕ, ℓ_K + d ≤ j →
      (atLevel K (ℓ_K + d)).card + d ≤ (leLevel (X ∩ K) (ℓ_K + d)).card := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      have hsub : atLevel K ℓ_K ⊆ leLevel (X ∩ K) ℓ_K := by
        intro u hu
        obtain ⟨huK, hul⟩ := Finset.mem_filter.1 hu
        have huX : u ∈ X := by
          by_contra hnotX
          cases hle : u.level with
          | zero => exact hnotX ((mem_blockedSet_zero hle).1 (mem_compOf.1 huK).1)
          | succ m =>
            obtain ⟨⟨_, hpred⟩, _⟩ := compOf_blockedSet_supported huK hle hnotX
            have := hmin _ hpred
            dsimp only at this
            omega
        exact Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨huX, huK⟩, by omega⟩
      exact Finset.card_le_card hsub
    | succ d ih =>
      intro hd
      have hne_prev : (atLevel K (ℓ_K + d)).Nonempty :=
        compOf_level_contiguous (Finset.mem_filter.1 hw_min).1 (Finset.mem_filter.1 hw_j).1
          (by have := (Finset.mem_filter.1 hw_min).2; omega)
          (by have := (Finset.mem_filter.1 hw_j).2; omega)
      have hstep := (card_atLevel_succ_le_of_supported (K := K) (X := X) (k := ℓ_K + d)
        (fun v hv hvk hvX => compOf_blockedSet_supported hv hvk hvX)).2 hne_prev
      have hih := ih (by omega)
      rw [show ℓ_K + (d + 1) = (ℓ_K + d) + 1 by omega, card_leLevel_succ]
      omega
  have hres := haux (j - ℓ_K) (by omega)
  rwa [Nat.add_sub_cancel' hlj] at hres

/-- **Klawe's measure** `m(U) = max_{v ∈ U} (v.level + 2 · |U_{≥ v.level}|)` (and `0` for `∅`). -/
private noncomputable def klaweMeasure {h : ℕ} (U : Finset (PyramidVertex h)) : ℕ :=
  U.sup fun v => v.level + 2 * (geLevel U v.level).card

/-- Positive-level Klawe measure `m_pos(U)`, maximizing only over `v ∈ U` with `1 ≤ v.level`. -/
private noncomputable def klaweMeasurePos {h : ℕ} (U : Finset (PyramidVertex h)) : ℕ :=
  (U.filter fun v => 1 ≤ v.level).sup fun v => v.level + 2 * (geLevel U v.level).card

/-- **Klawe's potential** `pot(B, W) = min { m(U) | B ⊆ blockedSet (U ∪ W) }`. -/
private noncomputable def klawePot {h : ℕ} (B W : Finset (PyramidVertex h)) : ℕ :=
  sInf {m | ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧ klaweMeasure U = m}

private theorem klaweMeasure_le_iff {h : ℕ} {U : Finset (PyramidVertex h)} {m : ℕ} :
    klaweMeasure U ≤ m ↔ ∀ v ∈ U, v.level + 2 * (geLevel U v.level).card ≤ m :=
  Finset.sup_le_iff

private theorem klaweMeasurePos_le_iff {h : ℕ} {U : Finset (PyramidVertex h)} {m : ℕ} :
    klaweMeasurePos U ≤ m ↔
      ∀ v ∈ U, 1 ≤ v.level → v.level + 2 * (geLevel U v.level).card ≤ m := by
  simp [klaweMeasurePos, Finset.sup_le_iff]

private theorem klaweMeasurePos_le_klaweMeasure {h : ℕ} (U : Finset (PyramidVertex h)) :
    klaweMeasurePos U ≤ klaweMeasure U :=
  Finset.sup_mono (Finset.filter_subset _ _)

private theorem two_mul_card_le_klaweMeasure {h : ℕ} (U : Finset (PyramidVertex h)) :
    2 * U.card ≤ klaweMeasure U := by
  by_cases hne : U.Nonempty
  · obtain ⟨v, hvU, hmin⟩ := Finset.exists_min_image U PyramidVertex.level hne
    have hge : geLevel U v.level = U := by
      ext u; simp only [geLevel, Finset.mem_filter]
      exact ⟨fun h => h.1, fun hu => ⟨hu, hmin u hu⟩⟩
    have hle : v.level + 2 * (geLevel U v.level).card ≤ klaweMeasure U :=
      Finset.le_sup (f := fun w => w.level + 2 * (geLevel U w.level).card) hvU
    rw [hge] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp [klaweMeasure]

private theorem klaweMeasure_eq_max {h : ℕ} (U : Finset (PyramidVertex h)) :
    klaweMeasure U = max (2 * U.card) (klaweMeasurePos U) := by
  refine le_antisymm ?_
    (max_le (two_mul_card_le_klaweMeasure U) (klaweMeasurePos_le_klaweMeasure U))
  rw [klaweMeasure_le_iff]
  intro v hvU
  by_cases h0 : v.level = 0
  · have hge : (geLevel U v.level).card ≤ U.card := Finset.card_filter_le _ _
    have : v.level + 2 * (geLevel U v.level).card ≤ 2 * U.card := by omega
    exact this.trans (le_max_left _ _)
  · have hpos : v.level + 2 * (geLevel U v.level).card ≤ klaweMeasurePos U :=
      Finset.le_sup (f := fun w => w.level + 2 * (geLevel U w.level).card)
        (Finset.mem_filter.2 ⟨hvU, by omega⟩)
    exact hpos.trans (le_max_right _ _)

private theorem klaweMeasure_mono {h : ℕ} {U₁ U₂ : Finset (PyramidVertex h)} (hsub : U₁ ⊆ U₂) :
    klaweMeasure U₁ ≤ klaweMeasure U₂ := by
  rw [klaweMeasure_le_iff]
  intro v hv
  have hge : geLevel U₁ v.level ⊆ geLevel U₂ v.level := Finset.filter_subset_filter _ hsub
  have hle : v.level + 2 * (geLevel U₂ v.level).card ≤ klaweMeasure U₂ :=
    Finset.le_sup (f := fun w => w.level + 2 * (geLevel U₂ w.level).card) (hsub hv)
  have hcard := Finset.card_le_card hge
  omega

private theorem klaweMeasurePos_mono {h : ℕ} {U₁ U₂ : Finset (PyramidVertex h)} (hsub : U₁ ⊆ U₂) :
    klaweMeasurePos U₁ ≤ klaweMeasurePos U₂ := by
  rw [klaweMeasurePos_le_iff]
  intro v hv hv1
  have hge : geLevel U₁ v.level ⊆ geLevel U₂ v.level := Finset.filter_subset_filter _ hsub
  have hle : v.level + 2 * (geLevel U₂ v.level).card ≤ klaweMeasurePos U₂ :=
    Finset.le_sup (f := fun w => w.level + 2 * (geLevel U₂ w.level).card)
      (Finset.mem_filter.2 ⟨hsub hv, hv1⟩)
  have hcard := Finset.card_le_card hge
  omega

private theorem klaweMeasurePos_insert_zero {h : ℕ} (U : Finset (PyramidVertex h))
    {v : PyramidVertex h} (hv : v.level = 0) :
    klaweMeasurePos (insert v U) = klaweMeasurePos U := by
  refine le_antisymm ?_ (klaweMeasurePos_mono (Finset.subset_insert v U))
  rw [klaweMeasurePos_le_iff]
  intro u hu hu1
  have huv : u ≠ v := fun heq => by rw [heq] at hu1; omega
  have huU : u ∈ U := (Finset.mem_insert.1 hu).resolve_left huv
  have hge : geLevel (insert v U) u.level = geLevel U u.level := by
    ext w
    simp only [geLevel, Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hw, hl⟩ => ⟨hw.resolve_left (fun heq => by rw [heq] at hl; omega), hl⟩,
      fun ⟨hw, hl⟩ => ⟨.inr hw, hl⟩⟩
  rw [hge]
  exact Finset.le_sup (s := U.filter fun w => 1 ≤ w.level)
    (f := fun w => w.level + 2 * (geLevel U w.level).card) (Finset.mem_filter.2 ⟨huU, hu1⟩)

private theorem exists_mem_geLevel_eq {h : ℕ} {U : Finset (PyramidVertex h)} {j : ℕ}
    (hne : (geLevel U j).Nonempty) :
    ∃ w ∈ U, j ≤ w.level ∧ geLevel U w.level = geLevel U j := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (geLevel U j) PyramidVertex.level hne
  obtain ⟨hwU, hjw⟩ := Finset.mem_filter.1 hw
  refine ⟨w, hwU, hjw, Finset.ext fun u => ?_⟩
  simp only [geLevel, Finset.mem_filter]
  exact ⟨fun ⟨hu, hl⟩ => ⟨hu, hjw.trans hl⟩,
    fun ⟨hu, hl⟩ => ⟨hu, hmin u (Finset.mem_filter.2 ⟨hu, hl⟩)⟩⟩

private theorem le_klaweMeasure_of_geLevel_nonempty {h : ℕ} {U : Finset (PyramidVertex h)} {j : ℕ}
    (hne : (geLevel U j).Nonempty) :
    j + 2 * (geLevel U j).card ≤ klaweMeasure U := by
  obtain ⟨w, hwU, hjw, hge⟩ := exists_mem_geLevel_eq hne
  have hle : w.level + 2 * (geLevel U w.level).card ≤ klaweMeasure U :=
    Finset.le_sup (f := fun x => x.level + 2 * (geLevel U x.level).card) hwU
  rw [hge] at hle; omega

private theorem le_klaweMeasurePos_of_geLevel_nonempty {h : ℕ} {U : Finset (PyramidVertex h)}
    {j : ℕ} (hj : 1 ≤ j) (hne : (geLevel U j).Nonempty) :
    j + 2 * (geLevel U j).card ≤ klaweMeasurePos U := by
  obtain ⟨w, hwU, hjw, hge⟩ := exists_mem_geLevel_eq hne
  have hle : w.level + 2 * (geLevel U w.level).card ≤ klaweMeasurePos U :=
    Finset.le_sup (f := fun x => x.level + 2 * (geLevel U x.level).card)
      (Finset.mem_filter.2 ⟨hwU, hj.trans hjw⟩)
  rw [hge] at hle; omega

private theorem klawePot_le_iff {h : ℕ} {B W : Finset (PyramidVertex h)} {m : ℕ} :
    klawePot B W ≤ m ↔
      ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧ klaweMeasure U ≤ m := by
  have hne : {k | ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧
      klaweMeasure U = k}.Nonempty :=
    ⟨klaweMeasure B, B, (subset_blockedSet B).trans (blockedSet_mono Finset.subset_union_left), rfl⟩
  constructor
  · intro hle
    obtain ⟨U, hU, hUm⟩ := Nat.sInf_mem hne
    exact ⟨U, hU, hUm.trans_le hle⟩
  · rintro ⟨U, hU, hUm⟩
    exact (Nat.sInf_le (s := {k | ∃ U : Finset (PyramidVertex h), B ⊆ blockedSet (U ∪ W) ∧
      klaweMeasure U = k}) ⟨U, hU, rfl⟩).trans hUm

/-- **Pyramid property.** If `X` blocks `v`, then some level `j ≤ v.level` satisfies
`geLevel X j ≠ ∅` and `v.level + 1 ≤ j + |(geLevel X j)|`. -/
private theorem blockedSet_exists_level_sum {h : ℕ} {X : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ blockedSet X) :
    ∃ j ≤ v.level, (geLevel X j).Nonempty ∧ v.level + 1 ≤ j + (geLevel X j).card := by
  let K := compOf (blockedSet X) v
  have hvK : v ∈ K := mem_compOf_self hv
  obtain ⟨w_min, hw_minK, hmin⟩ := Finset.exists_min_image K PyramidVertex.level ⟨v, hvK⟩
  let ℓ := w_min.level
  have hspread := compOf_blockedSet_level_spread (X := X) (v₀ := v) (ℓ_K := ℓ) (j := v.level)
    hmin ⟨w_min, Finset.mem_filter.2 ⟨hw_minK, rfl⟩⟩ ⟨v, Finset.mem_filter.2 ⟨hvK, rfl⟩⟩
  have hv_at : 1 ≤ (atLevel K v.level).card :=
    Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hvK, rfl⟩⟩
  have hsub : leLevel (X ∩ K) v.level ⊆ geLevel X ℓ := by
    intro u hu
    simp only [leLevel, geLevel, Finset.mem_filter, Finset.mem_inter] at hu ⊢
    exact ⟨hu.1.1, hmin u hu.1.2⟩
  have hcard_le := Finset.card_le_card hsub
  have hℓ_le : ℓ ≤ v.level := hmin v hvK
  change (atLevel K v.level).card + (v.level - ℓ) ≤ (leLevel (X ∩ K) v.level).card at hspread
  have hne : (geLevel X ℓ).Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨ℓ, hℓ_le, hne, by omega⟩

/-- **Persistent pyramid lower bound on Klawe's measure:** if `U` blocks `v`, then
`v.level + 2 ≤ klaweMeasure U`. -/
private theorem level_add_two_le_klaweMeasure {h : ℕ} {U : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ blockedSet U) :
    v.level + 2 ≤ klaweMeasure U := by
  obtain ⟨j, _, hne, hsum⟩ := blockedSet_exists_level_sum hv
  have hpos : 1 ≤ (geLevel U j).card := Finset.card_pos.2 hne
  have hle := le_klaweMeasure_of_geLevel_nonempty hne
  omega

/-- **Visiting dual lower bound on Klawe's measure:** if `U₁ ∪ U₂` blocks `v`, then
`v.level + 1 ≤ max (klaweMeasure U₁) (klaweMeasure U₂)`. -/
private theorem level_add_one_le_max_klaweMeasure {h : ℕ} {U₁ U₂ : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ blockedSet (U₁ ∪ U₂)) :
    v.level + 1 ≤ max (klaweMeasure U₁) (klaweMeasure U₂) := by
  obtain ⟨j, _, hne, hsum⟩ := blockedSet_exists_level_sum hv
  have hunion : geLevel (U₁ ∪ U₂) j = geLevel U₁ j ∪ geLevel U₂ j := by
    ext u; simp only [geLevel, Finset.mem_filter, Finset.mem_union]; tauto
  have hcard_le : (geLevel (U₁ ∪ U₂) j).card ≤ (geLevel U₁ j).card + (geLevel U₂ j).card := by
    rw [hunion]; exact Finset.card_union_le _ _
  by_cases h12 : (geLevel U₂ j).card ≤ (geLevel U₁ j).card
  · have hne1 : (geLevel U₁ j).Nonempty := Finset.card_pos.1 (by
      have := Finset.card_pos.2 hne; omega)
    have hle1 := le_klaweMeasure_of_geLevel_nonempty hne1
    exact le_trans (by omega) (le_max_left _ _)
  · have hne2 : (geLevel U₂ j).Nonempty := Finset.card_pos.1 (by omega)
    have hle2 := le_klaweMeasure_of_geLevel_nonempty hne2
    exact le_trans (by omega) (le_max_right _ _)

/-! ## Klawe's Limited Hiding Cardinality (LHC) and Move-4 -/

/-- Greedy top-down replacement inside a single connected component `K = compOf (blockedSet X) v₀`.
Given `|B'_K| + |W'_K| + slack ≤ |U_K|` (`slack ∈ {0, 1}`), produces `Y_K ⊆ K` hiding `B'_K` with
`|Y_K| ≤ |B'_K|` and `klaweMeasure Y_K ≤ ℓ_K + 2 · |U_K| - slack`. -/
private theorem greedy_component_replace {h : ℕ} {X U W' B' : Finset (PyramidVertex h)}
    {v₀ : PyramidVertex h} {ℓ_K slack : ℕ}
    (hX : X = U ∪ W') (hdisjUW : Disjoint U W')
    (hmin : ∀ u ∈ compOf (blockedSet X) v₀, ℓ_K ≤ u.level)
    (hmin_att : (atLevel (compOf (blockedSet X) v₀) ℓ_K).Nonempty)
    (hslack : (B' ∩ compOf (blockedSet X) v₀).card +
      (W' ∩ compOf (blockedSet X) v₀).card + slack ≤ (U ∩ compOf (blockedSet X) v₀).card)
    (hsl : slack ≤ 1) :
    ∃ Y : Finset (PyramidVertex h),
      Y ⊆ compOf (blockedSet X) v₀ ∧
      B' ∩ compOf (blockedSet X) v₀ ⊆ blockedSet Y ∧
      Y.card ≤ (B' ∩ compOf (blockedSet X) v₀).card ∧
      (Y = B' ∩ compOf (blockedSet X) v₀ ∨ Y.card < (B' ∩ compOf (blockedSet X) v₀).card) ∧
      klaweMeasure Y ≤ ℓ_K + 2 * (U ∩ compOf (blockedSet X) v₀).card - slack := by
  let K := compOf (blockedSet X) v₀
  let B_K := B' ∩ K
  let U_K := U ∩ K
  let W_K := W' ∩ K
  let X_K := X ∩ K
  let M_K := ℓ_K + 2 * U_K.card - slack
  have hX_K_card : X_K.card = U_K.card + W_K.card := by
    have heq : X_K = U_K ∪ W_K := by
      ext u; simp only [X_K, U_K, W_K, hX, Finset.mem_inter, Finset.mem_union]; tauto
    have hd : Disjoint U_K W_K :=
      hdisjUW.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [heq, Finset.card_union_of_disjoint hd]
  have hloop : ∀ n : ℕ, ∀ Y : Finset (PyramidVertex h), Y.card = n →
      Y ⊆ K → B_K ⊆ blockedSet Y → Y.card ≤ B_K.card → (Y = B_K ∨ Y.card < B_K.card) →
      ∃ Y' : Finset (PyramidVertex h),
        Y' ⊆ K ∧ B_K ⊆ blockedSet Y' ∧ Y'.card ≤ B_K.card ∧
        (Y' = B_K ∨ Y'.card < B_K.card) ∧ klaweMeasure Y' ≤ M_K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y hYn hYK hBY hYB hYshape
      by_cases hdone : klaweMeasure Y ≤ M_K
      · exact ⟨Y, hYK, hBY, hYB, hYshape, hdone⟩
      · rw [klaweMeasure_le_iff] at hdone
        push Not at hdone
        obtain ⟨y, hyY, hy_gt⟩ := hdone
        let j := y.level
        have hj_gt : ℓ_K < j := by
          have hj_ge : ℓ_K ≤ j := hmin y (hYK hyY)
          by_contra hle
          have hjeq : j = ℓ_K := by omega
          have hge_le : (geLevel Y j).card ≤ Y.card := Finset.card_filter_le _ _
          dsimp only [M_K, B_K, U_K, W_K, K, j] at *
          omega
        let Z := atLevel K j ∪ gtLevel X_K j
        let Y' := ltLevel Y j ∪ Z
        have hY'K : Y' ⊆ K := by
          intro u hu
          rcases Finset.mem_union.1 hu with hlt | hZ
          · exact hYK (Finset.mem_filter.1 hlt).1
          · rcases Finset.mem_union.1 hZ with hat | hgt
            · exact (Finset.mem_filter.1 hat).1
            · exact (Finset.mem_inter.1 (Finset.mem_filter.1 hgt).1).2
        have hZcard : Z.card + (j - ℓ_K) ≤ U_K.card + W_K.card := by
          have hspread := compOf_blockedSet_level_spread (X := X) (v₀ := v₀) (ℓ_K := ℓ_K) (j := j)
            hmin hmin_att ⟨y, Finset.mem_filter.2 ⟨hYK hyY, rfl⟩⟩
          have hcard_u : Z.card ≤ (atLevel K j).card + (gtLevel X_K j).card :=
            Finset.card_union_le _ _
          have hsplit_X := card_leLevel_add_gtLevel X_K j
          change (atLevel K j).card + (j - ℓ_K) ≤ (leLevel X_K j).card at hspread
          omega
        have hZ_lt : Z.card < (geLevel Y j).card := by
          have hge_le : (geLevel Y j).card ≤ Y.card := Finset.card_filter_le _ _
          dsimp only [M_K, B_K, U_K, W_K, K, j] at *
          omega
        have hY'lt : Y'.card < Y.card := by
          have hle1 : Y'.card ≤ (ltLevel Y j).card + Z.card := Finset.card_union_le _ _
          have hsplit_Y := card_ltLevel_add_geLevel Y j
          omega
        -- Show `K ∩ V_{≥ j} ⊆ blockedSet Z` by induction on level.
        have hK_ge_Z : ∀ w ∈ K, j ≤ w.level → w ∈ blockedSet Z := by
          intro w hwK hwj
          obtain ⟨l, p, hlp⟩ := w
          dsimp only at hwj
          induction l generalizing p with
          | zero =>
            have hj0 : j = 0 := by omega
            exact subset_blockedSet Z (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨hwK, hj0.symm⟩))
          | succ l ihl =>
            by_cases hjeq : l + 1 = j
            · exact subset_blockedSet Z (Finset.mem_union_left _
                (Finset.mem_filter.2 ⟨hwK, hjeq⟩))
            · by_cases hwX : (⟨l + 1, p, hlp⟩ : PyramidVertex h) ∈ X
              · exact subset_blockedSet Z (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hwX, hwK⟩, by dsimp only; omega⟩))
              · obtain ⟨⟨hv1, h1⟩, ⟨hv2, h2⟩⟩ := compOf_blockedSet_supported hwK rfl hwX
                exact (mem_blockedSet_succ hlp).2 (.inr
                  ⟨ihl p hv1 h1 (by omega), ihl (p + 1) hv2 h2 (by omega)⟩)
        -- Show `B_K ⊆ blockedSet Y'`.
        have hBY' : B_K ⊆ blockedSet Y' := by
          intro w hwB
          by_cases hlt : w.level < j
          · have hagree : ∀ u : PyramidVertex h, u.level < j → (u ∈ Y ↔ u ∈ Y') := by
              intro u hul
              by_cases hu : u ∈ Y
              · simp [Y', ltLevel, Z, atLevel, gtLevel, hu, hul]
              · simp [Y', ltLevel, Z, atLevel, gtLevel, hu]; omega
            exact (mem_blockedSet_iff_of_lt hagree hlt).1 (hBY hwB)
          · exact blockedSet_mono Finset.subset_union_right
              (hK_ge_Z w (Finset.mem_inter.1 hwB).2 (by omega))
        exact ih Y'.card (by omega) Y' rfl hY'K hBY' (by omega) (.inr (by omega))
  exact hloop B_K.card B_K rfl Finset.inter_subset_right (subset_blockedSet _) le_rfl (.inl rfl)

/-- Vertices at level `≥ ℓ` hidden by `U ∪ W` remain hidden when replacing `W` below level `ℓ`
with its blocked trace at level `ℓ` (`atLevel (blockedSet W) ℓ ∪ gtLevel W ℓ`). -/
private theorem mem_blockedSet_union_proj {h : ℕ} {U W : Finset (PyramidVertex h)} {ℓ : ℕ}
    (hminU : ∀ u ∈ U, ℓ ≤ u.level) {v : PyramidVertex h} (hvl : ℓ ≤ v.level)
    (hv : v ∈ blockedSet (U ∪ W)) :
    v ∈ blockedSet (U ∪ (atLevel (blockedSet W) ℓ ∪ gtLevel W ℓ)) := by
  let bW := blockedSet W
  let W' := atLevel bW ℓ ∪ gtLevel W ℓ
  obtain ⟨k, p, hkp⟩ := v
  dsimp only at hvl
  induction k generalizing p with
  | zero =>
    have hℓ0 : ℓ = 0 := by omega
    rcases Finset.mem_union.1 ((mem_blockedSet_zero rfl).1 hv) with hu | hw
    · exact subset_blockedSet _ (Finset.mem_union_left _ hu)
    · exact subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨subset_blockedSet W hw, hℓ0.symm⟩)))
  | succ k ih =>
    by_cases hkl : k + 1 = ℓ
    · by_cases hu : (⟨k + 1, p, hkp⟩ : PyramidVertex h) ∈ U
      · exact subset_blockedSet _ (Finset.mem_union_left _ hu)
      · have hvbW : (⟨k + 1, p, hkp⟩ : PyramidVertex h) ∈ bW := by
          rcases (mem_blockedSet_succ hkp).1 hv with hmem | ⟨h1, h2⟩
          · exact subset_blockedSet W ((Finset.mem_union.1 hmem).resolve_left hu)
          · have hagree : ∀ u : PyramidVertex h, u.level < ℓ → (u ∈ U ∪ W ↔ u ∈ W) := by
              intro u hul
              simp only [Finset.mem_union]
              exact ⟨fun h => h.resolve_left fun huU => by
                have := hminU u huU
                omega, .inr⟩
            exact (mem_blockedSet_succ hkp).2 (.inr
              ⟨(mem_blockedSet_iff_of_lt hagree (by dsimp only; omega)).1 h1,
               (mem_blockedSet_iff_of_lt hagree (by dsimp only; omega)).1 h2⟩)
        exact subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hvbW, hkl⟩)))
    · rcases (mem_blockedSet_succ hkp).1 hv with hmem | ⟨h1, h2⟩
      · rcases Finset.mem_union.1 hmem with hu | hw
        · exact subset_blockedSet _ (Finset.mem_union_left _ hu)
        · exact subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨hw, by dsimp only; omega⟩)))
      · exact (mem_blockedSet_succ hkp).2 (.inr
          ⟨ih p (by omega) (by omega) h1, ih (p + 1) (by omega) (by omega) h2⟩)

/-- Replacing a component slice `U_K ⊆ U` (at minimum level `ℓ_K`) by a smaller-or-equal set `Y_K`
of measure at most `ℓ_K + 2 * |U_K| - slack` does not increase `klaweMeasure` and strictly drops it
below `2 * |U|` when `slack = 1` and `klaweMeasurePos U < 2 * |U|`. -/
private theorem klawe_measure_replace_comp {h : ℕ} {U U_K Y_K : Finset (PyramidVertex h)}
    {ℓ_K slack : ℕ} (hUK_sub : U_K ⊆ U) (hdisj_YU : Disjoint Y_K (U \ U_K))
    (hUpos : 1 ≤ U_K.card) (hY_le : Y_K.card + slack ≤ U_K.card)
    (hU_K_ge : ∀ x ∈ U_K, ℓ_K ≤ x.level) (hY_K_ge : ∀ x ∈ Y_K, ℓ_K ≤ x.level)
    (hY_Km : klaweMeasure Y_K ≤ ℓ_K + 2 * U_K.card - slack) :
    klaweMeasure (Y_K ∪ (U \ U_K)) ≤ klaweMeasure U ∧
    (slack = 1 → klaweMeasurePos U < 2 * U.card → klaweMeasure (Y_K ∪ (U \ U_K)) < 2 * U.card) := by
  let U_rest := U \ U_K
  let U' := Y_K ∪ U_rest
  have hdisj_UK : Disjoint U_K U_rest := Finset.disjoint_sdiff
  have hU_split : U = U_K ∪ U_rest := (Finset.union_sdiff_of_subset hUK_sub).symm
  have hUcard : U.card = U_K.card + U_rest.card := by
    rw [hU_split, Finset.card_union_of_disjoint hdisj_UK]
  have hgeU_split : ∀ {m : ℕ}, m ≤ ℓ_K →
      (geLevel U m).card = U_K.card + (geLevel U_rest m).card ∧ (geLevel U m).Nonempty := by
    intro m hm
    have h1 : geLevel U m = U_K ∪ geLevel U_rest m := by
      ext x
      simp only [geLevel, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hxU, hxl⟩ =>
        if hxK : x ∈ U_K then .inl hxK else .inr ⟨Finset.mem_sdiff.2 ⟨hxU, hxK⟩, hxl⟩,
        fun h => h.elim (fun hxK => ⟨hUK_sub hxK, hm.trans (hU_K_ge x hxK)⟩)
          fun ⟨hxR, hxl⟩ => ⟨(Finset.mem_sdiff.1 hxR).1, hxl⟩⟩
    have h2 : Disjoint U_K (geLevel U_rest m) := hdisj_UK.mono_right (Finset.filter_subset _ _)
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hUpos
    exact ⟨by rw [h1, Finset.card_union_of_disjoint h2],
      ⟨u, Finset.mem_filter.2 ⟨hUK_sub hu, hm.trans (hU_K_ge u hu)⟩⟩⟩
  obtain ⟨hgeU_ell, hgeU_ell_ne⟩ := hgeU_split le_rfl
  have hbound_pt : ∀ v ∈ U',
      v.level + 2 * (geLevel U' v.level).card ≤ klaweMeasure U ∧
      (slack = 1 → klaweMeasurePos U < 2 * U.card →
        v.level + 2 * (geLevel U' v.level).card < 2 * U.card) := by
    intro v hvU'
    have hge_split :
        (geLevel U' v.level).card =
          (geLevel Y_K v.level).card + (geLevel U_rest v.level).card := by
      have h1 : geLevel U' v.level = geLevel Y_K v.level ∪ geLevel U_rest v.level := by
        ext x
        simp only [geLevel, U', Finset.mem_filter, Finset.mem_union]
        tauto
      have h2 : Disjoint (geLevel Y_K v.level) (geLevel U_rest v.level) :=
        hdisj_YU.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [h1, Finset.card_union_of_disjoint h2]
    by_cases hvl : v.level ≤ ℓ_K
    · have hgeY : geLevel Y_K v.level = Y_K := by
        ext x
        simp only [geLevel, Finset.mem_filter]
        exact ⟨fun h => h.1, fun hx => ⟨hx, hvl.trans (hY_K_ge x hx)⟩⟩
      obtain ⟨hgeU, hgeU_ne⟩ := hgeU_split hvl
      have hleM := le_klaweMeasure_of_geLevel_nonempty hgeU_ne
      rw [hge_split, hgeY]
      refine ⟨by omega, fun hs1 hpos => ?_⟩
      by_cases hv0 : v.level = 0
      · have : (geLevel U_rest v.level).card ≤ U_rest.card := Finset.card_filter_le _ _
        omega
      · have hpos_le := le_klaweMeasurePos_of_geLevel_nonempty (by omega) hgeU_ne
        omega
    · by_cases hYge : (geLevel Y_K v.level).Nonempty
      · have hY_le := (le_klaweMeasure_of_geLevel_nonempty hYge).trans hY_Km
        have hrest_le : (geLevel U_rest v.level).card ≤ (geLevel U_rest ℓ_K).card :=
          Finset.card_le_card fun x hx => by
            simp only [geLevel, Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, by omega⟩
        have hM_ell := le_klaweMeasure_of_geLevel_nonempty hgeU_ell_ne
        rw [hge_split]
        refine ⟨by omega, fun hs1 hpos => ?_⟩
        by_cases hℓ0 : ℓ_K = 0
        · have : (geLevel U ℓ_K).card ≤ U.card := Finset.card_filter_le _ _
          omega
        · have hpos_ell := le_klaweMeasurePos_of_geLevel_nonempty (by omega) hgeU_ell_ne
          omega
      · have hY0 : (geLevel Y_K v.level).card = 0 :=
          Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hYge)
        have hvU : v ∈ U := by
          rcases Finset.mem_union.1 hvU' with hvY | hvR
          · exact absurd ⟨v, Finset.mem_filter.2 ⟨hvY, le_rfl⟩⟩ hYge
          · exact (Finset.mem_sdiff.1 hvR).1
        have hrest_card : (geLevel U_rest v.level).card ≤ (geLevel U v.level).card :=
          Finset.card_le_card (Finset.filter_subset_filter
            (fun x : PyramidVertex h => v.level ≤ x.level)
            (Finset.sdiff_subset (s := U) (t := U_K)))
        have hv_le : v.level + 2 * (geLevel U v.level).card ≤ klaweMeasure U :=
          Finset.le_sup (f := fun x => x.level + 2 * (geLevel U x.level).card) hvU
        rw [hge_split, hY0, Nat.zero_add]
        refine ⟨by omega, fun _ hpos => ?_⟩
        have hv_pos : v.level + 2 * (geLevel U v.level).card ≤ klaweMeasurePos U :=
          Finset.le_sup (s := U.filter fun x => 1 ≤ x.level)
            (f := fun x => x.level + 2 * (geLevel U x.level).card)
            (Finset.mem_filter.2 ⟨hvU, by omega⟩)
        omega
  refine ⟨klaweMeasure_le_iff.2 fun v hv => (hbound_pt v hv).1, fun hs1 hpos => ?_⟩
  by_cases hU'ne : U'.Nonempty
  · exact (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun v hv =>
      (hbound_pt v hv).2 hs1 hpos
  · change klaweMeasure U' < 2 * U.card
    rw [Finset.not_nonempty_iff_eq_empty.1 hU'ne]
    simp only [klaweMeasure, Finset.sup_empty, Nat.bot_eq_zero]
    omega

/-- Component-level replacement step for `klawe_reduction_step`: replaces `U ∩ K` by greedy `Y_K`
inside one connected component `K = compOf (blockedSet (U ∪ W')) v₀`. -/
private theorem klawe_apply_comp {h : ℕ} {B W U W' B' : Finset (PyramidVertex h)}
    (hB'_sub_B : B' ⊆ B) (hUW'_inter : Disjoint U W')
    (hB'_sub_UW' : B' ⊆ blockedSet (U ∪ W'))
    (hlift : ∀ S : Finset (PyramidVertex h), B' ⊆ blockedSet (S ∪ W') → B ⊆ blockedSet (S ∪ W))
    {v₀ : PyramidVertex h} (hv₀ : v₀ ∈ blockedSet (U ∪ W')) {slack : ℕ} (hsl : slack ≤ 1)
    (hslack : (B' ∩ compOf (blockedSet (U ∪ W')) v₀).card +
        (W' ∩ compOf (blockedSet (U ∪ W')) v₀).card + slack ≤
      (U ∩ compOf (blockedSet (U ∪ W')) v₀).card)
    (hUpos : 1 ≤ (U ∩ compOf (blockedSet (U ∪ W')) v₀).card)
    (hprog : slack = 1 ∨
      (B' = B ∧ (U ∩ compOf (blockedSet (U ∪ W')) v₀) ≠ (B' ∩ compOf (blockedSet (U ∪ W')) v₀))) :
    ∃ U' : Finset (PyramidVertex h),
      B ⊆ blockedSet (U' ∪ W) ∧
      klaweMeasure U' ≤ klaweMeasure U ∧
      (U'.card < U.card ∨ (U'.card = U.card ∧ (U' \ B).card < (U \ B).card)) ∧
      (slack = 1 → klaweMeasurePos U < 2 * U.card → klaweMeasure U' < 2 * U.card) := by
  let X := U ∪ W'
  let bX := blockedSet X
  let K := compOf bX v₀
  have hKne : K.Nonempty := ⟨v₀, mem_compOf_self hv₀⟩
  obtain ⟨w_min, hw_minK, hminK⟩ := Finset.exists_min_image K PyramidVertex.level hKne
  let ℓ_K := w_min.level
  obtain ⟨Y_K, hY_KK, hB_KY, hY_KB, hY_shape, hY_Km⟩ :=
    greedy_component_replace (X := X) (U := U) (W' := W') (B' := B') (v₀ := v₀)
      (ℓ_K := ℓ_K) (slack := slack) rfl hUW'_inter hminK
      ⟨w_min, Finset.mem_filter.2 ⟨hw_minK, rfl⟩⟩ hslack hsl
  let U_K := U ∩ K
  let U_rest := U \ U_K
  let U' := Y_K ∪ U_rest
  have hdisj_YU : Disjoint Y_K U_rest := by
    rw [Finset.disjoint_left]
    intro x hxY hxR
    exact (Finset.mem_sdiff.1 hxR).2 (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hxR).1, hY_KK hxY⟩)
  have hU'hides : B ⊆ blockedSet (U' ∪ W) := by
    refine hlift U' fun v hvB' => ?_
    by_cases hvK : v ∈ K
    · exact blockedSet_mono (Finset.subset_union_left.trans' Finset.subset_union_left)
        (hB_KY (Finset.mem_inter.2 ⟨hvB', hvK⟩))
    · have hdisjK : Disjoint K (compOf bX v) :=
        compOf_disjoint_of_ne fun heq => hvK (by
          change v ∈ compOf bX v₀
          rw [heq]
          exact mem_compOf_self (hB'_sub_UW' hvB'))
      have hsubK₂ : X ∩ compOf bX v ⊆ U' ∪ W' := by
        intro x hx
        obtain ⟨hxX, hxK₂⟩ := Finset.mem_inter.1 hx
        have hxnotK : x ∉ K := Finset.disjoint_right.1 hdisjK hxK₂
        rcases Finset.mem_union.1 hxX with hxU | hxW'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.2 ⟨hxU, fun h => hxnotK (Finset.mem_inter.1 h).2⟩))
        · exact Finset.mem_union_right _ hxW'
      exact blockedSet_mono hsubK₂
        (compOf_blockedSet_subset_blockedSet_inter (mem_compOf_self (hB'_sub_UW' hvB')))
  have hslack' : (B' ∩ K).card + (W' ∩ K).card + slack ≤ U_K.card := hslack
  have hY_KB' : Y_K.card ≤ (B' ∩ K).card := hY_KB
  obtain ⟨hmU', hmove4⟩ := klawe_measure_replace_comp (U := U) (U_K := U_K) (Y_K := Y_K)
    Finset.inter_subset_left hdisj_YU hUpos (by omega)
    (fun x hx => hminK x (Finset.mem_inter.1 hx).2) (fun x hx => hminK x (hY_KK hx)) hY_Km
  have hU'card : U'.card = Y_K.card + U_rest.card := Finset.card_union_of_disjoint hdisj_YU
  have hUcard : U.card = U_K.card + U_rest.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset Finset.inter_subset_left]
  have hprogress : U'.card < U.card ∨ (U'.card = U.card ∧ (U' \ B).card < (U \ B).card) := by
    by_cases hlt : U'.card < U.card
    · exact .inl hlt
    · right
      refine ⟨by omega, ?_⟩
      change Y_K = B' ∩ K ∨ Y_K.card < (B' ∩ K).card at hY_shape
      have hY_eq_B : Y_K = B' ∩ K := hY_shape.resolve_right (by omega)
      have hB_eq_U : (B' ∩ K).card = U_K.card := by omega
      have hne_K : B' = B ∧ U_K ≠ B' ∩ K := hprog.resolve_left (by omega)
      have hsub_diff : U' \ B ⊆ U \ B := by
        intro x hx
        obtain ⟨hxU', hxnotB⟩ := Finset.mem_sdiff.1 hx
        rcases Finset.mem_union.1 hxU' with hxY | hxR
        · rw [hY_eq_B] at hxY
          exact absurd (hB'_sub_B (Finset.mem_inter.1 hxY).1) hxnotB
        · exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hxR).1, hxnotB⟩
      have hex_x : ∃ x ∈ U_K, x ∉ B' ∩ K := by
        by_contra hall
        push Not at hall
        exact hne_K.2 (Finset.eq_of_subset_of_card_le hall hB_eq_U.le)
      obtain ⟨x, hxUK, hxnotBK⟩ := hex_x
      have hxnotB : x ∉ B := fun hxB =>
        hxnotBK (Finset.mem_inter.2 ⟨hne_K.1 ▸ hxB, (Finset.mem_inter.1 hxUK).2⟩)
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub_diff, fun heq => ?_⟩)
      have hxU'B : x ∈ U' \ B :=
        heq ▸ Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hxUK).1, hxnotB⟩
      rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hxU'B).1 with hxY | hxR
      · exact hxnotBK (hY_eq_B ▸ hxY)
      · exact (Finset.mem_sdiff.1 hxR).2 hxUK
  exact ⟨U', hU'hides, hmU', hprogress, hmove4⟩

/-- One-step reduction for Klawe's LHC and Move-4.
Given `B ⊆ blockedSet (U ∪ W)`, `|B| + |W| ≤ |U|`, and `U ≠ B`:
1. Always produces `U'` hiding `B` with `W`, `klaweMeasure U' ≤ klaweMeasure U`, and strict
   decrease in `(|U|, |U \ B|)`.
2. Whenever `|B| + |W| < |U|` and `klaweMeasurePos U < 2 * |U|`, produces `U'` hiding `B` with `W`
   such that **`klaweMeasure U' < 2 * |U|`** (Move-4). -/
private theorem klawe_reduction_step {h : ℕ} {B W U : Finset (PyramidVertex h)}
    (hides : B ⊆ blockedSet (U ∪ W))
    (hcard : B.card + W.card ≤ U.card) (hne : U ≠ B) :
    ∃ U' : Finset (PyramidVertex h),
      B ⊆ blockedSet (U' ∪ W) ∧
      klaweMeasure U' ≤ klaweMeasure U ∧
      (U'.card < U.card ∨ (U'.card = U.card ∧ (U' \ B).card < (U \ B).card)) ∧
      (B.card + W.card < U.card → klaweMeasurePos U < 2 * U.card →
        klaweMeasure U' < 2 * U.card) := by
  have hUne : U.Nonempty := by
    by_contra hemp
    have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.1 hemp
    subst hU0
    have hB0 : B = ∅ := Finset.card_eq_zero.1 (by simp only [Finset.card_empty] at hcard; omega)
    exact hne hB0.symm
  obtain ⟨u_min, hu_min, hminU⟩ := Finset.exists_min_image U PyramidVertex.level hUne
  let ℓ := u_min.level
  let bW := blockedSet W
  let W' := atLevel bW ℓ ∪ gtLevel W ℓ
  let B' := B \ bW
  have hW'_card : W'.card ≤ W.card := by
    have h1 : W'.card ≤ (atLevel bW ℓ).card + (gtLevel W ℓ).card :=
      Finset.card_union_le (atLevel bW ℓ) (gtLevel W ℓ)
    have h2 : (atLevel bW ℓ).card ≤ (leLevel W ℓ).card :=
      card_atLevel_blockedSet_le_leLevel W ℓ
    have h3 := card_leLevel_add_gtLevel W ℓ
    omega
  have hW'_sub_bW : W' ⊆ bW := by
    intro v hv
    rcases Finset.mem_union.1 hv with h1 | h2
    · exact (Finset.mem_filter.1 h1).1
    · exact subset_blockedSet W (Finset.mem_filter.1 h2).1
  have hlift : ∀ S : Finset (PyramidVertex h),
      B' ⊆ blockedSet (S ∪ W') → B ⊆ blockedSet (S ∪ W) := by
    intro S hS v hvB
    by_cases hvbW : v ∈ bW
    · exact blockedSet_mono Finset.subset_union_right hvbW
    · have hvB' : v ∈ B' := Finset.mem_sdiff.2 ⟨hvB, hvbW⟩
      have hsub : S ∪ W' ⊆ blockedSet (S ∪ W) :=
        Finset.union_subset ((subset_blockedSet S).trans (blockedSet_mono Finset.subset_union_left))
          (hW'_sub_bW.trans (blockedSet_mono Finset.subset_union_right))
      exact blockedSet_subset_of_subset_blockedSet hsub (hS hvB')
  have hB'_ge : ∀ v ∈ B', ℓ ≤ v.level := by
    intro v hvB'
    obtain ⟨hvB, hnotbW⟩ := Finset.mem_sdiff.1 hvB'
    by_contra hlt
    have hagree : ∀ u : PyramidVertex h, u.level < ℓ → (u ∈ U ∪ W ↔ u ∈ W) := by
      intro u hul
      simp only [Finset.mem_union]
      exact ⟨fun hu => hu.resolve_left fun huU => by
        have := hminU u huU
        omega, .inr⟩
    exact hnotbW ((mem_blockedSet_iff_of_lt hagree (by omega)).1 (hides hvB))
  have hB'_sub_UW' : B' ⊆ blockedSet (U ∪ W') := fun v hv =>
    mem_blockedSet_union_proj hminU (hB'_ge v hv) (hides (Finset.mem_sdiff.1 hv).1)
  by_cases hUW'_inter : ¬ Disjoint U W'
  · rw [Finset.not_disjoint_iff] at hUW'_inter
    obtain ⟨x, hxU, hxW'⟩ := hUW'_inter
    let U' := U \ W'
    have hU'sub : U' ⊆ U := Finset.sdiff_subset
    have hU'lt : U'.card < U.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU'sub, fun heq => ?_⟩)
      exact (Finset.mem_sdiff.1 (heq ▸ hxU)).2 hxW'
    have hU'eq : U' ∪ W' = U ∪ W' := Finset.sdiff_union_self_eq_union
    refine ⟨U', hlift U' (hU'eq ▸ hB'_sub_UW'), klaweMeasure_mono hU'sub, .inl hU'lt, ?_⟩
    intro _ hpos
    rw [klaweMeasure_eq_max]
    exact max_lt (by omega) ((klaweMeasurePos_mono hU'sub).trans_lt hpos)
  · push Not at hUW'_inter
    let bX := blockedSet (U ∪ W')
    have hU_sub_bX : U ⊆ bX := (subset_blockedSet _).trans' Finset.subset_union_left
    have hW'_sub_bX : W' ⊆ bX := (subset_blockedSet _).trans' Finset.subset_union_right
    have hsumU : U.card = ∑ K ∈ compsOf bX, (U ∩ K).card := card_eq_sum_compsOf hU_sub_bX
    have hsumB' : B'.card = ∑ K ∈ compsOf bX, (B' ∩ K).card := card_eq_sum_compsOf hB'_sub_UW'
    have hsumW' : W'.card = ∑ K ∈ compsOf bX, (W' ∩ K).card := card_eq_sum_compsOf hW'_sub_bX
    by_cases hstrict : B'.card + W'.card < U.card
    · have hsum_lt :
          ∑ K ∈ compsOf bX, ((B' ∩ K).card + (W' ∩ K).card) <
            ∑ K ∈ compsOf bX, (U ∩ K).card := by
        rw [Finset.sum_add_distrib, ← hsumB', ← hsumW', ← hsumU]
        exact hstrict
      obtain ⟨K, hKmem, hKlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hKmem
      dsimp only [bX] at hKlt hv₀
      obtain ⟨U', h1, h2, h3, h4⟩ := klawe_apply_comp (B' := B') Finset.sdiff_subset hUW'_inter
        hB'_sub_UW' hlift hv₀ (slack := 1) le_rfl (by omega) (by omega) (.inl rfl)
      exact ⟨U', h1, h2, h3, fun _ hpos => h4 rfl hpos⟩
    · have heq_sum : B'.card + W'.card = U.card := by
        have hB'le : B'.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
        omega
      by_cases hex_lt : ∃ K ∈ compsOf bX, (B' ∩ K).card + (W' ∩ K).card < (U ∩ K).card
      · obtain ⟨K, hKmem, hKlt⟩ := hex_lt
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hKmem
        dsimp only [bX] at hKlt hv₀
        obtain ⟨U', h1, h2, h3, _⟩ := klawe_apply_comp (B' := B') Finset.sdiff_subset hUW'_inter
          hB'_sub_UW' hlift hv₀ (slack := 1) le_rfl (by omega) (by omega) (.inl rfl)
        exact ⟨U', h1, h2, h3, fun hlt _ => by
          have : B'.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
          omega⟩
      · push Not at hex_lt
        have heq_all : ∀ K ∈ compsOf bX, (B' ∩ K).card + (W' ∩ K).card = (U ∩ K).card := by
          intro K hK
          have hsum_eq : ∑ K ∈ compsOf bX, (U ∩ K).card =
              ∑ K ∈ compsOf bX, ((B' ∩ K).card + (W' ∩ K).card) := by
            rw [Finset.sum_add_distrib, ← hsumB', ← hsumW', ← hsumU, heq_sum]
          exact ((Finset.sum_eq_sum_iff_of_le hex_lt).1 hsum_eq K hK).symm
        have hB'eqB : B' = B := by
          have hB'le : B'.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
          exact Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
        have hex_ne : ∃ K ∈ compsOf bX, U ∩ K ≠ B' ∩ K := by
          by_contra hall
          push Not at hall
          apply hne
          ext x
          by_cases hx : x ∈ bX
          · have hx_iff := Finset.ext_iff.1 (hall _ (Finset.mem_image_of_mem _ hx)) x
            simp only [Finset.mem_inter, mem_compOf_self hx, and_true] at hx_iff
            rw [← hB'eqB]
            exact hx_iff
          · exact ⟨fun hxU => absurd (hU_sub_bX hxU) hx,
              fun hxB => absurd (hB'_sub_UW' (hB'eqB ▸ hxB)) hx⟩
        obtain ⟨K, hKmem, hKne⟩ := hex_ne
        obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hKmem
        have hUpos : 1 ≤ (U ∩ compOf bX v₀).card := by
          by_contra h0
          have hU0 : U ∩ compOf bX v₀ = ∅ := Finset.card_eq_zero.1 (by omega)
          have hB0 : B' ∩ compOf bX v₀ = ∅ := Finset.card_eq_zero.1 (by
            have := heq_all _ hKmem
            omega)
          exact hKne (hU0.trans hB0.symm)
        have hKeq := heq_all _ hKmem
        dsimp only [bX] at hKeq hUpos hv₀ hKne
        obtain ⟨U', h1, h2, h3, _⟩ := klawe_apply_comp (B' := B') Finset.sdiff_subset hUW'_inter
          hB'_sub_UW' hlift hv₀ (slack := 0) (by omega) (by omega) hUpos (.inr ⟨hB'eqB, hKne⟩)
        exact ⟨U', h1, h2, h3, fun hlt _ => by
          have : B'.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
          omega⟩

/-- **Klawe's Limited Hiding Cardinality (LHC) on `Π_h`.** Every hiding set `U` for `(B, W)`
can be replaced without increasing `klaweMeasure` by a hiding set `U*` with either `U* = B` or
`|U*| < |B| + |W|`. -/
private theorem klawe_pyramid_lhc {h : ℕ} {B W U : Finset (PyramidVertex h)}
    (hides : B ⊆ blockedSet (U ∪ W)) :
    ∃ U' : Finset (PyramidVertex h),
      B ⊆ blockedSet (U' ∪ W) ∧ klaweMeasure U' ≤ klaweMeasure U ∧
      (U' = B ∨ U'.card < B.card + W.card) := by
  have haux : ∀ n : ℕ, ∀ U : Finset (PyramidVertex h),
      U.card * (U.card + 1) + (U \ B).card = n → B ⊆ blockedSet (U ∪ W) →
      ∃ U' : Finset (PyramidVertex h),
        B ⊆ blockedSet (U' ∪ W) ∧ klaweMeasure U' ≤ klaweMeasure U ∧
        (U' = B ∨ U'.card < B.card + W.card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hmeas hU
      by_cases hdone : U = B ∨ U.card < B.card + W.card
      · exact ⟨U, hU, le_rfl, hdone⟩
      · push Not at hdone
        obtain ⟨U₁, hU₁, hM₁, hprog, _⟩ := klawe_reduction_step hU hdone.2 hdone.1
        have hlt : U₁.card * (U₁.card + 1) + (U₁ \ B).card < n := by
          have hsdiff : (U₁ \ B).card ≤ U₁.card := Finset.card_le_card Finset.sdiff_subset
          rcases hprog with hlt_c | ⟨heq_c, hlt_d⟩
          · have h1 : (U₁.card + 1) * (U₁.card + 2) ≤ U.card * (U.card + 1) :=
              Nat.mul_le_mul hlt_c (Nat.succ_le_succ hlt_c)
            have h2 : U₁.card * (U₁.card + 1) + U₁.card < (U₁.card + 1) * (U₁.card + 2) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
              omega
            omega
          · rw [← hmeas, heq_c]; omega
        obtain ⟨U', hU', hM', hfin⟩ := ih _ hlt U₁ rfl hU₁
        exact ⟨U', hU', hM'.trans hM₁, hfin⟩
  exact haux _ U rfl hides

/-- **Klawe's Move-4 potential drop on `Π_h`.** If `|B| + |W| < |U|` and
`klaweMeasurePos U < 2 * |U|`, then `klawePot B W < 2 * |U|`. -/
private theorem klawe_pyramid_move4 {h : ℕ} {B W U : Finset (PyramidVertex h)}
    (hides : B ⊆ blockedSet (U ∪ W))
    (hlt : B.card + W.card < U.card) (hpos : klaweMeasurePos U < 2 * U.card) :
    klawePot B W < 2 * U.card := by
  have hne : U ≠ B := fun heq => by subst heq; omega
  obtain ⟨U', hU', _, _, hlt'⟩ := klawe_reduction_step hides (Nat.le_of_lt hlt) hne
  exact (klawePot_le_iff.2 ⟨U', hU', le_rfl⟩).trans_lt (hlt' hlt hpos)

private theorem mem_blockedSet_of_forall_adj {h : ℕ} {X : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv0 : v.level ≠ 0)
    (hpred : ∀ u, (pyramid h).Adj u v → u ∈ blockedSet X) : v ∈ blockedSet X := by
  obtain ⟨_ | k, j, hkj⟩ := v
  · exact absurd rfl hv0
  · exact (mem_blockedSet_succ hkj).2 (.inr
      ⟨hpred ⟨k, j, by omega⟩ (pyramid_adj.2 ⟨rfl, .inl rfl⟩),
       hpred ⟨k, j + 1, by omega⟩ (pyramid_adj.2 ⟨rfl, .inr rfl⟩)⟩)

/-! ## One-step sliding invariant -/

/-- Klawe's sliding invariant for budget `s ≥ 1` on `Π_h`. -/
private def KlaweInv {h : ℕ} (s : ℕ) (C : BWConfig (PyramidVertex h)) : Prop :=
  (C.card < s ∨ C.white.Nonempty → klawePot C.black C.white ≤ 2 * s - 1) ∧
  (C.black.card = s ∧ C.white = ∅ →
    klawePot C.black ∅ ≤ 2 * s - 1 ∨ klaweMeasurePos C.black ≤ 2 * s - 1)

private theorem klaweInv_empty {h : ℕ} {s : ℕ} : KlaweInv (h := h) s BWConfig.empty := by
  refine ⟨fun _ => klawePot_le_iff.2 ⟨∅, by simp, by simp [klaweMeasure]⟩, ?_⟩
  rintro ⟨h0, _⟩
  exact .inl (klawePot_le_iff.2 ⟨∅, by simp, by simp [klaweMeasure]⟩)

private theorem klaweInv_placeBlack {h s : ℕ} (hs : 1 ≤ s) {B W : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∉ B ∪ W) (hpred : ∀ u, (pyramid h).Adj u v → u ∈ B ∪ W)
    (hcardD : (⟨insert v B, W⟩ : BWConfig (PyramidVertex h)).card ≤ s)
    (hinv : KlaweInv s ⟨B, W⟩) :
    KlaweInv s ⟨insert v B, W⟩ := by
  have hvB : v ∉ B := fun h => hv (Finset.mem_union_left _ h)
  have hcard_lt : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s := by
    have := Finset.card_insert_of_notMem hvB
    simp only [BWConfig.card] at hcardD ⊢
    omega
  obtain ⟨U, hUhides, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inl hcard_lt))
  by_cases hv0 : v.level = 0
  · obtain ⟨Us, hUshides, hUsm, hUssmall⟩ := klawe_pyramid_lhc hUhides
    have hUsm' : klaweMeasure Us ≤ 2 * s - 1 := hUsm.trans hUm
    have hUspos : klaweMeasurePos (insert v Us) ≤ 2 * s - 1 := by
      rw [klaweMeasurePos_insert_zero Us hv0]
      exact (klaweMeasurePos_le_klaweMeasure Us).trans hUsm'
    have hUsins_hides : insert v B ⊆ blockedSet (insert v Us ∪ W) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxB
      · exact subset_blockedSet _ (Finset.mem_union_left _ (Finset.mem_insert_self x Us))
      · exact blockedSet_mono
          (Finset.union_subset_union (Finset.subset_insert v Us) Finset.Subset.rfl) (hUshides hxB)
    by_cases hsmall : Us.card + 1 ≤ s - 1
    · have hm_ins : klaweMeasure (insert v Us) ≤ 2 * s - 1 := by
        rw [klaweMeasure_eq_max]
        have := Finset.card_insert_le v Us
        exact max_le (by omega) hUspos
      have hpot : klawePot (insert v B) W ≤ 2 * s - 1 :=
        klawePot_le_iff.2 ⟨insert v Us, hUsins_hides, hm_ins⟩
      exact ⟨fun _ => hpot, fun ⟨_, hW⟩ => by subst hW; exact .inl hpot⟩
    · have hUscard_le : Us.card ≤ s - 1 := by
        have := two_mul_card_le_klaweMeasure Us
        omega
      have hUseqB : Us = B := hUssmall.elim id fun hlt => by
        simp only [BWConfig.card] at hcard_lt hlt
        omega
      have hBcard_eq : B.card = Us.card := congrArg Finset.card hUseqB.symm
      have hW0 : W = ∅ := Finset.card_eq_zero.1 (by simp only [BWConfig.card] at hcard_lt; omega)
      subst hW0
      have hBcard : (insert v B).card = s := by
        rw [Finset.card_insert_of_notMem hvB]
        omega
      refine ⟨fun h => ?_, fun _ => .inr (hUseqB ▸ hUspos)⟩
      rcases h with hlt | hne
      · simp only [BWConfig.card, Finset.card_empty] at hlt
        omega
      · exact absurd hne (by simp)
  · have hv_blk : v ∈ blockedSet (U ∪ W) :=
      mem_blockedSet_of_forall_adj hv0 fun u hu => (Finset.mem_union.1 (hpred u hu)).elim
        (fun hb => hUhides hb) (fun hw => subset_blockedSet _ (Finset.mem_union_right _ hw))
    have hpot : klawePot (insert v B) W ≤ 2 * s - 1 :=
      klawePot_le_iff.2 ⟨U, Finset.insert_subset hv_blk hUhides, hUm⟩
    exact ⟨fun _ => hpot, fun ⟨_, hW⟩ => by subst hW; exact .inl hpot⟩

private theorem klaweInv_removeWhite {h s : ℕ} (hs : 1 ≤ s) {B W : Finset (PyramidVertex h)}
    {v : PyramidVertex h} (hv : v ∈ W) (hpred : ∀ u, (pyramid h).Adj u v → u ∈ B ∪ W)
    (hcardC : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card ≤ s)
    (hinv : KlaweInv s ⟨B, W⟩) :
    KlaweInv s ⟨B, W.erase v⟩ := by
  obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inr ⟨v, hv⟩))
  have hcard_lt : B.card + (W.erase v).card < s := by
    have := Finset.card_erase_add_one hv
    simp only [BWConfig.card] at hcardC
    omega
  have hpot : klawePot B (W.erase v) ≤ 2 * s - 1 := by
    by_cases hv0 : v.level = 0
    · let U₁ := insert v U
      have hU₁hides : B ⊆ blockedSet (U₁ ∪ W.erase v) := by
        have heq : U₁ ∪ W.erase v = U ∪ W := by
          ext x
          simp only [U₁, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | hxU) | ⟨_, hxW⟩)
            · exact .inr hv
            · exact .inl hxU
            · exact .inr hxW
          · rintro (hxU | hxW)
            · exact .inl (.inr hxU)
            · exact if hxv : x = v then .inl (.inl hxv) else .inr ⟨hxv, hxW⟩
        rw [heq]
        exact hU
      have hpos₁ : klaweMeasurePos U₁ ≤ 2 * s - 1 := by
        rw [klaweMeasurePos_insert_zero U hv0]
        exact (klaweMeasurePos_le_klaweMeasure U).trans hUm
      have hUcard : U.card ≤ s - 1 := by
        have := two_mul_card_le_klaweMeasure U
        omega
      by_cases hU₁le : U₁.card ≤ s - 1
      · refine klawePot_le_iff.2 ⟨U₁, hU₁hides, ?_⟩
        rw [klaweMeasure_eq_max]
        exact max_le (by omega) hpos₁
      · have hU₁eq : U₁.card = s := by
          have : U₁.card ≤ U.card + 1 := Finset.card_insert_le v U
          omega
        have hlt := klawe_pyramid_move4 hU₁hides (by omega) (by omega)
        omega
    · have hlt_agree : ∀ u : PyramidVertex h, u.level < v.level →
          (u ∈ U ∪ W ↔ u ∈ U ∪ W.erase v) := fun u hul => by
        simp [show u ≠ v from fun heq => by rw [heq] at hul; omega]
      have hv_blk : v ∈ blockedSet (U ∪ W.erase v) :=
        mem_blockedSet_of_forall_adj hv0 fun u hu =>
          (mem_blockedSet_iff_of_lt hlt_agree (by simp only [pyramid_adj] at hu; omega)).1
            ((Finset.mem_union.1 (hpred u hu)).elim (fun hb => hU hb)
              fun hw => subset_blockedSet _ (Finset.mem_union_right _ hw))
      have hsub : U ∪ W ⊆ blockedSet (U ∪ W.erase v) := fun x hx =>
        (Finset.mem_union.1 hx).elim
          (fun hxU => subset_blockedSet _ (Finset.mem_union_left _ hxU))
          fun hxW => if hxv : x = v then hxv ▸ hv_blk
            else subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxv, hxW⟩))
      exact klawePot_le_iff.2 ⟨U, hU.trans (blockedSet_subset_of_subset_blockedSet hsub), hUm⟩
  exact ⟨fun _ => hpot, fun ⟨_, hW⟩ => by rw [← hW]; exact .inl hpot⟩

private theorem klaweMeasurePos_slideBlack {h s : ℕ} {B : Finset (PyramidVertex h)}
    {u v : PyramidVertex h} (huv : (pyramid h).Adj u v) (hu : u ∈ B)
    (hpred : ∀ w, (pyramid h).Adj w v → w ∈ B ∪ ∅)
    (hBcard : B.card = s) (hposB : klaweMeasurePos B ≤ 2 * s - 1) :
    klaweMeasurePos (insert v (B.erase u)) ≤ 2 * s - 1 := by
  have hv_pos : 1 ≤ v.level := by simp only [pyramid_adj] at huv; omega
  have hvu : v.level = u.level + 1 := (pyramid_adj.1 huv).1
  rw [klaweMeasurePos_le_iff]
  intro w hw hw1
  by_cases hwl : w.level = v.level
  · obtain ⟨l, j, hlj⟩ := v
    cases l with
    | zero => dsimp only at hv_pos; omega
    | succ l =>
      have hlu : l = u.level := by dsimp only at hvu; omega
      let p₁ : PyramidVertex h := ⟨l, j, by omega⟩
      let p₂ : PyramidVertex h := ⟨l, j + 1, by omega⟩
      have hp₁B : p₁ ∈ B := by simpa using hpred p₁ (pyramid_adj.2 ⟨rfl, .inl rfl⟩)
      have hp₂B : p₂ ∈ B := by simpa using hpred p₂ (pyramid_adj.2 ⟨rfl, .inr rfl⟩)
      have hp₁₂ : p₁ ≠ p₂ := fun heq => by
        have := congrArg PyramidVertex.pos heq
        simp [p₁, p₂] at this
      have hsub_ge : insert p₁ (insert p₂ (geLevel B (l + 1))) ⊆ geLevel B l := by
        intro x hx
        simp only [Finset.mem_insert, geLevel, Finset.mem_filter] at hx ⊢
        rcases hx with rfl | rfl | ⟨hxB, hxl⟩
        · exact ⟨hp₁B, le_rfl⟩
        · exact ⟨hp₂B, le_rfl⟩
        · exact ⟨hxB, by omega⟩
      have hp₁not : p₁ ∉ insert p₂ (geLevel B (l + 1)) := by
        simp only [Finset.mem_insert, geLevel, Finset.mem_filter]
        rintro (heq | ⟨_, hl⟩)
        · exact hp₁₂ heq
        · dsimp only [p₁] at hl
          omega
      have hp₂not : p₂ ∉ geLevel B (l + 1) := by
        simp only [geLevel, Finset.mem_filter]
        rintro ⟨_, hl⟩
        dsimp only [p₂] at hl
        omega
      have hge_gap : (geLevel B (l + 1)).card + 2 ≤ (geLevel B l).card := by
        have hle := Finset.card_le_card hsub_ge
        rw [Finset.card_insert_of_notMem hp₁not, Finset.card_insert_of_notMem hp₂not] at hle
        omega
      have hge_new :
          (geLevel (insert ⟨l + 1, j, hlj⟩ (B.erase u)) (l + 1)).card ≤
            (geLevel B (l + 1)).card + 1 := by
        have hsub : geLevel (insert ⟨l + 1, j, hlj⟩ (B.erase u)) (l + 1) ⊆
            insert ⟨l + 1, j, hlj⟩ (geLevel B (l + 1)) := by
          intro x hx
          simp only [geLevel, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
          rcases hx.1 with rfl | ⟨_, hxB⟩
          · exact .inl rfl
          · exact .inr ⟨hxB, hx.2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [hwl]
      dsimp only
      by_cases hl0 : l = 0
      · have hflt : (geLevel B l).card ≤ B.card := Finset.card_filter_le _ _
        omega
      · have hu_le : u.level + 2 * (geLevel B u.level).card ≤ klaweMeasurePos B :=
          Finset.le_sup (s := B.filter fun x => 1 ≤ x.level)
            (f := fun x => x.level + 2 * (geLevel B x.level).card)
            (Finset.mem_filter.2 ⟨hu, by omega⟩)
        rw [← hlu] at hu_le
        omega
  · have hwB : w ∈ B := by
      rcases Finset.mem_insert.1 hw with rfl | hmem
      · exact absurd rfl hwl
      · exact Finset.mem_of_mem_erase hmem
    have hge_le : (geLevel (insert v (B.erase u)) w.level).card ≤ (geLevel B w.level).card := by
      by_cases hlt : w.level ≤ u.level
      · have h1 : geLevel (insert v (B.erase u)) w.level =
            insert v ((geLevel B w.level).erase u) := by
          ext x
          simp only [geLevel, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨h, hxl⟩ =>
              h.elim (fun rfl => .inl rfl) fun ⟨hxu, hxB⟩ => .inr ⟨hxu, hxB, hxl⟩,
            fun h => h.elim (fun hxv => ⟨.inl hxv, hxv ▸ by omega⟩)
              fun ⟨hxu, hxB, hxl⟩ => ⟨.inr ⟨hxu, hxB⟩, hxl⟩⟩
        have her : ((geLevel B w.level).erase u).card + 1 = (geLevel B w.level).card :=
          Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hu, hlt⟩)
        rw [h1, ← her]
        exact Finset.card_insert_le v ((geLevel B w.level).erase u)
      · refine Finset.card_le_card fun x hx => ?_
        simp only [geLevel, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
        rcases hx.1 with rfl | ⟨_, hxB⟩
        · omega
        · exact ⟨hxB, hx.2⟩
    have hw_le : w.level + 2 * (geLevel B w.level).card ≤ klaweMeasurePos B :=
      Finset.le_sup (s := B.filter fun x => 1 ≤ x.level)
        (f := fun x => x.level + 2 * (geLevel B x.level).card)
        (Finset.mem_filter.2 ⟨hwB, hw1⟩)
    omega

private theorem klaweInv_slideBlack {h s : ℕ} {B W : Finset (PyramidVertex h)}
    {u v : PyramidVertex h} (huv : (pyramid h).Adj u v) (hu : u ∈ B) (hv : v ∉ B ∪ W)
    (hpred : ∀ w, (pyramid h).Adj w v → w ∈ B ∪ W)
    (hcardC : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card ≤ s) (hinv : KlaweInv s ⟨B, W⟩) :
    KlaweInv s ⟨insert v (B.erase u), W⟩ := by
  have hv_pos : 1 ≤ v.level := by simp only [pyramid_adj] at huv; omega
  have hpot_of_pot : klawePot B W ≤ 2 * s - 1 →
      klawePot (insert v (B.erase u)) W ≤ 2 * s - 1 := fun hpotB => by
    obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 hpotB
    have hv_blk : v ∈ blockedSet (U ∪ W) :=
      mem_blockedSet_of_forall_adj (by omega) fun w hw => (Finset.mem_union.1 (hpred w hw)).elim
        (fun hb => hU hb) (fun hw' => subset_blockedSet _ (Finset.mem_union_right _ hw'))
    exact klawePot_le_iff.2
      ⟨U, Finset.insert_subset hv_blk ((Finset.erase_subset u B).trans hU), hUm⟩
  by_cases hltW : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s ∨ W.Nonempty
  · have hpot' := hpot_of_pot (hinv.1 hltW)
    exact ⟨fun _ => hpot', fun ⟨_, hW⟩ => by subst hW; exact .inl hpot'⟩
  · push Not at hltW
    have hW0 : W = ∅ := hltW.2
    subst hW0
    have hBcard : B.card = s := by
      simp only [BWConfig.card, Finset.card_empty] at hcardC hltW
      omega
    have hB'card : (insert v (B.erase u)).card = s := by
      have hvBe : v ∉ B.erase u := fun h =>
        hv (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hvBe]
      have := Finset.card_erase_add_one hu
      omega
    rcases hinv.2 ⟨hBcard, rfl⟩ with hpotB | hposB
    · have hpot' := hpot_of_pot hpotB
      exact ⟨fun _ => hpot', fun _ => .inl hpot'⟩
    · have hposB' := klaweMeasurePos_slideBlack huv hu hpred hBcard hposB
      refine ⟨fun h => ?_, fun _ => .inr hposB'⟩
      rcases h with hlt | hne
      · simp only [BWConfig.card, Finset.card_empty] at hlt
        omega
      · exact absurd hne (by simp)

private theorem klaweInv_slideWhite {h s : ℕ} {B W : Finset (PyramidVertex h)}
    {u v : PyramidVertex h} (huv : (pyramid h).Adj u v) (hv : v ∈ W)
    (hpred : ∀ w, (pyramid h).Adj w v → w ≠ u → w ∈ B ∪ W)
    (hinv : KlaweInv s ⟨B, W⟩) :
    KlaweInv s ⟨B, insert u (W.erase v)⟩ := by
  obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inr ⟨v, hv⟩))
  have hlt_sub : ∀ w : PyramidVertex h, w.level < v.level →
      w ∈ blockedSet (U ∪ W) → w ∈ blockedSet (U ∪ insert u (W.erase v)) := by
    intro w hwl hw
    have hsub : ∀ x : PyramidVertex h, x.level < v.level →
        x ∈ U ∪ W → x ∈ U ∪ insert u (W.erase v) := by
      intro x hxl hx
      have hxv : x ≠ v := fun heq => by rw [heq] at hxl; omega
      rcases Finset.mem_union.1 hx with hxU | hxW
      · exact Finset.mem_union_left _ hxU
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxv, hxW⟩))
    obtain ⟨k, j, hkj⟩ := w
    dsimp only at hwl
    induction k generalizing j with
    | zero => exact (mem_blockedSet_zero rfl).2 (hsub _ hwl ((mem_blockedSet_zero rfl).1 hw))
    | succ k ih =>
      rcases (mem_blockedSet_succ hkj).1 hw with hmem | ⟨h1, h2⟩
      · exact subset_blockedSet _ (hsub _ hwl hmem)
      · exact (mem_blockedSet_succ hkj).2 (.inr
          ⟨ih j (by omega) (by omega) h1, ih (j + 1) (by omega) (by omega) h2⟩)
  have hv_blk : v ∈ blockedSet (U ∪ insert u (W.erase v)) := by
    refine mem_blockedSet_of_forall_adj (by simp only [pyramid_adj] at huv; omega) fun p hp => ?_
    by_cases hpu : p = u
    · subst hpu
      exact subset_blockedSet _ (Finset.mem_union_right _ (Finset.mem_insert_self p _))
    · exact hlt_sub p (by simp only [pyramid_adj] at hp; omega)
        ((Finset.mem_union.1 (hpred p hp hpu)).elim (fun hb => hU hb)
          fun hw => subset_blockedSet _ (Finset.mem_union_right _ hw))
  have hsub_all : U ∪ W ⊆ blockedSet (U ∪ insert u (W.erase v)) := fun x hx =>
    (Finset.mem_union.1 hx).elim
      (fun hxU => subset_blockedSet _ (Finset.mem_union_left _ hxU))
      fun hxW => if hxv : x = v then hxv ▸ hv_blk
        else subset_blockedSet _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxv, hxW⟩)))
  have hpot : klawePot B (insert u (W.erase v)) ≤ 2 * s - 1 :=
    klawePot_le_iff.2 ⟨U, hU.trans (blockedSet_subset_of_subset_blockedSet hsub_all), hUm⟩
  exact ⟨fun _ => hpot, fun ⟨_, hW⟩ => absurd hW ((Finset.insert_nonempty u _).ne_empty)⟩

/-- Every disjoint sliding move of budget `s ≥ 1` preserves `KlaweInv s`. -/
private theorem klaweInv_step {h s : ℕ} (hs : 1 ≤ s) {C D : BWConfig (PyramidVertex h)}
    (hstep : BWSlideStep (pyramid h) C D)
    (hcardC : C.card ≤ s) (hcardD : D.card ≤ s) (hinv : KlaweInv s C) :
    KlaweInv s D := by
  cases hstep with
  | @placeBlack B W v hv hpred => exact klaweInv_placeBlack hs hv hpred hcardD hinv
  | @removeBlack B W v hv =>
    have hpot : klawePot (B.erase v) W ≤ 2 * s - 1 := by
      by_cases hltW : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s ∨ W.Nonempty
      · obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 hltW)
        exact klawePot_le_iff.2 ⟨U, (Finset.erase_subset v B).trans hU, hUm⟩
      · push Not at hltW
        have hW0 : W = ∅ := hltW.2
        subst hW0
        have hBcard : B.card = s := by
          simp only [BWConfig.card, Finset.card_empty] at hcardC hltW
          omega
        rcases hinv.2 ⟨hBcard, rfl⟩ with hpotB | hposB
        · obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 hpotB
          exact klawePot_le_iff.2 ⟨U, (Finset.erase_subset v B).trans hU, hUm⟩
        · refine klawePot_le_iff.2 ⟨B.erase v, by simpa using subset_blockedSet (B.erase v), ?_⟩
          rw [klaweMeasure_eq_max]
          have hcard_er := Finset.card_erase_add_one hv
          exact max_le (by omega) ((klaweMeasurePos_mono (Finset.erase_subset v B)).trans hposB)
    exact ⟨fun _ => hpot, fun ⟨_, hW⟩ => by subst hW; exact .inl hpot⟩
  | @placeWhite B W v hv =>
    have hvW : v ∉ W := fun h => hv (Finset.mem_union_right _ h)
    have hcard_lt : (⟨B, W⟩ : BWConfig (PyramidVertex h)).card < s := by
      have := Finset.card_insert_of_notMem hvW
      simp only [BWConfig.card] at hcardD ⊢
      omega
    obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inl hcard_lt))
    have hpot : klawePot B (insert v W) ≤ 2 * s - 1 :=
      klawePot_le_iff.2 ⟨U, hU.trans (blockedSet_mono
        (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert v W))), hUm⟩
    exact ⟨fun _ => hpot, fun ⟨_, hW⟩ => absurd hW ((Finset.insert_nonempty v W).ne_empty)⟩
  | @removeWhite B W v hv hpred => exact klaweInv_removeWhite hs hv hpred hcardC hinv
  | @slideBlack B W u v huv hu hv hpred => exact klaweInv_slideBlack huv hu hv hpred hcardC hinv
  | @slideWhite B W u v huv _ hv hpred => exact klaweInv_slideWhite huv hv hpred hinv

private theorem klaweInv_of_slideReach {h s : ℕ} (hs : 1 ≤ s) {C : BWConfig (PyramidVertex h)}
    (hreach : BWSlideReach (pyramid h) s BWConfig.empty C) : KlaweInv s C := by
  have haux : ∀ {A B : BWConfig (PyramidVertex h)},
      BWSlideReach (pyramid h) s A B → A.card ≤ s → KlaweInv s A → KlaweInv s B := by
    intro A B hAB
    induction hAB using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ hinv => hinv
    | @head X Y hXY _ ih =>
      intro hX hinvX
      obtain ⟨hstep, _, _, hcardY⟩ := hXY
      exact ih hcardY (klaweInv_step hs hstep hX hcardY hinvX)
  exact haux hreach (by simp) klaweInv_empty

/-- Cross-hiding lemma: if `Disjoint B W`, `B ⊆ blockedSet (U_B ∪ W)`, and
`W ⊆ blockedSet (U_W ∪ B)`, then `B ∪ W ⊆ blockedSet (U_B ∪ U_W)`. -/
private theorem union_subset_blockedSet_of_mutual {h : ℕ}
    {B W U_B U_W : Finset (PyramidVertex h)} (hdisj : Disjoint B W)
    (hB : B ⊆ blockedSet (U_B ∪ W)) (hW : W ⊆ blockedSet (U_W ∪ B)) :
    B ∪ W ⊆ blockedSet (U_B ∪ U_W) := by
  have hmain : ∀ k : ℕ, ∀ v : PyramidVertex h, v.level = k →
      (v ∈ blockedSet (U_B ∪ W) ∨ v ∈ blockedSet (U_W ∪ B)) →
      v ∈ blockedSet (U_B ∪ U_W) := by
    intro k
    induction k with
    | zero =>
      intro v hv0 hv
      rcases hv with h1 | h2
      · rcases Finset.mem_union.1 ((mem_blockedSet_zero hv0).1 h1) with hu | hw
        · exact subset_blockedSet _ (Finset.mem_union_left _ hu)
        · rcases Finset.mem_union.1 ((mem_blockedSet_zero hv0).1 (hW hw)) with hu | hb
          · exact subset_blockedSet _ (Finset.mem_union_right _ hu)
          · exact absurd hw (Finset.disjoint_left.1 hdisj hb)
      · rcases Finset.mem_union.1 ((mem_blockedSet_zero hv0).1 h2) with hu | hb
        · exact subset_blockedSet _ (Finset.mem_union_right _ hu)
        · rcases Finset.mem_union.1 ((mem_blockedSet_zero hv0).1 (hB hb)) with hu | hw
          · exact subset_blockedSet _ (Finset.mem_union_left _ hu)
          · exact absurd hw (Finset.disjoint_left.1 hdisj hb)
    | succ k ih =>
      intro v hvk hv
      obtain ⟨l, j, hlj⟩ := v
      dsimp only at hvk
      subst hvk
      let p₁ : PyramidVertex h := ⟨k, j, by omega⟩
      let p₂ : PyramidVertex h := ⟨k, j + 1, by omega⟩
      have hfromB : (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∈ blockedSet (U_B ∪ W) →
          (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∉ W →
          (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∈ blockedSet (U_B ∪ U_W) := by
        intro h1 hnotW
        rcases (mem_blockedSet_succ hlj).1 h1 with hmem | ⟨hp1, hp2⟩
        · exact subset_blockedSet _ (Finset.mem_union_left _
            ((Finset.mem_union.1 hmem).resolve_right hnotW))
        · exact (mem_blockedSet_succ hlj).2 (.inr
            ⟨ih p₁ rfl (.inl hp1), ih p₂ rfl (.inl hp2)⟩)
      have hfromW : (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∈ blockedSet (U_W ∪ B) →
          (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∉ B →
          (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∈ blockedSet (U_B ∪ U_W) := by
        intro h2 hnotB
        rcases (mem_blockedSet_succ hlj).1 h2 with hmem | ⟨hp1, hp2⟩
        · exact subset_blockedSet _ (Finset.mem_union_right _
            ((Finset.mem_union.1 hmem).resolve_right hnotB))
        · exact (mem_blockedSet_succ hlj).2 (.inr
            ⟨ih p₁ rfl (.inr hp1), ih p₂ rfl (.inr hp2)⟩)
      rcases hv with h1 | h2
      · by_cases hw : (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∈ W
        · exact hfromW (hW hw) (Finset.disjoint_right.1 hdisj hw)
        · exact hfromB h1 hw
      · by_cases hb : (⟨k + 1, j, hlj⟩ : PyramidVertex h) ∈ B
        · exact hfromB (hB hb) (Finset.disjoint_left.1 hdisj hb)
        · exact hfromW h2 hb
  intro v hv
  rcases Finset.mem_union.1 hv with hb | hw
  · exact hmain v.level v rfl (.inl (hB hb))
  · exact hmain v.level v rfl (.inr (hW hw))

end Klawe

/-! ## Lower bounds for the sink and every non-source vertex of `Π_h` -/

/-- Split a run that introduces a black pebble on `v` at its first black placement on `v`. -/
private theorem exists_split_first_placeBlack {V : Type*} [DecidableEq V] {G : Digraph V} {s : ℕ}
    {C₀ D : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G s).MTr C₀ ms D)
    {v : V} (hv0 : v ∉ C₀.black) (hvD : v ∈ D.black) :
    ∃ (C₁ : BWConfig V) (ms₁ ms₂ : List (BWMove V)),
      (blackWhitePebbleGame G s).MTr C₀ ms₁ C₁ ∧
      v ∉ C₁.black ∧
      (∀ u, G.Adj u v → u ∈ C₁.pebbles) ∧
      C₁.card + 1 ≤ s ∧
      (blackWhitePebbleGame G s).MTr C₁ ms₂ D := by
  induction h with
  | refl => exact absurd hvD hv0
  | @stepL C₁ m C₂ ms C₃ htr hrest ih =>
    by_cases hv₂ : v ∈ C₂.black
    · cases htr.1 with
      | @placeBlack w hw =>
        rcases Finset.mem_insert.1 hv₂ with rfl | hmem
        · have hcard : C₁.card + 1 ≤ s := by
            have := Finset.card_insert_of_notMem hv0
            have h2 := htr.2
            simp only [BWConfig.card] at h2 ⊢; omega
          exact ⟨C₁, [], .placeBlack v :: ms, .refl, hv0, hw, hcard, .stepL htr hrest⟩
        · exact absurd hmem hv0
      | removeBlack => exact absurd (Finset.mem_of_mem_erase hv₂) hv0
      | placeWhite => exact absurd hv₂ hv0
      | removeWhite => exact absurd hv₂ hv0
    · obtain ⟨C', ms₁, ms₂, h1, hnot, hpred, hcard, h2⟩ := ih hv₂ hvD
      exact ⟨C', m :: ms₁, ms₂, .stepL htr h1, hnot, hpred, hcard, h2⟩

private theorem three_le_of_blackWhitePebblable_pyramid_top {h s : ℕ} (hh : h ≠ 0)
    (hs : BlackWhitePebblable (pyramid h) s (PyramidVertex.top h)) : 3 ≤ s :=
  hs.three_le_of_two_adj pyramid_irrefl
    (show (pyramid h).Adj ⟨h - 1, 0, by omega⟩ (PyramidVertex.top h) from
      pyramid_adj.2 ⟨by simp; omega, .inl rfl⟩)
    (show (pyramid h).Adj ⟨h - 1, 1, by omega⟩ (PyramidVertex.top h) from
      pyramid_adj.2 ⟨by simp; omega, .inr rfl⟩)
    fun e => by simpa using congrArg PyramidVertex.pos e

/-- **Klawe's lower bound (persistent form) for the sink of `Π_h`.** -/
private theorem persistent_pyramid_top_lb {h s : ℕ} (hh : h ≠ 0)
    (hs : PersistentBlackWhitePebblable (pyramid h) s (PyramidVertex.top h)) :
    h / 2 + 3 ≤ s := by
  have h3 : 3 ≤ s := three_le_of_blackWhitePebblable_pyramid_top hh hs.blackWhitePebblable
  obtain ⟨ms, hms⟩ := hs
  have hms' : (blackWhitePebbleGame (pyramid h) ((s - 1) + 1)).MTr .empty ms
      ⟨{PyramidVertex.top h}, ∅⟩ := by rwa [Nat.sub_add_cancel (by omega)]
  have hslide := mTr_to_slideReach pyramid_irrefl (fun _ _ => pyramid_asymm) hms'
    (by simp) (by simp [BWConfig.card]; omega)
  have hdedup0 : dedupConfig (BWConfig.empty : BWConfig (PyramidVertex h)) = .empty := by
    ext <;> simp [dedupConfig]
  have hdedup1 : dedupConfig (⟨{PyramidVertex.top h}, ∅⟩ : BWConfig (PyramidVertex h)) =
      ⟨{PyramidVertex.top h}, ∅⟩ := by
    ext <;> simp [dedupConfig]
  rw [hdedup0, hdedup1] at hslide
  have hinv := klaweInv_of_slideReach (by omega : 1 ≤ s - 1) hslide
  obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 (hinv.1 (.inl (by simp [BWConfig.card]; omega)))
  have hlb := level_add_two_le_klaweMeasure (v := PyramidVertex.top h)
    (by simpa using hU (Finset.mem_singleton_self _))
  simp only [PyramidVertex.top_level] at hlb; omega

/-- **Klawe's lower bound (visiting form) for the sink of `Π_h`.** -/
private theorem visiting_pyramid_top_lb {h s : ℕ} (hh : h ≠ 0)
    (hs : BlackWhitePebblable (pyramid h) s (PyramidVertex.top h)) :
    (h + 1) / 2 + 2 ≤ s := by
  have h3 : 3 ≤ s := three_le_of_blackWhitePebblable_pyramid_top hh hs
  by_cases h1 : h = 1
  · omega
  · obtain ⟨ms₁, ms₂, D, h₁, htopD, h₂⟩ :=
      (blackWhitePebblable_iff_exists_black pyramid_irrefl).1 hs
    obtain ⟨C₁, msa, msb, hma, _, hpred, hC₁card, hmb⟩ :=
      exists_split_first_placeBlack h₁ (Finset.notMem_empty _) htopD
    have hback_all : (blackWhitePebbleGame (pyramid h) s).MTr C₁ (msb ++ ms₂) .empty :=
      LTS.MTr.comp _ hmb h₂
    have hma' : (blackWhitePebbleGame (pyramid h) ((s - 1) + 1)).MTr .empty msa C₁ := by
      rwa [Nat.sub_add_cancel (by omega)]
    have hfwd_slide := mTr_to_slideReach pyramid_irrefl (fun _ _ => pyramid_asymm) hma'
      (by simp) (by omega)
    have hdedup0 : dedupConfig (BWConfig.empty : BWConfig (PyramidVertex h)) = .empty := by
      ext <;> simp [dedupConfig]
    rw [hdedup0] at hfwd_slide
    have hinv_fwd := klaweInv_of_slideReach (by omega : 1 ≤ s - 1) hfwd_slide
    -- Build the reversed sliding run from `.empty` to `(dedupConfig C₁).swap`.
    have hback_tog : BWTogReach (pyramid h) ((s - 1) + 1) (dedupConfig C₁) .empty := by
      rw [← hdedup0]
      exact mTr_to_togReach pyramid_irrefl
        (by rwa [Nat.sub_add_cancel (by omega)] :
          (blackWhitePebbleGame (pyramid h) ((s - 1) + 1)).MTr C₁ (msb ++ ms₂) .empty)
        (by omega)
    -- Every disjoint toggling step embeds into `blackWhitePebbleGame`, so we can reverse it!
    have htog_to_mTr : ∀ {A B : BWConfig (PyramidVertex h)},
        BWTogReach (pyramid h) s A B → ∃ ms', (blackWhitePebbleGame (pyramid h) s).MTr A ms' B := by
      intro A B hAB
      induction hAB with
      | refl => exact ⟨[], .refl⟩
      | @tail X Y _ hXY ih =>
        obtain ⟨ms', hms'⟩ := ih
        obtain ⟨hstep, _, _, hcardY⟩ := hXY
        have htr : ∃ m, (blackWhitePebbleGame (pyramid h) s).Tr X m Y := by
          cases hstep with
          | @placeBlack B0 W0 v _ hp => exact ⟨.placeBlack v, .placeBlack hp, hcardY⟩
          | @removeBlack B0 W0 v _ => exact ⟨.removeBlack v, .removeBlack, hcardY⟩
          | @placeWhite B0 W0 v _ => exact ⟨.placeWhite v, .placeWhite, hcardY⟩
          | @removeWhite B0 W0 v _ hp => exact ⟨.removeWhite v, .removeWhite hp, hcardY⟩
        obtain ⟨m, hm⟩ := htr
        exact ⟨ms' ++ [m], LTS.MTr.stepR _ hms' hm⟩
    have hback_tog_s : BWTogReach (pyramid h) s (dedupConfig C₁) .empty := by
      rwa [Nat.sub_add_cancel (by omega)] at hback_tog
    obtain ⟨ms_d, hms_d⟩ := htog_to_mTr hback_tog_s
    obtain ⟨ms_rev, hms_rev⟩ := exists_blackWhitePebbleGame_mTr_reverse pyramid_irrefl hms_d
      ((dedupConfig_card_le C₁).trans (by omega))
    have hms_rev' : (blackWhitePebbleGame (pyramid h) ((s - 1) + 1)).MTr .empty ms_rev
        (dedupConfig C₁).swap := by
      rw [Nat.sub_add_cancel (by omega)]
      simpa [BWConfig.swap_empty] using hms_rev
    have hdisj_sw : Disjoint (dedupConfig C₁).swap.black (dedupConfig C₁).swap.white :=
      (dedupConfig_disjoint C₁).symm
    have hrev_slide :=
      mTr_to_slideReach pyramid_irrefl (fun _ _ => pyramid_asymm) hms_rev' (by simp)
        (by
          simpa [BWConfig.card_swap] using
            (dedupConfig_card_le C₁).trans (by omega : C₁.card ≤ s - 1))
    rw [hdedup0, dedupConfig_of_disjoint hdisj_sw] at hrev_slide
    have hinv_rev := klaweInv_of_slideReach (by omega : 1 ≤ s - 1) hrev_slide
    let B₀ := (dedupConfig C₁).black
    let W₀ := (dedupConfig C₁).white
    have hdisj0 : Disjoint B₀ W₀ := dedupConfig_disjoint C₁
    have hcard0 : B₀.card + W₀.card ≤ s - 1 := (dedupConfig_card_le C₁).trans (by omega)
    let p₁ : PyramidVertex h := ⟨h - 1, 0, by omega⟩
    let p₂ : PyramidVertex h := ⟨h - 1, 1, by omega⟩
    have hp₁ : p₁ ∈ B₀ ∪ W₀ := by
      have hm := hpred p₁ (pyramid_adj.2 ⟨by simp [p₁]; omega, .inl rfl⟩)
      rwa [← dedupConfig_pebbles] at hm
    have hp₂ : p₂ ∈ B₀ ∪ W₀ := by
      have hm := hpred p₂ (pyramid_adj.2 ⟨by simp [p₂]; omega, .inr rfl⟩)
      rwa [← dedupConfig_pebbles] at hm
    have hp₁₂ : p₁ ≠ p₂ := fun heq => by
      have := congrArg PyramidVertex.pos heq; simp [p₁, p₂] at this
    -- Helper when a single set `S` with `p₁, p₂ ∈ S` satisfies `KlaweInv (s - 1) ⟨S, ∅⟩`.
    have finish_pure : ∀ S : Finset (PyramidVertex h), p₁ ∈ S → p₂ ∈ S → S.card ≤ s - 1 →
        KlaweInv (s - 1) ⟨S, ∅⟩ → (h + 1) / 2 + 2 ≤ s := by
      intro S hp1S hp2S hSc hinvS
      have finish_pot : klawePot S ∅ ≤ 2 * (s - 1) - 1 → (h + 1) / 2 + 2 ≤ s := by
        intro hpotS
        obtain ⟨U, hU, hUm⟩ := klawePot_le_iff.1 hpotS
        have htop : PyramidVertex.top h ∈ blockedSet U := by
          have : PyramidVertex.top h = ⟨h - 1 + 1, 0, by omega⟩ :=
            PyramidVertex.ext (by simp; omega) rfl
          rw [this]
          refine (mem_blockedSet_succ (by omega)).2 (.inr ⟨?_, ?_⟩)
          · simpa [p₁] using hU hp1S
          · simpa [p₂] using hU hp2S
        have hlb := level_add_two_le_klaweMeasure htop
        simp only [PyramidVertex.top_level] at hlb
        omega
      by_cases hlt : S.card < s - 1
      · exact finish_pot (hinvS.1 (.inl (by simpa [BWConfig.card] using hlt)))
      · rcases hinvS.2 ⟨by dsimp only; omega, rfl⟩ with hpotS | hposS
        · exact finish_pot hpotS
        · dsimp only at hposS
          have hsub : ({p₁, p₂} : Finset (PyramidVertex h)) ⊆ geLevel S (h - 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, geLevel, Finset.mem_filter] at hx ⊢
            rcases hx with rfl | rfl
            · exact ⟨hp1S, le_rfl⟩
            · exact ⟨hp2S, le_rfl⟩
          have h2le : 2 ≤ (geLevel S (h - 1)).card := by
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hp₁₂] at this
          have hpos_le : p₁.level + 2 * (geLevel S p₁.level).card ≤ klaweMeasurePos S :=
            Finset.le_sup (s := S.filter fun x => 1 ≤ x.level)
              (f := fun x => x.level + 2 * (geLevel S x.level).card)
              (Finset.mem_filter.2 ⟨hp1S, by simp [p₁]; omega⟩)
          dsimp only [p₁] at hpos_le
          omega
    by_cases hW0 : W₀ = ∅
    · rw [hW0, Finset.union_empty] at hp₁ hp₂
      have heq_c : dedupConfig C₁ = ⟨B₀, ∅⟩ := by ext <;> simp [B₀, W₀, hW0]
      have hinv' : KlaweInv (s - 1) ⟨B₀, ∅⟩ := heq_c ▸ hinv_fwd
      exact finish_pure B₀ hp₁ hp₂ (by omega) hinv'
    · by_cases hB0 : B₀ = ∅
      · rw [hB0, Finset.empty_union] at hp₁ hp₂
        have heq_c : (dedupConfig C₁).swap = ⟨W₀, ∅⟩ := by ext <;> simp [B₀, W₀, BWConfig.swap, hB0]
        have hinv' : KlaweInv (s - 1) ⟨W₀, ∅⟩ := heq_c ▸ hinv_rev
        exact finish_pure W₀ hp₁ hp₂ (by omega) hinv'
      · -- Both `B₀` and `W₀` are nonempty!
        have hWne : W₀.Nonempty := Finset.ne_empty_iff_nonempty.1 hW0
        have hBne : B₀.Nonempty := Finset.ne_empty_iff_nonempty.1 hB0
        obtain ⟨U_B, hUB, hUBm⟩ := klawePot_le_iff.1 (hinv_fwd.1 (.inr hWne))
        obtain ⟨U_W, hUW, hUWm⟩ := klawePot_le_iff.1 (hinv_rev.1 (.inr hBne))
        have hboth : B₀ ∪ W₀ ⊆ blockedSet (U_B ∪ U_W) :=
          union_subset_blockedSet_of_mutual hdisj0 hUB hUW
        have htop : PyramidVertex.top h ∈ blockedSet (U_B ∪ U_W) := by
          have : PyramidVertex.top h = ⟨h - 1 + 1, 0, by omega⟩ :=
            PyramidVertex.ext (by simp; omega) rfl
          rw [this]
          exact (mem_blockedSet_succ (by omega)).2 (.inr ⟨hboth hp₁, hboth hp₂⟩)
        have hlb := level_add_one_le_max_klaweMeasure htop
        simp only [PyramidVertex.top_level] at hlb
        have hmax : max (klaweMeasure U_B) (klaweMeasure U_W) ≤ 2 * (s - 1) - 1 :=
          max_le hUBm hUWm
        omega

/-! ## Sub-pyramid reduction to arbitrary non-source vertices -/

private def inBelow {h : ℕ} (v u : PyramidVertex h) : Prop :=
  u.level ≤ v.level ∧ v.pos ≤ u.pos ∧ u.level + u.pos ≤ v.level + v.pos

private instance instDecidableInBelow {h : ℕ} (v : PyramidVertex h) : DecidablePred (inBelow v) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Project a vertex inside `v.below` onto `pyramid v.level` (sending `v ↦ top v.level`). -/
private def subPyramidProj {h : ℕ} (v : PyramidVertex h) (u : PyramidVertex h) :
    PyramidVertex v.level :=
  if hu : inBelow v u then
    ⟨u.level, u.pos - v.pos, by unfold inBelow at hu; omega⟩
  else
    ⟨0, 0, Nat.zero_le _⟩

private theorem subPyramidProj_self {h : ℕ} (v : PyramidVertex h) :
    subPyramidProj v v = PyramidVertex.top v.level := by
  have hv : inBelow v v := ⟨le_rfl, le_rfl, le_rfl⟩
  simp only [subPyramidProj, hv, dite_true, Nat.sub_self, PyramidVertex.top]

private theorem subPyramidProj_injOn {h : ℕ} (v : PyramidVertex h) :
    Set.InjOn (subPyramidProj v) {u | inBelow v u} := by
  intro a ha b hb hab
  simp only [Set.mem_ofPred_eq] at ha hb
  simp only [subPyramidProj, ha, hb, dite_true, PyramidVertex.ext_iff] at hab
  unfold inBelow at ha hb
  exact PyramidVertex.ext hab.1 (by omega)

/-- Map a configuration supported inside `v.below` into `pyramid v.level`. -/
private def projConfig {h : ℕ} (v : PyramidVertex h) (C : BWConfig (PyramidVertex h)) :
    BWConfig (PyramidVertex v.level) :=
  ⟨C.black.image (subPyramidProj v), C.white.image (subPyramidProj v)⟩

private theorem projConfig_card_le {h : ℕ} (v : PyramidVertex h) (C : BWConfig (PyramidVertex h)) :
    (projConfig v C).card ≤ C.card :=
  Nat.add_le_add Finset.card_image_le Finset.card_image_le

private theorem image_subPyramidProj_filter_insert {h : ℕ} (v w : PyramidVertex h)
    (S : Finset (PyramidVertex h)) (hw : inBelow v w) :
    ((insert w S).filter (inBelow v)).image (subPyramidProj v) =
      insert (subPyramidProj v w) ((S.filter (inBelow v)).image (subPyramidProj v)) := by
  simp [Finset.filter_insert, hw]

private theorem image_subPyramidProj_filter_erase {h : ℕ} (v w : PyramidVertex h)
    (S : Finset (PyramidVertex h)) (hw : inBelow v w) :
    ((S.erase w).filter (inBelow v)).image (subPyramidProj v) =
      ((S.filter (inBelow v)).image (subPyramidProj v)).erase (subPyramidProj v w) := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨x, ⟨⟨hxw, hxS⟩, hxb⟩, hxy⟩ =>
    ⟨fun hy => hxw (subPyramidProj_injOn v hxb hw (hxy.trans hy)), x, ⟨hxS, hxb⟩, hxy⟩,
    fun ⟨hy, x, ⟨hxS, hxb⟩, hxy⟩ =>
      ⟨x, ⟨⟨fun hxw => hy (hxy.symm.trans (hxw ▸ rfl)), hxS⟩, hxb⟩, hxy⟩⟩

private theorem filter_inBelow_erase_of_not {h : ℕ} {v w : PyramidVertex h}
    (S : Finset (PyramidVertex h)) (hw : ¬ inBelow v w) :
    (S.erase w).filter (inBelow v) = S.filter (inBelow v) := by
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem fun hm => hw (Finset.mem_filter.1 hm).2]

/-- Project a run filtered to `inBelow v` onto `pyramid v.level`. -/
private theorem project_filtered_mTr {h s : ℕ} (v : PyramidVertex h)
    {C D : BWConfig (PyramidVertex h)} {ms : List (BWMove (PyramidVertex h))}
    (hrun : (blackWhitePebbleGame (pyramid h) s).MTr C ms D) :
    ∃ ms', (blackWhitePebbleGame (pyramid v.level) s).MTr
      (projConfig v (C.filter (inBelow v))) ms' (projConfig v (D.filter (inBelow v))) := by
  induction hrun with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ ms C₃ htr _ ih =>
    obtain ⟨ms', ih'⟩ := ih
    set F₁ := C₁.filter (inBelow v)
    set F₂ := C₂.filter (inBelow v)
    have hcardF₂ : (projConfig v F₂).card ≤ s :=
      (projConfig_card_le v F₂).trans ((C₂.card_filter_le _).trans htr.2)
    have hpred_lift : ∀ w, inBelow v w → (∀ u, (pyramid h).Adj u w → u ∈ C₁.pebbles) →
        ∀ u', (pyramid v.level).Adj u' (subPyramidProj v w) → u' ∈ (projConfig v F₁).pebbles := by
      intro w hw hpw u' hu'
      let u : PyramidVertex h := ⟨u'.level, v.pos + u'.pos, by have := u'.le; have := v.le; omega⟩
      have hu_below : inBelow v u :=
        ⟨by have := u'.le; dsimp only [u]; omega, by dsimp only [u]; omega,
          by have := u'.le; dsimp only [u]; omega⟩
      have hu_proj : subPyramidProj v u = u' := by
        simp only [subPyramidProj, hu_below, dite_true, u, Nat.add_sub_cancel_left]
      have huw : (pyramid h).Adj u w := by
        simp only [subPyramidProj, hw, dite_true, pyramid_adj] at hu'
        unfold inBelow at hw; simp only [pyramid_adj, u]; omega
      exact (Finset.mem_union.1 (hpw u huw)).elim
        (fun hm => Finset.mem_union_left _
          (hu_proj ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hm, hu_below⟩)))
        (fun hm => Finset.mem_union_right _
          (hu_proj ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hm, hu_below⟩)))
    cases htr.1 with
    | @placeBlack w hpw =>
      by_cases hwb : inBelow v w
      · have heq : (⟨insert (subPyramidProj v w) (projConfig v F₁).black,
            (projConfig v F₁).white⟩ : BWConfig (PyramidVertex v.level)) = projConfig v F₂ :=
          BWConfig.ext (image_subPyramidProj_filter_insert v w _ hwb).symm rfl
        exact ⟨.placeBlack (subPyramidProj v w) :: ms',
          .stepL ⟨heq ▸ .placeBlack (hpred_lift w hwb hpw), hcardF₂⟩ ih'⟩
      · have heq : F₂ = F₁ := by ext <;> simp [F₁, F₂, BWConfig.filter, Finset.filter_insert, hwb]
        exact ⟨ms', heq ▸ ih'⟩
    | @removeBlack w =>
      by_cases hwb : inBelow v w
      · have heq : (⟨(projConfig v F₁).black.erase (subPyramidProj v w),
            (projConfig v F₁).white⟩ : BWConfig (PyramidVertex v.level)) = projConfig v F₂ :=
          BWConfig.ext (image_subPyramidProj_filter_erase v w _ hwb).symm rfl
        exact ⟨.removeBlack (subPyramidProj v w) :: ms', .stepL ⟨heq ▸ .removeBlack, hcardF₂⟩ ih'⟩
      · have heq : F₂ = F₁ := BWConfig.ext (filter_inBelow_erase_of_not _ hwb) rfl
        exact ⟨ms', heq ▸ ih'⟩
    | @placeWhite w =>
      by_cases hwb : inBelow v w
      · have heq : (⟨(projConfig v F₁).black,
            insert (subPyramidProj v w) (projConfig v F₁).white⟩ :
              BWConfig (PyramidVertex v.level)) = projConfig v F₂ :=
          BWConfig.ext rfl (image_subPyramidProj_filter_insert v w _ hwb).symm
        exact ⟨.placeWhite (subPyramidProj v w) :: ms', .stepL ⟨heq ▸ .placeWhite, hcardF₂⟩ ih'⟩
      · have heq : F₂ = F₁ := by ext <;> simp [F₁, F₂, BWConfig.filter, Finset.filter_insert, hwb]
        exact ⟨ms', heq ▸ ih'⟩
    | @removeWhite w hpw =>
      by_cases hwb : inBelow v w
      · have heq : (⟨(projConfig v F₁).black,
            (projConfig v F₁).white.erase (subPyramidProj v w)⟩ :
              BWConfig (PyramidVertex v.level)) = projConfig v F₂ :=
          BWConfig.ext rfl (image_subPyramidProj_filter_erase v w _ hwb).symm
        exact ⟨.removeWhite (subPyramidProj v w) :: ms',
          .stepL ⟨heq ▸ .removeWhite (hpred_lift w hwb hpw), hcardF₂⟩ ih'⟩
      · have heq : F₂ = F₁ := BWConfig.ext rfl (filter_inBelow_erase_of_not _ hwb)
        exact ⟨ms', heq ▸ ih'⟩

/-- Every non-source vertex `v` of `Π_h` needs at least `(v.level + 1) / 2 + 2` pebbles in any
visiting black-white run. -/
theorem PyramidVertex.le_of_blackWhitePebblable {h s : ℕ} {v : PyramidVertex h} (hv : v.level ≠ 0)
    (hs : BlackWhitePebblable (pyramid h) s v) : (v.level + 1) / 2 + 2 ≤ s := by
  obtain ⟨ms₁, ms₂, C, h₁, hvC, h₂⟩ := hs
  obtain ⟨ms₁', h₁'⟩ := project_filtered_mTr v h₁
  obtain ⟨ms₂', h₂'⟩ := project_filtered_mTr v h₂
  have hemp : projConfig v (BWConfig.empty.filter (inBelow v)) = .empty := by
    ext <;> simp [projConfig, BWConfig.filter]
  rw [hemp] at h₁' h₂'
  have hv_in : PyramidVertex.top v.level ∈ (projConfig v (C.filter (inBelow v))).pebbles := by
    have hv_b : inBelow v v := ⟨le_rfl, le_rfl, le_rfl⟩
    rw [← subPyramidProj_self v]
    rcases Finset.mem_union.1 hvC with hvb | hvw
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hvb, hv_b⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hvw, hv_b⟩))
  exact visiting_pyramid_top_lb hv ⟨ms₁', ms₂', _, h₁', hv_in, h₂'⟩

/-- Every non-source vertex `v` of `Π_h` needs at least `v.level / 2 + 3` pebbles in any
persistent black-white run. -/
theorem PyramidVertex.le_of_persistentBlackWhitePebblable {h s : ℕ} {v : PyramidVertex h}
    (hv : v.level ≠ 0) (hs : PersistentBlackWhitePebblable (pyramid h) s v) :
    v.level / 2 + 3 ≤ s := by
  obtain ⟨ms, hms⟩ := hs
  obtain ⟨ms', hms'⟩ := project_filtered_mTr v hms
  have hemp : projConfig v (BWConfig.empty.filter (inBelow v)) = .empty := by
    ext <;> simp [projConfig, BWConfig.filter]
  have hsing : projConfig v ((⟨{v}, ∅⟩ : BWConfig (PyramidVertex h)).filter (inBelow v)) =
      ⟨{PyramidVertex.top v.level}, ∅⟩ := by
    have hv_b : inBelow v v := ⟨le_rfl, le_rfl, le_rfl⟩
    ext x
    · simp only [projConfig, BWConfig.filter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, ⟨rfl, _⟩, hx⟩ => hx.symm.trans (subPyramidProj_self v),
        fun hx => ⟨v, ⟨rfl, hv_b⟩, (subPyramidProj_self v).trans hx.symm⟩⟩
    · simp [projConfig, BWConfig.filter]
  rw [hemp, hsing] at hms'
  exact persistent_pyramid_top_lb hv ⟨ms', hms'⟩

/-! ## Exact prices and separations -/

/-- Every source of `Π_h` has visiting black-white pebbling price `1`. -/
theorem blackWhitePebblingPrice_pyramid_source {h : ℕ} (v : PyramidVertex h) (hv : v.level = 0) :
    blackWhitePebblingPrice (pyramid h) v = 1 :=
  blackWhitePebblingPrice_eq_one_of_source fun _ => pyramid_not_adj_of_level_zero hv

/-- Every source of `Π_h` has persistent black-white pebbling price `1`. -/
theorem persistentBlackWhitePebblingPrice_pyramid_source {h : ℕ} (v : PyramidVertex h)
    (hv : v.level = 0) :
    persistentBlackWhitePebblingPrice (pyramid h) v = 1 :=
  persistentBlackWhitePebblingPrice_eq_one_of_source fun _ => pyramid_not_adj_of_level_zero hv

/-- **Klawe's theorem (visiting form, arbitrary vertex).** Every non-source vertex `v` of `Π_h`
has visiting black-white pebbling price `(v.level + 1) / 2 + 2`. -/
theorem blackWhitePebblingPrice_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    blackWhitePebblingPrice (pyramid h) v = (v.level + 1) / 2 + 2 :=
  blackWhitePebblingPrice_eq (blackWhitePebblable_pyramid v hv)
    fun _ => PyramidVertex.le_of_blackWhitePebblable hv

/-- **Klawe's theorem (persistent form, arbitrary vertex).** Every non-source vertex `v` of `Π_h`
has persistent black-white pebbling price `v.level / 2 + 3`. -/
theorem persistentBlackWhitePebblingPrice_pyramid {h : ℕ} (v : PyramidVertex h) (hv : v.level ≠ 0) :
    persistentBlackWhitePebblingPrice (pyramid h) v = v.level / 2 + 3 :=
  persistentBlackWhitePebblingPrice_eq (persistentBlackWhitePebblable_pyramid v hv)
    fun _ => PyramidVertex.le_of_persistentBlackWhitePebblable hv

/-- **Klawe's theorem (visiting form).** The pyramid `Π_h` of height `h ≥ 1` has visiting
black-white pebbling price `(h + 1) / 2 + 2`. -/
theorem blackWhitePebblingPrice_pyramid_top {h : ℕ} (hh : h ≠ 0) :
    blackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) = (h + 1) / 2 + 2 :=
  blackWhitePebblingPrice_pyramid _ hh

/-- **Klawe's theorem (persistent form).** The pyramid `Π_h` of height `h ≥ 1` has persistent
black-white pebbling price `h / 2 + 3`. -/
theorem persistentBlackWhitePebblingPrice_pyramid_top {h : ℕ} (hh : h ≠ 0) :
    persistentBlackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) = h / 2 + 3 :=
  persistentBlackWhitePebblingPrice_pyramid _ hh

/-- On every pyramid of positive even height `2 * (m + 1)`, the persistent black-white pebbling
price strictly exceeds the visiting price by `1`. -/
theorem persistentBlackWhitePebblingPrice_pyramid_top_eq_add_one (m : ℕ) :
    persistentBlackWhitePebblingPrice (pyramid (2 * (m + 1)))
        (PyramidVertex.top (2 * (m + 1))) =
      blackWhitePebblingPrice (pyramid (2 * (m + 1)))
        (PyramidVertex.top (2 * (m + 1))) + 1 := by
  rw [persistentBlackWhitePebblingPrice_pyramid_top (by omega),
    blackWhitePebblingPrice_pyramid_top (by omega)]
  omega

/-- **Black vs. black-white separation on pyramids (visiting form).** For every `h ≥ 1`, twice the
visiting black-white price of `Π_h` exceeds Cook's black pebbling price by at most `3`. -/
theorem two_mul_blackWhitePebblingPrice_pyramid_top_le {h : ℕ} (hh : h ≠ 0) :
    2 * blackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) ≤
      blackPebblingPrice (pyramid h) (PyramidVertex.top h) + 3 := by
  rw [blackWhitePebblingPrice_pyramid_top hh, blackPebblingPrice_pyramid_top hh]
  omega

/-- **Black vs. black-white separation on pyramids (persistent form).** For every `h ≥ 1`, twice
the persistent black-white price of `Π_h` exceeds Cook's black pebbling price by at most `4`. -/
theorem two_mul_persistentBlackWhitePebblingPrice_pyramid_top_le {h : ℕ} (hh : h ≠ 0) :
    2 * persistentBlackWhitePebblingPrice (pyramid h) (PyramidVertex.top h) ≤
      blackPebblingPrice (pyramid h) (PyramidVertex.top h) + 4 := by
  rw [persistentBlackWhitePebblingPrice_pyramid_top hh, blackPebblingPrice_pyramid_top hh]
  omega

end Cslib.Pebbling
