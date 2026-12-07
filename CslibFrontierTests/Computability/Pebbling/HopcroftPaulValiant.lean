/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Pebbling.HopcroftPaulValiant
public import CslibFrontier.Computability.Pebbling.Pyramid

/-!
# Tests for Hopcroft–Paul–Valiant universal black-pebbling upper bound

Concrete threshold evaluations of `hpvEdgeBound` and finite-DAG client witnesses (`n = 1`,
parametric `Path_N` at `N = 20, 300, 5000`, `DAG_40` with fan-in 2, reverse binary tree
`revTree15`, and `pyramid 5`).
-/

public section

namespace CslibFrontierTests.Computability.Pebbling.HopcroftPaulValiant

open Cslib.Pebbling

/-! ## Concrete `hpvEdgeBound` evaluations across thresholds -/

example : hpvEdgeBound 14 0 = 1 := by simp

example : hpvEdgeBound 14 255 = 256 := by simp

example : hpvEdgeBound 14 256 = 448 := by
  rw [hpvEdgeBound_of_le (by omega)]
  have hlog : Real.logb 2 ((256 : ℕ) : ℝ) = 8 := by
    rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hlog, show ((14 : ℕ) : ℝ) * ((256 : ℕ) : ℝ) / 8 = ((448 : ℕ) : ℝ) by norm_num,
    Nat.floor_natCast]

example : hpvEdgeBound 14 2048 = 2606 := by
  rw [hpvEdgeBound_of_le (by omega)]
  have hlog : Real.logb 2 ((2048 : ℕ) : ℝ) = 11 := by
    rw [show ((2048 : ℕ) : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hlog, Nat.floor_eq_iff (by positivity)]
  constructor <;> norm_num

/-! ## `n = 1` base-case witness -/

private lemma wf_bot_fin1 : WellFounded (⊥ : Digraph (Fin 1)).Adj :=
  ⟨fun x => Acc.intro x fun _ h => False.elim h⟩

example : BlackPebblable (⊥ : Digraph (Fin 1)) 1 0 := by
  have hm : ({p : Fin 1 × Fin 1 | (⊥ : Digraph (Fin 1)).Adj p.1 p.2} : Set _).ncard = 0 := by
    rw [Set.ncard_eq_zero]
    ext ⟨u, v⟩
    simp
  have h := blackPebblable_hopcroftPaulValiant_edges wf_bot_fin1
    (d := 2) (fun _ => by simp) (0 : Fin 1)
  rwa [hm, hpvEdgeBound_of_lt (by omega)] at h

/-! ## Parametric `Path_N` witnesses (`N = 20, 300, 5000`) -/

private def pathN (N : ℕ) : Digraph (Fin N) where
  Adj u v := u.val + 1 = v.val

private instance (N : ℕ) : DecidableRel (pathN N).Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val))

private lemma wf_pathN (N : ℕ) : WellFounded (pathN N).Adj :=
  Subrelation.wf (fun {u v} (h : u.val + 1 = v.val) => Fin.lt_def.2 (by omega))
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private lemma pathN_indeg_le_one {N : ℕ} (v : Fin N) :
    {u | (pathN N).Adj u v}.ncard ≤ 1 := by
  have hsub : {u : Fin N | (pathN N).Adj u v} ⊆
      ({⟨v.val - 1, by omega⟩} : Finset (Fin N)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_singleton, Set.mem_ofPred_eq] at hu ⊢
    change u.val + 1 = v.val at hu
    exact Fin.ext (by dsimp; omega)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; simp)

private lemma pathN_edgeCount (N : ℕ) (hN : 1 ≤ N) :
    ({p : Fin N × Fin N | (pathN N).Adj p.1 p.2} : Set _).ncard = N - 1 := by
  have hset : ({p : Fin N × Fin N | (pathN N).Adj p.1 p.2} : Set _) =
      ((Finset.univ.filter fun p : Fin N × Fin N => (pathN N).Adj p.1 p.2) :
        Finset (Fin N × Fin N)) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hset, Set.ncard_coe_finset]
  symm
  rw [← Finset.card_fin (N - 1)]
  refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)) ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (fun p : Fin N × Fin N => p.1.val) h)
  · intro p hp
    rcases p with ⟨u, v⟩
    rw [Finset.mem_filter] at hp
    have hadj : u.val + 1 = v.val := hp.2
    refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext hadj)

private lemma pathN_pebble_walk (N : ℕ) :
    ∀ k (hk : k < N), ∃ ms, (blackPebbleGame (pathN N) 2).MTr ∅ ms {⟨k, hk⟩}
  | 0, hk => by
    refine ⟨[.place ⟨0, hk⟩], .stepL ⟨.place fun u hu => ?_, by simp⟩ .refl⟩
    exfalso
    exact absurd hu (by simp [pathN])
  | k + 1, hk => by
    obtain ⟨ms, hms⟩ := pathN_pebble_walk N k (by omega)
    let vk : Fin N := ⟨k, by omega⟩
    let vk1 : Fin N := ⟨k + 1, hk⟩
    have hplace : BlackStep (pathN N) {vk} (.place vk1) {vk1, vk} :=
      .place fun u hu => by
        simp only [Finset.mem_singleton]
        have hu' : u.val + 1 = k + 1 := hu
        exact Fin.ext (by dsimp [vk]; omega)
    have hrem : BlackStep (pathN N) {vk1, vk} (.remove vk) {vk1} := by
      have her : ({vk1, vk} : Finset (Fin N)).erase vk = {vk1} := by
        have hne : vk ≠ vk1 := fun h => by
          have := congrArg Fin.val h
          dsimp [vk, vk1] at this
          omega
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, h⟩ => h.elim id (fun h' => absurd h' hx), fun h => ⟨h ▸ hne.symm, Or.inl h⟩⟩
      exact her ▸ .remove
    have htail : (blackPebbleGame (pathN N) 2).MTr {vk} [.place vk1, .remove vk] {vk1} :=
      .stepL ⟨hplace, Finset.card_le_two⟩ (.stepL ⟨hrem, by simp⟩ .refl)
    exact ⟨ms ++ [.place vk1, .remove vk], Cslib.LTS.MTr.comp _ hms htail⟩

example : blackPebblingPrice (pathN 20) ⟨19, by omega⟩ ≤ 2 :=
  blackPebblingPrice_le ⟨(pathN_pebble_walk 20 19 (by omega)).choose, {⟨19, by omega⟩},
    (pathN_pebble_walk 20 19 (by omega)).choose_spec, Finset.mem_singleton_self _⟩

example : BlackPebblable (pathN 20) 20 ⟨19, by omega⟩ := by
  have h := blackPebblable_hopcroftPaulValiant_edges (wf_pathN 20) pathN_indeg_le_one ⟨19, by omega⟩
  rwa [pathN_edgeCount 20 (by omega), hpvEdgeBound_of_lt (by omega)] at h

example : BlackPebblable (pathN 300) ⌊(12 : ℝ) * 299 / Real.logb 2 299⌋₊ ⟨299, by omega⟩ := by
  have h := blackPebblable_hopcroftPaulValiant_edges (wf_pathN 300)
    (fun v => pathN_indeg_le_one v) ⟨299, by omega⟩
  rw [pathN_edgeCount 300 (by omega), hpvEdgeBound_of_le (by omega)] at h
  simpa using h

example : (blackPebblingPrice (pathN 5000) ⟨4999, by omega⟩ : ℝ) ≤
    28 * 5000 / Real.logb 2 5000 := by
  have h := blackPebblingPrice_hopcroftPaulValiant_fanInTwo (wf_pathN 5000)
    (fun v => (pathN_indeg_le_one v).trans (by decide))
    (by norm_num : 2 ≤ Fintype.card (Fin 5000)) ⟨4999, by omega⟩
  simpa [Fintype.card_fin] using h

/-! ## Concrete fan-in-2 witnesses (`dag40`, `revTree15`, `pyramid 5`) -/

private def dag40 : Digraph (Fin 40) where
  Adj u v := u.val + 1 = v.val ∨ u.val + 2 = v.val

private instance : DecidableRel dag40.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val ∨ u.val + 2 = v.val))

private lemma wf_dag40 : WellFounded dag40.Adj :=
  Subrelation.wf
    (fun {u v} (h : u.val + 1 = v.val ∨ u.val + 2 = v.val) => by
      rcases h with h | h <;> exact Fin.lt_def.2 (by omega))
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private lemma dag40_indeg_le_two (v : Fin 40) : {u | dag40.Adj u v}.ncard ≤ 2 := by
  have hsub : {u : Fin 40 | dag40.Adj u v} ⊆
      ({⟨v.val - 1, by omega⟩, ⟨v.val - 2, by omega⟩} : Finset (Fin 40)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq] at hu ⊢
    rcases (show u.val + 1 = v.val ∨ u.val + 2 = v.val from hu) with hu | hu
    · exact Or.inl (Fin.ext (by dsimp; omega))
    · exact Or.inr (Fin.ext (by dsimp; omega))
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)

example : (blackPebblingPrice dag40 ⟨39, by omega⟩ : ℝ) ≤ 28 * 40 / Real.logb 2 40 := by
  have h := blackPebblingPrice_hopcroftPaulValiant_fanInTwo wf_dag40 dag40_indeg_le_two
    (by norm_num : 2 ≤ Fintype.card (Fin 40)) ⟨39, by omega⟩
  simpa [Fintype.card_fin] using h

private def revTree15 : Digraph (Fin 15) where
  Adj u v := u.val = 2 * v.val + 1 ∨ u.val = 2 * v.val + 2

private instance : DecidableRel revTree15.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val = 2 * v.val + 1 ∨ u.val = 2 * v.val + 2))

private lemma wf_revTree15 : WellFounded revTree15.Adj :=
  Subrelation.wf
    (fun {u v} (h : u.val = 2 * v.val + 1 ∨ u.val = 2 * v.val + 2) => by
      rcases h with h | h <;> exact show 14 - u.val < 14 - v.val by omega)
    (InvImage.wf (fun x : Fin 15 => 14 - x.val) Nat.lt_wfRel.wf)

private lemma revTree15_indeg_le_two (v : Fin 15) : {u | revTree15.Adj u v}.ncard ≤ 2 := by
  have hsub : {u : Fin 15 | revTree15.Adj u v} ⊆
      ({⟨min 14 (2 * v.val + 1), by omega⟩, ⟨min 14 (2 * v.val + 2), by omega⟩} :
        Finset (Fin 15)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq] at hu ⊢
    rcases (show u.val = 2 * v.val + 1 ∨ u.val = 2 * v.val + 2 from hu) with hu | hu
    · exact Or.inl (Fin.ext (by dsimp; omega))
    · exact Or.inr (Fin.ext (by dsimp; omega))
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)

example : (blackPebblingPrice revTree15 0 : ℝ) ≤ 28 * 15 / Real.logb 2 15 := by
  have h := blackPebblingPrice_hopcroftPaulValiant_fanInTwo wf_revTree15 revTree15_indeg_le_two
    (by norm_num : 2 ≤ Fintype.card (Fin 15)) 0
  simpa [Fintype.card_fin] using h

example : BlackPebblable revTree15 15 0 := by
  have hset : ({p : Fin 15 × Fin 15 | revTree15.Adj p.1 p.2} : Set _) =
      ((Finset.univ.filter fun p : Fin 15 × Fin 15 => revTree15.Adj p.1 p.2) :
        Finset (Fin 15 × Fin 15)) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hm : ({p : Fin 15 × Fin 15 | revTree15.Adj p.1 p.2} : Set _).ncard = 14 := by
    rw [hset, Set.ncard_coe_finset]
    decide
  have h := blackPebblable_hopcroftPaulValiant_edges wf_revTree15 revTree15_indeg_le_two 0
  rwa [hm, hpvEdgeBound_of_lt (by omega)] at h

/-- `pyramid 5` has exact black pebbling price `7`, satisfying the HPV fan-in-2 upper bound. -/
theorem pyramid5_price_witness :
    blackPebblingPrice (pyramid 5) (PyramidVertex.top 5) = 7 ∧
      (blackPebblingPrice (pyramid 5) (PyramidVertex.top 5) : ℝ) ≤
        28 * 21 / Real.logb 2 21 := by
  have h7 : blackPebblingPrice (pyramid 5) (PyramidVertex.top 5) = 7 :=
    blackPebblingPrice_pyramid_top (by decide)
  refine ⟨h7, ?_⟩
  rw [h7]
  have hlog_pos : 0 < Real.logb 2 21 := Real.logb_pos one_lt_two (by norm_num)
  have hlog_lt : Real.logb 2 21 < 5 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  rw [le_div_iff₀ hlog_pos]
  push_cast
  nlinarith

end CslibFrontierTests.Computability.Pebbling.HopcroftPaulValiant
