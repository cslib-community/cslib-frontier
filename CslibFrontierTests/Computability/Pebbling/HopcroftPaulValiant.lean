/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
module

-- upstream: local-only (tests)
import CslibFrontier.Computability.Pebbling.HopcroftPaulValiant
import CslibFrontier.Computability.Pebbling.Basic
import CslibFrontier.Computability.Pebbling.Pyramid

/-!
# Tests for Hopcroft–Paul–Valiant universal black-pebbling upper bound
-/

set_option linter.privateModule false

namespace Cslib.Pebbling.Tests.HopcroftPaulValiant

open Cslib.Pebbling

/-! ## Concrete `hpvEdgeBound` evaluations across thresholds -/

example : hpvEdgeBound 14 0 = 1 := by simp

example : hpvEdgeBound 14 19 = 20 := by simp

example : hpvEdgeBound 14 30 = 31 := by simp

example : hpvEdgeBound 14 77 = 78 := by simp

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

example : (blackPebbleGame (⊥ : Digraph (Fin 1)) 1).MTr ∅ [.place 0] {0} :=
  .stepL ⟨.place fun _ h => False.elim h, by decide⟩ .refl

example : blackPebblingPrice (⊥ : Digraph (Fin 1)) 0 = 1 :=
  blackPebblingPrice_eq_one_of_source fun _ h => False.elim h

example : BlackPebblable (⊥ : Digraph (Fin 1)) 1 0 := by
  have hm : ({p : Fin 1 × Fin 1 | (⊥ : Digraph (Fin 1)).Adj p.1 p.2} : Set _).ncard = 0 := by
    rw [Set.ncard_eq_zero]
    ext ⟨u, v⟩
    simp
  have h := blackPebblable_hopcroftPaulValiant_edges wf_bot_fin1
    (d := 2) (fun v => by simp) (0 : Fin 1)
  rwa [hm, hpvEdgeBound_of_lt (by omega)] at h

/-! ## Concrete `Path_20` witness: explicit 2-pebble no-sliding walk vs HPV bound -/

private def path20 : Digraph (Fin 20) where
  Adj u v := u.val + 1 = v.val

private instance : DecidableRel path20.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val + 1 = v.val))

private lemma wf_path20 : WellFounded path20.Adj :=
  Subrelation.wf (fun {u v} (h : u.val + 1 = v.val) => Fin.lt_def.2 (by omega))
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private lemma path20_indeg_le_one (v : Fin 20) : {u | path20.Adj u v}.ncard ≤ 1 := by
  have hsub : {u : Fin 20 | path20.Adj u v} ⊆ ({⟨v.val - 1, by omega⟩} : Finset (Fin 20)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_singleton, Set.mem_ofPred_eq] at hu ⊢
    change u.val + 1 = v.val at hu
    exact Fin.ext (by dsimp; omega)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset]; simp)

private lemma path20_edgeCount :
    ({p : Fin 20 × Fin 20 | path20.Adj p.1 p.2} : Set _).ncard = 19 := by
  have hset : ({p : Fin 20 × Fin 20 | path20.Adj p.1 p.2} : Set _) =
      ((Finset.univ.filter fun p : Fin 20 × Fin 20 => path20.Adj p.1 p.2) :
        Finset (Fin 20 × Fin 20)) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hset, Set.ncard_coe_finset]
  symm
  rw [← Finset.card_fin 19]
  refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)) ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (fun p : Fin 20 × Fin 20 => p.1.val) h)
  · intro p hp
    rcases p with ⟨u, v⟩
    rw [Finset.mem_filter] at hp
    have hadj : u.val + 1 = v.val := hp.2
    refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext hadj)

private lemma path20_pebble_walk :
    ∀ k (hk : k < 20), ∃ ms, (blackPebbleGame path20 2).MTr ∅ ms {⟨k, hk⟩}
  | 0, hk => by
    refine ⟨[.place ⟨0, hk⟩], .stepL ⟨.place fun u hu => ?_, by simp⟩ .refl⟩
    exfalso
    exact absurd hu (by simp [path20])
  | k + 1, hk => by
    obtain ⟨ms, hms⟩ := path20_pebble_walk k (by omega)
    let vk : Fin 20 := ⟨k, by omega⟩
    let vk1 : Fin 20 := ⟨k + 1, hk⟩
    have hplace : BlackStep path20 {vk} (.place vk1) {vk1, vk} :=
      .place fun u hu => by
        simp only [Finset.mem_singleton]
        have hu' : u.val + 1 = k + 1 := hu
        exact Fin.ext (by dsimp [vk]; omega)
    have hcard_ins : ({vk1, vk} : Finset (Fin 20)).card ≤ 2 := Finset.card_le_two
    have hrem : BlackStep path20 {vk1, vk} (.remove vk) {vk1} := by
      have her : ({vk1, vk} : Finset (Fin 20)).erase vk = {vk1} := by
        have hne : vk ≠ vk1 := fun h => by
          have := congrArg Fin.val h
          dsimp [vk, vk1] at this
          omega
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact absurd rfl hx
        · rintro rfl
          exact ⟨hne.symm, Or.inl rfl⟩
      exact her ▸ .remove
    have htail : (blackPebbleGame path20 2).MTr {vk} [.place vk1, .remove vk] {vk1} :=
      .stepL ⟨hplace, hcard_ins⟩ (.stepL ⟨hrem, by simp⟩ .refl)
    exact ⟨ms ++ [.place vk1, .remove vk], LTS.MTr.comp _ hms htail⟩

example : blackPebblingPrice path20 ⟨19, by omega⟩ ≤ 2 :=
  blackPebblingPrice_le ⟨(path20_pebble_walk 19 (by omega)).choose, {⟨19, by omega⟩},
    (path20_pebble_walk 19 (by omega)).choose_spec, Finset.mem_singleton_self _⟩

example : (blackPebblingPrice path20 ⟨19, by omega⟩ : ℝ) ≤ 12 * 20 / Real.logb 2 20 := by
  have h := blackPebblingPrice_hopcroftPaulValiant wf_path20 (d := 1) (by omega)
    path20_indeg_le_one (by norm_num : 2 ≤ Fintype.card (Fin 20)) ⟨19, by omega⟩
  norm_num [Fintype.card_fin] at h ⊢
  exact h

example : BlackPebblable path20 20 ⟨19, by omega⟩ := by
  have h := blackPebblable_hopcroftPaulValiant_edges wf_path20 path20_indeg_le_one ⟨19, by omega⟩
  rwa [path20_edgeCount, hpvEdgeBound_of_lt (by omega)] at h

/-! ## Concrete `DAG_40_d2` witness (`n = 40`, `m = 77`, `d = 2`) + prefix split `k* = 20` -/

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

private lemma dag40_edgeCount :
    ({p : Fin 40 × Fin 40 | dag40.Adj p.1 p.2} : Set _).ncard = 77 := by
  have hset : ({p : Fin 40 × Fin 40 | dag40.Adj p.1 p.2} : Set _) =
      ((Finset.univ.filter fun p : Fin 40 × Fin 40 => dag40.Adj p.1 p.2) :
        Finset (Fin 40 × Fin 40)) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hset, Set.ncard_coe_finset]
  symm
  have hsum : (Finset.univ : Finset (Fin 39 ⊕ Fin 38)).card = 77 := by decide
  rw [← hsum]
  refine Finset.card_bij (fun s _ => match s with
      | .inl i => (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      | .inr j => (⟨j.val, by omega⟩, ⟨j.val + 2, by omega⟩)) ?_ ?_ ?_
  · rintro (i | j) _
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl rfl⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr rfl⟩
  · rintro (i₁ | j₁) _ (i₂ | j₂) _ h
    · exact congrArg Sum.inl (Fin.ext (congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h))
    · exfalso
      have h1 := congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h
      have h2 := congrArg (fun p : Fin 40 × Fin 40 => p.2.val) h
      dsimp at h1 h2
      omega
    · exfalso
      have h1 := congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h
      have h2 := congrArg (fun p : Fin 40 × Fin 40 => p.2.val) h
      dsimp at h1 h2
      omega
    · exact congrArg Sum.inr (Fin.ext (congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h))
  · intro p hp
    rcases p with ⟨u, v⟩
    rw [Finset.mem_filter] at hp
    rcases (show u.val + 1 = v.val ∨ u.val + 2 = v.val from hp.2) with h1 | h2
    · refine ⟨.inl ⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext h1)
    · refine ⟨.inr ⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext h2)

example : (blackPebblingPrice dag40 ⟨39, by omega⟩ : ℝ) ≤ 28 * 40 / Real.logb 2 40 := by
  have h := blackPebblingPrice_hopcroftPaulValiant_fanInTwo wf_dag40 dag40_indeg_le_two
    (by norm_num : 2 ≤ Fintype.card (Fin 40)) ⟨39, by omega⟩
  simpa [Fintype.card_fin] using h

example : BlackPebblable dag40 78 ⟨39, by omega⟩ := by
  have h := blackPebblable_hopcroftPaulValiant_edges wf_dag40 dag40_indeg_le_two ⟨39, by omega⟩
  rwa [dag40_edgeCount, hpvEdgeBound_of_lt (by omega)] at h

example :
    (Finset.univ.filter fun p : Fin 40 × Fin 40 =>
      dag40.Adj p.1 p.2 ∧ p.1.val < 20 ∧ p.2.val < 20).card = 37 ∧
    (Finset.univ.filter fun u : Fin 40 =>
      u.val < 20 ∧ ∃ v : Fin 40, 20 ≤ v.val ∧ dag40.Adj u v).card = 2 := by
  constructor
  · symm
    have hsum : (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card = 37 := by decide
    rw [← hsum]
    refine Finset.card_bij (fun s _ => match s with
        | .inl i => (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
        | .inr j => (⟨j.val, by omega⟩, ⟨j.val + 2, by omega⟩)) ?_ ?_ ?_
    · rintro (i | j) _ <;> rw [Finset.mem_filter]
      · exact ⟨Finset.mem_univ _, Or.inl rfl, by dsimp; omega, by dsimp; omega⟩
      · exact ⟨Finset.mem_univ _, Or.inr rfl, by dsimp; omega, by dsimp; omega⟩
    · rintro (i₁ | j₁) _ (i₂ | j₂) _ h
      · exact congrArg Sum.inl (Fin.ext (congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h))
      · exfalso
        have h1 := congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h
        have h2 := congrArg (fun p : Fin 40 × Fin 40 => p.2.val) h
        dsimp at h1 h2
        omega
      · exfalso
        have h1 := congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h
        have h2 := congrArg (fun p : Fin 40 × Fin 40 => p.2.val) h
        dsimp at h1 h2
        omega
      · exact congrArg Sum.inr (Fin.ext (congrArg (fun p : Fin 40 × Fin 40 => p.1.val) h))
    · intro p hp
      rcases p with ⟨u, v⟩
      rw [Finset.mem_filter] at hp
      dsimp only at hp
      rcases hp.2 with ⟨h1 | h2, _, hv⟩
      · refine ⟨.inl ⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext h1)
      · refine ⟨.inr ⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        exact Prod.ext (Fin.ext rfl) (Fin.ext h2)
  · have hset : (Finset.univ.filter fun u : Fin 40 =>
        u.val < 20 ∧ ∃ v : Fin 40, 20 ≤ v.val ∧ dag40.Adj u v) =
        ({⟨18, by omega⟩, ⟨19, by omega⟩} : Finset (Fin 40)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hu, ⟨v, hv, h⟩⟩
        change u.val + 1 = v.val ∨ u.val + 2 = v.val at h
        rcases h with h1 | h2
        · exact Or.inr (Fin.ext (by dsimp; omega))
        · rcases (show u.val = 18 ∨ u.val = 19 by omega) with h | h
          · exact Or.inl (Fin.ext (by dsimp; omega))
          · exact Or.inr (Fin.ext (by dsimp; omega))
      · rintro (rfl | rfl)
        · exact ⟨by dsimp; omega, ⟨⟨20, by omega⟩, by dsimp; omega, Or.inr rfl⟩⟩
        · exact ⟨by dsimp; omega, ⟨⟨20, by omega⟩, by dsimp; omega, Or.inl rfl⟩⟩
    rw [hset]
    decide

/-! ## Reverse binary tree `revTree15` (`n = 15`, `d = 2`, non-standard topological order) -/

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

/-! ## `Pyramid_5` witnesses (`pyramid 5` price `7` + explicit 21-vertex pyramid prefix split) -/

example : blackPebblingPrice (pyramid 5) (PyramidVertex.top 5) = 7 :=
  blackPebblingPrice_pyramid_top (by decide)

example : (blackPebblingPrice (pyramid 5) (PyramidVertex.top 5) : ℝ) ≤
    28 * 21 / Real.logb 2 21 := by
  rw [blackPebblingPrice_pyramid_top (by decide)]
  have hlog_pos : 0 < Real.logb 2 21 := Real.logb_pos one_lt_two (by norm_num)
  have hlog_lt : Real.logb 2 21 < 5 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  rw [le_div_iff₀ hlog_pos]
  push_cast
  nlinarith

private def pyr5Edge (u v : ℕ) : Bool :=
  (6 ≤ v && v < 11 && (u + 6 == v || u + 5 == v)) ||
  (11 ≤ v && v < 15 && (u + 5 == v || u + 4 == v)) ||
  (15 ≤ v && v < 18 && (u + 4 == v || u + 3 == v)) ||
  (18 ≤ v && v < 20 && (u + 3 == v || u + 2 == v)) ||
  (v == 20 && (u == 18 || u == 19))

private def pyramid5 : Digraph (Fin 21) where
  Adj u v := pyr5Edge u.val v.val = true

private instance : DecidableRel pyramid5.Adj := fun u v =>
  inferInstanceAs (Decidable (pyr5Edge u.val v.val = true))

private lemma wf_pyramid5 : WellFounded pyramid5.Adj :=
  Subrelation.wf
    (fun {u v} (h : pyr5Edge u.val v.val = true) => by
      simp only [pyr5Edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact Fin.lt_def.2 (by omega))
    (InvImage.wf Fin.val Nat.lt_wfRel.wf)

private lemma pyramid5_indeg_le_two (v : Fin 21) : {u | pyramid5.Adj u v}.ncard ≤ 2 := by
  let a : Fin 21 :=
    if 18 ≤ v.val then if v.val = 20 then ⟨18, by omega⟩ else ⟨v.val - 3, by omega⟩
    else if 15 ≤ v.val then ⟨v.val - 4, by omega⟩
    else if 11 ≤ v.val then ⟨v.val - 5, by omega⟩
    else ⟨v.val - 6, by omega⟩
  let b : Fin 21 :=
    if 18 ≤ v.val then if v.val = 20 then ⟨19, by omega⟩ else ⟨v.val - 2, by omega⟩
    else if 15 ≤ v.val then ⟨v.val - 3, by omega⟩
    else if 11 ≤ v.val then ⟨v.val - 4, by omega⟩
    else ⟨v.val - 5, by omega⟩
  have hsub : {u : Fin 21 | pyramid5.Adj u v} ⊆ ({a, b} : Finset (Fin 21)) := by
    intro u hu
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq] at hu ⊢
    change pyr5Edge u.val v.val = true at hu
    simp only [pyr5Edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hu
    dsimp [a, b]
    split_ifs <;> rcases hu with (((⟨⟨_, _⟩, h | h⟩ | ⟨⟨_, _⟩, h | h⟩) | ⟨⟨_, _⟩, h | h⟩) |
      ⟨⟨_, _⟩, h | h⟩) | ⟨_, h | h⟩
    all_goals first
      | exact Or.inl (Fin.ext (by dsimp; omega))
      | exact Or.inr (Fin.ext (by dsimp; omega))
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (by rw [Set.ncard_coe_finset]; exact Finset.card_le_two)

example : BlackPebblable pyramid5 31 ⟨20, by omega⟩ := by
  have hset : ({p : Fin 21 × Fin 21 | pyramid5.Adj p.1 p.2} : Set _) =
      ((Finset.univ.filter fun p : Fin 21 × Fin 21 => pyramid5.Adj p.1 p.2) :
        Finset (Fin 21 × Fin 21)) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hm : ({p : Fin 21 × Fin 21 | pyramid5.Adj p.1 p.2} : Set _).ncard = 30 := by
    rw [hset, Set.ncard_coe_finset]
    decide
  have h := blackPebblable_hopcroftPaulValiant_edges
    wf_pyramid5 pyramid5_indeg_le_two ⟨20, by omega⟩
  rwa [hm, hpvEdgeBound_of_lt (by omega)] at h

example : (blackPebblingPrice pyramid5 ⟨20, by omega⟩ : ℝ) ≤ 28 * 21 / Real.logb 2 21 := by
  have h := blackPebblingPrice_hopcroftPaulValiant_fanInTwo wf_pyramid5 pyramid5_indeg_le_two
    (by norm_num : 2 ≤ Fintype.card (Fin 21)) ⟨20, by omega⟩
  simpa [Fintype.card_fin] using h

example :
    (Finset.univ.filter fun p : Fin 21 × Fin 21 =>
      pyramid5.Adj p.1 p.2 ∧ p.1.val < 13 ∧ p.2.val < 13).card = 14 ∧
    (Finset.univ.filter fun p : Fin 21 × Fin 21 =>
      pyramid5.Adj p.1 p.2 ∧ 13 ≤ p.1.val ∧ 13 ≤ p.2.val).card = 9 ∧
    (Finset.univ.filter fun u : Fin 21 =>
      u.val < 13 ∧ ∃ v : Fin 21, 13 ≤ v.val ∧ pyramid5.Adj u v).card = 5 := by
  decide

/-! ## Parametric `Path_N` asymptotic witnesses (`N = 300`, `N = 5000`) -/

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

/-! ## `#print axioms` checks for every public declaration -/

/--
info: 'Cslib.Pebbling.hpvEdgeBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.hpvEdgeBound

/--
info: 'Cslib.Pebbling.hpvEdgeBound_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.hpvEdgeBound_of_lt

/--
info: 'Cslib.Pebbling.hpvEdgeBound_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.hpvEdgeBound_of_le

/--
info: 'Cslib.Pebbling.hpvEdgeBound_le_mul_div_logb' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.hpvEdgeBound_le_mul_div_logb

/--
info: 'Cslib.Pebbling.blackPebblable_hopcroftPaulValiant_edges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.blackPebblable_hopcroftPaulValiant_edges

/--
info: 'Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant

/--
info: 'Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant_fanInTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant_fanInTwo

end Cslib.Pebbling.Tests.HopcroftPaulValiant
