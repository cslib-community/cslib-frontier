/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Ring

/-!
# AFK22 Unconditional Expected-Run Bound (`E[runs] ≤ ks.prod`)

Proves the unconditional expected-run bound `E[runs] ≤ ks.prod` for the recursive
without-replacement multi-round tree-finder `treeExtract` from
`CslibFrontier/Crypto/Protocols/TreeSpecialSound/Extractor.lean` (step toward #12979), both in
extended nonnegatives (`treeExtract_expected_runs_ennreal_le`) and as a summable real expectation
(`treeExtract_expected_runs_le`).

The key single-round step couples `treeExtract` to `detExtract` via
`treeExtract_round_map_eq_detExtract`, expresses the deterministic run count as a sum over queried
positions (`detExtract_cost_eq_sum_queried`), and bounds the uniform-order query probability of
every challenge `c` by `k / |C|` via swap double counting (`card_filter_detQueriedPos_le`,
`detQueriedPos_prob_le`).

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.detQueriedPos`: exact position-query indicator for
  `detExtract`.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.detExtract_cost_eq_sum_queried`,
  `.detExtract_expected_runs_ennreal_le`: exact call-cost formula and single-round expected-run
  bound for `detExtract (k' + 1)`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.card_filter_detQueriedPos_le`,
  `.detQueriedPos_prob_le`: uniform-permutation swap double-counting bound `≤ k / |C|` on the
  probability that a fixed challenge `c` is queried.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_runs_summable`,
  `.treeExtract_expected_runs_ennreal_le`, `.treeExtract_expected_runs_le`: summability and
  unconditional expected-run bound `E[runs] ≤ ks.prod` in `ℝ≥0∞` and `ℝ`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat–Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], TCC 2022, LNCS 13747 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ## 1. Position-Query Indicator and Exact Cost Formula -/

/-- Exact position-query indicator for `detExtract`: position `0` is always queried, and position
`i > 0` is queried iff position `0` succeeded and strictly fewer than `k` positions strictly before
`i` succeeded. -/
@[expose] def detQueriedPos {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k : ℕ) (π : Fin (Fintype.card C) ≃ C)
    (i : Fin (Fintype.card C)) : Bool :=
  (i.val == 0) ||
    ((ω (π ⟨0, Fintype.card_pos⟩)).1 &&
      decide ((Finset.univ.filter fun j : Fin (Fintype.card C) =>
        j < i ∧ (ω (π j)).1 = true).card < k))

private theorem filter_lt_succ_eq {C : Type} [Fintype C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C)
    (pos : ℕ) (hLtN : pos < Fintype.card C) :
    (Finset.univ.filter fun j : Fin (Fintype.card C) =>
      j.val < pos + 1 ∧ (ω (π j)).1 = true) =
      if (ω (π ⟨pos, hLtN⟩)).1 = true then
        insert ⟨pos, hLtN⟩ (Finset.univ.filter fun j : Fin (Fintype.card C) =>
          j.val < pos ∧ (ω (π j)).1 = true)
      else
        Finset.univ.filter fun j : Fin (Fintype.card C) =>
          j.val < pos ∧ (ω (π j)).1 = true := by
  ext j
  split_ifs with hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
    exact ⟨fun ⟨h, hT⟩ => h.elim (fun hlt => Or.inr ⟨hlt, hT⟩) Or.inl,
      fun h => h.elim (fun heq => ⟨Or.inr heq, (Fin.ext heq : j = ⟨pos, hLtN⟩) ▸ hi⟩)
        fun ⟨hlt, hT⟩ => ⟨Or.inl hlt, hT⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff, le_iff_lt_or_eq]
    exact ⟨fun ⟨h, hT⟩ =>
        ⟨h.resolve_right fun heq => hi ((Fin.ext heq : j = ⟨pos, hLtN⟩) ▸ hT), hT⟩,
      fun ⟨hlt, hT⟩ => ⟨Or.inl hlt, hT⟩⟩

private theorem sum_queried_tail_split {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k' : ℕ) (π : Fin (Fintype.card C) ≃ C)
    (pos : ℕ) (hLtN : pos < Fintype.card C) (hQi : detQueriedPos ω (k' + 1) π ⟨pos, hLtN⟩ = true) :
    (∑ j : Fin (Fintype.card C),
      if pos ≤ j.val ∧ detQueriedPos ω (k' + 1) π j = true then (ω (π j)).2.val else 0) =
      (ω (π ⟨pos, hLtN⟩)).2.val + ∑ j : Fin (Fintype.card C),
        if pos + 1 ≤ j.val ∧ detQueriedPos ω (k' + 1) π j = true then
          (ω (π j)).2.val else 0 := by
  let i : Fin (Fintype.card C) := ⟨pos, hLtN⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr (fun h => absurd ⟨le_rfl, hQi⟩ h)]
  congr 1
  have hi0 : (if pos + 1 ≤ i.val ∧ detQueriedPos ω (k' + 1) π i = true then
      (ω (π i)).2.val else 0) = 0 :=
    ite_eq_right_iff.mpr fun h => absurd h.1 (by dsimp only [i]; omega)
  rw [← Finset.add_sum_erase (s := Finset.univ)
    (f := fun j : Fin (Fintype.card C) =>
      if pos + 1 ≤ j.val ∧ detQueriedPos ω (k' + 1) π j = true then (ω (π j)).2.val else 0)
    (Finset.mem_univ i), hi0, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.val ≠ pos := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases hjPos : pos ≤ j.val
  · simp only [hjPos, show pos + 1 ≤ j.val by omega, true_and]
  · simp only [hjPos, show ¬ pos + 1 ≤ j.val by omega, false_and, ↓reduceIte]

private theorem sum_queried_single_when_done {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k' : ℕ) (π : Fin (Fintype.card C) ≃ C)
    (hc0 : (ω (π ⟨0, Fintype.card_pos⟩)).1 = true)
    (pos : ℕ) (hLtN : pos < Fintype.card C) (hQi : detQueriedPos ω (k' + 1) π ⟨pos, hLtN⟩ = true)
    (hGe : k' + 1 ≤ (Finset.univ.filter fun j : Fin (Fintype.card C) =>
      j.val < pos + 1 ∧ (ω (π j)).1 = true).card) :
    (∑ j : Fin (Fintype.card C),
      if pos ≤ j.val ∧ detQueriedPos ω (k' + 1) π j = true then (ω (π j)).2.val else 0) =
      (ω (π ⟨pos, hLtN⟩)).2.val := by
  let i : Fin (Fintype.card C) := ⟨pos, hLtN⟩
  rw [Finset.sum_eq_single i]
  · simp only [i, le_refl, hQi, and_self, ↓reduceIte]
  · intro j _ hjNe
    refine ite_eq_right_iff.mpr fun ⟨hjPos, hjQ⟩ => False.elim ?_
    have hjGt : pos < j.val := Nat.lt_of_le_of_ne hjPos fun hEq => hjNe (Fin.ext hEq.symm)
    have hj0 : (j.val == 0) = false := beq_false_of_ne (by omega)
    simp only [detQueriedPos, hj0, Bool.false_or, hc0, Bool.true_and, decide_eq_true_eq] at hjQ
    have hle := Finset.card_le_card (show
      (Finset.univ.filter fun l : Fin (Fintype.card C) => l.val < pos + 1 ∧ (ω (π l)).1 = true) ⊆
      Finset.univ.filter fun l : Fin (Fintype.card C) => l < j ∧ (ω (π l)).1 = true from
      fun l hl => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact ⟨Fin.lt_def.mpr (by omega), hl.2⟩)
    omega
  · intro hni
    exact absurd (Finset.mem_univ i) hni

private theorem detScan_cost_drop_eq {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k' : ℕ) (π : Fin (Fintype.card C) ≃ C)
    (hc0 : (ω (π ⟨0, Fintype.card_pos⟩)).1 = true) :
    ∀ (rem pos acc : ℕ), pos + rem = Fintype.card C → 1 ≤ pos →
      let goodBefore := (Finset.univ.filter fun j : Fin (Fintype.card C) =>
        j.val < pos ∧ (ω (π j)).1 = true).card
      goodBefore < k' + 1 →
      (detScan ω ((k' + 1) - goodBefore) ((List.ofFn π).drop pos) acc).2 =
        acc + ∑ j : Fin (Fintype.card C),
          if pos ≤ j.val ∧ detQueriedPos ω (k' + 1) π j = true then (ω (π j)).2.val else 0
  | 0, pos, acc, hSum, _, _ => by
    obtain rfl : pos = Fintype.card C := by omega
    rw [List.drop_of_length_le (by simp only [List.length_ofFn, le_refl]),
      Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.mpr fun h => absurd h.1 (by omega)),
      Nat.add_zero]
    cases (k' + 1) - (Finset.univ.filter fun j : Fin (Fintype.card C) =>
        j.val < Fintype.card C ∧ (ω (π j)).1 = true).card <;>
      simp only [detScan, Nat.add_zero]
  | rem + 1, pos, acc, hSum, hPos1, hGoodLt => by
    have hLtN : pos < Fintype.card C := by omega
    let i : Fin (Fintype.card C) := ⟨pos, hLtN⟩
    let S := Finset.univ.filter fun j : Fin (Fintype.card C) => j.val < pos ∧ (ω (π j)).1 = true
    let S' := Finset.univ.filter fun j : Fin (Fintype.card C) =>
      j.val < pos + 1 ∧ (ω (π j)).1 = true
    have hSLt : S.card < k' + 1 := hGoodLt
    have hDrop : (List.ofFn π).drop pos = π i :: (List.ofFn π).drop (pos + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa only [List.length_ofFn] using hLtN),
        List.getElem_ofFn]
    have hQi : detQueriedPos ω (k' + 1) π i = true := by
      simp only [detQueriedPos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hc0, true_and]
      exact Or.inr (by simpa only [Fin.lt_def, i] using hGoodLt)
    change (detScan ω ((k' + 1) - S.card) ((List.ofFn π).drop pos) acc).2 = _
    rw [hDrop, show (k' + 1) - S.card = ((k' + 1) - S.card - 1) + 1 by omega]
    simp only [detScan]
    have hFilterSucc := filter_lt_succ_eq ω π pos hLtN
    split_ifs with hiT
    · have hiNotIn : i ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, i, lt_self_iff_false,
          false_and, not_false_eq_true]
      have hCardSucc : S'.card = S.card + 1 := by
        rw [show S' = insert i S from hFilterSucc.trans (ite_eq_left hiT),
          Finset.card_insert_of_notMem hiNotIn]
      by_cases hDone : (k' + 1) - S.card - 1 = 0
      · rw [hDone]
        simp only [detScan]
        rw [sum_queried_single_when_done ω k' π hc0 pos hLtN hQi (show k' + 1 ≤ S'.card by omega)]
      · rw [show (k' + 1) - S.card - 1 = (k' + 1) - S'.card by omega,
          detScan_cost_drop_eq ω k' π hc0 rem (pos + 1) (acc + (ω (π i)).2.val)
            (by omega) (by omega) (show S'.card < k' + 1 by omega), add_assoc,
          sum_queried_tail_split ω k' π pos hLtN hQi]
    · have hCardSucc : S'.card = S.card :=
        congrArg Finset.card (hFilterSucc.trans (ite_eq_right hiT))
      rw [show (k' + 1) - S.card - 1 + 1 = (k' + 1) - S'.card by omega,
        detScan_cost_drop_eq ω k' π hc0 rem (pos + 1) (acc + (ω (π i)).2.val)
          (by omega) (by omega) (show S'.card < k' + 1 by omega), add_assoc,
        sum_queried_tail_split ω k' π pos hLtN hQi]

/-- Exact call cost of `detExtract (k' + 1) ω π` expressed as the sum of queried position costs. -/
theorem detExtract_cost_eq_sum_queried {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (k' : ℕ) (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C) :
    (detExtract (k' + 1) ω π).2 =
      ∑ i : Fin (Fintype.card C),
        if detQueriedPos ω (k' + 1) π i = true then (ω (π i)).2.val else 0 := by
  let i0 : Fin (Fintype.card C) := ⟨0, Fintype.card_pos⟩
  have hQi0 : detQueriedPos ω (k' + 1) π i0 = true := by
    simp only [detQueriedPos, i0, beq_self_eq_true, Bool.true_or]
  simp only [detExtract]
  split_ifs with hc0
  · have hSet : (Finset.univ.filter fun j : Fin (Fintype.card C) =>
        j.val < 1 ∧ (ω (π j)).1 = true) = {i0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hj, _⟩ => Fin.ext (Nat.lt_one_iff.mp hj), fun h => h ▸ ⟨Nat.zero_lt_one, hc0⟩⟩
    rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
    · simp only [detScan]
      simpa only [Nat.zero_le, true_and] using (sum_queried_single_when_done ω 0 π hc0 0
        Fintype.card_pos hQi0 (by rw [hSet, Finset.card_singleton])).symm
    · have hNpos : 1 ≤ Fintype.card C := Fintype.card_pos
      have hCard1 : (Finset.univ.filter fun j : Fin (Fintype.card C) =>
          j.val < 1 ∧ (ω (π j)).1 = true).card = 1 := by
        rw [hSet, Finset.card_singleton]
      have hCall := detScan_cost_drop_eq ω k' π hc0 (Fintype.card C - 1) 1 (ω (π i0)).2.val
        (by omega) le_rfl (by omega)
      rw [List.drop_one, show (k' + 1) - (Finset.univ.filter fun j : Fin (Fintype.card C) =>
          j.val < 1 ∧ (ω (π j)).1 = true).card = k' by omega] at hCall
      have hSplit := sum_queried_tail_split ω k' π 0 Fintype.card_pos hQi0
      simp only [Nat.zero_le, true_and, Nat.zero_add] at hSplit
      exact hCall.trans hSplit.symm
  · rw [Finset.sum_eq_single i0]
    · simp only [hQi0, ↓reduceIte, i0]
    · intro j _ hjNe
      have hj0 : (j.val == 0) = false := beq_false_of_ne fun h => hjNe (Fin.ext h)
      have hc0f : (ω (π ⟨0, Fintype.card_pos⟩)).1 = false := Bool.eq_false_iff.mpr hc0
      simp only [detQueriedPos, hj0, hc0f, Bool.false_and, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte]
    · intro hni
      exact absurd (Finset.mem_univ i0) hni

/-! ## 2. Uniform Permutation Double Counting (`detQueriedPos_prob_le`) -/

private theorem card_filter_lt_card_le {N : ℕ} (A : Finset (Fin N)) (k : ℕ) :
    (A.filter fun j => (A.filter fun l => l < j).card < k).card ≤ k := by
  let f : Fin N → ℕ := fun j => (A.filter fun l => l < j).card
  have hmono : StrictMonoOn f A := fun a ha b _ hab =>
    Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun l hl => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hl).1, lt_trans (Finset.mem_filter.mp hl).2 hab⟩).mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, fun h => lt_irrefl a (Finset.mem_filter.mp h).2⟩
  exact (Finset.card_le_card_of_injOn f
    (fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (hmono.injOn.mono (Finset.filter_subset _ _))).trans_eq (Finset.card_range k)

private theorem perm_zero_fiber_const (C : Type) [Fintype C] [Nonempty C] [DecidableEq C]
    (c₁ c₂ : C) :
    (Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
      π ⟨0, Fintype.card_pos⟩ = c₁).card =
    (Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
      π ⟨0, Fintype.card_pos⟩ = c₂).card := by
  refine Finset.card_bij (fun π _ => π.trans (Equiv.swap c₁ c₂))
    (fun π hπ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hπ ⊢
      simp only [hπ, Equiv.swap_apply_left])
    (fun _ _ _ _ hEq => Equiv.ext fun i =>
      (Equiv.swap c₁ c₂).injective (congrFun (congrArg DFunLike.coe hEq) i))
    fun π' hπ' => ⟨π'.trans (Equiv.swap c₁ c₂), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hπ' ⊢
      simp only [hπ', Equiv.swap_apply_right],
      Equiv.ext fun i => by simp only [Equiv.trans_apply, Equiv.swap_apply_self]⟩

private def queriedCond {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k : ℕ) (c : C) (π : Fin (Fintype.card C) ≃ C) : Prop :=
  let S : Finset C := insert c (Finset.univ.filter fun x => (ω x).1 = true)
  π ⟨0, Fintype.card_pos⟩ ∈ S ∧
    (Finset.univ.filter fun j : Fin (Fintype.card C) => j < π.symm c ∧ π j ∈ S).card < k

private theorem detQueriedPos_iff_queriedCond {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (ω : C → Bool × Fin (M + 1)) {k : ℕ} (hk : 1 ≤ k) (c : C)
    (π : Fin (Fintype.card C) ≃ C) :
    detQueriedPos ω k π (π.symm c) = true ↔ queriedCond ω k c π := by
  by_cases hc0 : π.symm c = ⟨0, Fintype.card_pos⟩
  · rw [detQueriedPos, show ((π.symm c).val == 0) = true by simp only [hc0, beq_self_eq_true],
      Bool.true_or, queriedCond, hc0]
    exact ⟨fun _ => ⟨Finset.mem_insert.mpr (Or.inl (by rw [← hc0, π.apply_symm_apply])), by
      rwa [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        Fin.not_lt_zero j (Finset.mem_filter.mp hj).2.1)]⟩, fun _ => rfl⟩
  · have hne : π ⟨0, Fintype.card_pos⟩ ≠ c := fun h => hc0 (by rw [← h, π.symm_apply_apply])
    rw [detQueriedPos, show ((π.symm c).val == 0) = false from beq_false_of_ne fun h =>
      hc0 (Fin.ext h), Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, queriedCond]
    exact and_congr (by simp only [Finset.mem_insert, hne, false_or, Finset.mem_filter,
      Finset.mem_univ, true_and]) (congrArg (· < k) (congrArg Finset.card (Finset.ext fun j => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨hj, hT⟩ => ⟨hj, Or.inr hT⟩, fun ⟨hj, h⟩ =>
          ⟨hj, h.resolve_left fun hEq => hj.ne ((Equiv.eq_symm_apply π).mpr hEq)⟩⟩))).to_iff

private theorem swap_mem_S_iff {C : Type} [DecidableEq C] (S : Finset C) {c x : C}
    (hcS : c ∈ S) (hx : x ∈ S) (y : C) : Equiv.swap c x y ∈ S ↔ y ∈ S := by
  by_cases h1 : y = c
  · simp only [h1, Equiv.swap_apply_left, hx, hcS]
  · by_cases h2 : y = x
    · simp only [h2, Equiv.swap_apply_right, hcS, hx]
    · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem queriedCond_swap_iff {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (k : ℕ) (c : C) (π : Fin (Fintype.card C) ≃ C)
    (x : C) (hx : x ∈ insert c (Finset.univ.filter fun y => (ω y).1 = true)) :
    let S := insert c (Finset.univ.filter fun y => (ω y).1 = true)
    let A := Finset.univ.filter fun j : Fin (Fintype.card C) => π j ∈ S
    queriedCond ω k c (π.trans (Equiv.swap c x)) ↔
      π ⟨0, Fintype.card_pos⟩ ∈ S ∧ (A.filter fun l => l < π.symm x).card < k := by
  intro S A
  have hcS : c ∈ S := Finset.mem_insert_self c _
  have hSymm : (π.trans (Equiv.swap c x)).symm c = π.symm x := by
    rw [Equiv.symm_trans_apply]
    exact congrArg π.symm ((Equiv.symm_apply_eq _).mpr (Equiv.swap_apply_right c x).symm)
  have hA : (Finset.univ.filter fun j : Fin (Fintype.card C) =>
      j < (π.trans (Equiv.swap c x)).symm c ∧ (π.trans (Equiv.swap c x)) j ∈ S) =
      A.filter fun j => j < π.symm x := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSymm, A, Equiv.trans_apply,
      swap_mem_S_iff S hcS hx]
    exact and_comm
  dsimp only [queriedCond]
  rw [Equiv.trans_apply, swap_mem_S_iff S hcS hx, hA]

open Classical in
private theorem queriedCond_inner_le {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (ω : C → Bool × Fin (M + 1)) (k : ℕ) (c : C) (π : Fin (Fintype.card C) ≃ C) :
    (∑ x ∈ insert c (Finset.univ.filter fun y => (ω y).1 = true),
      if queriedCond ω k c (π.trans (Equiv.swap c x)) then 1 else 0) ≤ k := by
  let S := insert c (Finset.univ.filter fun y => (ω y).1 = true)
  let A := Finset.univ.filter fun j : Fin (Fintype.card C) => π j ∈ S
  by_cases h0 : π ⟨0, Fintype.card_pos⟩ ∈ S
  · refine (le_of_eq ?_).trans (card_filter_lt_card_le A k)
    rw [Finset.card_filter]
    exact Finset.sum_bij (fun x _ => π.symm x)
      (fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Equiv.apply_symm_apply]⟩)
      (fun _ _ _ _ h => π.symm.injective h)
      (fun j hj => ⟨π j, (Finset.mem_filter.mp hj).2, π.symm_apply_apply j⟩)
      fun x hx => if_congr ((queriedCond_swap_iff ω k c π x hx).trans (and_iff_right h0)) rfl rfl
  · exact (Finset.sum_eq_zero fun x hx => ite_eq_right_iff.mpr fun hQ =>
      absurd ((queriedCond_swap_iff ω k c π x hx).mp hQ).1 h0).trans_le (Nat.zero_le _)

/-- **Swap double-counting bound**: over uniform permutations `π : Fin |C| ≃ C`, at most a `k / |C|`
fraction query challenge `c` (expressed in `ℕ` as `|C| · #{π | queried c} ≤ k · |Fin |C| ≃ C|`). -/
theorem card_filter_detQueriedPos_le {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (ω : C → Bool × Fin (M + 1)) {k : ℕ} (hk : 1 ≤ k) (c : C) :
    Fintype.card C * (Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
        detQueriedPos ω k π (π.symm c) = true).card ≤
      k * Fintype.card (Fin (Fintype.card C) ≃ C) := by
  classical
  let N := Fintype.card C
  let i0 : Fin N := ⟨0, Fintype.card_pos⟩
  let S : Finset C := insert c (Finset.univ.filter fun x => (ω x).1 = true)
  have hcS : c ∈ S := Finset.mem_insert_self c _
  let cntQ := (Finset.univ.filter fun π : Fin N ≃ C => queriedCond ω k c π).card
  let fiberC := (Finset.univ.filter fun π : Fin N ≃ C => π i0 = c).card
  have hSwap : ∀ x ∈ S, (Finset.univ.filter fun π : Fin N ≃ C =>
      queriedCond ω k c (π.trans (Equiv.swap c x))).card = cntQ := fun x _ =>
    Finset.card_bij (fun π _ => π.trans (Equiv.swap c x))
      (fun _ hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩)
      (fun _ _ _ _ hEq => Equiv.ext fun i =>
        (Equiv.swap c x).injective (congrFun (congrArg DFunLike.coe hEq) i))
      fun π hπ => ⟨π.trans (Equiv.swap c x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl] using
          (Finset.mem_filter.mp hπ).2⟩,
        Equiv.ext fun i => by simp only [Equiv.trans_apply, Equiv.swap_apply_self]⟩
  have hFiberCard (T : Finset C) :
      (Finset.univ.filter fun π : Fin N ≃ C => π i0 ∈ T).card = T.card * fiberC := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun π : Fin N ≃ C => π i0 ∈ T)
      (f := fun π : Fin N ≃ C => π i0) (t := T)
      (fun _ hπ => (Finset.mem_filter.mp hπ).2)]
    exact (Finset.sum_congr rfl fun x hx => (congrArg Finset.card (Finset.ext fun π => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hx, h⟩⟩)).trans
      (perm_zero_fiber_const C x c)).trans (by
        simp only [Finset.sum_const, smul_eq_mul]
        exact congrArg (T.card * Finset.card ·) (Finset.ext fun _ => Iff.rfl))
  have hDouble : S.card * cntQ ≤ S.card * fiberC * k := by
    rw [← hFiberCard S]
    have hL : S.card * cntQ = ∑ π : Fin N ≃ C,
        ∑ x ∈ S, if queriedCond ω k c (π.trans (Equiv.swap c x)) then 1 else 0 := by
      rw [Finset.sum_comm]
      calc S.card * cntQ = ∑ _ ∈ S, cntQ := by simp only [Finset.sum_const, smul_eq_mul]
        _ = ∑ x ∈ S, ∑ π : Fin N ≃ C,
              if queriedCond ω k c (π.trans (Equiv.swap c x)) then 1 else 0 :=
          Finset.sum_congr rfl fun x hx => by rw [← hSwap x hx, Finset.card_filter]
    rw [hL, ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun π : Fin N ≃ C => π i0 ∈ S)) fun π _ hNot =>
      Finset.sum_eq_zero fun x hx => ite_eq_right_iff.mpr fun hQ => absurd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ π,
          (swap_mem_S_iff S hcS hx (π i0)).mp (hQ : queriedCond ω k c _).1⟩) hNot]
    exact (Finset.sum_le_sum fun π _ => queriedCond_inner_le ω k c π).trans_eq
      (by simp only [Finset.sum_const, smul_eq_mul])
  have hTotal : Fintype.card (Fin N ≃ C) = N * fiberC := by
    simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] using hFiberCard Finset.univ
  have hCancel : cntQ ≤ fiberC * k :=
    Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hDouble)
      (Finset.card_pos.mpr ⟨c, hcS⟩)
  rw [congrArg Finset.card (Finset.filter_congr fun π _ => detQueriedPos_iff_queriedCond ω hk c π),
    hTotal]
  calc N * cntQ ≤ N * (fiberC * k) := Nat.mul_le_mul_left N hCancel
    _ = k * (N * fiberC) := by ring

/-- Probability over uniform `π : Fin |C| ≃ C` that `c` is queried by `detExtract` is
`≤ k / |C|`. -/
theorem detQueriedPos_prob_le {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    {M : ℕ} (ω : C → Bool × Fin (M + 1)) {k : ℕ} (hk : 1 ≤ k) (c : C) :
    ((Finset.univ.filter fun π : Fin (Fintype.card C) ≃ C =>
        detQueriedPos ω k π (π.symm c) = true).card : ℝ) /
      Fintype.card (Fin (Fintype.card C) ≃ C) ≤ (k : ℝ) / Fintype.card C := by
  have hNpos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hFpos : (0 : ℝ) < Fintype.card (Fin (Fintype.card C) ≃ C) := by
    have : Nonempty (Fin (Fintype.card C) ≃ C) := ⟨(Fintype.equivFin C).symm⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_div_iff₀ hFpos hNpos]
  exact_mod_cast by simpa only [mul_comm] using card_filter_detQueriedPos_le ω hk c

/-! ## 3. Summability and Unconditional Expected-Run Bounds (`E[runs] ≤ ks.prod`) -/

/-- Summability of run counts under `treeExtract` (immediate from the hard `maxExtractRuns rs`
cap). -/
theorem treeExtract_runs_summable {Resp : Type} {rs : List RoundSpec} {ks : List ℕ}
    (hLen : ks.length = rs.length) (P : InteractiveProver Resp rs)
    (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    Summable fun out : Option (TranscriptTree Resp rs ks) × ℕ =>
      (treeExtract hLen P check out).toReal * (out.2 : ℝ) := by
  refine ((Probability.PMF.summable_toReal (treeExtract hLen P check)).mul_right
    (maxExtractRuns rs : ℝ)).of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) fun out => ?_
  by_cases hMem : out ∈ (treeExtract hLen P check).support
  · exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast treeExtract_cost_le hMem) ENNReal.toReal_nonneg
  · rw [((treeExtract hLen P check).apply_eq_zero_iff out).mpr hMem,
      ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Single-round expected call cost of `detExtract (k' + 1)` over uniform permutations `π`
is at most `((k' + 1) / |C|) · ∑ c, (ω c).2`. -/
theorem detExtract_expected_runs_ennreal_le {C : Type} [Fintype C] [Nonempty C]
    [DecidableEq C] {M : ℕ} (k' : ℕ) (ω : C → Bool × Fin (M + 1)) :
    (∑ π : Fin (Fintype.card C) ≃ C,
      (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
        ⟨(Fintype.equivFin C).symm⟩ π) * ((detExtract (k' + 1) ω π).2 : ℝ≥0∞)) ≤
      (((k' + 1 : ℕ) : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) * ∑ c : C, ((ω c).2.val : ℝ≥0∞) := by
  let N := Fintype.card C
  have hNon : Nonempty (Fin N ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  have hStep : ∀ π : Fin N ≃ C, ((detExtract (k' + 1) ω π).2 : ℝ≥0∞) =
      ∑ c : C, if detQueriedPos ω (k' + 1) π (π.symm c) = true then
        ((ω c).2.val : ℝ≥0∞) else 0 := fun π => by
    rw [detExtract_cost_eq_sum_queried, Nat.cast_sum, ← Equiv.sum_comp π.symm]
    exact Finset.sum_congr rfl fun c _ => by
      simp only [Equiv.apply_symm_apply, Nat.cast_ite, Nat.cast_zero]
  simp_rw [hStep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, Probability.PMF.uniformOfFintype_apply,
    Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm _ (((ω c).2.val : ℝ≥0∞)), mul_comm (((k' + 1 : ℕ) : ℝ≥0∞) / _)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul
    (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
    (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast by
    simpa only [Nat.mul_comm] using card_filter_detQueriedPos_le ω (Nat.succ_pos k') c

/-- **Unconditional AFK22 expected-run bound in `ℝ≥0∞`**: for any multi-round prover `P`, the
expected number of base-leaf calls made by `treeExtract` is at most `ks.prod`. -/
theorem treeExtract_expected_runs_ennreal_le {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} (hLen : ks.length = rs.length)
      (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool),
      ∑' out : Option (TranscriptTree Resp rs ks) × ℕ,
        treeExtract hLen P check out * (out.2 : ℝ≥0∞) ≤ (ks.prod : ℝ≥0∞)
  | [], [], _, .done resp, check => by
    rw [treeExtract_done, Probability.PMF.tsum_map_mul, List.prod_nil, Nat.cast_one]
    exact (tsum_le_tsum fun _ => by
      split_ifs <;> simp only [Nat.cast_one, mul_one, le_refl]).trans_eq resp.tsum_coe
  | hd :: _, 0 :: _, hLen, .step _ first _, _ => by
    rw [treeExtract_zero, Probability.PMF.tsum_map_mul]
    simp only [Nat.cast_zero, mul_zero, tsum_zero, List.prod_cons, zero_mul, le_refl]
  | hd :: tl, (k' + 1) :: rest, hLen, .step State first next, check => by
    classical
    let M := maxExtractRuns tl
    let N := Fintype.card hd.Chal
    have hNon : Nonempty (Fin N ≃ hd.Chal) := ⟨(Fintype.equivFin hd.Chal).symm⟩
    let pSubFn : (hd.Msg × State) → ∀ _ : hd.Chal, PMF (Bool × Fin (M + 1)) := fun p c =>
      (treeExtract (Nat.succ.inj hLen) (next p.2 c)
        fun ms cs r => check (p.1, ms) (c, cs) r).map (summary M)
    have hMapRuns : ∑' out : Option (TranscriptTree Resp (hd :: tl) ((k' + 1) :: rest)) × ℕ,
        treeExtract hLen (.step State first next) check out * (out.2 : ℝ≥0∞) =
      ∑' x : Bool × ℕ, ((treeExtract hLen (.step State first next) check).map
        fun out => (out.1.isSome, out.2)) x * (x.2 : ℝ≥0∞) :=
      (Probability.PMF.tsum_map_mul (treeExtract hLen (.step State first next) check)
        (fun out => (out.1.isSome, out.2)) (fun x => (x.2 : ℝ≥0∞))).symm
    rw [hMapRuns, treeExtract_round_map_eq_detExtract (Nat.succ.inj hLen) first next check,
      Probability.PMF.tsum_bind_mul, List.prod_cons, Nat.cast_mul]
    refine (tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
      (by rw [ENNReal.tsum_mul_right, first.tsum_coe, one_mul])
    rw [Probability.PMF.tsum_bind_mul]
    simp_rw [Probability.PMF.tsum_map_mul, tsum_fintype]
    calc ∑ ω, Probability.PMF.pi (pSubFn p) ω *
            ∑ π, (@PMF.uniformOfFintype (Fin N ≃ hd.Chal) _ hNon π) *
              ((detExtract (k' + 1) ω π).2 : ℝ≥0∞)
        ≤ ∑ ω, Probability.PMF.pi (pSubFn p) ω *
            ((((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) * ∑ c : hd.Chal, ((ω c).2.val : ℝ≥0∞)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (detExtract_expected_runs_ennreal_le k' ω) zero_le
      _ = (((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) *
            ∑ c : hd.Chal, ∑ a : Bool × Fin (M + 1), pSubFn p c a * (a.2.val : ℝ≥0∞) := by
          simp_rw [mul_left_comm _ (((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)), ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by
            rw [← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _),
              ← Probability.PMF.tsum_map_mul (Probability.PMF.pi (pSubFn p))
                (fun ω => ω c) (fun a => (a.2.val : ℝ≥0∞)),
              Probability.PMF.pi_map_eval]
      _ ≤ (((k' + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) * ∑ _ : hd.Chal, (rest.prod : ℝ≥0∞) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) zero_le
          rw [← tsum_fintype (L := .unconditional _), Probability.PMF.tsum_map_mul]
          refine (tsum_le_tsum fun out =>
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.min_le_left _ _)) zero_le).trans
            (treeExtract_expected_runs_ennreal_le (Nat.succ.inj hLen) (next p.2 c)
              fun ms cs r => check (p.1, ms) (c, cs) r)
      _ = ((k' + 1 : ℕ) : ℝ≥0∞) * (rest.prod : ℝ≥0∞) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, ENNReal.div_mul_cancel
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- **Unconditional AFK22 expected-run bound**: for any multi-round prover `P`, the expected
number of base-leaf calls made by `treeExtract` is at most `K = ks.prod`. -/
theorem treeExtract_expected_runs_le {Resp : Type}
    {rs : List RoundSpec} {ks : List ℕ} (hLen : ks.length = rs.length)
    (P : InteractiveProver Resp rs) (check : AllMsgs rs → AllChals rs → Resp → Bool) :
    ∑' out : Option (TranscriptTree Resp rs ks) × ℕ,
      (treeExtract hLen P check out).toReal * (out.2 : ℝ) ≤ (ks.prod : ℝ) := by
  have hNonneg : ∀ out : Option (TranscriptTree Resp rs ks) × ℕ,
      0 ≤ (treeExtract hLen P check out).toReal * (out.2 : ℝ) := fun _ =>
    mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hOfR : ENNReal.ofReal (∑' out : Option (TranscriptTree Resp rs ks) × ℕ,
      (treeExtract hLen P check out).toReal * (out.2 : ℝ)) ≤ (ks.prod : ℝ≥0∞) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hNonneg (treeExtract_runs_summable hLen P check)]
    refine (le_of_eq (tsum_congr fun out => ?_)).trans
      (treeExtract_expected_runs_ennreal_le hLen P check)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_natCast]
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hOfR

-- Concrete 1-round witness (`Chal = Fin 3`, `k = 2`): verifies `detQueriedPos_prob_le` (`≤ 2 / 3`)
-- and `treeExtract_expected_runs_le` (`E[runs] ≤ 2`).
private example :
    let r : RoundSpec := { Msg := Unit, Chal := Fin 3 }
    let check : AllMsgs [r] → AllChals [r] → Unit → Bool := fun _ cs _ => decide (cs.1 ≠ 2)
    let P : InteractiveProver Unit [r] :=
      .step Unit (PMF.pure ((), ())) (fun _ _ => .done (PMF.pure ()))
    let ω : Fin 3 → Bool × Fin 2 := fun c => (decide (c ≠ 2), ⟨1, by decide⟩)
    (((Finset.univ.filter fun π : Fin (Fintype.card (Fin 3)) ≃ Fin 3 =>
        detQueriedPos ω 2 π (π.symm 0) = true).card : ℝ) /
      Fintype.card (Fin (Fintype.card (Fin 3)) ≃ Fin 3) ≤ (2 : ℝ) / 3) ∧
      (∑' out : Option (TranscriptTree Unit [r] [2]) × ℕ,
        (treeExtract rfl P check out).toReal * (out.2 : ℝ) ≤ 2) := by
  let r : RoundSpec := { Msg := Unit, Chal := Fin 3 }
  let check : AllMsgs [r] → AllChals [r] → Unit → Bool := fun _ cs _ => decide (cs.1 ≠ 2)
  let P : InteractiveProver Unit [r] :=
    .step Unit (PMF.pure ((), ())) (fun _ _ => .done (PMF.pure ()))
  let ω : Fin 3 → Bool × Fin 2 := fun c => (decide (c ≠ 2), ⟨1, by decide⟩)
  refine ⟨?_, ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      detQueriedPos_prob_le ω (by decide : 1 ≤ 2) 0
  · simpa only [List.prod_cons, List.prod_nil, mul_one, Nat.cast_ofNat] using
      treeExtract_expected_runs_le (rs := [r]) (ks := [2]) rfl P check

end Cslib.Crypto.Protocols.TreeSpecialSound
