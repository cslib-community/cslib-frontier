/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.Tournament
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.TournamentCounts

/-!
# Superquadratic sensitivity separation: labeling

A counting argument proves that good edge labelings exist. Functions agreeing with a prescribed
assignment on `s` coordinates are counted via an explicit equivalence with functions on the
complement, showing that each sixteen-vertex labeling event fixes `16.choose 2 = 120` internal
edges and therefore has `r ^ (k * k - 120)` elements. For `k = 2 * M ^ 2 + 1`, `M ≥ 3`, and
`r = Nat.ceil (Real.sqrt M)`, the union bound over all sixteen-vertex maps and target assignments
leaves a labeling avoiding every bad event, giving a good labeling of the regular cyclic
tournament.

## Main results

* `regular_goodLabeling_exists`: the regular cyclic tournament has a good labeling with
  `Nat.ceil (Real.sqrt M)` labels for `3 ≤ M`.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (files `FixedCoordinates.lean`, `LabelingBounds.lean`,
  `LabelingConstraints.lean`, `LabelingEstimate.lean`, `LabelingEvents.lean`, and `Labeling.lean`
  under `lean/OAI/Combinatorics/Sensitivity/`), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation

noncomputable section

namespace Internal

/-- Functions with prescribed coordinates are equivalent to functions on the remaining
coordinates. -/
private def fixedCoordinatesEquiv {α β : Type} [DecidableEq α] (s : Finset α) (v : α → β) :
    {f : α → β // ∀ i ∈ s, f i = v i} ≃ ({i : α // i ∉ s} → β) where
  toFun f i := f.val i.val
  invFun f := ⟨fun i => if h : i ∈ s then v i else f ⟨i, h⟩, by
    intro i hi
    simp only [dite_eq_left hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp only [dite_eq_left hi]
      exact (f.property i hi).symm
    · simp only [dite_eq_right hi]
  right_inv f := by
    funext i
    simp only [dite_eq_right i.property]

/-- The number of functions `α → β` agreeing with `v` on `s` is
`Fintype.card β ^ (Fintype.card α - s.card)`. -/
private theorem card_fixedCoordinates {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (s : Finset α) (v : α → β)
    [DecidablePred (fun f : α → β => ∀ i ∈ s, f i = v i)] :
    (Finset.univ.filter fun f : α → β => ∀ i ∈ s, f i = v i).card =
      Fintype.card β ^ (Fintype.card α - s.card) := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (fixedCoordinatesEquiv s v), Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- Every natural number satisfies `M ≤ (Nat.ceil (Real.sqrt M)) ^ 2`. -/
private theorem le_ceil_sqrt_sq (M : ℕ) : M ≤ (Nat.ceil (Real.sqrt M)) ^ 2 := by
  have hs := Nat.le_ceil (Real.sqrt (M : ℝ))
  have hr := Real.sqrt_nonneg (M : ℝ)
  have he := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have hh : (M : ℝ) ≤ (Nat.ceil (Real.sqrt M) : ℝ) ^ 2 := by nlinarith
  exact_mod_cast hh

/-- For `3 ≤ M`, `120 ≤ (2 * M ^ 2 + 1) * (2 * M ^ 2 + 1)`. -/
private theorem labeling_space_large {M : ℕ} (hM : 3 ≤ M) :
    120 ≤ (2 * M ^ 2 + 1) * (2 * M ^ 2 + 1) := by
  have : 19 ≤ 2 * M ^ 2 + 1 := by nlinarith
  nlinarith

/-- If `3 ≤ M` and `M ≤ r ^ 2`, then `(2 * M ^ 2 + 1) ^ 16 * M ^ 20 ≤ 3 ^ 16 * r ^ 104`. -/
private theorem labeling_union_bound_numerator {M r : ℕ} (hM : 3 ≤ M) (hMr : M ≤ r ^ 2) :
    (2 * M ^ 2 + 1) ^ 16 * M ^ 20 ≤ 3 ^ 16 * r ^ 104 := by
  have hk : 2 * M ^ 2 + 1 ≤ 3 * M ^ 2 := by nlinarith
  have hp : M ^ 52 ≤ r ^ 104 := by
    calc
      M ^ 52 ≤ (r ^ 2) ^ 52 := Nat.pow_le_pow_left hMr 52
      _ = r ^ 104 := by rw [← pow_mul]
  calc
    (2 * M ^ 2 + 1) ^ 16 * M ^ 20 ≤ (3 * M ^ 2) ^ 16 * M ^ 20 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 16)
    _ = 3 ^ 16 * M ^ 52 := by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    _ ≤ 3 ^ 16 * r ^ 104 := Nat.mul_le_mul_left _ hp

/-- For `3 ≤ M`, `3 ^ 16 < M ^ 20`. -/
private theorem labeling_union_bound_constant {M : ℕ} (hM : 3 ≤ M) :
    3 ^ 16 < M ^ 20 := by
  calc
    3 ^ 16 ≤ M ^ 16 := Nat.pow_le_pow_left hM 16
    _ < M ^ 20 := Nat.pow_lt_pow_right (by omega) (by omega)

/-- If `3 ≤ M` and `M ≤ r ^ 2`, then `(2 * M ^ 2 + 1) ^ 16 < r ^ 104`. -/
private theorem labeling_power_bound {M r : ℕ} (hM : 3 ≤ M) (hMr : M ≤ r ^ 2) :
    (2 * M ^ 2 + 1) ^ 16 < r ^ 104 := by
  have hr : 0 < r := (Nat.pow_pos_iff.mp
    (lt_of_lt_of_le (show 0 < M by omega) hMr)).resolve_right (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := M ^ 20)
  calc
    (2 * M ^ 2 + 1) ^ 16 * M ^ 20 ≤ 3 ^ 16 * r ^ 104 := labeling_union_bound_numerator hM hMr
    _ < M ^ 20 * r ^ 104 := Nat.mul_lt_mul_of_pos_right (labeling_union_bound_constant hM)
      (pow_pos hr 104)
    _ = r ^ 104 * M ^ 20 := Nat.mul_comm _ _

namespace Tournament
variable {k r n : ℕ} (T : Tournament k)

/-- For injective `v`, the condition that `A (v i, v j) = m j` for all `i, j ∈ s` with
`T.Adj (v i) (v j)` is equivalent to `A p = m (Function.invFun v p.2)` for every internal edge `p`
of `s.image v`. -/
private theorem labelingConstraint_iff {α β : Type} [Nonempty α]
    (s : Finset α) (v : α → Fin k) (m : α → β) (hv : Function.Injective v)
    (A : (Fin k × Fin k) → β) :
    (∀ i ∈ s, ∀ j ∈ s, T.Adj (v i) (v j) → A (v i, v j) = m j) ↔
      ∀ p ∈ T.internalEdges (s.image v), A p = m (Function.invFun v p.2) := by
  refine ⟨fun h ⟨x, y⟩ hp => ?_, fun h i hi j hj ha => ?_⟩
  · obtain ⟨⟨hx, hy⟩, ha⟩ := T.mem_internalEdges.mp hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    simpa only [Function.leftInverse_invFun hv j] using h i hi j hj ha
  · have hp : (v i, v j) ∈ T.internalEdges (s.image v) :=
      T.mem_internalEdges.mpr ⟨⟨Finset.mem_image_of_mem v hi, Finset.mem_image_of_mem v hj⟩, ha⟩
    simpa only [Function.leftInverse_invFun hv j] using h (v i, v j) hp

open scoped Classical in
/-- Labelings whose edges between injected vertices have the prescribed target labels. -/
private def labelingEvent (v : Fin n → Fin k) (m : Fin n → Fin r) :
    Finset ((Fin k × Fin k) → Fin r) :=
  if Function.Injective v then
    Finset.univ.filter fun A => ∀ i j, T.Adj (v i) (v j) → A (v i, v j) = m j
  else ∅

/-- For injective `v`, `A ∈ T.labelingEvent v m` iff `A (v i, v j) = m j` whenever
`T.Adj (v i) (v j)`. -/
private theorem mem_labelingEvent_iff {v : Fin n → Fin k} {m : Fin n → Fin r}
    {A : (Fin k × Fin k) → Fin r} (hv : Function.Injective v) :
    A ∈ T.labelingEvent v m ↔ ∀ i j, T.Adj (v i) (v j) → A (v i, v j) = m j := by
  classical
  simp only [labelingEvent, ite_eq_left hv, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For injective `v`, the labeling event is the set of labelings taking the value
`m (Function.invFun v p.2)` on every internal edge `p` of the image of `v`. -/
private theorem labelingEvent_eq [NeZero n] (v : Fin n → Fin k) (m : Fin n → Fin r)
    (hv : Function.Injective v) :
    T.labelingEvent v m = Finset.univ.filter fun A =>
      ∀ p ∈ T.internalEdges (Finset.univ.image v), A p = m (Function.invFun v p.2) := by
  classical
  rw [labelingEvent, ite_eq_left hv]
  exact Finset.filter_congr fun A _ => by
    simpa only [Finset.mem_univ, forall_const] using
      T.labelingConstraint_iff Finset.univ v m hv A

/-- For injective `v`, the labeling event has exactly `r ^ (k * k - n.choose 2)` elements. -/
private theorem card_labelingEvent [NeZero n] (v : Fin n → Fin k) (m : Fin n → Fin r)
    (hv : Function.Injective v) :
    (T.labelingEvent v m).card = r ^ (k * k - n.choose 2) := by
  classical
  rw [T.labelingEvent_eq v m hv]
  have hi : (Finset.univ.image v).card = n :=
    (Finset.card_image_of_injective _ hv).trans (Fintype.card_fin n)
  simpa only [T.card_internalEdges, hi, Fintype.card_fin, Fintype.card_prod] using
    card_fixedCoordinates (T.internalEdges (Finset.univ.image v))
      fun p => m (Function.invFun v p.2)

/-- Every labeling event has at most `r ^ (k * k - n.choose 2)` elements; it is empty when `v` is
not injective. -/
private theorem card_labelingEvent_le [NeZero n] (v : Fin n → Fin k) (m : Fin n → Fin r) :
    (T.labelingEvent v m).card ≤ r ^ (k * k - n.choose 2) := by
  classical
  by_cases hv : Function.Injective v
  · exact (T.card_labelingEvent v m hv).le
  · simp only [labelingEvent, ite_eq_right hv, Finset.card_empty, Nat.zero_le]

open scoped Classical in
/-- Union of labeling events over all vertex maps and target-label assignments. -/
private def badLabelings (n r : ℕ) : Finset ((Fin k × Fin k) → Fin r) :=
  Finset.univ.biUnion fun v : Fin n → Fin k =>
    Finset.univ.biUnion fun m : Fin n → Fin r => T.labelingEvent v m

/-- Every labeling event is contained in `T.badLabelings n r`. -/
private theorem labelingEvent_subset_bad {v : Fin n → Fin k} {m : Fin n → Fin r} :
    T.labelingEvent v m ⊆ T.badLabelings n r := by
  classical
  intro A hA
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hA⟩⟩

/-- Union bound: `(T.badLabelings n r).card ≤ k ^ n * r ^ n * r ^ (k * k - n.choose 2)`. -/
private theorem card_badLabelings_le [NeZero n] :
    (T.badLabelings n r).card ≤ k ^ n * r ^ n * r ^ (k * k - n.choose 2) := by
  classical
  calc
    (T.badLabelings n r).card ≤ ∑ v : Fin n → Fin k,
        (Finset.univ.biUnion fun m : Fin n → Fin r => T.labelingEvent v m).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin n → Fin k, ∑ _m : Fin n → Fin r, r ^ (k * k - n.choose 2) :=
      Finset.sum_le_sum fun v _ => Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun m _ => T.card_labelingEvent_le v m)
    _ = k ^ n * r ^ n * r ^ (k * k - n.choose 2) := by simp [Nat.mul_assoc]

/-- If `A ∉ T.badLabelings n r`, then for every injective `v : Fin n → Fin k` and every
`m : Fin k → Fin r` there is an edge `v i → v j` of `T` with `A (v i, v j) ≠ m (v j)`. -/
private theorem labeled_edge_of_not_bad {n : ℕ} (A : (Fin k × Fin k) → Fin r)
    (hA : A ∉ T.badLabelings n r) (v : Fin n → Fin k)
    (hv : Function.Injective v) (m : Fin k → Fin r) :
    ∃ i j : Fin n, T.Adj (v i) (v j) ∧ A (v i, v j) ≠ m (v j) := by
  by_contra hn
  exact hA (T.labelingEvent_subset_bad ((T.mem_labelingEvent_iff hv).mpr fun i j ha =>
    not_not.mp fun h => hn ⟨i, j, ha, h⟩))

/-- If `0 < r`, `120 ≤ k * k` and `k ^ 16 < r ^ 104`, then `T` admits a good labeling with `r`
labels. -/
private theorem goodLabeling_exists_of_power_bound (hr : 0 < r) (hN : 120 ≤ k * k)
    (hkr : k ^ 16 < r ^ 104) : Nonempty (GoodLabeling T r) := by
  have htotal : k ^ 16 * r ^ 16 * r ^ (k * k - 120) < r ^ (k * k) := by
    calc
      k ^ 16 * r ^ 16 * r ^ (k * k - 120) < r ^ 104 * r ^ 16 * r ^ (k * k - 120) :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right hkr (pow_pos hr 16)) (pow_pos hr _)
      _ = r ^ (104 + 16 + (k * k - 120)) := by rw [pow_add, pow_add]
      _ = r ^ (k * k) := congrArg (fun e : ℕ => r ^ e) (by omega)
  have hc : (T.badLabelings 16 r).card <
      (Finset.univ : Finset ((Fin k × Fin k) → Fin r)).card := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      using (T.card_badLabelings_le (r := r) (n := 16)).trans_lt htotal
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨⟨fun i j => A (i, j), fun I hI m => ?_⟩⟩
  let e : Fin 16 ≃ I := (Finset.equivFinOfCardEq hI).symm
  obtain ⟨i, j, ha, hne⟩ := T.labeled_edge_of_not_bad A hA (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective) m
  exact ⟨(e i).val, (e i).property, (e j).val, (e j).property, ha, hne⟩

end Tournament

/-- If `3 ≤ M` and `M ≤ r ^ 2`, then every tournament on `2 * M ^ 2 + 1` vertices admits a good
labeling with `r` labels. -/
private theorem goodLabeling_exists {M r : ℕ} (hM : 3 ≤ M) (hMr : M ≤ r ^ 2)
    (T : Tournament (2 * M ^ 2 + 1)) : Nonempty (GoodLabeling T r) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => absurd (h ▸ hMr) (by omega)
  exact T.goodLabeling_exists_of_power_bound hr (labeling_space_large hM)
    (labeling_power_bound hM hMr)

/-- For `3 ≤ M`, the regular cyclic tournament on `2 * M ^ 2 + 1` vertices admits a good labeling
with `Nat.ceil (Real.sqrt M)` labels. -/
theorem regular_goodLabeling_exists {M : ℕ} (hM : 3 ≤ M) :
    Nonempty (GoodLabeling (regularCyclicTournament M).toTournament
      (Nat.ceil (Real.sqrt M))) :=
  goodLabeling_exists hM (le_ceil_sqrt_sq M) _

end Internal

end

end Cslib.QueryComplexity.SensitivitySeparation
