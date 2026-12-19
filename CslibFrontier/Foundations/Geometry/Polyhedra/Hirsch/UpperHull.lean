/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.ProjectionRows

/-!
# Hirsch construction: `UpperHull`

Formalizes the `UpperHull` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `upperHull`, `axes`, `Models`, `costRows`.

## Main results

* `upper_mem`, `upper_bound`, `upper_vertex`, `axis_mem`, `axis_nonneg`, `Models.join`, and 2
  further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.UpperHull` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {V : ℕ}

/-- Definition `upperHull` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
def upperHull (s : Finset (Values V)) : Set (Values V) :=
  {x | ∃ y ∈ convexHull ℝ (s : Set (Values V)), y ≤ x}

/-- Theorem `upper_mem` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem upper_mem {s : Finset (Values V)} {v : Values V} (hv : v ∈ s) : v ∈ upperHull s :=
  ⟨v, subset_convexHull _ _ hv, le_rfl⟩

/-- Theorem `upper_bound` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem upper_bound {s : Finset (Values V)} {x c : Values V} {a : ℝ}
    (hc : 0 ≤ c) (hs : ∀ y ∈ s, a ≤ dot c y) (hx : x ∈ upperHull s) : a ≤ dot c x := by
  obtain ⟨y, hy, hh⟩ := hx
  exact le_trans
    (convexHull_min (show (s : Set (Values V)) ⊆ {y | a ≤ dot c y} from hs)
      ((convex_Ici a).linear_preimage (dot c)) hy)
    (dot_mono hc hh)

/-- Theorem `upper_vertex` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem upper_vertex {s : Finset (Values V)} {x : Values V}
    (hx : x ∈ (upperHull s).extremePoints ℝ) :
    x ∈ s := by
  obtain ⟨y, hy, hle⟩ := hx.1
  have he : y = x := by
    have hp : x ∈ openSegment ℝ y (x + x - y) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    apply (mem_extremePoints.mp hx).2 y ⟨y, hy, le_rfl⟩ (x + x - y) _ hp |>.1
    exact ⟨y, hy, fun l => by change y l ≤ x l + x l - y l; linarith [hle l]⟩
  subst y
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  exact mem_extremePoints.mpr ⟨hy, fun u hu v hv hh =>
    (mem_extremePoints.mp hx).2 u ⟨u, hu, le_rfl⟩ v ⟨v, hv, le_rfl⟩ hh⟩

/-- Definition `axes` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
def axes (V : ℕ) : Finset (Halfspace V) := Finset.univ.image (fun l => (Pi.single l 1, 0))

/-- Theorem `axis_mem` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem axis_mem (l : Fin V) : (Pi.single l 1, 0) ∈ axes V :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Theorem `axis_nonneg` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem axis_nonneg (l : Fin V) : (0 : Values V) ≤ Pi.single l 1 := by
  intro j
  simp only [Pi.zero_apply, Pi.single_apply]
  split <;> norm_num

/-- `Models` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
structure Models (rows : Finset (Halfspace V)) (s : Finset (Values V)) : Prop where
  /-- Field `proj` of `Models`. -/
  proj : axes V ⊆ rows
  /-- Field `nonneg` of `Models`. -/
  nonneg : ∀ r ∈ rows, 0 ≤ r.1
  /-- Field `body` of `Models`. -/
  body : above rows = upperHull s

/-- Theorem `Models.join` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem Models.join {rows : Finset (Halfspace V)} {s : Finset (Values V)} (model : Models rows s)
    {v : Values V} (hv : 0 ≤ v) : Models (joinRows rows v) (insert v s) := by
  classical
  have hn := join_nonneg v model.nonneg
  refine ⟨?_, hn, Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨_, model.proj (axis_mem l), ?_⟩
    simp [min_eq_left (show 0 ≤ v l from hv l)]
  · intro x hx
    obtain ⟨t, ⟨ht, ht'⟩, hh⟩ := (join_iff ..).mp hx
    have ins : v ∈ convexHull ℝ (↑(insert v s) : Set (Values V)) := subset_convexHull _ _ (by simp)
    rcases ht'.eq_or_lt with rfl | ht'
    · refine ⟨v, ins, fun l => ?_⟩
      simpa [residual] using hh _ (model.proj (axis_mem l))
    · let y := (1 - t)⁻¹ • (x - t • v)
      have hy : y ∈ above rows := by
        intro r hr
        have hb := hh r hr
        unfold residual at hb
        simp only [y, map_smul, map_sub, smul_eq_mul]
        rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht')]
        linarith
      obtain ⟨z, hz, hzy⟩ := model.body ▸ hy
      have hz' : z ∈ convexHull ℝ (↑(insert v s) : Set (Values V)) :=
        convexHull_mono (by simp) hz
      refine ⟨t • v + (1 - t) • z, convex_convexHull ℝ _ ins hz' ht (by linarith) (by ring),
        fun l => ?_⟩
      have hb : z l ≤ (1 - t)⁻¹ * (x l - t * v l) := hzy l
      rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr ht')] at hb
      change t * v l + (1 - t) * z l ≤ x l
      linarith
  · intro x hx r hr
    apply upper_bound (hn _ hr) _ hx
    intro y hy
    suffices y ∈ above (joinRows rows v) from this _ hr
    apply (join_iff ..).mpr
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨1, by simp, by simp⟩
    · have he := model.body.symm ▸ upper_mem hy
      exact ⟨0, by simp, fun q hq => by rw [zero_mul]; exact sub_nonneg.mpr (he q hq)⟩

/-- Definition `costRows` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
def costRows (V : ℕ) : ℕ → ℕ
  | 0 => V + 1
  | k + 1 => costRows V k + (costRows V k) ^ 2

/-- Theorem `costRows_mono` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem costRows_mono (V : ℕ) : Monotone (costRows V) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right ..)

/-- Theorem `upper_model` in the `UpperHull` stage of [OpenAI2026Hirsch]. -/
theorem upper_model (s : Finset (Values V)) (hs : ∀ v ∈ s, 0 ≤ v) :
    ∃ rows, Models rows s ∧ rows.card ≤ costRows V s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨insert (0, 1) (axes V), ⟨Finset.subset_insert .., ?_, ?_⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hr
        exact axis_nonneg l
    · ext x
      simp [above, upperHull]
    · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (Fintype.card_fin _)) 1)
  | @insert v s hv ih =>
    obtain ⟨rows, hm, hc⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    refine ⟨_, hm.join (hs v (by simp)), ?_⟩
    rw [Finset.card_insert_of_notMem hv, costRows]
    exact (join_size ..).trans (Nat.add_le_add hc (Nat.pow_le_pow_left hc _))

end Cslib.Polyhedra.Hirsch.Layer
