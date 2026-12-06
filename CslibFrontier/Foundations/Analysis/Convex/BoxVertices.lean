/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Analysis/Convex/Hull.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Coordinatewise affine maps send a box into the convex hull of the vertex images

Let `F : (ι → ℝ) → E` be **affine in each coordinate separately**: for every point `θ` and
coordinate `i`, the map `x ↦ F (update θ i x)` sends convex combinations to the same convex
combinations. Polynomials in which no variable occurs to a power above one (multi-affine
polynomials, such as `g c` or `R ℓ`) are of this kind, with values in any real vector space. Then
`F` maps the box `Icc lo hi` into the convex hull of the images of its `2 ^ card ι` vertices
(`mem_convexHull_image_of_update_affine`): split one coordinate at a time, writing `θ i` as a
convex combination of `lo i` and `hi i`.

This is the step from component tolerances to a matrix polytope: a state matrix `A (θ)` that is
multi-affine in the parameters lies, over the whole parameter box, in the convex hull of its values
at the corners. A map that is not affine in some coordinate, such as `θ ↦ 1 / θ` or
`θ ↦ θ₁ θ₂ / (θ₁ + θ₂)`, can leave this hull.

For real-valued functions the same splitting gives the extrema directly. `Cslib.IsMultiaffine g`
says that `g` is affine in each coordinate; then `g` attains its greatest value on the box at a
corner `Cslib.boxCorner lo hi e` (`Cslib.IsMultiaffine.exists_corner_ge`), so a lower bound at
every corner is a lower bound on the box (`Cslib.IsMultiaffine.le_of_forall_corner`).

## Main definitions

* `Cslib.IsMultiaffine`, `Cslib.boxCorner`.

## Main results

* `mem_convexHull_image_of_update_affine`: the box lies in the hull of the vertex images.
* `Cslib.IsMultiaffine.exists_corner_ge`, `Cslib.IsMultiaffine.le_of_forall_corner`: extrema of a
  multiaffine function on a box are attained at corners.
-/

public section

open Set Function

variable {ι E : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- **A coordinatewise affine map sends a box into the convex hull of its vertex images.** If
`F` is affine in each coordinate separately, then for every `θ` in the box `Icc lo hi` the value
`F θ` is a convex combination of the values `F v` at the vertices `v` of the box, the points with
`v i = lo i` or `v i = hi i` for every `i`. -/
theorem mem_convexHull_image_of_update_affine {F : (ι → ℝ) → E}
    (hF : ∀ (θ : ι → ℝ) (i : ι) (a b s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      F (update θ i (s * a + t * b)) = s • F (update θ i a) + t • F (update θ i b))
    {lo hi θ : ι → ℝ} (hθ : θ ∈ Icc lo hi) :
    F θ ∈ convexHull ℝ (F '' {v | ∀ i, v i = lo i ∨ v i = hi i}) := by
  have := Fintype.ofFinite ι
  set H := convexHull ℝ (F '' {v | ∀ i, v i = lo i ∨ v i = hi i})
  -- Induction on the set `S` of coordinates that are not yet at a vertex value.
  suffices h : ∀ S : Finset ι, ∀ θ ∈ Icc lo hi, (∀ i ∉ S, θ i = lo i ∨ θ i = hi i) → F θ ∈ H from
    h Finset.univ θ hθ fun i hi => absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun θ _ hv => subset_convexHull ℝ _ ⟨θ, fun i => hv i (Finset.notMem_empty i), rfl⟩
  | insert j S _ ih =>
    intro θ hθ hv
    have hlo : lo j ≤ θ j := hθ.1 j
    have hhi : θ j ≤ hi j := hθ.2 j
    -- Moving coordinate `j` to an end of its interval reaches the induction hypothesis.
    have hend : ∀ x, lo j ≤ x → x ≤ hi j → (x = lo j ∨ x = hi j) → F (update θ j x) ∈ H := by
      intro x h₁ h₂ hx
      refine ih _ ⟨fun i => ?_, fun i => ?_⟩ fun i hi => ?_
      · rcases eq_or_ne i j with rfl | h
        · simpa using h₁
        · simpa [update_of_ne h] using hθ.1 i
      · rcases eq_or_ne i j with rfl | h
        · simpa using h₂
        · simpa [update_of_ne h] using hθ.2 i
      · rcases eq_or_ne i j with rfl | h
        · simpa using hx
        · simpa [update_of_ne h] using hv i (by simp [h, hi])
    rcases (hlo.trans hhi).eq_or_lt with heq | hlt
    · have h := hend (θ j) hlo hhi (Or.inl (le_antisymm (heq ▸ hhi) hlo))
      rwa [update_eq_self] at h
    · have hd : 0 < hi j - lo j := sub_pos.2 hlt
      have hs : 0 ≤ (hi j - θ j) / (hi j - lo j) := div_nonneg (sub_nonneg.2 hhi) hd.le
      have ht : 0 ≤ (θ j - lo j) / (hi j - lo j) := div_nonneg (sub_nonneg.2 hlo) hd.le
      have hst : (hi j - θ j) / (hi j - lo j) + (θ j - lo j) / (hi j - lo j) = 1 := by
        field_simp
        ring
      have hc : (hi j - θ j) / (hi j - lo j) * lo j + (θ j - lo j) / (hi j - lo j) * hi j =
          θ j := by
        field_simp
        ring
      have h := hF θ j (lo j) (hi j) _ _ hs ht hst
      rw [hc, update_eq_self] at h
      rw [h]
      exact convex_convexHull ℝ _ (hend _ le_rfl hlt.le (Or.inl rfl))
        (hend _ hlt.le le_rfl (Or.inr rfl)) hs ht hst

namespace Cslib

/-- A function `g : (α → ℝ) → ℝ` is *multiaffine* if it is affine in each coordinate separately:
`g (update q i t) = (1 - t) * g (update q i 0) + t * g (update q i 1)`. -/
@[expose] def IsMultiaffine {α : Type*} [DecidableEq α] (g : (α → ℝ) → ℝ) : Prop :=
  ∀ (q : α → ℝ) (i : α) (t : ℝ),
    g (update q i t) = (1 - t) * g (update q i 0) + t * g (update q i 1)

/-- A multiaffine function maps a convex combination in one coordinate to the same convex
combination of values. -/
theorem IsMultiaffine.update_convex {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) (q : α → ℝ) (i : α) (a b s : ℝ) :
    g (update q i ((1 - s) * a + s * b)) =
      (1 - s) * g (update q i a) + s * g (update q i b) := by
  rw [hg q i ((1 - s) * a + s * b), hg q i a, hg q i b]
  ring

/-- The negation of a multiaffine function is multiaffine. -/
theorem IsMultiaffine.neg {α : Type*} [DecidableEq α] {g : (α → ℝ) → ℝ}
    (hg : IsMultiaffine g) : IsMultiaffine (fun q => -g q) := fun q i t => by
  dsimp only
  rw [hg q i t]
  ring

/-- Corner of a hypercube box `∏ i, [lo i, hi i]` indexed by `e : α → Bool`. -/
@[expose] def boxCorner {α : Type*} (lo hi : α → ℝ) (e : α → Bool) : α → ℝ :=
  fun i => if e i then hi i else lo i

/-- The corners of a nonempty box lie in the box. -/
theorem boxCorner_mem {α : Type*} {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i)
    (e : α → Bool) (i : α) : lo i ≤ boxCorner lo hi e i ∧ boxCorner lo hi e i ≤ hi i := by
  unfold boxCorner
  split_ifs
  · exact ⟨hle i, le_rfl⟩
  · exact ⟨le_rfl, hle i⟩

/-- On a closed hypercube box, a multiaffine function attains its maximum at some corner. -/
theorem IsMultiaffine.exists_corner_ge {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi : α → ℝ} (hle : ∀ i, lo i ≤ hi i)
    {u : α → ℝ} (hu : ∀ i, lo i ≤ u i ∧ u i ≤ hi i) :
    ∃ e : α → Bool, g u ≤ g (boxCorner lo hi e) := by
  let _ : Fintype α := Fintype.ofFinite α
  suffices h : ∀ (S : Finset α) (x : α → ℝ),
      (∀ i, lo i ≤ x i ∧ x i ≤ hi i) →
      (∀ i ∉ S, x i = lo i ∨ x i = hi i) →
      ∃ e : α → Bool, g x ≤ g (boxCorner lo hi e) by
    exact h Finset.univ u hu (fun i hi => absurd (Finset.mem_univ i) hi)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hsnap
    classical
    refine ⟨fun i => decide (x i = hi i), ?_⟩
    have hxeq : x = boxCorner lo hi (fun i => decide (x i = hi i)) := by
      funext i
      unfold boxCorner
      by_cases hhi : x i = hi i
      · simp [hhi]
      · simp [(hsnap i (Finset.notMem_empty i)).resolve_right hhi]
    exact hxeq ▸ le_rfl
  | insert a s has ih =>
    intro x hx hsnap
    have hge_endpoint : g x ≤ g (update x a (lo a)) ∨ g x ≤ g (update x a (hi a)) := by
      rcases eq_or_lt_of_le (hle a) with heq | hlt
      · have hxa : x a = lo a := le_antisymm ((hx a).2.trans heq.symm.le) (hx a).1
        left
        rw [← hxa, update_eq_self]
      · let θ : ℝ := (x a - lo a) / (hi a - lo a)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (hx a).1) (sub_pos.mpr hlt).le
        have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right (hx a).2 _)
        have hcomb : (1 - θ) * lo a + θ * hi a = x a := by
          dsimp only [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hgx : g x = (1 - θ) * g (update x a (lo a)) + θ * g (update x a (hi a)) := by
          have := hg.update_convex x a (lo a) (hi a) θ
          rwa [hcomb, update_eq_self] at this
        rcases le_total (g (update x a (lo a))) (g (update x a (hi a))) with hle_g | hle_g
        · right; rw [hgx]; nlinarith
        · left; rw [hgx]; nlinarith
    rcases hge_endpoint with hlo_ge | hhi_ge
    · obtain ⟨e, he⟩ := ih (update x a (lo a))
        (fun i => by
          rcases eq_or_ne i a with rfl | hia
          · simp [hle i]
          · simpa [update_of_ne hia] using hx i)
        (fun i his => by
          rcases eq_or_ne i a with rfl | hia
          · left; simp
          · simpa [update_of_ne hia] using hsnap i (by simp [hia, his]))
      exact ⟨e, hlo_ge.trans he⟩
    · obtain ⟨e, he⟩ := ih (update x a (hi a))
        (fun i => by
          rcases eq_or_ne i a with rfl | hia
          · simp [hle i]
          · simpa [update_of_ne hia] using hx i)
        (fun i his => by
          rcases eq_or_ne i a with rfl | hia
          · right; simp
          · simpa [update_of_ne hia] using hsnap i (by simp [hia, his]))
      exact ⟨e, hhi_ge.trans he⟩

/-- **A lower bound at every corner is a lower bound on the box**, for a multiaffine function. -/
theorem IsMultiaffine.le_of_forall_corner {α : Type*} [Finite α] [DecidableEq α]
    {g : (α → ℝ) → ℝ} (hg : IsMultiaffine g) {lo hi u : α → ℝ}
    (hu : ∀ i, lo i ≤ u i ∧ u i ≤ hi i) {c : ℝ} (hc : ∀ e, c ≤ g (boxCorner lo hi e)) :
    c ≤ g u := by
  obtain ⟨e, he⟩ := hg.neg.exists_corner_ge (fun i => (hu i).1.trans (hu i).2) hu
  linarith [hc e]

end Cslib
