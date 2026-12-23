/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.Continuity
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-! # Convex functions and convex hulls

Compositions and finite sums of convex functions, the convex hull of a finite family, and the
maximum principle, over any
ordered field. Jensen's inequality itself is Mathlib's `ConvexOn.map_sum_le`.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

open _root_.Finset

variable {𝕜 E β ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup β]
    [PartialOrder β]
  [Module 𝕜 β] {s s' : Set E} {f : E → β}

open _root_.ConvexOn in
/-- An increasing convex function of a convex function is convex. -/
theorem ConvexOn.comp_of_mapsTo {φ : β → β} {t : Set β} (hφ : ConvexOn 𝕜 t φ) (hf : ConvexOn 𝕜 s f)
    (mono : MonotoneOn φ t) (hst : Set.MapsTo f s t) : ConvexOn 𝕜 s (φ ∘ f) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb h =>
    (mono (hst (hf.1 hx hy ha hb h)) (hφ.1 (hst hx) (hst hy) ha hb h) (hf.2 hx hy ha hb h)).trans
      (hφ.2 (hst hx) (hst hy) ha hb h)⟩

open _root_.ConcaveOn in
/-- An increasing concave function of a concave function is concave. -/
theorem ConcaveOn.comp_of_mapsTo {φ : β
    → β} {t : Set β} (hφ : ConcaveOn 𝕜 t φ) (hf : ConcaveOn 𝕜 s f)
    (mono : MonotoneOn φ t) (hst : Set.MapsTo f s t) : ConcaveOn 𝕜 s (φ ∘ f) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb h => (hφ.2 (hst hx) (hst hy) ha hb h).trans
    (mono (hφ.1 (hst hx) (hst hy) ha hb h) (hst (hf.1 hx hy ha hb h)) (hf.2 hx hy ha hb h))⟩

variable [IsOrderedAddMonoid β]

theorem convexOn_sum {t : Finset ι} {f : ι → E → β} (hs : Convex 𝕜 s) (hf : ∀ i ∈ t,
    ConvexOn 𝕜 s (f i)) :
    ConvexOn 𝕜 s fun x => ∑ i ∈ t, f i x :=
  ⟨hs, fun _ hx _ hy _ _ ha hb h => by
    rw [smul_sum, smul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => (hf i hi).2 hx hy ha hb h⟩

theorem concaveOn_sum {t : Finset ι} {f : ι → E → β} (hs : Convex 𝕜 s) (hf : ∀ i ∈ t,
    ConcaveOn 𝕜 s (f i)) :
    ConcaveOn 𝕜 s fun x => ∑ i ∈ t, f i x :=
  ⟨hs, fun _ hx _ hy _ _ ha hb h => by
    rw [smul_sum, smul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => (hf i hi).2 hx hy ha hb h⟩

variable [PosSMulMono 𝕜 β]

open _root_.ConvexOn Cslib.CryptoNotes.ConvexOn in
/-- The maximum principle: a bound on a convex function extends from a set to its convex hull. -/
theorem ConvexOn.le_of_mem_convexHull (hf : ConvexOn 𝕜 s f) (h : s' ⊆ s) {r : β} (hr : ∀ y ∈ s',
    f y ≤ r) {x : E}
    (hx : x ∈ convexHull 𝕜 s') : f x ≤ r :=
  (convexHull_min (t := {x ∈ s | f x ≤ r}) (fun y hy => ⟨h hy, hr y hy⟩) (hf.convex_le r) hx).2

open _root_.ConcaveOn Cslib.CryptoNotes.ConcaveOn in
theorem ConcaveOn.le_of_mem_convexHull (hf : ConcaveOn 𝕜 s f) (h : s' ⊆ s) {r : β} (hr : ∀ y ∈ s',
    r ≤ f y) {x : E}
    (hx : x ∈ convexHull 𝕜 s') : r ≤ f x :=
  (convexHull_min (t := {x ∈ s | r ≤ f x}) (fun y hy => ⟨h hy, hr y hy⟩) (hf.convex_ge r) hx).2

/-- The convex hull of finitely many points is the set of their convex combinations. -/
theorem mem_convexHull_range_iff [IsStrictOrderedRing 𝕜] {p : ι → E} [Fintype ι] {x : E} :
    x ∈ convexHull 𝕜 (Set.range p) ↔ ∃ w : ι → 𝕜, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i,
        w i • p i = x := by
  classical
  refine ⟨fun hx =>
      ?_, fun ⟨w, h₀, h₁, e⟩ => mem_convexHull_of_exists_fintype w p h₀ h₁ Set.mem_range_self e⟩
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, h₀, h₁, rfl⟩ := hx
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => ?_, ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    exacts [h₀ i h, le_rfl]
  · simpa [Finset.sum_ite_mem] using h₁
  · rw [Finset.affineCombination_eq_linear_combination s p w h₁]
    simp [ite_smul, Finset.sum_ite_mem]

end Cslib.CryptoNotes
