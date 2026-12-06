/-
Copyright (c) 2026 Erik Demaine, OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Preservation of polygonal route contacts

## Main definitions

* `Cslib.Polygonal.Route.OpenSegmentsThrough` indexes open segments passing through a point.
* `Cslib.Polygonal.Route.PreservesContactsOn` records equality of support and crossing parity
  on a protected set. Replacement visits lift to source visits, and replacement open segments
  embed into source segments on the same supporting lines.

## Main results

* `Cslib.Polygonal.Route.PreservesContactsOn.mono` restricts these guarantees to a subset.
-/

public section

namespace Cslib.Polygonal.Route

/-- The indices of the open segments of `p` containing `w`. -/
abbrev OpenSegmentsThrough (p : Route) (w : ℂ) :=
  {i : Fin p.segments // w ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ)}

/-- Contact data preserved when replacing the source route `p` by `q` on a protected set. -/
structure PreservesContactsOn (p q : Route) (K : Set ℂ) : Prop where
  /-- The two continuous supports agree on the protected set. -/
  support_eq : q.support ∩ K = p.support ∩ K
  /-- Crossing parity with any observer route in the protected set is unchanged. -/
  parity_eq : ∀ r : Route, r.support ⊆ K → q.intersectionParity r = p.intersectionParity r
  /-- Each protected visit comes from a source visit with the same interior status. -/
  visits : ∀ (i : Fin q.segments) {t : ℝ}, t ∈ Set.Icc 0 1 → q.eval i t ∈ K →
    ∃ (j : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ p.eval j u = q.eval i t ∧
      (t ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1)
  /-- Open segments through each protected point inject into the source open segments
  there, retaining supporting lines. -/
  open_segments : ∀ z ∈ K,
    ∃ f : q.OpenSegmentsThrough z ↪ p.OpenSegmentsThrough z,
      ∀ i, affineSpan ℝ ({q.point i.val.castSucc, q.point i.val.succ} : Set ℂ) =
        affineSpan ℝ ({p.point (f i).val.castSucc, p.point (f i).val.succ} : Set ℂ)

/-- Preserving contacts on a set preserves them on each of its subsets. -/
theorem PreservesContactsOn.mono {p q : Route} {K L : Set ℂ}
    (h : PreservesContactsOn p q K) (hLK : L ⊆ K) : PreservesContactsOn p q L where
  support_eq := Set.inter_eq_inter_mono_right h.support_eq hLK
  parity_eq r hr := h.parity_eq r (hr.trans hLK)
  visits i _ ht hz := h.visits i ht (hLK hz)
  open_segments w hw := h.open_segments w (hLK hw)

end Cslib.Polygonal.Route
