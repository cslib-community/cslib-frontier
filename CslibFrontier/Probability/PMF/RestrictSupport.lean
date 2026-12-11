/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF

/-!
# Restricting a `PMF` to Its Support Subtype

Packages any `p : PMF R` as a probability mass function on its support subtype
`{r : R // r ∈ p.support}` (`PMF.restrictSupport`), together with its evaluation equation
(`restrictSupport_apply`) and subtype-inclusion pushforward (`restrictSupport_map_val`).

## Main definitions

* `Cslib.Probability.PMF.restrictSupport`: restriction of a `PMF` to its support subtype (with
  `@[simp]` accessor `restrictSupport_apply`).

## Main results

* `Cslib.Probability.PMF.restrictSupport_map_val`: pushing `p.restrictSupport` forward along
  `Subtype.val` recovers `p`.
-/

public section

namespace Cslib.Probability.PMF

/-- Restrict a `PMF` to its support subtype `{r : R // r ∈ p.support}`. -/
noncomputable def restrictSupport {R : Type*} (p : PMF R) : PMF {r : R // r ∈ p.support} :=
  ⟨fun r => p r.val, by
    change HasSum (p ∘ Subtype.val) 1
    rw [hasSum_subtype_iff_indicator]
    convert _root_.PMF.hasSum_coe_one p using 1
    funext r
    by_cases hr : r ∈ p.support
    · simp [Set.indicator_of_mem hr]
    · simp [hr, (_root_.PMF.apply_eq_zero_iff p r).mpr hr]⟩

/-- Probability mass of `p.restrictSupport` at a supported element. -/
@[simp]
theorem restrictSupport_apply {R : Type*} (p : PMF R) (r : {r : R // r ∈ p.support}) :
    restrictSupport p r = p r.val := by
  rfl

/-- Pushing `restrictSupport p` forward along `Subtype.val` recovers `p`. -/
theorem restrictSupport_map_val {R : Type*} (p : PMF R) :
    (restrictSupport p).map Subtype.val = p := by
  classical
  ext r
  rw [_root_.PMF.map_apply]
  by_cases hr : r ∈ p.support
  · rw [tsum_eq_single (⟨r, hr⟩ : {r : R // r ∈ p.support})]
    · simp only [↓reduceIte, restrictSupport_apply]
    · intro x hx
      have hne : r ≠ x.val := fun h => hx (Subtype.ext h.symm)
      simp [hne]
  · have hzero : ∀ x : {r : R // r ∈ p.support},
        (if r = x.val then restrictSupport p x else 0) = 0 := fun x => by
      have hne : r ≠ x.val := fun h => hr (h ▸ x.property)
      simp [hne]
    rw [tsum_congr hzero, tsum_zero]
    exact ((_root_.PMF.apply_eq_zero_iff p r).mpr hr).symm

end Cslib.Probability.PMF
