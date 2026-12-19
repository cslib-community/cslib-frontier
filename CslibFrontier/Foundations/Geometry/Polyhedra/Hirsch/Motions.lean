/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Prices

/-!
# Hirsch construction: `Motions`

Formalizes the `Motions` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `Motion`, `Fixed`.

## Main results

* `Fixed.rigid`, `Motion.floor`, `Motion.contest`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Motions` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer.SampleData

variable {L V : ℕ} {code : Bundles L V} {par : Parameters code}
  (data : SampleData par) (z p : Values V)

/-- `Motion` in the `Motions` stage of [OpenAI2026Hirsch]. -/
structure Motion (w v f g : Values V) : Prop where
  /-- Field `first` of `Motion`. -/
  first : ∀ l, z l ≤ par.mu → w l = 0 ∧ f l = 0
  /-- Field `coarse` of `Motion`. -/
  coarse : ∀ c ∈ data.cuts, ∀ mask, dot (replace par.M c mask) z = 1 →
    dot (replace par.M c mask) w = 0
  /-- Field `second` of `Motion`. -/
  second : ∀ l, data.cost p l ≤ -(3 * par.lam / 4) → g l = 0
  /-- Field `low` of `Motion`. -/
  low : ∀ l, data.cost p l ≤ par.lam / 4 → v l = 0
  /-- Field `locked` of `Motion`. -/
  locked : ∀ l, data.Locked p l → v l = 0
  /-- Field `priceLink` of `Motion`. -/
  priceLink : ∀ l, p l = z l - 3 * par.mu → v l = w l
  /-- Field `firstLink` of `Motion`. -/
  firstLink : ∀ l, par.sigma ≤ z l → f l = 0
  /-- Field `secondLink` of `Motion`. -/
  secondLink : ∀ l, par.lam < data.cost p l → g l = 0

/-- Definition `Fixed` in the `Motions` stage of [OpenAI2026Hirsch]. -/
def Fixed : Prop :=
  ∀ w v f g, data.Motion z p w v f g → w = 0 ∧ v = 0 ∧ f = 0 ∧ g = 0

variable {data z p}

/-- Theorem `Fixed.rigid` in the `Motions` stage of [OpenAI2026Hirsch]. -/
theorem Fixed.rigid (fix : data.Fixed z p) (hf : data.Prices z p) : data.Rigid z p := by
  classical
  have nonzero : ∀ l : Fin V, (Pi.single l 1 : Values V) ≠ 0 := by
    intro l he
    simpa using congrFun he l
  have blank : data.Motion z p 0 0 0 0 := by constructor <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dir hz hp hl hc
    exact (fix dir dir 0 0 ⟨fun l hh => ⟨hz l hh, rfl⟩, hc, blank.second, hp, hl, fun _ _ => rfl,
      blank.firstLink, blank.secondLink⟩).1
  · intro l hl
    by_contra! hn
    apply nonzero l
    have hm : data.Motion z p 0 0 (Pi.single l 1) 0 := {
      blank with
      first := fun j hj => ⟨rfl, by
        have hne : j ≠ l := fun h => hn.not_ge (h ▸ hj)
        simp [hne]⟩
      firstLink := fun j hj => by
        have hne : j ≠ l := fun h => hl.not_ge (h ▸ hj)
        simp [hne] }
    exact (fix _ _ _ _ hm).2.2.1
  · intro l hl
    by_contra! hn
    apply nonzero l
    have hm : data.Motion z p 0 0 0 (Pi.single l 1) := {
      blank with
      second := fun j hj => by
        have hne : j ≠ l := fun h => hl.not_ge (h ▸ hj)
        simp [hne]
      secondLink := fun j hj => by
        have hne : j ≠ l := fun h => hn.not_gt (h ▸ hj)
        simp [hne] }
    exact (fix _ _ _ _ hm).2.2.2
  · intro l hz hl
    by_contra hn
    apply nonzero l
    have hm : data.Motion z p 0 (Pi.single l 1) 0 0 := {
      blank with
      low := fun j hj => by
        have hne : j ≠ l := fun h => by
          subst h
          linarith [par.lpos]
        simp [hne]
      locked := fun j hj => by
        have hne : j ≠ l := fun h => hn (h ▸ hj)
        simp [hne]
      priceLink := fun j hj => by
        have hne : j ≠ l := fun h => by
          subst h
          linarith [hf.floor j, par.priceSmall]
        simp [hne] }
    exact (fix _ _ _ _ hm).2.1

/-- Theorem `Motion.floor` in the `Motions` stage of [OpenAI2026Hirsch]. -/
theorem Motion.floor {w v f g} (hm : data.Motion z p w v f g) (l : Fin V)
    (he : p l = -(par.K * par.eps)) : v l = 0 := by
  apply hm.low
  unfold cost
  rw [he, ← neg_mul, mul_div_cancel_right₀ _ par.epos.ne']
  linarith [data.current.2, (data.range data.site).1, par.lpos, par.lsmall]

/-- Theorem `Motion.contest` in the `Motions` stage of [OpenAI2026Hirsch]. -/
theorem Motion.contest {w v f g} (hm : data.Motion z p w v f g) (e : code.Contest)
    (he : code.bid par.q e (data.u p e.1) = 0) : code.bid par.q e v = 0 :=
  code.bid_zero fun l hl => hm.locked l ⟨e, hl, he⟩

end Cslib.Polyhedra.Hirsch.Layer.SampleData
