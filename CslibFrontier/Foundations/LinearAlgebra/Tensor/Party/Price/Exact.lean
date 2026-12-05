/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed

/-!
# Exact wire prices and prices in bits

A binary wire in the spectral spaces of [OpenAI2026EuclideanSpectrum, §2.2] costs exactly the
distance between its endpoints. This extra condition on a priced space puts its distance in the
existing cone of prices. The price in bits gives the zero tensor value `⊥` and converts the
natural logarithm used by `PricedSpace.price` to the base-two logarithm used in the paper.
-/

public section

namespace Cslib.PartyTensor.PricedSpace

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The scaled exponent of every binary wire equals its distance, including coincident ends. -/
structure HasExactWirePrices : Prop where
  /-- A binary wire costs the distance between its two sites. -/
  wire_eq_dist : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (a b : I),
    P.scale z * (P.point z).wireExponent a b = dist (z a) (z b)

/-- Exact wire calibration puts the distance itself in the cone of spectral prices. -/
theorem HasExactWirePrices.isPrice_dist {P : PricedSpace K X} (h : P.HasExactWirePrices) :
    IsPrice K (dist : X → X → ℝ) := by
  apply isPrice_of_finset
  intro S
  classical
  let e := Fintype.equivFin S
  let z := Subtype.val ∘ e.symm
  simpa only [h.wire_eq_dist z, z, Function.comp_apply, Equiv.symm_apply_apply] using
    (((isPrice_wireExponent (P.point z)).smul (P.scale_nonneg z)).comp e)

/-- A positive-dimensional wire costs its length times the logarithm of its dimension. -/
theorem HasExactWirePrices.price_wire {P : PricedSpace K X} (h : P.HasExactWirePrices)
    (z : I → X) (a b : I) {n : ℕ} (hn : 0 < n) :
    P.price z (wire K n a b) = dist (z a) (z b) * Real.log n := by
  rw [price, (P.point z).apply_wire a b hn, Real.log_rpow (Nat.cast_pos.mpr hn), ← mul_assoc,
    h.wire_eq_dist z]

open Classical in
/-- Price measured in bits. A zero array has price minus infinity. -/
@[expose] noncomputable def priceBits (z : I → X) (t : PartyTensor K I) : WithBot ℝ :=
  if ∃ x, t.entry x ≠ 0 then ↑(P.price z t / Real.log 2) else ⊥

/-- Precisely the zero array has price minus infinity. This also covers empty index types. -/
theorem priceBits_eq_bot_iff (z : I → X) (t : PartyTensor K I) :
    P.priceBits z t = ⊥ ↔ ∀ x, t.entry x = 0 := by
  classical
  by_cases h : ∃ x, t.entry x ≠ 0
  · obtain ⟨x, hx⟩ := h
    simp [priceBits, show ∃ y, t.entry y ≠ 0 from ⟨x, hx⟩, show ¬ ∀ y, t.entry y = 0 from
      fun h => hx (h x)]
  · simpa [priceBits, h] using not_exists.mp h

/-- Regrouping the legs or adding an unoccupied site preserves the extended price in bits. -/
theorem priceBits_push (z : I → X) (π : J → I) (t : PartyTensor K J) :
    P.priceBits z (push π t) = P.priceBits (z ∘ π) t := by
  classical
  have h : (∃ x, (push π t).entry x ≠ 0) ↔ ∃ y, t.entry y ≠ 0 :=
    ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨y, hy⟩ => ⟨fun _ j => y j.val, hy⟩⟩
  simp only [priceBits, h, P.price_push]

/-- A nonzero tensor all of whose legs are at one site costs zero bits. -/
theorem priceBits_const (a : X) {t : PartyTensor K I} {x : ∀ i, t.Index i} (h : t.entry x ≠ 0) :
    P.priceBits (fun _ => a) t = 0 := by
  classical
  simp [priceBits, P.price_const a h, show ∃ y, t.entry y ≠ 0 from ⟨x, h⟩]

/-- A positive-dimensional wire costs its length times the number of bits in its label. -/
theorem HasExactWirePrices.priceBits_wire {P : PricedSpace K X} (h : P.HasExactWirePrices)
    (z : I → X) (a b : I) {n : ℕ} (hn : 0 < n) :
    P.priceBits z (wire K n a b) = ↑(dist (z a) (z b) * Real.logb 2 n) := by
  classical
  have hw : ∃ x, (wire K n a b).entry x ≠ 0 := by
    refine ⟨fun _ _ => ⟨0, hn⟩, ?_⟩
    change (unit K (Fin 2) n).entry (fun _ => ⟨0, hn⟩) ≠ 0
    simp [unit_entry]
  simp only [priceBits, ite_eq_left hw, h.price_wire z a b hn, Real.logb, mul_div_assoc]

end Cslib.PartyTensor.PricedSpace
