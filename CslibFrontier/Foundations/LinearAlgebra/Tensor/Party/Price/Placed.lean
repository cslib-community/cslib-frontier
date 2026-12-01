/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Prices of tensors placed in a space

A *priced space* (`Cslib.PartyTensor.PricedSpace`) is a pseudometric space `X` with a spectral
point `φ_z` for every finite family `z` of points, compatibly with grouping legs, and a scale
`D > 0`. A tensor whose party `p` is placed at `z p` has the *price* `H(t; z) = D log φ_z(t)`
(`Cslib.PartyTensor.PricedSpace.price`), as in [OpenAI2026HamiltonianPermanent, Section 2.1]; the
price of the zero tensor, `-∞` there, is not used here.

The rules (P1) of prices follow from the axioms of spectral points: a restriction does not raise
the price (`PricedSpace.price_le_of_le`), prices add on products (`PricedSpace.price_mul`), and a
nonzero tensor with all its legs at one point has price zero (`PricedSpace.price_const`). The
structure assumes, as the spectral spaces of [OpenAI2026HamiltonianPermanent, Section 2.1] do, that
a wire costs at most its length: `D` times the wire exponent of two points is at most their
distance (`PricedSpace.wire_le`; the paper has equality). The transport rule (P2) of
[OpenAI2026HamiltonianPermanent, Lemma 2.1], `|H(t; z) - H(t; z')| ≤ ∑ p, d(z p, z' p) log q_p`
for local dimensions `q_p`, follows by the paper's proof (`PricedSpace.transport`): place the legs
at both families at once and move each leg along a wire of its dimension
(`Cslib.PartyTensor.SpectralPoint.apply_push_le`). The other parts of that lemma, the sum rule
(P3) and the closedness of price sublevels, are not formalized here.

The *weighted price* of a tensor with real weights on the letters of its legs
[OpenAI2026HamiltonianPermanent, Equation (11.1)] is the supremum over `h ≥ 1` and the weights
`w` of `(H([t^{⊗h}]_w; z) + ∑ p, w p) / h`, where the *sector* `[t^{⊗h}]_w` projects each leg of
the grouped power onto the words of weight `w p` (`PartyTensor.sector`,
`PricedSpace.weightedPrice`). Zero sectors are left out, and the supremum is taken in `EReal`.

## Main definitions

* `Cslib.PartyTensor.PricedSpace`: spectral points on the finite families of points of a space.
* `Cslib.PartyTensor.PricedSpace.price`: the price of a placed tensor.
* `Cslib.PartyTensor.sector`: a sector of a grouped power.
* `Cslib.PartyTensor.PricedSpace.weightedPrice`: the weighted price.

## Main results

* `Cslib.PartyTensor.PricedSpace.price_push`, `PricedSpace.price_le_of_le`,
  `PricedSpace.price_mul`, `PricedSpace.price_const`: the rules (P1).
* `Cslib.PartyTensor.PricedSpace.transport`: transport (P2) [OpenAI2026HamiltonianPermanent,
  Lemma 2.1].
* `Cslib.PartyTensor.PricedSpace.price_le_card_log`: a nonzero tensor at points within distance
  one of a single point costs at most the logarithms of its local dimensions.
* `Cslib.PartyTensor.PricedSpace.le_weightedPrice`: each nonzero sector bounds the weighted price
  from below; `PricedSpace.weightedPrice_ne_bot`: so does each nonzero entry.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.1, Lemma 2.1
  and Equation (11.1)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor

open Finset

/-- A *priced space*: a pseudometric space with a spectral point on the tensors over each finite
family of points, the same after grouping legs, and a scale, such that the price of a wire is at
most its length: `D` times the wire exponent between two points is at most their distance. This is
the defining property of the spectral spaces of [OpenAI2026HamiltonianPermanent, Section 2.1]
(there the prices induce the distances, an equality). -/
structure PricedSpace (K : Type) [Field K] (X : Type*) [PseudoMetricSpace X] where
  /-- The spectral point on the tensors over a finite family of points. -/
  point : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → SpectralPoint K I
  /-- The scale `D` of the prices. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- Legs at the same point are grouped: giving the legs of `t` to the parties `π` and placing the
  parties at `z` is placing the legs at `z ∘ π`. -/
  point_push : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (z : I → X) (π : J → I) (t : PartyTensor K J), point z (push π t) = point (z ∘ π) t
  /-- **Wires cost at most their length**: `D` times the wire exponent of two points is at most
  their distance. -/
  wire_le : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (a b : I),
    scale * (point z).wireExponent a b ≤ dist (z a) (z b)

open Classical in
/-- The *sector* `[t^{⊗h}]_w` of the `h`-th grouped power of `t`, for weights `wt` on the letters
of the legs: each leg `p` projected onto the words of weight `w p`, the weight of a word being the
sum of the weights of its letters. -/
@[expose] noncomputable def sector {K : Type} [CommSemiring K] {I : Type} (t : PartyTensor K I)
    (wt : ∀ p, t.Index p → ℝ) (h : ℕ) (w : I → ℝ) : PartyTensor K I :=
  (t ^ h).withEntry fun x =>
    if ∀ p, ∑ e : Fin h, wt p (x p e) = w p then (t ^ h).entry x else 0

namespace PricedSpace

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (P : PricedSpace K X)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The *price* `H(t; z) = D log φ_z(t)` of a tensor whose party `p` is placed at `z p`. -/
noncomputable def price (z : I → X) (t : PartyTensor K I) : ℝ :=
  P.scale * Real.log (P.point z t)

/-- Grouping legs at their points does not change the price. -/
theorem price_push (z : I → X) (π : J → I) (t : PartyTensor K J) :
    P.price z (push π t) = P.price (z ∘ π) t := by
  rw [price, price, P.point_push]

/-- Moving the legs one way: the price at `z` is at most the price at `z'` plus the transport
cost. The legs of `t` are placed at both families at once, on the parties `I ⊕ I`, and each leg is
moved along a wire of its dimension (`Cslib.PartyTensor.SpectralPoint.apply_push_le`). -/
private theorem price_le_price_add (z z' : I → X) (t : PartyTensor K I) (y : ∀ p, t.Index p)
    (hy : t.entry y ≠ 0) :
    P.scale * Real.log (P.point z t) ≤
      P.scale * Real.log (P.point z' t) +
        ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · have : z = z' := funext fun p => (hI.false p).elim
    subst this
    simp
  set F := P.point (Sum.elim z z')
  have hz : P.point z t = F (push Sum.inl t) := by rw [P.point_push]; rfl
  have hz' : P.point z' t = F (push Sum.inr t) := by rw [P.point_push]; rfl
  have h1 : 1 ≤ P.point z' t := (P.point z').toUpperFunctional.one_le hy
  have hq (p : I) : (1 : ℝ) ≤ Fintype.card (t.Index p) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y p⟩
  have hle := F.apply_push_le Sum.inl Sum.inr t
  rw [← hz, ← hz'] at hle
  have hpos : 0 < ∏ p, (Fintype.card (t.Index p) : ℝ) ^ F.wireExponent (Sum.inl p) (Sum.inr p) :=
    Finset.prod_pos fun p _ => Real.rpow_pos_of_pos (by linarith [hq p]) _
  have hlog : Real.log (P.point z t) ≤
      ∑ p, F.wireExponent (Sum.inl p) (Sum.inr p) * Real.log (Fintype.card (t.Index p)) +
        Real.log (P.point z' t) := by
    have h0 : 0 < P.point z t := lt_of_lt_of_le one_pos ((P.point z).toUpperFunctional.one_le hy)
    refine (Real.log_le_log h0 hle).trans_eq ?_
    rw [Real.log_mul hpos.ne' (by linarith), Real.log_prod (fun p _ =>
      (Real.rpow_pos_of_pos (by linarith [hq p]) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Real.log_rpow (by linarith [hq p]) _
  have hwire (p : I) : P.scale * F.wireExponent (Sum.inl p) (Sum.inr p) ≤ dist (z p) (z' p) :=
    P.wire_le (Sum.elim z z') (Sum.inl p) (Sum.inr p)
  calc P.scale * Real.log (P.point z t)
      ≤ P.scale * (∑ p, F.wireExponent (Sum.inl p) (Sum.inr p) *
          Real.log (Fintype.card (t.Index p)) + Real.log (P.point z' t)) :=
        mul_le_mul_of_nonneg_left hlog P.scale_pos.le
    _ = P.scale * Real.log (P.point z' t) + ∑ p, (P.scale * F.wireExponent (Sum.inl p)
          (Sum.inr p)) * Real.log (Fintype.card (t.Index p)) := by
        rw [mul_add, Finset.mul_sum, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ P.scale * Real.log (P.point z' t) +
          ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) := by
        gcongr with p
        exact hwire p

/-- **Transport** (P2) [OpenAI2026HamiltonianPermanent, Lemma 2.1]: moving the legs of a nonzero
tensor changes its price by at most the distances moved times the logarithms of the local
dimensions. -/
theorem transport (z z' : I → X) (t : PartyTensor K I) (y : ∀ p, t.Index p)
    (hy : t.entry y ≠ 0) :
    |P.scale * Real.log (P.point z t) - P.scale * Real.log (P.point z' t)| ≤
      ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.price_le_price_add z z' t y hy]
  · have := P.price_le_price_add z' z t y hy
    simp only [dist_comm (z' _)] at this
    linarith

/-- The spectral point is at least one at a nonzero tensor. -/
theorem one_le_point [Nonempty I] (z : I → X) {t : PartyTensor K I} {y : ∀ p, t.Index p}
    (h : t.entry y ≠ 0) : 1 ≤ P.point z t :=
  (P.point z).toUpperFunctional.one_le h

/-- **(P1), restrictions.** A nonzero restriction of a tensor costs at most the tensor. -/
theorem price_le_of_le [Nonempty I] (z : I → X) {s t : PartyTensor K I} (hst : s ≤ t)
    {y : ∀ p, s.Index p} (hs : s.entry y ≠ 0) : P.price z s ≤ P.price z t := by
  have h1 := P.one_le_point z hs
  have h2 : P.point z s ≤ P.point z t := (P.point z).toUpperFunctional.monotone hst
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h2) P.scale_pos.le

/-- **(P1), products.** Prices add on products of nonzero tensors. -/
theorem price_mul [Nonempty I] (z : I → X) {s t : PartyTensor K I} {y : ∀ p, s.Index p}
    {y' : ∀ p, t.Index p} (hs : s.entry y ≠ 0) (ht : t.entry y' ≠ 0) :
    P.price z (s * t) = P.price z s + P.price z t := by
  have h1 := P.one_le_point z hs
  have h2 := P.one_le_point z ht
  have hmul : P.point z (s * t) = P.point z s * P.point z t := (P.point z).map_mul s t
  rw [price, price, price, hmul, Real.log_mul (by positivity) (by positivity), mul_add]

/-- A nonzero tensor over a single party is equivalent to `1`, so a spectral point is `1` there. -/
private theorem point_unit (z : Unit → X) {s : PartyTensor K Unit} {y : ∀ p, s.Index p}
    (hs : s.entry y ≠ 0) : P.point z s = 1 := by
  have hle : s ≤ 1 := by
    refine ⟨fun p a _ => s.entry fun q => (Subsingleton.elim p q) ▸ a, fun x => ?_⟩
    simp only [localApply, Finset.univ_unique, Finset.prod_singleton, one_entry, mul_one]
    have hone : Fintype.card (∀ p : Unit, (1 : PartyTensor K Unit).Index p) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨fun _ => (), fun _ => funext fun _ => rfl⟩
    rw [Finset.sum_const, Finset.card_univ, hone, one_smul]
  have h1 : P.point z s ≤ 1 := by
    have := (P.point z).toUpperFunctional.monotone hle
    rwa [(P.point z).map_one] at this
  exact le_antisymm h1 (P.one_le_point z hs)

/-- **(P1), one point.** A nonzero tensor with all its legs at one point has price zero. -/
theorem price_const (z₀ : X) {t : PartyTensor K I} {y : ∀ p, t.Index p} (h : t.entry y ≠ 0) :
    P.price (fun _ => z₀) t = 0 := by
  have hpush := P.price_push (fun _ : Unit => z₀) (fun _ : I => ()) t
  rw [show ((fun _ : Unit => z₀) ∘ fun _ : I => ()) = fun _ => z₀ from rfl] at hpush
  have hs : (push (fun _ : I => ()) t).entry (fun _ j => y j.val) ≠ 0 := h
  rw [← hpush, price, P.point_unit _ hs, Real.log_one, mul_zero]

/-- A nonzero tensor whose parties are placed within distance one of a single point costs at most
the sum of the logarithms of its local dimensions: (P1) at that point, then (P2). -/
theorem price_le_card_log (z : I → X) (o : X) (hz : ∀ p, dist (z p) o ≤ 1)
    {t : PartyTensor K I} {y : ∀ p, t.Index p} (h : t.entry y ≠ 0) :
    P.price z t ≤ ∑ p, Real.log (Fintype.card (t.Index p)) := by
  have htr := P.transport z (fun _ => o) t y h
  have h0 := P.price_const o h
  rw [price] at h0
  have hle := (le_abs_self _).trans htr
  rw [h0, sub_zero] at hle
  refine hle.trans (Finset.sum_le_sum fun p _ => ?_)
  have hcard : (1 : ℝ) ≤ Fintype.card (t.Index p) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y p⟩
  exact mul_le_of_le_one_left (Real.log_nonneg hcard) (hz p)

/-- The *weighted price* of `t` with weights `wt` on the letters of its legs, placed at `z`
[OpenAI2026HamiltonianPermanent, Equation (11.1)]: the supremum over `h ≥ 1` and `w` of
`(H([t^{⊗h}]_w; z) + ∑ p, w p) / h`, over the nonzero sectors. -/
noncomputable def weightedPrice (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) :
    EReal :=
  ⨆ (h : ℕ) (_ : 1 ≤ h) (w : I → ℝ) (_ : ∃ x, (t.sector wt h w).entry x ≠ 0),
    (((P.price z (t.sector wt h w) + ∑ p, w p) / h : ℝ) : EReal)

/-- Each nonzero sector bounds the weighted price from below. -/
theorem le_weightedPrice (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {h : ℕ}
    (hh : 1 ≤ h) (w : I → ℝ) {x} (hx : (t.sector wt h w).entry x ≠ 0) :
    (((P.price z (t.sector wt h w) + ∑ p, w p) / h : ℝ) : EReal) ≤ P.weightedPrice z t wt :=
  le_iSup_of_le h <| le_iSup_of_le hh <| le_iSup_of_le w <| le_iSup_of_le ⟨x, hx⟩ le_rfl

/-- A tensor with a nonzero entry has a weighted price above `⊥`: its sector of `h = 1` at the
weights of that entry is nonzero. -/
theorem weightedPrice_ne_bot (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ)
    {x : ∀ p, t.Index p} (hx : t.entry x ≠ 0) : P.weightedPrice z t wt ≠ ⊥ := by
  have hs : (t.sector wt 1 fun p => wt p (x p)).entry (fun p _ => x p) = t.entry x := by
    simp only [sector, withEntry_entry, Fin.sum_univ_one, implies_true, ↓reduceIte]
    change ∏ _k : Fin 1, t.entry (fun p => x p) = t.entry x
    simp
  have hle := P.le_weightedPrice z t wt le_rfl (fun p => wt p (x p)) (x := fun p _ => x p)
    (by rwa [hs])
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle

end PricedSpace

end Cslib.PartyTensor
