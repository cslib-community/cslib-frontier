/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts

/-!
# Ports of a characteristic

[OpenAI, Section 2.2][OpenAI2026HamiltonianPermanent] defines ports for a characteristic `χ`: the
class `𝒳_χ` of Hadamard spaces that carry spectral prices over a field of characteristic `χ`
admits ports when regular multigraphs of one fixed degree and unbounded orders have one constant
`C` bounding, for every placement of their vertices in a space of the class, the mean squared
distance of two independent uniform vertices by `C` times the mean squared length of a uniform arc.
Every bound of [Anonymous][Anonymous2026MonotoneCNF] is a proof by cases on this property.

The library had two predicates for ports. `Cslib.RotationMap.HasPorts` is the definition above for
any indexed family of metric spaces. `Cslib.PartyTensor.HasPorts K` fixes one field `K`, and is
`Cslib.RotationMap.HasPorts` of the complete CAT(0) price spaces over `K`
(`Cslib.PartyTensor.hasPorts_iff_metricPorts`). This module adds the predicate of the papers,
for a characteristic, and relates the three:

* `Cslib.PartyTensor.CharPriceSpace p` is the class `𝒳_p`, modelled as the complete CAT(0) spaces
  whose distances are prices over some field of characteristic `p`
  (`Cslib.PartyTensor.HadamardPriceSpace`);
* `Cslib.PartyTensor.AdmitsPorts p` is `Cslib.RotationMap.HasPorts` of that class, the definition
  of [OpenAI, Section 2.2];
* the characteristic admits ports exactly when the fields of characteristic `p` have field ports
  with the same graphs and constant (`Cslib.PartyTensor.admitsPorts_iff`), so it gives field ports
  over every field of characteristic `p` (`Cslib.PartyTensor.AdmitsPorts.hasPorts`), and a field
  without ports shows that its characteristic has none
  (`Cslib.PartyTensor.not_admitsPorts_of_not_hasPorts`).

[OpenAI, Section 2.2] also proves that `𝒳_χ` depends only on `χ`, which would make field ports of
one field imply those of its characteristic. That is not formalized, so the converse of
`Cslib.PartyTensor.AdmitsPorts.hasPorts` for a single field is open here.

## Main definitions

* `Cslib.PartyTensor.CharPriceSpace`: a complete CAT(0) price space over a field of
  characteristic `p`.
* `Cslib.PartyTensor.AdmitsPorts`: the characteristic `p` admits ports.

## Main results

* `Cslib.RotationMap.HasPorts.of_isometry`: ports pass to a family whose members embed
  isometrically into members of a family with ports.
* `Cslib.PartyTensor.admitsPorts_iff`: ports of a characteristic are uniform field ports.
* `Cslib.PartyTensor.AdmitsPorts.hasPorts`, `Cslib.PartyTensor.not_admitsPorts_of_not_hasPorts`:
  the relation to field ports.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 2.2][OpenAI2026HamiltonianPermanent]
* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4.2][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib

namespace RotationMap

/-- A Poincaré bound passes to a space that embeds isometrically. -/
theorem HasPoincareBound.of_isometry {V D : Type*} [Fintype V] [Fintype D] {G : RotationMap V D}
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {b : ℝ} (h : G.HasPoincareBound X b)
    {e : Y → X} (he : Isometry e) : G.HasPoincareBound Y b := fun f => by
  simpa only [Function.comp_apply, he.dist_eq] using h (e ∘ f)

/-- **Ports pass to isometric subspaces.** If every member of `Y` embeds isometrically into some
member of `X` and `X` admits ports, then `Y` admits ports, with the same graphs and constant. -/
theorem HasPorts.of_isometry {ι κ : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : κ → Type*} [∀ j, MetricSpace (Y j)] (h : HasPorts X)
    (hY : ∀ j, ∃ i, ∃ e : Y j → X i, Isometry e) : HasPorts Y := by
  obtain ⟨D, dD, nD, b, hb, hG⟩ := h
  refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  obtain ⟨V, fV, nV, G, hv, hG⟩ := hG n
  refine ⟨V, fV, nV, G, hv, fun j => ?_⟩
  obtain ⟨i, e, he⟩ := hY j
  exact (hG i).of_isometry he

end RotationMap

namespace PartyTensor

/-- The class `𝒳_p` of [OpenAI, Section 2.2][OpenAI2026HamiltonianPermanent]: a complete CAT(0)
space whose distances are prices over some field of characteristic `p`. -/
structure CharPriceSpace (p : ℕ) where
  /-- The field. -/
  K : Type
  [field : Field K]
  [charP : CharP K p]
  /-- The price space over the field. -/
  space : HadamardPriceSpace.{0} K

attribute [instance] CharPriceSpace.field CharPriceSpace.charP

/-- **The characteristic `p` admits ports** [OpenAI, Section 2.2][OpenAI2026HamiltonianPermanent]:
the class of complete CAT(0) price spaces over fields of characteristic `p` admits ports. -/
@[expose] def AdmitsPorts (p : ℕ) : Prop :=
  RotationMap.HasPorts fun X : CharPriceSpace p => X.space.Carrier

/-- **Ports of a characteristic are uniform field ports**: one degree, one constant and regular
graphs of unbounded order pass the finite spectral-point test over every field of
characteristic `p`. -/
theorem admitsPorts_iff (p : ℕ) :
    AdmitsPorts p ↔ ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (b : ℝ), 0 ≤ b ∧
      ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : RotationMap V D),
        n ≤ Fintype.card V ∧
          ∀ (K : Type) [Field K] [CharP K p], G.HasWirePoincareBound K b := by
  constructor <;> rintro ⟨D, dD, nD, b, hb, h⟩ <;> refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    exact ⟨V, fV, nV, G, hv, fun K _ _ =>
      (G.hasWirePoincareBound_iff.{0} K).2 fun X => hG ⟨K, X⟩⟩
  · obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
    exact ⟨V, fV, nV, G, hv, fun X =>
      (G.hasWirePoincareBound_iff.{0} X.K).1 (hG X.K) X.space⟩

/-- **Ports of a characteristic give field ports** over every field of that characteristic, with
the same graphs and constant. -/
theorem AdmitsPorts.hasPorts {p : ℕ} (h : AdmitsPorts p) (K : Type) [Field K] [CharP K p] :
    HasPorts K := by
  obtain ⟨D, dD, nD, b, hb, h⟩ := (admitsPorts_iff p).1 h
  refine ⟨D, dD, nD, b, hb, fun n => ?_⟩
  obtain ⟨V, fV, nV, G, hv, hG⟩ := h n
  exact ⟨V, fV, nV, G, hv, hG K⟩

/-- A field without ports shows that its characteristic admits no ports. -/
theorem not_admitsPorts_of_not_hasPorts {p : ℕ} {K : Type} [Field K] [CharP K p]
    (h : ¬HasPorts K) : ¬AdmitsPorts p :=
  fun hp => h (hp.hasPorts K)

end PartyTensor

end Cslib
