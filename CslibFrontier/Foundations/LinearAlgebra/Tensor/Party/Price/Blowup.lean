/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact

/-!
# Spectral points and prices under rescaling

For fixed nonempty parties each tensor's spectral value is between zero and its number of
entries. Compactness of these intervals gives pointwise ultralimits which preserve all the
spectral-point laws. If the rescaled diagonal rates and wire distances converge, these
limits give an actual spectral space with compatible prices on tensors with a nonzero entry.

`SpectralPoint.exists_ultralimit` gives the compactness step for
`SpectralSpace.exists_of_rescaled_family`. The final result
`SpectralSpace.exists_of_tendsto_prices` recovers the rates from ordinary price limits.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Homogeneous flat
  prices][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Filter Finset
open scoped Topology

section
variable {K : Type*} [CommSemiring K]

/-- Every family of spectral points on nonempty parties has a pointwise spectral limit
along each specified ultrafilter. -/
theorem SpectralPoint.exists_ultralimit {α : Type*} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (U : Ultrafilter α) (p : α → SpectralPoint K I) :
    ∃ q : SpectralPoint K I, ∀ T : PartyTensor K I, Tendsto (fun a => p a T) U (𝓝 (q T)) := by
  have hc (T : PartyTensor K I) : ∃ x : ℝ, Tendsto (fun a => p a T) U (𝓝 x) := by
    have hI := isCompact_Icc (a := (0 : ℝ)) (b := Fintype.card (∀ i, T.Index i))
    obtain ⟨x, _, hx⟩ := hI.ultrafilter_le_nhds (U.map fun a => p a T) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact Eventually.of_forall fun a => ⟨(p a).nonneg T, (p a).toUpperFunctional.le_card T⟩)
    exact ⟨x, hx⟩
  choose q hq using hc
  let Q : SpectralPoint K I :=
    { toFun := q
      nonneg := fun T => ge_of_tendsto' (hq T) fun a => (p a).nonneg T
      map_one := tendsto_nhds_unique (hq 1)
        (tendsto_const_nhds.congr fun a => (p a).map_one.symm)
      map_mul := fun T W => tendsto_nhds_unique (hq (T * W))
        (((hq T).mul (hq W)).congr fun a => ((p a).map_mul T W).symm)
      le_sum := fun T b h => le_of_tendsto_of_tendsto' (hq T)
        (tendsto_finsetSum univ fun i _ => hq (b i)) fun a => (p a).le_sum T b h }
  exact ⟨Q, hq⟩

end

namespace SpectralSpace

variable {K : Type*} [Field K] {Y : Type*} {E : Type}
  [PseudoMetricSpace Y] [DecidableEq Y] [PseudoMetricSpace E] [DecidableEq E]
  (S : SpectralSpace K Y)

/-- Realize rescaled diagonal limits as the rates of a native spectral space. Its tensor
prices are ultralimits of the rescaled original prices, including when the limiting rate is
zero. A chart is required to recover each pair distance only in the limit. -/
theorem exists_of_rescaled_family {α : Type*} {V : α → Type*}
    [∀ a, PseudoMetricSpace (V a)] [∀ a, DecidableEq (V a)] (G : ∀ a, SpectralSpace K (V a))
    (U : Ultrafilter α) (chart : ∀ a, E → V a)
    (r : α → ℝ) (hr : ∀ᶠ a in (U : Filter α), 0 ≤ r a) (d : Finset E → ℝ)
    (hd : ∀ A, Tendsto (fun a => r a * (G a).delta (A.image (chart a))) U (𝓝 (d A)))
    (hmetric : ∀ x y, Tendsto (fun a => r a * dist (chart a x) (chart a y)) U (𝓝 (dist x y))) :
    ∃ Q : SpectralSpace K E, Q.delta = d ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
        (y : ∀ i, T.Index i), T.entry y ≠ 0 →
          Tendsto (fun a => r a * (G a).toPricedSpace.price (chart a ∘ z) T) U
            (𝓝 (Q.toPricedSpace.price z T)) := by
  classical
  let point {I : Type} [Fintype I] [DecidableEq I] (z : I → E) : SpectralPoint K I :=
    if _ : Nonempty I then (SpectralPoint.exists_ultralimit U (fun a => (G a).point
      (chart a ∘ z))).choose else SpectralPoint.support K I
  have hp {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → E) (T : PartyTensor K I) :
      Tendsto (fun a => (G a).point (chart a ∘ z) T) U (𝓝 (point z T)) := by
    simpa only [point, dite_eq_left (inferInstance : Nonempty I)] using
      (SpectralPoint.exists_ultralimit U (fun a => (G a).point (chart a ∘ z))).choose_spec T
  have hzero : d ∅ = 0 := tendsto_nhds_unique (hd ∅) (by simp [SpectralSpace.delta_empty])
  have hprice {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
      (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
      Tendsto (fun a => r a * (G a).toPricedSpace.price (chart a ∘ z) T) U
        (𝓝 (d (univ.image z) * Real.log (point z T))) := by
    rcases isEmpty_or_nonempty I with hi | hi
    · simp [PricedSpace.price, toPricedSpace, univ_eq_empty, hzero, SpectralSpace.delta_empty]
    have hn : 0 < point z T := zero_lt_one.trans_le (ge_of_tendsto' (hp z T)
      fun a => ((G a).point (chart a ∘ z)).toUpperFunctional.one_le hy)
    simpa only [PricedSpace.price, toPricedSpace, image_image, mul_assoc] using
      (hd (univ.image z)).mul ((hp z T).log hn.ne')
  let Q : SpectralSpace K E :=
    { point := point
      delta := d
      delta_nonneg := fun A => ge_of_tendsto (hd A) (hr.mono fun a ha =>
        mul_nonneg ha ((G a).delta_nonneg _))
      delta_empty := hzero
      delta_pair := fun x y => tendsto_nhds_unique (hd {x,y}) (by
        simpa only [image_insert, image_singleton, SpectralSpace.delta_pair] using hmetric x y)
      point_unit := fun z hpos n hn => by
        apply tendsto_nhds_unique (hp z (unit K _ n))
        apply tendsto_const_nhds.congr'
        filter_upwards [hr, (hd (univ.image z)).eventually (lt_mem_nhds hpos)] with a ha hz
        have hδ : 0 < (G a).delta (univ.image (chart a ∘ z)) := by
          simpa only [image_image] using pos_of_mul_pos_right hz ha
        exact ((G a).point_unit _ hδ n hn).symm
      price_push := fun z π T y hy => tendsto_nhds_unique
        (hprice z (push π T) _ (push_entry_ne_zero π hy))
        ((hprice (z ∘ π) T y hy).congr fun a => congrArg (r a * ·)
          ((G a).price_push (chart a ∘ z) π T y hy).symm) }
  exact ⟨Q, rfl, hprice⟩

/-- Ordinary limits of all nonzero tensor prices already determine a spectral blowup:
the diagonal tensors supply its rates and an ultrafilter selects compatible spectral points. -/
theorem exists_of_tendsto_prices (chart : ℝ → E → Y)
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
      (y : ∀ i, T.Index i), T.entry y ≠ 0 → ∃ p : ℝ,
        Tendsto (fun h => S.toPricedSpace.price (chart h ∘ z) T / h) (𝓝[>] 0) (𝓝 p))
    (hm : ∀ x y, Tendsto (fun h => h⁻¹ * dist (chart h x) (chart h y)) (𝓝[>] 0) (𝓝 (dist x y))) :
    ∃ Q : SpectralSpace K E,
      (∀ A, Tendsto (fun h => S.delta (A.image (chart h)) / h) (𝓝[>] 0) (𝓝 (Q.delta A))) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
        (y : ∀ i, T.Index i), T.entry y ≠ 0 → Tendsto (fun h => S.toPricedSpace.price
          (chart h ∘ z) T / h) (𝓝[>] 0) (𝓝 (Q.toPricedSpace.price z T)) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hdiag (A : Finset E) : ∃ d : ℝ, Tendsto
      (fun h : ℝ => h⁻¹ * S.delta (A.image (chart h))) (𝓝[>] 0) (𝓝 d) := by
    rcases A.eq_empty_or_nonempty with rfl | ha
    · exact ⟨0, by simp [S.delta_empty]⟩
    let : Nonempty A := ha.to_subtype
    obtain ⟨d, hd⟩ := hp (fun v : A => v.val) (unit K A 2) (fun _ => (0 : Fin 2))
      (by rw [unit_entry_of fun _ _ => rfl]; exact one_ne_zero)
    have himg (h : ℝ) : univ.image (chart h ∘ fun v : A => v.val) = A.image (chart h) := by
      ext
      simp [Function.comp_def]
    simp_rw [S.price_unit_two, himg] at hd
    refine ⟨d / Real.log 2, (hd.div_const _).congr fun h => ?_⟩
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  choose d hd using hdiag
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨Q, hQ, ht⟩ := exists_of_rescaled_family (fun _ => S) U chart Inv.inv
    ((hpos.filter_mono hU).mono fun _ h => inv_nonneg.mpr h.le) d (fun A => (hd A).mono_left hU)
    (fun x y => (hm x y).mono_left hU)
  refine ⟨Q, fun A => by simpa [hQ, div_eq_inv_mul] using hd A, ?_⟩
  intro I _ _ z T y hy
  obtain ⟨p, h⟩ := hp z T y hy
  have heq := tendsto_nhds_unique (h.mono_left hU) (by simpa [div_eq_inv_mul] using ht z T y hy)
  exact heq ▸ h

end SpectralSpace

end Cslib.PartyTensor
