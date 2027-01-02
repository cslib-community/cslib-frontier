/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Constructions.UnitInterval -- shake: keep (volume instances)

/-!
# Nonuniqueness of conditional divergence

Copy a sample into a second space with only countable and cocountable events.
Every such event has probability zero or one, so the joint law is a product.
Nevertheless, conditioning by copying gives a point mass singular to the
second marginal at every input.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.5, pp. 30–31.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped unitInterval

/-- The σ-algebra of countable sets and their complements. -/
@[expose, instance_reducible] def countableCocountable (α : Type*) : MeasurableSpace α where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := .inl Set.countable_empty
  measurableSet_compl s h := by simpa only [compl_compl] using h.symm
  measurableSet_iUnion f h := by
    by_cases ha : ∀ i, (f i).Countable
    · exact .inl (Set.countable_iUnion ha)
    obtain ⟨i, hi⟩ := not_forall.mp ha
    exact .inr (((h i).resolve_left hi).mono (Set.compl_subset_compl.mpr (Set.subset_iUnion f i)))

/-- Copying to the countable-cocountable space and drawing independently give
the same joint law. The pointwise divergences from the marginal are infinity
and zero respectively. `ULift` distinguishes the two measurable structures. -/
theorem copy_eq_independent_of_null_singletons {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    letI := countableCocountable (ULift.{0} α)
    ∃ h : Measurable (ULift.up : α → ULift.{0} α),
      let ν := μ.map ULift.up
      let K := Kernel.deterministic ULift.up h
      μ ⊗ₘ K = μ.prod ν ∧ μ ⊗ₘ Kernel.const α ν = μ.prod ν ∧
      ∀ x, ¬ K x ≪ ν ∧ klDiv (K x) ν = ⊤ ∧ klDiv (Kernel.const α ν x) ν = 0 := by
  let m := countableCocountable (ULift.{0} α)
  let f : α → ULift.{0} α := ULift.up
  have hi : Function.Injective f := fun _ _ h => congrArg ULift.down h
  have hf : Measurable f := by
    intro t ht
    rcases ht with ht | ht
    · exact (ht.preimage hi).measurableSet
    · simpa only [Set.preimage_compl, compl_compl] using (ht.preimage hi).measurableSet.compl
  refine ⟨hf, ?_, Measure.compProd_const, fun x => ?_⟩
  · rw [Measure.compProd_deterministic]
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.map_apply (show Measurable (fun a : α => (a, ULift.up a)) from
      measurable_id.prodMk hf) (hs.prod ht), Measure.prod_prod,
      Measure.map_apply (show Measurable ULift.up from hf) ht]
    change μ (s ∩ f ⁻¹' t) = μ s * μ (f ⁻¹' t)
    rcases ht with ht | ht
    · have hz := (ht.preimage hi).measure_zero μ
      rw [hz, mul_zero]
      exact measure_mono_null Set.inter_subset_right hz
    · have hz : μ (f ⁻¹' t)ᶜ = 0 := (ht.preimage hi).measure_zero μ
      have hu : μ (f ⁻¹' t) = 1 := by simpa using measure_inter_conull (s := Set.univ) hz
      rw [measure_inter_conull hz, hu, mul_one]
  · have hn : ¬ Kernel.deterministic f hf x ≪ μ.map f := by
      intro h
      have hz : μ.map f {f x} = 0 := by
        rw [Measure.map_apply hf (show MeasurableSet {f x} from Or.inl (Set.countable_singleton _))]
        exact ((Set.countable_singleton _).preimage hi).measure_zero μ
      have he := h hz
      rw [Kernel.deterministic_apply,
        Measure.dirac_apply_of_mem (a := f x) (s := {f x}) rfl] at he
      exact one_ne_zero he
    exact ⟨hn, klDiv_of_not_ac hn, klDiv_self _⟩

private example := copy_eq_independent_of_null_singletons (volume : Measure I)

end Cslib.Probability
