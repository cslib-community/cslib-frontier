/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Probability.Divergence.AlgebraDense
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Relative entropy on rectangular partitions

Finite sets of measurable events on each axis are ordered by inclusion.
Their joint membership patterns form a directed family of rectangular
partitions generating the product σ-algebra.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter MeasurableSpace
open scoped ENNReal Topology

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

omit mX in
private lemma finite_code (s : Finset (Set X)) :
    ∃ (n : ℕ) (u : X → Fin n), generateFrom (s : Set (Set X)) =
      (inferInstance : MeasurableSpace (Fin n)).comap u := by
  classical
  let v := fun x : X => fun i : s => decide (x ∈ i.val)
  let e := Fintype.equivFin (s → Bool)
  refine ⟨_, e ∘ v, le_antisymm (generateFrom_le ?_) ?_⟩
  · intro t ht
    refine ⟨{a | e.symm a ⟨t, ht⟩ = true}, (Set.toFinite _).measurableSet, ?_⟩
    ext x
    simp [v]
  let := generateFrom (s : Set (Set X))
  have hv : Measurable[generateFrom (s : Set (Set X))] v := by
    apply measurable_pi_iff.mpr
    intro i
    have hi : MeasurableSet[generateFrom (s : Set (Set X))] i.val :=
      measurableSet_generateFrom i.property
    simpa [v, decide_eq_true_eq] using
      (Measurable.ite hi (measurable_const (a := true)) (measurable_const (a := false)))
  exact ((measurable_of_countable e).comp hv).comap_le

private abbrev Events (X : Type*) [MeasurableSpace X] := Finset {s : Set X // MeasurableSet s}

private lemma exists_codes (X : Type*) [m : MeasurableSpace X] :
    ∃ (n : Events X → ℕ) (u : ∀ s : Events X, X → Fin (n s)),
      (∀ s, Measurable (u s)) ∧
      (Monotone fun s => (inferInstance : MeasurableSpace (Fin (n s))).comap (u s)) ∧
      m = ⨆ s, (inferInstance : MeasurableSpace (Fin (n s))).comap (u s) := by
  classical
  let t := fun s : Events X => s.image Subtype.val
  choose n u hu using fun s => finite_code (t s)
  refine ⟨n, u, ?_, ?_, ?_⟩
  · intro s
    apply Measurable.of_comap_le
    rw [← hu]
    apply generateFrom_le
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact b.property
  · intro s r h
    dsimp only
    rw [← hu, ← hu]
    exact generateFrom_mono (Finset.image_mono _ h)
  simp_rw [← hu, iSup_generateFrom]
  have he : (⋃ s : Events X, (t s : Set (Set X))) = {a | MeasurableSet a} := by
    ext a
    constructor
    · intro ha
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
      exact b.property
    intro ha
    exact Set.mem_iUnion.mpr ⟨{⟨a, ha⟩}, Finset.mem_image.mpr ⟨⟨a, ha⟩, by simp, rfl⟩⟩
  rw [he, generateFrom_measurableSet]

/-- Separate quantization as in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Remark 4.3, p. 71, and (4.29), p. 83. This holds for any
pair of probability measures on a product, in particular a joint law
and the product of its marginals. -/
theorem klDiv_eq_iSup_map_grid (P Q : Measure (X × Y)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (n : ℕ) (k : ℕ) (f : X → Fin n) (g : Y → Fin k)
      (_ : Measurable f) (_ : Measurable g),
      klDiv (P.map (Prod.map f g)) (Q.map (Prod.map f g)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => iSup_le fun k => iSup_le fun f =>
    iSup_le fun g => iSup_le fun hf => iSup_le fun hg => klDiv_map_le P Q (hf.prodMap hg))
  obtain ⟨n, f, hf, hmf, hX⟩ := exists_codes X
  obtain ⟨k, g, hg, hmg, hY⟩ := exists_codes Y
  let u := fun a : Events X × Events Y => Prod.map (f a.1) (g a.2)
  have ht : Tendsto (fun a => klDiv (P.map (u a)) (Q.map (u a))) atTop (𝓝 (klDiv P Q)) := by
    refine tendsto_klDiv_map_of_iSup P Q
      (Y := fun a : Events X × Events Y => Fin (n a.1) × Fin (k a.2)) u ?_ ?_
    · intro a b h
      simp only [u, Prod.instMeasurableSpace, comap_prodMap]
      exact prod_mono (hmf h.1) (hmg h.2)
    simp only [u, Prod.instMeasurableSpace, comap_prodMap]
    simp only [MeasurableSpace.prod, iSup_sup_eq]
    conv_lhs =>
      rw [hX, hY, MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
    simp only [iSup_prod, iSup_const]
  refine le_of_tendsto ht (Eventually.of_forall fun a => ?_)
  exact le_iSup_of_le (n a.1) (le_iSup_of_le (k a.2) (le_iSup_of_le (f a.1)
    (le_iSup_of_le (g a.2) (le_iSup_of_le (hf _) (le_iSup_of_le (hg _) le_rfl)))))

end Cslib.Probability
