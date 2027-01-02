/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Probability.Divergence.AlgebraDense
import CslibFrontier.Probability.Divergence.Grid

/-!
# Mutual information from partial observations

The product of the marginals commutes with separate measurements. Thus
rectangular quantization and increasing observations recover the information
of a joint law even when it is infinite.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter MeasurableSpace
open scoped ENNReal Topology

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  (P : Measure (X × Y)) [IsProbabilityMeasure P]

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, (4.29), p. 83.
A finite measurable partition is encoded by a finite-valued observation.
Empty fibers contribute zero. -/
theorem measureMutualInfo_eq_iSup_map_grid :
    measureMutualInfo P = ⨆ (n : ℕ) (k : ℕ) (f : X → Fin n) (g : Y → Fin k)
      (_ : Measurable f) (_ : Measurable g), measureMutualInfo (P.map (Prod.map f g)) := by
  rw [measureMutualInfo, klDiv_eq_iSup_map_grid]
  refine iSup_congr fun n => iSup_congr fun k => iSup_congr fun f =>
    iSup_congr fun g => iSup_congr fun hf => iSup_congr fun hg => ?_
  rw [measureMutualInfo, prod_marginals_map P hf hg]

/-- Increasing observations generating the σ-algebra on each side recover
the mutual information of the pair. -/
theorem tendsto_measureMutualInfo_map_of_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    {Z W : ι → Type*} [mZ : ∀ k, MeasurableSpace (Z k)] [mW : ∀ k, MeasurableSpace (W k)]
    (f : ∀ k, X → Z k) (g : ∀ k, Y → W k)
    (hf : Monotone fun k => (mZ k).comap (f k)) (hg : Monotone fun k => (mW k).comap (g k))
    (hX : mX = ⨆ k, (mZ k).comap (f k)) (hY : mY = ⨆ k, (mW k).comap (g k)) :
    Tendsto (fun k => measureMutualInfo (P.map (Prod.map (f k) (g k)))) atTop
      (𝓝 (measureMutualInfo P)) := by
  have hmf (k : ι) : Measurable (f k) :=
    Measurable.of_comap_le ((le_iSup _ k).trans_eq hX.symm)
  have hmg (k : ι) : Measurable (g k) :=
    Measurable.of_comap_le ((le_iSup _ k).trans_eq hY.symm)
  simp only [measureMutualInfo, prod_marginals_map P (hmf _) (hmg _)]
  refine tendsto_klDiv_map_of_iSup P _ (Y := fun k => Z k × W k)
    (fun k => Prod.map (f k) (g k)) ?_ ?_
  · intro a b hab
    simp only [Prod.instMeasurableSpace, comap_prodMap]
    exact prod_mono (hf hab) (hg hab)
  simp only [Prod.instMeasurableSpace, comap_prodMap]
  simp only [MeasurableSpace.prod, iSup_sup_eq]
  conv_lhs =>
    rw [hX, hY, MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]

variable {A : ℕ → Type*} {B : ℕ → Type*} [∀ k, MeasurableSpace (A k)]
  [∀ k, MeasurableSpace (B k)]

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, (4.30), p. 83.
Observe longer prefixes of the first process and keep the second observation fixed. -/
theorem tendsto_measureMutualInfo_prefix_left (Q : Measure ((∀ k, A k) × Y))
    [IsProbabilityMeasure Q] :
    Tendsto (fun n : ℕ => measureMutualInfo
      (Q.map (Prod.map (fun x (i : Fin n) => x i) id))) atTop (𝓝 (measureMutualInfo Q)) := by
  exact tendsto_measureMutualInfo_map_of_iSup Q (Z := fun n => ∀ i : Fin n, A i)
    (W := fun _ => Y) (fun n x (i : Fin n) => x i) (fun _ => id)
    (comap_prefix_mono_iSup A).1 monotone_const (comap_prefix_mono_iSup A).2 (by simp)

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, (4.31), p. 83.
The information of two processes is the limit along simultaneous prefixes. -/
theorem tendsto_measureMutualInfo_prefix (Q : Measure ((∀ k, A k) × (∀ k, B k)))
    [IsProbabilityMeasure Q] :
    Tendsto (fun n : ℕ => measureMutualInfo
      (Q.map (Prod.map (fun x (i : Fin n) => x i) (fun y (i : Fin n) => y i))))
      atTop (𝓝 (measureMutualInfo Q)) :=
  tendsto_measureMutualInfo_map_of_iSup Q (Z := fun n => ∀ i : Fin n, A i)
    (W := fun n => ∀ i : Fin n, B i) (fun n x (i : Fin n) => x i) (fun n y (i : Fin n) => y i)
    (comap_prefix_mono_iSup A).1 (comap_prefix_mono_iSup B).1
    (comap_prefix_mono_iSup A).2 (comap_prefix_mono_iSup B).2

end Cslib.Probability
