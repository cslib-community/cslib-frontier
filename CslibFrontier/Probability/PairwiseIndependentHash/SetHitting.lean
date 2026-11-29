/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Pairwise-Independent Hitting Bounds for Arbitrary Target Sets

Convenience wrappers around `IsPairwiseIndependentHash.dens_filter_disjoint_image_le` for hitting
an arbitrary nonempty target set `G ⊆ Y` over the full domain `S = Finset.univ` and indexed
domains `Fin K`.

## Main results

* `Cslib.Probability.IsPairwiseIndependentHash.dens_filter_forall_notMem_le`: over a nonempty
  finite domain `X`, a pairwise independent family misses `G` with probability at most
  `|Y| / (|X| * #G)`.
* `Cslib.Probability.IsPairwiseIndependentHash.dens_miss_target_set_le`: real-valued `Fin K`
  specialization of the arbitrary-target miss bound.
-/

public section

namespace Cslib.Probability.IsPairwiseIndependentHash

open Finset

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

/-- Over a nonempty finite domain `X`, a pairwise independent family misses a nonempty target set
`G` everywhere with probability at most `|Y| / (|X| * #G)`. -/
theorem dens_filter_forall_notMem_le [Fintype X] [Nonempty X] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) {G : Finset Y} (hG : G.Nonempty) :
    dens {i | ∀ x : X, h i x ∉ G} ≤ Fintype.card Y / (Fintype.card X * #G) := by
  classical
  have hEq : ({i : ι | ∀ x : X, h i x ∉ G} : Finset ι) =
      ({i : ι | Disjoint (Finset.univ.image (h i)) G} : Finset ι) := by
    ext i
    simp [Finset.disjoint_left]
  convert hh.dens_filter_disjoint_image_le Finset.univ_nonempty hG using 1
  · congr 1
  · simp [Finset.card_univ]

/-- Real-valued `Fin K` wrapper for the arbitrary-target pairwise-independent hitting bound:
drawing `K > 0` pairwise independent samples from `Y`, the density of seeds missing a nonempty
target set `G ⊆ Y` is at most `|Y| / (#G * K)`. -/
theorem dens_miss_target_set_le {K : ℕ} (hK : 0 < K) {h : ι → Fin K → Y}
    (hh : IsPairwiseIndependentHash h) {G : Finset Y} (hG : G.Nonempty) :
    ((dens {s : ι | ∀ i : Fin K, h s i ∉ G} : ℚ≥0) : ℝ) ≤
      (Fintype.card Y : ℝ) / ((#G : ℝ) * (K : ℝ)) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hq : dens {s : ι | ∀ i : Fin K, h s i ∉ G} ≤
      Fintype.card Y / (Fintype.card (Fin K) * #G) := by
    convert hh.dens_filter_forall_notMem_le hG using 2
    ext; simp
  simpa [NNRat.cast_div, NNRat.cast_mul, NNRat.cast_natCast, Fintype.card_fin, mul_comm] using
    (NNRat.cast_le (K := ℝ)).2 hq

end Cslib.Probability.IsPairwiseIndependentHash
