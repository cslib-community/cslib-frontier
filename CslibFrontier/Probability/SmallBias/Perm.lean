/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SmallBias

/-!
# Coordinate-permutation invariance of Fourier bias and small-bias spaces

Permuting coordinates of a bit-string distribution relabels the character set in `bias`
(`Cslib.BitString.bias_map_perm`), so small-bias spaces are closed under coordinate permutations
(`Cslib.BitString.IsSmallBias.map_perm`).
-/

public section

namespace Cslib.BitString

open Finset

/-- Permuting coordinates of a distribution relabels the character subset in `bias`. -/
theorem bias_map_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : PMF (ι → Bool)) (π : Equiv.Perm ι) (S : Finset ι) :
    bias (X.map (fun x i => x (π i))) S = bias X (S.map π.toEmbedding) := by
  rw [bias_map, bias]
  refine sum_congr rfl fun x _ => congrArg ((X x).toReal * ·) ?_
  rw [chi, chi, Finset.prod_map]
  rfl

/-- Small-bias distributions are invariant under coordinate permutations. -/
theorem IsSmallBias.map_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} {X : PMF (ι → Bool)} (hX : IsSmallBias δ X) (π : Equiv.Perm ι) :
    IsSmallBias δ (X.map (fun x i => x (π i))) := fun S hSne => by
  rw [bias_map_perm]
  exact hX _ hSne.map

end Cslib.BitString
