/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Internal.AffineAndFlat
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Internal.HyperplaneSewing
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Internal.Soundness

/-!
# Binary Reed–Muller Distance, AKKLR Characterization, and Optimal BKSSZ `O(1 / ε + 2 ^ d)` Testing

1. **Exact binary Reed–Muller minimum distance `2 ^ (n - d)` & `(2 ^ (d + 1) - 1)`-wise
   uniformity** (`minDist_and_kwise_reedMuller_zmod2`) [Reed1954] [Muller1954], closing the
   binary `d ≥ q` case of `CslibFrontier.Foundations.Data.Code.ReedMuller`.
2. **AKKLR `(d + 1)`-flat characterization & BKSSZ universal-constant soundness**
   (`mem_reedMuller_zmod2_iff_forall_flatSum`, `bkssz_hyperplane_sewing_bound`,
   `bkssz_rmFlatTest_complete_and_sound`) [AlonKaufmanKrivelevichLitsynRon2005]
   [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]: single-flat rejection
   `≥ min(2 ^ d · δ, 1 / 64)` with constant `1 / 64` independent of both `n` and `d`, giving
   `O(1 / ε + 2 ^ d)` query complexity.

## Main definitions

* `Cslib.PropertyTesting.ReedMuller.ofBoolTable`: Boolean-to-`ZMod 2` oracle table conversion.
* `Cslib.PropertyTesting.ReedMuller.IsFlatFrame`, `FlatFrame`: `𝔽₂`-linearly independent frames.
* `Cslib.PropertyTesting.ReedMuller.flatSum`: parity sum over an affine flat `x₀ + span v`.
* `Cslib.PropertyTesting.ReedMuller.relDistRM`: relative Hamming distance to `RM(n, d)`.
* `Cslib.PropertyTesting.ReedMuller.rmFlatTest`: `2 ^ (d + 1)`-query AKKLR–BKSSZ `PCP.LocalTest`.

## Main results

* `Cslib.PropertyTesting.ReedMuller.minDist_and_kwise_reedMuller_zmod2`: exact minimum distance
  `2 ^ (n - d)` and `(2 ^ (d + 1) - 1)`-wise uniformity of binary Reed–Muller codes.
* `Cslib.PropertyTesting.ReedMuller.mem_reedMuller_zmod2_iff_forall_flatSum`: AKKLR `(d + 1)`-flat
  characterization of binary Reed–Muller codes.
* `Cslib.PropertyTesting.ReedMuller.bkssz_hyperplane_sewing_bound`: BKSSZ hyperplane-sewing bound
  on the number of hyperplanes where a far function is close to degree `d`.
* `Cslib.PropertyTesting.ReedMuller.bkssz_rmFlatTest_complete_and_sound`: completeness, universal-
  constant `min(2 ^ d · δ, 1 / 64)` single-trial soundness, and `O(1 / ε + 2 ^ d)` amplification.

## Implementation notes

Public data definitions live in `BinaryReedMullerBKSSZ.Defs` and are re-exported verbatim here.
Shared internal `𝔽₂`-affine, Möbius, frame, and hyperplane primitives live in the privately
imported submodules under `BinaryReedMullerBKSSZ/Internal/`.

## References

* [N. Alon, T. Kaufman, M. Krivelevich, S. Litsyn, D. Ron, *Testing Reed–Muller
  Codes*][AlonKaufmanKrivelevichLitsynRon2005]
* [A. Bhattacharyya, S. Kopparty, G. Schoenebeck, M. Sudan, D. Zuckerman, *Optimal Testing of
  Reed–Muller Codes*][BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]
* [D. E. Muller, *Application of Boolean algebra to switching circuit design and to error
  detection*][Muller1954]
* [I. S. Reed, *A class of multiple-error-correcting codes and the decoding scheme*][Reed1954]
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function
open scoped BigOperators

open scoped Classical in
/-- **Exact minimum distance `2 ^ (n - d)`, `(2 ^ (d + 1) - 1)`-wise coordinate surjectivity, and
`(2 ^ (d + 1) - 1)`-wise uniformity** (`d ≤ n`) [Reed1954] [Muller1954]. -/
theorem minDist_and_kwise_reedMuller_zmod2 {n d : ℕ} (hdn : d ≤ n) :
    Code.minDist (Code.reedMuller (ZMod 2) n d : Set ((Fin n → ZMod 2) → ZMod 2)) =
      ((2 ^ (n - d) : ℕ) : ℕ∞) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val)) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      ∀ y : S → ZMod 2,
        #{g : Code.reedMuller (ZMod 2) n d | (fun x : S => g.val x.val) = y} * 2 ^ #S =
          Fintype.card (Code.reedMuller (ZMod 2) n d)) :=
  Internal.minDist_and_kwise_reedMuller_zmod2_impl hdn

/-- **AKKLR `(d + 1)`-flat exact characterization** [AlonKaufmanKrivelevichLitsynRon2005]. -/
theorem mem_reedMuller_zmod2_iff_forall_flatSum {n d : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      ∀ (x₀ : Fin n → ZMod 2) (v : FlatFrame n (d + 1)), flatSum f x₀ v.val = 0 :=
  Internal.mem_reedMuller_zmod2_iff_forall_flatSum_impl f

open scoped Classical in
/-- **BKSSZ hyperplane-sewing bound** (`d + 6 ≤ n`) for an affine hyperplane
`{x | ∑ i, a i * x i = b}` [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
theorem bkssz_hyperplane_sewing_bound {n d : ℕ} (hdn : d + 6 ≤ n) (b : ZMod 2)
    {f : (Fin n → ZMod 2) → ZMod 2} (hfar : (2 : ℝ) ^ (-(d + 3 : ℤ)) ≤ relDistRM n d f) :
    #{a : Fin n → ZMod 2 | a ≠ 0 ∧
      ∃ P ∈ Code.reedMuller (ZMod 2) n d,
        (#{x : Fin n → ZMod 2 | (∑ i, a i * x i) = b ∧ f x ≠ P x} : ℝ) ≤
          (2 : ℝ) ^ (-(d + 5 : ℤ)) * 2 ^ (n - 1)} < 2 ^ (d + 5) :=
  Internal.bkssz_hyperplane_sewing_bound_impl hdn b hfar

/-- **BKSSZ universal-constant `1 / 64` soundness and `O(1 / ε + 2 ^ d)` tester** (`k` repeated
trials of `rmFlatTest n d`, bounding both the query-index cardinality and the image of `query r` for
every random choice `r` by `4 / ε + 256 * 2 ^ d`)
[BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
theorem bkssz_rmFlatTest_complete_and_sound {n d : ℕ} (hdn : d + 1 ≤ n) :
    (∀ g : (Fin n → Bool) → Bool, ofBoolTable g ∈ Code.reedMuller (ZMod 2) n d →
      ∀ k : ℕ, ((rmFlatTest n d).repeatAll k).acceptProb g = 1) ∧
    (∀ g : (Fin n → Bool) → Bool,
      min ((2 : ℝ) ^ d * relDistRM n d (ofBoolTable g)) (1 / 64) ≤
        1 - (rmFlatTest n d).acceptProb g) ∧
    (∀ g : (Fin n → Bool) → Bool, ∀ ε : ℝ, 0 < ε → ε ≤ relDistRM n d (ofBoolTable g) →
      let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
      ((rmFlatTest n d).repeatAll k).acceptProb g ≤ 1 / 3) ∧
    (∀ ε : ℝ, 0 < ε →
      let k := max ⌈2 / ((2 : ℝ) ^ d * ε)⌉₊ 128
      (fun {P R Q Γ : Type} [Fintype Q] (_ : PCP.LocalTest P R Q Γ) => (Fintype.card Q : ℝ))
          ((rmFlatTest n d).repeatAll k) ≤ 4 / ε + 256 * (2 : ℝ) ^ d ∧
      ∀ r, (#(univ.image (((rmFlatTest n d).repeatAll k).query r)) : ℝ) ≤
          4 / ε + 256 * (2 : ℝ) ^ d) :=
  Internal.bkssz_rmFlatTest_complete_and_sound_impl hdn

end Cslib.PropertyTesting.ReedMuller
