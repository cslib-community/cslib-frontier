/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LocallyDecodable.Hadamard
import CslibFrontier.Computability.LocallyDecodable.LinearTwoQueryGKST
import CslibFrontier.Foundations.Combinatorics.Additive.MatchingCut
import CslibFrontier.Foundations.Data.Code.Hadamard
import Mathlib.Tactic.NormNum

/-!
# Cross-module witnesses for `MatchingCut` and `LinearTwoQueryGKST`

Checks:
1. Exact tightness of `gkst_matching_cut` on the 2-cube `ZMod 2 × ZMod 2` (`|V| = 4`, two
   coordinate matchings of size `2`, achieving `4 = (1 / 2) * 4 * log₂ 4`).
2. Concrete instantiation of `finrank_span_le_of_bipartite_representations` on `ZMod 2 × ZMod 2`.
3. Unconditional instantiation of `IsLocallyDecodable.two_rpow_le_card_of_isXorLinear` on the
   canonical Hadamard `(2, 1 / 8, 1 / 4)` locally decodable `𝔽₂`-linear code.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GkstMatchingCut

open scoped BigOperators
open Cslib.BitString Cslib.Code Cslib.Combinatorics.Additive

/-- Coordinate matchings on the 2-cube `ZMod 2 × ZMod 2`. -/
private def cubeMatch : Fin 2 → Finset (Sym2 (ZMod 2 × ZMod 2))
  | 0 => {s((0, 0), (1, 0)), s((0, 1), (1, 1))}
  | 1 => {s((0, 0), (0, 1)), s((1, 0), (1, 1))}

private def cubeCoord : Fin 2 → ZMod 2 × ZMod 2 → ZMod 2
  | 0, v => v.1
  | 1, v => v.2

private theorem isSym2Matching_cubeMatch : ∀ i, IsSym2Matching (cubeMatch i) := by
  change ∀ i : Fin 2, (∀ e ∈ cubeMatch i, ¬ e.IsDiag) ∧
    ∀ e₁ ∈ cubeMatch i, ∀ e₂ ∈ cubeMatch i, e₁ ≠ e₂ →
      ∀ v : ZMod 2 × ZMod 2, ¬ (v ∈ e₁ ∧ v ∈ e₂)
  decide

/-- Exact tightness of `gkst_matching_cut` on the 2-cube (`∑ |M_i| = 4 = (1 / 2) * 4 * log₂ 4`). -/
example :
    ∑ i : Fin 2, ((cubeMatch i).card : ℝ) = 4 ∧
      ∑ i : Fin 2, ((cubeMatch i).card : ℝ) ≤
        (1 / 2 : ℝ) * (Fintype.card (ZMod 2 × ZMod 2) : ℝ) *
          Real.logb 2 (Fintype.card (ZMod 2 × ZMod 2) : ℝ) := by
  refine ⟨by norm_num [show (cubeMatch 0).card = 2 from by decide,
    show (cubeMatch 1).card = 2 from by decide],
    gkst_matching_cut cubeMatch cubeCoord isSym2Matching_cubeMatch (by decide)⟩

/-- Concrete witness instantiating `finrank_span_le_of_bipartite_representations` on
`ZMod 2 × ZMod 2` with `m = 2` additive representations for each basis vector. -/
example :
    let A : Finset (ZMod 2 × ZMod 2) := Finset.univ
    let C : Finset (ZMod 2 × ZMod 2) := {(1, 0), (0, 1)}
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (C : Set (ZMod 2 × ZMod 2))) : ℝ) ≤
      (((A.card : ℝ) + (A.card : ℝ)) / (2 * (2 : ℕ))) *
        Real.logb 2 ((A.card : ℝ) + (A.card : ℝ)) :=
  finrank_span_le_of_bipartite_representations Finset.univ Finset.univ {(1, 0), (0, 1)}
    (Finset.univ ×ˢ Finset.univ) 2 (by decide) Finset.Subset.rfl (by decide)

/-- Unconditional instantiation of `IsLocallyDecodable.two_rpow_le_card_of_isXorLinear` on the
canonical Hadamard `(2, 1 / 8, 1 / 4)` locally decodable linear code (`hadamardCode`). -/
example (k : ℕ) :
    let C := hadamardCode (ι := Fin k)
    IsXorLinear C ∧ IsLocallyDecodable C 2 (1 / 8) (1 / 4) ∧
      (2 : ℝ) ^ ((1 / 8 : ℝ) * (1 / 4) / 4 * (k : ℝ) - 2) ≤
        (Fintype.card (Fin k → Bool) : ℝ) := by
  have hlin : IsXorLinear (hadamardCode (ι := Fin k)) := fun x y a => hadamardCode_add_left x y a
  have hLDC : IsLocallyDecodable (hadamardCode (ι := Fin k)) 2 (1 / 8) (1 / 4) := by
    have heps : (1 / 2 : ℝ) - 2 * (1 / 8) = 1 / 4 := by norm_num
    exact isLocallyDecodable_iff.mpr
      ⟨hadamardDecoder, heps ▸ isLocalDecoder_hadamardDecoder (ι := Fin k) (1 / 8)⟩
  have hbound := hLDC.two_rpow_le_card_of_isXorLinear hlin (by norm_num) (by norm_num)
  rw [Fintype.card_fin] at hbound
  exact ⟨hlin, hLDC, hbound⟩

end CslibFrontierTests.GkstMatchingCut
