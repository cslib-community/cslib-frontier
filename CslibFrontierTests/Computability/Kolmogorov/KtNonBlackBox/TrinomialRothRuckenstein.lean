/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein

/-!
# Tests for `CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein`

Concrete `GF(4)` (`r_tr = 3 ^ 0 = 1`) word-level Sudan / Roth–Ruckenstein evaluations,
algebraic/encoding correspondences, list-decoding instantiation, and polynomial-time
certificate checks.
-/

public section

namespace CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein

open Cslib Cslib.Kolmogorov.KtNonBlackBox Turing.MultiTapeTM

/-- Concrete `GF(4)` (`r_tr = 1`, `Qsize = 4`) Hadamard inner product, bivariate word utilities,
`stripXWord`, `shiftYWord`, `rrRootsWord`, and `rsHadamardEncodeWord`. -/
example :
    hadamardDotWord 3 3 = false ∧ hadamardDotWord 3 2 = true ∧
      maxRowLen [[1], [1, 2, 3], []] = 3 ∧
      rowIsZeroWord 1 [0, 4] = true ∧ bivIsZeroWord 1 [[0], [4, 0]] = true ∧
      evalZeroPolyWord [[1, 2], [3]] = [1, 3] ∧
      xValWord 1 [[0, 1, 2], [0, 1]] = 1 ∧
      stripXWord 1 [[0, 1, 2], [0, 1]] = [[1, 2], [1]] ∧
      rrRootsWord 1 4 2 [[0, 1, 2], [0, 1]] = [[1, 2]] ∧
      wordToLowBits 2 2 = [false, true] ∧
      wordsToBits 2 2 [1, 2] = [true, false, false, true] ∧
      rsHadamardEncodeWord 1 2 [true, false, false, true] [false, true, true, false] = false ∧
      rsHadamardEncodeWord 1 2 [true, false, false, true] [false, true, false, true] = true := by
  decide

/-- Concrete Sudan-box helper shapes and edge cases (`M = 2`, empty received table). -/
example :
    (bivOfBoxVecWord 2 3 [1, 2, 3, 4, 5, 6]) = [[1, 2], [3, 4], [5, 6]] ∧
      (rsHadamardDecodeWord 1 4 2 2 [] 0).length = 4 := by
  decide

/-- Algebraic and word-level encoding/decoding correspondences, plus concrete instantiation of
`listDecodes_rsHadamardListCode` (confirming non-vacuous hypotheses at `t = 2, k_rs = 2, M = 2`). -/
example (t k_rs M : ℕ) (xBits zBits table : List Bool) (k : Fin (4 * M ^ 3)) :
    rsHadamardEncode t k_rs (BitString.ofList (k_rs * (2 * 3 ^ t)) xBits)
        (BitString.ofList (2 * (2 * 3 ^ t)) zBits) =
      rsHadamardEncodeWord (3 ^ t) k_rs xBits zBits ∧
      List.ofFn ((rsHadamardListCode t k_rs M).decode
          (fun z => table.getD (BitString.equivFin (2 * (2 * 3 ^ t)) z).val false) k) =
        rsHadamardDecodeWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k_rs M table k.val ∧
      (rsHadamardListCode 2 2 2).ListDecodes (1 / 2 - 1 / (2 : ℝ)) :=
  ⟨rsHadamardEncode_eq_rsHadamardEncodeWord t k_rs xBits zBits,
    list_ofFn_rsHadamardDecode_eq_decodeWord t k_rs M table k,
    listDecodes_rsHadamardListCode (by omega) (by decide)⟩

/-- Polynomial-time certificates for `hadamardDotWord`, `rsHadamardEncodeWord`, and
`rsHadamardDecodeWord`. -/
example (t : ℕ) :
    Nonempty (ComputableInPolyTime (fun p : ℕ × ℕ => hadamardDotWord p.1 p.2)
      (encProd encNat encNat) encBool) ∧
    Nonempty (ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        rsHadamardEncodeWord p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBool) ∧
    Nonempty (ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × ℕ) =>
        rsHadamardDecodeWord (3 ^ t) (2 ^ (2 * 3 ^ t)) p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encUnary) (encProd encBits encUnary)) encBits) := by
  refine ⟨⟨computableInPolyTime_hadamardDotWord⟩, ?_, ?_⟩
  · refine ⟨computableInPolyTime_rsHadamardEncodeWord ?_ ?_ ?_ ?_⟩ <;> fun_prop
  · exact ⟨computableInPolyTime_rsHadamardDecodeWord
      (ComputableInPolyTime.const (3 ^ t)) (ComputableInPolyTime.const (2 ^ (2 * 3 ^ t)))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun _ => ⟨t, rfl, rfl⟩)⟩

end CslibFrontierTests.Computability.Kolmogorov.KtNonBlackBox.TrinomialRothRuckenstein
