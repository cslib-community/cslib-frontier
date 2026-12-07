/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.GF2Rank

/-!
# Tests for `GF2Rank`

Concrete checks for `reduceByBasis`, `rrefInsert`, `rrefBasis`, `hasKernel`,
`hasKernel_ofFn_iff`, and `computableInPolyTime_hasKernel`.
-/

public section

namespace CslibFrontierTests.OracleBQPGF2Rank

open Cslib.Complexity.GF2Rank Turing.MultiTapeTM

-- `reduceByBasis` clears stored pivot columns by XORing the corresponding basis rows.
example : reduceByBasis [(0, [true, true])] [true, false] = [false, true] := by
  decide

-- `rrefInsert` clears the new pivot column across existing basis rows.
example : rrefInsert 2 [(0, [true, true])] [false, true] =
    [(1, [false, true]), (0, [true, false])] := by
  decide

-- `rrefBasis` reduces a 2×2 full-rank matrix to two pivots and a rank-1 matrix to one pivot.
example : (rrefBasis 2 [[true, false], [false, true]]).length = 2 := by
  decide

example : (rrefBasis 2 [[true, true], [true, true]]).length = 1 := by
  decide

-- `hasKernel` distinguishes full-rank and rank-deficient matrices, including edge cases.
example : hasKernel 2 2 [true, false, false, true] = false := by
  decide

example : hasKernel 2 2 [true, true, true, true] = true := by
  decide

example : hasKernel 0 2 [] = true := by
  decide

example : hasKernel 0 0 [] = false := by
  decide

-- `hasKernel_ofFn_iff` characterizes existence of a nonzero orthogonal vector on concrete `zs`.
example :
    ∃ s : Fin 2 → Bool, s ≠ 0 ∧
      ∀ r : Fin 2, Function.curry (fun _ : Fin 2 × Fin 2 => true) r ⬝ᵥ s = false := by
  rw [← hasKernel_ofFn_iff]
  decide

example :
    ¬∃ s : Fin 2 → Bool, s ≠ 0 ∧
      ∀ r : Fin 2, Function.curry (fun p : Fin 2 × Fin 2 => p.1 == p.2) r ⬝ᵥ s = false := by
  rw [← hasKernel_ofFn_iff]
  decide

-- `computableInPolyTime_hasKernel` composes cleanly on square-matrix inputs `(n, bits)`.
example : ComputableInPolyTime (fun x : ℕ × List Bool => hasKernel x.1 x.1 x.2)
    (encProd encUnary encBits) encBool :=
  computableInPolyTime_hasKernel.comp
    (((ComputableInPolyTime.fst encUnary encBits).prod
      (ComputableInPolyTime.fst encUnary encBits)).prod
      (ComputableInPolyTime.snd encUnary encBits))

end CslibFrontierTests.OracleBQPGF2Rank
