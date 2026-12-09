module
-- upstream: local-only (tests)

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Data.List.OfFnReindex

/-! Concrete checks for `CslibFrontier.Foundations.Data.List.OfFnReindex`. -/

namespace CslibFrontierTests.OfFnReindex

-- `List.reverse_ofFn_rev`: `n = 0`, `n = 1`, and a non-injective list with repeated values.
example : (List.ofFn (Fin.elim0 : Fin 0 → ℕ)).reverse = [] := by
  rw [List.reverse_ofFn_rev]
  decide

example : (List.ofFn fun _ : Fin 1 => (7 : ℕ)).reverse = [7] := by
  rw [List.reverse_ofFn_rev]
  decide

example : (List.ofFn fun i : Fin 5 => [1, 2, 1, 3, 2][i]).reverse = [2, 3, 1, 2, 1] := by
  rw [List.reverse_ofFn_rev]
  decide

example :
    (List.ofFn fun i : Fin 5 => [1, 2, 1, 3, 2][i]).reverse =
      List.ofFn (fun i : Fin 5 => [1, 2, 1, 3, 2][i.rev]) ∧
    List.ofFn (fun i : Fin 5 => [1, 2, 1, 3, 2][i.rev]) = [2, 3, 1, 2, 1] :=
  ⟨List.reverse_ofFn_rev _, by decide⟩

-- `List.eraseIdx_ofFn_succAbove`: length `1`, index `0`, interior indices (with repeated values),
-- and `Fin.last n`.
example : (List.ofFn fun _ : Fin 1 => (9 : ℕ)).eraseIdx (0 : Fin 1).val = [] := by
  rw [List.eraseIdx_ofFn_succAbove]
  decide

example : (List.ofFn fun i : Fin 4 => [4, 7, 4, 9][i]).eraseIdx (0 : Fin 4).val = [7, 4, 9] := by
  rw [List.eraseIdx_ofFn_succAbove]
  decide

example : (List.ofFn fun i : Fin 4 => [4, 7, 4, 9][i]).eraseIdx (1 : Fin 4).val = [4, 4, 9] := by
  rw [List.eraseIdx_ofFn_succAbove]
  decide

example : (List.ofFn fun i : Fin 4 => [4, 7, 4, 9][i]).eraseIdx (2 : Fin 4).val = [4, 7, 9] := by
  rw [List.eraseIdx_ofFn_succAbove]
  decide

example :
    (List.ofFn fun i : Fin 4 => [4, 7, 4, 9][i]).eraseIdx (Fin.last 3).val = [4, 7, 4] := by
  rw [List.eraseIdx_ofFn_succAbove]
  decide

example :
    (List.ofFn fun i : Fin 4 => [4, 7, 4, 9][i]).eraseIdx (2 : Fin 4).val =
      List.ofFn (fun i : Fin 3 => [4, 7, 4, 9][(2 : Fin 4).succAbove i]) ∧
    List.ofFn (fun i : Fin 3 => [4, 7, 4, 9][(2 : Fin 4).succAbove i]) = [4, 7, 9] :=
  ⟨List.eraseIdx_ofFn_succAbove _ (2 : Fin 4), by decide⟩

end CslibFrontierTests.OfFnReindex
