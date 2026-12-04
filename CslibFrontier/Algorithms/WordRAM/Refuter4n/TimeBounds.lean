/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RunCode
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A polynomial bound on the run of the packed `4n - 9d` refuter

`runTime C` (`RunCode`) is the instruction bound of `runCode`, the loop of the refuter of issue
`#4322` (Milestone 4) as one Word-RAM program: the decoding of the input, the entry block, and
the steps and choices of the run. It is an explicit expression in the step times of
`PackedAffineRepCode`, `PackedStepCode`, `PackedDispatchCode` and `PackedChooseCode`. This module
bounds it by a polynomial in the input size: `runTime C ≤ 42901 (n + C.size + 1) ^ 5`, in the
library's Word-RAM cost model, for the packed table-based implementation. It is arithmetic on
those expressions only: no program and no execution statement is here.

The step times are bounded by monomials in `N + 1`, for the name bound `N = n + C.size`,
`E ≤ 7 N` equation words (`eqnBound_le`), `n ≤ N` parameter rows and `N` pair records; one
affine representation is at most `435 (N + 1) ^ 3`. The numerals are sums of coefficients and are
not optimised. The bounds of the search on the terminal state, and so of the refuter as a whole,
are not here.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.runTime_le`: `runTime C ≤ 42901 (n + C.size + 1) ^ 5`.

Supporting lemma, not a result: `findAffineRepTime_le` (one affine representation, at most
`435 (N + 1) ^ 3`).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n

variable {n : ℕ}

/-- For `E ≤ 7 N`, the instruction bound `evalAuxTime N E` of one query of the evaluation oracle
is at most `418 (N + 1) ^ 2`. -/
private theorem evalAuxTime_le {N E : ℕ} (hE : E ≤ 7 * N) :
    evalAuxTime N E ≤ 418 * (N + 1) ^ 2 := by
  unfold evalAuxTime
  calc 18 * (E + N) + 30 * (E + N + 2) * (N + 1) + 34
      ≤ 18 * (7 * N + N) + 30 * (7 * N + N + 2) * (N + 1) + 34 := by gcongr
    _ ≤ 418 * (N + 1) ^ 2 := by
      ring_nf
      omega

/-- For `E ≤ 7 N`, the instruction bound `findAffineRepTime N E` of one affine representation is
at most `435 (N + 1) ^ 3`. -/
theorem findAffineRepTime_le {N E : ℕ} (hE : E ≤ 7 * N) :
    findAffineRepTime N E ≤ 435 * (N + 1) ^ 3 := by
  unfold findAffineRepTime
  calc (N + 1) * evalAuxTime N E + 11 * N + 6
      ≤ (N + 1) * (418 * (N + 1) ^ 2) + 11 * N + 6 := by
        gcongr
        exact evalAuxTime_le hE
    _ ≤ 435 * (N + 1) ^ 3 := by
      ring_nf
      omega

/-- For `E ≤ 7 N` and `n ≤ N`, the instruction bound `pUnitDeleteTime N E n` of one unit deletion
is at most `540 (N + 1) ^ 4`. -/
private theorem pUnitDeleteTime_le {N E n : ℕ} (hE : E ≤ 7 * N) (hn : n ≤ N) :
    pUnitDeleteTime N E n ≤ 540 * (N + 1) ^ 4 := by
  unfold pUnitDeleteTime
  calc (N + 1) * (findAffineRepTime N E + 17) + 14 * n + 74
      ≤ (N + 1) * (435 * (N + 1) ^ 3 + 17) + 14 * N + 74 := by
        gcongr
        exact findAffineRepTime_le hE
    _ ≤ 540 * (N + 1) ^ 4 := by
      ring_nf
      omega

/-- For `E ≤ 7 N` and `n ≤ N`, the instruction bound `stepTimeBound N E n N` of one step with `N`
pair records is at most `4836 (N + 1) ^ 4`. -/
private theorem stepTimeBound_le {N E n : ℕ} (hE : E ≤ 7 * N) (hn : n ≤ N) :
    stepTimeBound N E n N ≤ 4836 * (N + 1) ^ 4 := by
  unfold stepTimeBound
  calc 2 * (8 * N * (12 * N + 32)) + 183 * (N + E) + 310 * N + 98 * E + 42 * n + 60 * N +
        pUnitDeleteTime N E n + 1030
      ≤ 2 * (8 * N * (12 * N + 32)) + 183 * (N + 7 * N) + 310 * N + 98 * (7 * N) + 42 * N +
        60 * N + 540 * (N + 1) ^ 4 + 1030 := by
        gcongr
        exact pUnitDeleteTime_le hE hn
    _ ≤ 4836 * (N + 1) ^ 4 := by
      ring_nf
      omega

/-- For `E ≤ 7 N`, the instruction bound `chooseTime N E N` of one step choice with `N` pair
records is at most `1112 (N + 1) ^ 2`. -/
private theorem chooseTime_le {N E : ℕ} (hE : E ≤ 7 * N) :
    chooseTime N E N ≤ 1112 * (N + 1) ^ 2 := by
  unfold chooseTime
  calc 224 * N + 58 * E + N * (31 * N + 19 * E + 52) + 266
      ≤ 224 * N + 58 * (7 * N) + N * (31 * N + 19 * (7 * N) + 52) + 266 := by gcongr
    _ ≤ 1112 * (N + 1) ^ 2 := by
      ring_nf
      omega

/-- **The run of the refuter is polynomial in the input size.** The instruction bound
`runTime C` of `runCode` (the decoding, the entry block and the loop of steps and choices) is at
most `42901 (n + C.size + 1) ^ 5`, in the library's Word-RAM cost model, for the packed
table-based implementation. -/
theorem runTime_le (C : Circuit (fullSignature 2 Bool) n 1) :
    runTime C ≤ 42901 * (n + C.size + 1) ^ 5 := by
  obtain ⟨N, hN⟩ : ∃ N, N = nameBound C := ⟨_, rfl⟩
  have hN' : n + C.size = N := hN.symm
  have hE : eqnBound C ≤ 7 * N := hN ▸ eqnBound_le C
  have hn : n ≤ N := by omega
  have hm : 5 * n + 7 * C.size ≤ 7 * N := by omega
  have hi : initTime C ≤ 73 * N + 50 := by
    simp only [initTime]
    omega
  rw [hN']
  unfold runTime
  rw [← hN]
  calc initTime C + 14 + chooseTime N (eqnBound C) N +
        (5 * n + 7 * C.size) * (stepTimeBound N (eqnBound C) n N +
          chooseTime N (eqnBound C) N + 2) + 2
      ≤ (73 * N + 50) + 14 + 1112 * (N + 1) ^ 2 +
        (7 * N) * (4836 * (N + 1) ^ 4 + 1112 * (N + 1) ^ 2 + 2) + 2 := by
        gcongr
        · exact chooseTime_le hE
        · exact stepTimeBound_le hE hn
        · exact chooseTime_le hE
    _ ≤ 42901 * (N + 1) ^ 5 := by
      ring_nf
      omega

end Cslib.Algorithms.WordRAM.Refuter4n
