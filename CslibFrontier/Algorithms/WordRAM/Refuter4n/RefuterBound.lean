/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
import CslibFrontier.Algorithms.WordRAM.Refuter4n.TimeBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The final bound of the packed `4n - 9d` refuter on the Word-RAM

`RefuterCode` attaches to the fixed program `refuterCode d ev` the instruction bound
`refuterTime d ev C = refuterOverhead C + 2 ^ d * (ev.cost + perCandidate C)`. This module bounds
the two summands that do not depend on the evaluator by explicit polynomials in the input size
`n + C.size`, and restates the success statement with these bounds. It adds no
program and no definition: it is arithmetic on `refuterTime`, on top of the bounds of
`TimeBounds` (`runTime_le` for the run, `findAffineRepTime_le` for the affine representation of
the family).

**What is bounded.** All statements are in the library's Word-RAM cost model
(`Cslib.WordRAM.ExecWithin`: every instruction counts one), for the packed table-based
implementation proved equal to the search of `refute`. The bound has the form asked for in issue
`#4322`: overhead, plus the number of candidates times the cost of evaluation and setup.

* `refuterOverhead C` is charged once: reading the circuit, the entry block and the run of the
  refuter with every step and every choice, the family of the terminal state, the setup of the
  search loop and the last loop test. It is at most `43960 (n + C.size + 1) ^ 5`.
* `perCandidate C` is charged for each of the `2 ^ d` indices besides the evaluator call: the
  point word, the value of the circuit, the two loads of the call, the copy of the value, the
  comparison with the latch and the next index, and the loop test. It is at most
  `148 (n + C.size + 1) ^ 2`.
* `ev.cost` is the bound of one evaluator call from the contract `FramedEvaluator`, which
  includes the setup of the evaluator.

**What is not claimed.** The numerals are sums of coefficients and are not optimised.

* The bound is a worst case: the program runs all `2 ^ d` iterations and keeps the first
  disagreement, while the pure search stops at it.
* `ev.cost` is a parameter. No polynomial bound on it is claimed, so no `poly(n, 2 ^ d)` total is
  claimed, and the polynomial-time evaluator adapter stays open on the issue.
* Instructions have unit cost at the admitted widths `RefuterFits`: words of at least
  `n + C.size + 2` bits (linear in the input size, so one instruction combines a whole mask), at
  least `7` bits, more than `d` bits, and wide enough for the address of the end of the evaluator
  window. No claim is made for logarithmic word width.
* `refuterCode d ev` is one fixed program per `n`, `f`, evaluator and `d`, chosen before the
  circuit. It is not one program for all of them: the uniform result stays open on the issue.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.refuterTime_le`: the final bound,
  `refuterTime d ev C ≤ 43960 (n + C.size + 1) ^ 5 + 2 ^ d (ev.cost + 148 (n + C.size + 1) ^ 2)`.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuter_disagrees_within`: under the refuter hypotheses,
  the program halts within a bound in `n`, `d` and `ev.cost` that does not depend on `C`, with the
  word of a point on which `C` and `f` disagree.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit Cslib.BitString

variable {n r : ℕ} {f : BooleanFunction n}

/-- For `E ≤ 7 N`, the instruction bound `familyTime N E` of `familyCode` is at most
`1037 (N + 1) ^ 3`. -/
private theorem familyTime_le {N E : ℕ} (hE : E ≤ 7 * N) :
    familyTime N E ≤ 1037 * (N + 1) ^ 3 := by
  unfold familyTime
  calc 17 * N + findAffineRepTime N E + 13 * N + 8 * N * (12 * N + 32) + 220
      ≤ 17 * N + 435 * (N + 1) ^ 3 + 13 * N + 8 * N * (12 * N + 32) + 220 := by
        gcongr
        exact findAffineRepTime_le hE
    _ ≤ 1037 * (N + 1) ^ 3 := by
      ring_nf
      omega

/-- The instructions charged once are at most `43960 (n + C.size + 1) ^ 5`. -/
private theorem refuterOverhead_le (C : Circuit (fullSignature 2 Bool) n 1) :
    refuterOverhead C ≤ 43960 * (n + C.size + 1) ^ 5 := by
  have h₁ := runTime_le C
  have h₂ := familyTime_le (eqnBound_le C)
  have hN : nameBound C = n + C.size := rfl
  rw [hN] at h₂
  have h₃ : 1037 * (n + C.size + 1) ^ 3 ≤ 1037 * (n + C.size + 1) ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have h₄ : 1 ≤ (n + C.size + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  simp only [refuterOverhead, hN]
  omega

/-- The instructions charged per candidate besides the evaluator call are at most
`148 (n + C.size + 1) ^ 2`. -/
private theorem perCandidate_le (C : Circuit (fullSignature 2 Bool) n 1) :
    perCandidate C ≤ 148 * (n + C.size + 1) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = nameBound C := ⟨_, rfl⟩
  have hN' : n + C.size = N := hN.symm
  have hn : n ≤ N := by omega
  have hs : C.size ≤ N := by omega
  rw [hN']
  simp only [perCandidate, pointTime, circuitEvalTime]
  rw [← hN]
  calc 21 * N + 43 + (n * (5 * N + 18) + 12) + (23 * C.size + 11) + 15
      ≤ 21 * N + 43 + (N * (5 * N + 18) + 12) + (23 * N + 11) + 15 := by gcongr
    _ ≤ 148 * (N + 1) ^ 2 := by
      ring_nf
      omega

/-- **Final bound**, in the library's Word-RAM cost model, for the packed table-based
implementation proved equal to the search of `refute`: overhead, plus the number `2 ^ d` of
evaluator calls times the cost of one evaluation and its setup. `2 ^ d` is the number of loop
iterations that `refuterTime` charges. -/
theorem refuterTime_le (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) :
    refuterTime d ev C ≤
      43960 * (n + C.size + 1) ^ 5 + 2 ^ d * (ev.cost + 148 * (n + C.size + 1) ^ 2) := by
  unfold refuterTime
  gcongr
  · exact refuterOverhead_le C
  · exact perCandidate_le C

/-- **Success within a bound free of `C`, under the refuter hypotheses.** For a `d`-affine disperser
`f` with a framed evaluator `ev`, and every circuit with `C.size + 9 d < 4 n` (so
`n + C.size + 1 ≤ 5 n`), at every admitted width the fixed program halts within
`43960 (5 n) ^ 5 + 2 ^ d (ev.cost + 148 (5 n) ^ 2) + 1` instructions with the word
`2 * pointWord x + 1` of an input `x` on which `C` and `f` disagree. -/
theorem refuter_disagrees_within (ev : FramedEvaluator n f r) {d : ℕ}
    (hf : IsAffineDisperser f d) (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : C.size + 9 * d < 4 * n) {w : ℕ} (hw : RefuterFits d ev C w) :
    ∃ x t, Executes w ((refuterCode d ev).program (searchBank r SReg.result))
        (.init (encode C)) (2 * pointWord x + 1) t ∧
      t ≤ 43960 * (5 * n) ^ 5 + 2 ^ d * (ev.cost + 148 * (5 * n) ^ 2) + 1 ∧
      C.eval fullInterpretation x 0 ≠ f x := by
  obtain ⟨t, ht, hle⟩ := computesInTime_refuter ev d C w hw (inputFits_encode C hw.1)
  obtain ⟨x, hx, hne⟩ := refuter_result_of_disperser hf C hC
  have hs : n + C.size + 1 ≤ 5 * n := by omega
  refine ⟨x, t, hx ▸ ht, hle.trans ?_, hne⟩
  dsimp only
  gcongr
  exact (refuterTime_le d ev C).trans (by gcongr)

end Cslib.Algorithms.WordRAM.Refuter4n
