/-
Copyright (c) 2026 Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PolyTimeEvaluator
import CslibFrontier.Algorithms.WordRAM.Refuter4n.TimeBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The final bound of the uniform packed `4n - 9d` refuter on the Word-RAM

`RefuterCode` attaches to the single fixed uniform program `refuterCode ev` (independent of `n`,
`d`, and `C`) the instruction bound
`refuterTime d ev C = refuterOverhead C + 2 ^ d * (ev.cost n + perCandidate C)`. This module
bounds the two summands that do not depend on the evaluator by explicit polynomials in `n + C.size`,
restates the success theorem uniformly across all `(n, d, C)`, and composes it with
`exists_framedEvaluator_of_computableInPolyTime` (`PolyTimeEvaluator`) to give a single uniform
Word-RAM program running in `O((n + 1) ^ deg * 2 ^ d)` instructions for every polynomial-time
affine disperser family `f : ∀ n, BooleanFunction n` (completing the polynomial-time evaluator
adapter and uniform Word-RAM program for issue `#4322`, Milestone 4).

**What is bounded.** All statements are in the library's Word-RAM cost model
(`Cslib.WordRAM.ExecWithin` / `Cslib.WordRAM.Executes`: every instruction counts one), for the
packed table-based implementation proved equal to the search of `refute`.

* `refuterOverhead C` is charged once: the 8-instruction prelude unpacking `d`, reading the
  circuit, the entry block and the run of the refuter with every step and every choice, the family
  of the terminal state, the setup of the search loop and the last loop test. It is at most
  `43970 (n + C.size + 1) ^ 5`.
* `perCandidate C` is charged for each of the `2 ^ d` indices besides the evaluator call: the
  point word, the value of the circuit, the three loads of the call, the copy of the value, the
  comparison with the latch and the next index, and the loop test. It is at most
  `149 (n + C.size + 1) ^ 2`.
* For a polynomial-time family `f` (`Turing.MultiTapeTM.ComputableInPolyTime`),
  `exists_framedEvaluator_of_computableInPolyTime` supplies a uniform `ev : FramedEvaluator f r`
  with polynomially bounded `ev.space` and `ev.cost`, giving a uniform `poly(n, 2 ^ d)` Word-RAM
  bound (`exists_uniform_refuter_of_computableInPolyTime`).

**Scope.** Instructions have unit cost at the admitted widths `RefuterFits`: words of at least
`n + C.size + 2` bits (linear in the input size, so one instruction combines a whole mask), at
least `7` bits, more than `d` bits, and wide enough for `runEnd C + ev.space n`. Simulation on a
deterministic multi-tape Turing machine (removing the linear word-width model assumption) lives in
`CslibFrontier/Algorithms/WordRAM/Refuter4n/TuringRefuter.lean`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.refuterTime_le`: the final bound,
  `refuterTime d ev C ≤ 43970 (n + C.size + 1) ^ 5 + 2 ^ d (ev.cost n + 149 (n + C.size + 1) ^ 2)`.
* `Cslib.Algorithms.WordRAM.Refuter4n.refuter_disagrees_within`: under the refuter hypotheses,
  the uniform program `(refuterCode ev).program (searchBank r SReg.result)` halts within a bound in
  `n`, `d` and `ev.cost n` free of `C`, with `2 * pointWord x + 1` for a disagreeing input `x`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exists_uniform_refuter_of_computableInPolyTime`: for any
  polynomial-time Boolean function family `f`, one fixed standard-basis Word-RAM program refutes
  every circuit `C` with `C.size + 9 * d < 4 * n` whenever `f n` is a `d`-affine disperser, within
  `K * (n + 1) ^ deg * 2 ^ d` instructions at every admitted width.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit Cslib.BitString

variable {n r : ℕ} {f : ∀ n, BooleanFunction n}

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

/-- The instructions charged once are at most `43970 (n + C.size + 1) ^ 5`. -/
private theorem refuterOverhead_le (C : Circuit (fullSignature 2 Bool) n 1) :
    refuterOverhead C ≤ 43970 * (n + C.size + 1) ^ 5 := by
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
`149 (n + C.size + 1) ^ 2`. -/
private theorem perCandidate_le (C : Circuit (fullSignature 2 Bool) n 1) :
    perCandidate C ≤ 149 * (n + C.size + 1) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = nameBound C := ⟨_, rfl⟩
  have hN' : n + C.size = N := hN.symm
  have hn : n ≤ N := by omega
  have hs : C.size ≤ N := by omega
  rw [hN']
  simp only [perCandidate, pointTime, circuitEvalTime]
  rw [← hN]
  calc 21 * N + 43 + (n * (5 * N + 18) + 12) + (23 * C.size + 11) + 16
      ≤ 21 * N + 43 + (N * (5 * N + 18) + 12) + (23 * N + 11) + 16 := by gcongr
    _ ≤ 149 * (N + 1) ^ 2 := by
      ring_nf
      omega

/-- **Final bound**, in the library's Word-RAM cost model, for the uniform packed table-based
implementation proved equal to the search of `refute`: overhead, plus the number `2 ^ d` of
evaluator calls times the cost of one evaluation and its setup. -/
theorem refuterTime_le (d : ℕ) (ev : FramedEvaluator f r)
    (C : Circuit (fullSignature 2 Bool) n 1) :
    refuterTime d ev C ≤
      43970 * (n + C.size + 1) ^ 5 + 2 ^ d * (ev.cost n + 149 * (n + C.size + 1) ^ 2) := by
  unfold refuterTime
  gcongr
  · exact refuterOverhead_le C
  · exact perCandidate_le C

/-- **Uniform success within a bound free of `C`, under the refuter hypotheses.** For a uniform
framed evaluator `ev` of `f`, every `n` and `d` such that `f n` is a `d`-affine disperser, and
every circuit `C` with `C.size + 9 d < 4 n` (so `n + C.size + 1 ≤ 5 n`), at every admitted width
the single fixed program `(refuterCode ev).program (searchBank r SReg.result)` halts on
`encodeInput d C` within `43970 (5 n) ^ 5 + 2 ^ d (ev.cost n + 149 (5 n) ^ 2) + 1` instructions
with `2 * pointWord x + 1` for an input `x` on which `C` and `f n` disagree. -/
theorem refuter_disagrees_within (ev : FramedEvaluator f r) {n d : ℕ}
    (hf : IsAffineDisperser (f n) d) (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : C.size + 9 * d < 4 * n) {w : ℕ} (hw : RefuterFits d ev C w) :
    ∃ x t, Executes w ((refuterCode ev).program (searchBank r SReg.result))
        (.init (encodeInput d C)) (2 * pointWord x + 1) t ∧
      t ≤ 43970 * (5 * n) ^ 5 + 2 ^ d * (ev.cost n + 149 * (5 * n) ^ 2) + 1 ∧
      C.eval fullInterpretation x 0 ≠ f n x := by
  obtain ⟨t, ht, hle⟩ := computesInTime_refuter ev ⟨n, d, C⟩ w hw
    (inputFits_encodeInput d C hw.1 hw.2.1)
  obtain ⟨x, hx, hne⟩ := refuter_result_of_disperser hf C hC
  have hs : n + C.size + 1 ≤ 5 * n := by omega
  refine ⟨x, t, hx ▸ ht, hle.trans ?_, hne⟩
  dsimp only
  gcongr
  exact (refuterTime_le d ev C).trans (by gcongr)

/-- **Uniform deterministic `poly(n, 2 ^ d)` Word-RAM refuter for polynomial-time affine
dispersers** (issue `#4322`, Milestone 4). For any Boolean function family `f : ∀ n, BooleanFunction
n` computable in polynomial time by a multi-tape Turing machine (`encBits → encBool`), there exist
one fixed standard-basis Word-RAM program `p`, a polynomially bounded workspace schedule `space`,
and constants `K, deg` such that for every `n`, `d` with `f n` a `d`-affine disperser, every
circuit `C` with `C.size + 9 * d < 4 * n`, and every admitted width `w` satisfying `FitsWidth C w`,
`d < w`, and `Fits w (runEnd C + space n)`, `p` halts on `encodeInput d C` within
`K * (n + 1) ^ deg * 2 ^ d` instructions with `2 * pointWord x + 1` for a disagreeing input `x`. -/
theorem exists_uniform_refuter_of_computableInPolyTime
    (hfPoly : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool => f x.length (BitString.ofList x.length x))
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool) :
    ∃ (R : ℕ) (p : Cslib.WordRAM.Program .standard R) (space : ℕ → ℕ) (K deg : ℕ),
      Cslib.PolynomiallyBounded space ∧
      ∀ {n d : ℕ}, IsAffineDisperser (f n) d →
        ∀ (C : Circuit (fullSignature 2 Bool) n 1), C.size + 9 * d < 4 * n →
        ∀ {w : ℕ}, FitsWidth C w → d < w → Fits w (runEnd C + space n) →
          ∃ x t, Executes w p (.init (encodeInput d C)) (2 * pointWord x + 1) t ∧
            t ≤ K * (n + 1) ^ deg * 2 ^ d ∧ C.eval fullInterpretation x 0 ≠ f n x := by
  obtain ⟨r, ev, hspace, hcost⟩ := exists_framedEvaluator_of_computableInPolyTime hfPoly
  obtain ⟨Dc, dc, hDc⟩ := polynomiallyBounded_iff_le.1 hcost
  let deg := max 5 dc
  let K := 43970 * 5 ^ 5 + Dc + 149 * 5 ^ 2 + 1
  refine ⟨49 + r, (refuterCode ev).program (searchBank r SReg.result), ev.space, K, deg, hspace,
    fun {n d} hdisp C hC {w} hwC hdw hsp => ?_⟩
  obtain ⟨x, t, hexec, htle, hne⟩ := refuter_disagrees_within ev hdisp C hC ⟨hwC, hdw, hsp⟩
  refine ⟨x, t, hexec, htle.trans ?_, hne⟩
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 Nat.zero_lt_two
  have h5n : 5 * n ≤ 5 * (n + 1) := by omega
  have hp (k : ℕ) (hk : k ≤ deg) : (5 * n) ^ k ≤ 5 ^ k * (n + 1) ^ deg := calc
    (5 * n) ^ k ≤ (5 * (n + 1)) ^ k := Nat.pow_le_pow_left h5n k
    _ = 5 ^ k * (n + 1) ^ k := mul_pow 5 (n + 1) k
    _ ≤ 5 ^ k * (n + 1) ^ deg := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) hk)
  have hp5 := hp 5 (le_max_left 5 dc)
  have hp2 := hp 2 (le_trans (by decide) (le_max_left 5 dc))
  have hpc : ev.cost n ≤ Dc * (n + 1) ^ deg :=
    (hDc n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right 5 dc)))
  have hp1 : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc 43970 * (5 * n) ^ 5 + 2 ^ d * (ev.cost n + 149 * (5 * n) ^ 2) + 1
      ≤ 2 ^ d * (43970 * (5 ^ 5 * (n + 1) ^ deg)) +
          2 ^ d * (Dc * (n + 1) ^ deg + 149 * (5 ^ 2 * (n + 1) ^ deg)) +
          2 ^ d * (n + 1) ^ deg := by
        have ha : 43970 * (5 * n) ^ 5 ≤ 2 ^ d * (43970 * (5 ^ 5 * (n + 1) ^ deg)) :=
          (Nat.mul_le_mul_left 43970 hp5).trans (Nat.le_mul_of_pos_left _ h1)
        have hb : 2 ^ d * (ev.cost n + 149 * (5 * n) ^ 2) ≤
            2 ^ d * (Dc * (n + 1) ^ deg + 149 * (5 ^ 2 * (n + 1) ^ deg)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hpc (Nat.mul_le_mul_left 149 hp2))
        have hc : 1 ≤ 2 ^ d * (n + 1) ^ deg := Nat.mul_le_mul h1 hp1
        omega
    _ = K * (n + 1) ^ deg * 2 ^ d := by
      simp only [K]
      ring

end Cslib.Algorithms.WordRAM.Refuter4n
