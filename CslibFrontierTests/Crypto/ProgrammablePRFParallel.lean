/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy
import CslibFrontierTests.Crypto.ProgrammablePRF

set_option linter.privateModule false

/-!
# Checked tests for the parallel construction of Figure 7

Exercises `CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel`,
`…ParallelCorrect` and `…ParallelPrivacy` as a client with a satisfying instance of every
hypothesis of `parallel_programmingCorrect` and `parallel_generalFunctionalProgPrivate`.

The one-bit scheme `pointBit` and its efficiency, correctness and `0`-XOR privacy certificates
come from `CslibFrontierTests.Crypto.ProgrammablePRF`, as an instance of the hypotheses of these
two steps toward Theorem 5.3. They then give `parallel pointBit outLen` programming correctness
and general functional programming privacy (for families that are random-to-random in the
chosen-member sense) with δ-loss `0` for every polynomial-time `outLen`. The scheme
`failAtFalse` of the same test, whose `Prog` fails at the target value `[false]`, illustrates by
evaluation, at one master key, that programming Figure 7 fails when programming a copy does and
succeeds when none does.
-/

namespace CslibFrontierTests.Crypto.ProgrammablePRFParallel

open Cslib Cslib.Crypto Cslib.Crypto.ProgrammablePRF Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.ProgrammablePRF
open scoped NNReal

/-- Figure 7 fails exactly when a copy does: with pad `[false, true]`, programming `[]` to
`[false, false]` asks the first copy of `failAtFalse` for `[false]`, which fails, while
programming it to `[true, false]` asks both copies for `[true]` and returns their keys. -/
example (n : ℕ) :
    ProbComp.eval ((failAtFalse.parallel fun _ => 2).prog n ⟨[(), ()], [false, true]⟩ []
        [false, false]) = PMF.pure none ∧
      ProbComp.eval ((failAtFalse.parallel fun _ => 2).prog n ⟨[(), ()], [false, true]⟩ []
        [true, false]) = PMF.pure (some ⟨[[true], [true]], [false, true]⟩) := by
  constructor <;>
    simp [parallel, failAtFalse, BitString.listXor, List.allSome, List.range_succ, List.mapM_cons]

/-- Programming correctness of Figure 7 (`parallel_programmingCorrect`) applies to `pointBit`
with any polynomially bounded number of copies. -/
example (outLen : ℕ → ℕ) (houtLen : PolynomiallyBounded outLen) :
    (pointBit.parallel outLen).ProgrammingCorrect :=
  parallel_programmingCorrect pointBit outLen (fun _ => rfl) pointBit_programmingCorrect houtLen

/-- Privacy of Figure 7 under the chosen-member hypothesis (`parallel_generalFunctionalProgPrivate`)
applies to `pointBit`: every polynomial-time number of copies has general functional programming
privacy with δ-loss `0`. -/
example (outLen : ℕ → ℕ) (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (pointBit.parallel outLen).GeneralFunctionalProgPrivate (encParallelProgKey encBits) 0 := by
  have h : (pointBit.parallel outLen).GeneralFunctionalProgPrivate (encParallelProgKey encBits)
      (fun n => (outLen n : ℝ≥0) * (0 : ℕ → ℝ≥0) n) :=
    parallel_generalFunctionalProgPrivate pointBit outLen pointBit_isPPT (fun _ => rfl)
      pointBit_programmingCorrect pointBit_xorPrivate houtLen
  have hzero : (fun n => (outLen n : ℝ≥0) * (0 : ℕ → ℝ≥0) n) = 0 := funext fun n => by simp
  rwa [hzero] at h

end CslibFrontierTests.Crypto.ProgrammablePRFParallel
