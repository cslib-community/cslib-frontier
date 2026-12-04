/-
Copyright (c) 2026 Contributors to the cslib-frontier Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.PietrzakVDF.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Word-level Pietrzak VDF over `QR_N^+`: unit, boundary, and soundness tests

Client and regression checks for
[Scheme.lean](../../CslibFrontier/Crypto/Computational/PietrzakVDF/Scheme.lean) and
[Security.lean](../../CslibFrontier/Crypto/Computational/PietrzakVDF/Security.lean):

* Signed-unit quotient (`SignedUnit N := (ZMod N)ˣ ⧸ {±1}`) arithmetic, `wordProve`, and
  `wordVerify` on `N = 15, 21`.
* Concrete Fiat–Shamir dishonest-round localization (`findDishonestRound`), fork extraction
  (`vdfForkExtract` + `isSignedLowOrderSolution_of_fork`) extracting order-4 element `(2, 4)`
  modulo `15` from valid proofs on challenges `0` and `4` for the false claim `(1, 4)`.
* Non-vacuity (`not_signedLowOrderHard_const_15`, `not_signedLowOrderHard_of_witness` on `N = 21`)
  and boundary exclusions (`-1`, `0`, `N ≤ 3`).
* Concrete instantiation of `SignedLowOrderHard.pietrzakFSSoundness_step_of_signedLowOrderHard` with
  `rounds := fun _ => 2`, `challengeBits := id`, and an adaptive PPT adversary, plus the
  unconditional degenerate instantiation at `setup := fun _ => PMF.pure 3` (`N ≤ 3`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PietrzakVDFSecurity

open Cslib Cslib.Crypto Cslib.Crypto.PietrzakVDF Cslib.Probability Turing.MultiTapeTM

/-! ### Signed-unit arithmetic and VDF completeness checks -/

example : absMod 15 14 = 1 ∧ absMod 15 11 = 4 ∧
    isSignedUnit 15 14 = false ∧ isSignedUnit 15 4 = true := by
  decide

example : signedMul 15 4 4 = 1 ∧ signedPow 15 2 4 = 1 ∧
    signedPow 15 2 2 = 4 ∧ wordEval 15 2 2 = 1 := by
  decide

example : wordProve 15 2 2 [1, 1] = [1, 4] ∧
    wordVerify 2 ⟨15, 2, 1⟩ ⟨[1, 4]⟩ [1, 1] = true := by
  decide

example : wordVerify 2 ⟨21, 2, wordEval 21 2 2⟩ ⟨wordProve 21 2 2 [3, 5]⟩ [3, 5] = true := by
  decide

/-! ### Concrete dishonest-round localization and fork extraction -/

-- On `N = 15, k = 1, x = 1`, the true VDF output is `wordEval 15 1 1 = 1`. The false claim
-- `(1, 4)` with midpoint `μ = 2` passes verification on both `r₁ = 0` and `r₂ = 4`.
example : wordEval 15 1 1 = 1 ∧
    wordVerify 1 ⟨15, 1, 4⟩ ⟨[2]⟩ [0] = true ∧
    wordVerify 1 ⟨15, 1, 4⟩ ⟨[2]⟩ [4] = true := by
  decide

private theorem signedInv_15_one : signedInv 15 1 = 1 := by
  have h1 : isSignedUnit 15 1 = true := by decide
  have hi := signedUnitOf_signedInv h1
  rw [signedUnitOf_one (by decide : 1 < 15), inv_one] at hi
  exact signedUnitOf_inj (isSignedUnit_signedInv h1) h1
    (hi.trans (signedUnitOf_one (by decide)).symm)

example :
    let w := findDishonestRound 15 1 1 4 [2] [0]
    w.found = true ∧ w.round = 0 ∧ w.curX = 1 ∧ w.curY = 4 ∧ w.midpoint = 2 := by
  decide

example :
    let p₁ : VdfForkPassOut := ⟨1, 0, 1, 4, 2, 0⟩
    let p₂ : VdfForkPassOut := ⟨1, 0, 1, 4, 2, 4⟩
    vdfForkExtract 0 15 (fun _ => 1) p₁ p₂ = (2, 4) ∧
      isSignedLowOrderSolution 15 (2, 4) = true := by
  refine ⟨?_, by decide⟩
  simp only [vdfForkExtract,
    show wordIterSquare 15 1 (2 ^ ((fun _ : ℕ => 1) 0 - (0 + 1))) = 1 from by decide,
    signedInv_15_one]
  decide

-- Mismatched pass tags or equal challenges yield no extracted witness (`(0, 0)`).
example :
    vdfForkExtract 0 15 (fun _ => 1) ⟨0, 0, 1, 4, 2, 0⟩ ⟨1, 0, 1, 4, 2, 4⟩ = (0, 0) ∧
    vdfForkExtract 0 15 (fun _ => 1) ⟨1, 0, 1, 4, 2, 0⟩ ⟨2, 0, 1, 4, 2, 4⟩ = (0, 0) ∧
    vdfForkExtract 0 15 (fun _ => 1) ⟨1, 0, 1, 4, 2, 4⟩ ⟨1, 0, 1, 4, 2, 4⟩ = (0, 0) := by
  decide

example :
    isSignedLowOrderSolution 15
      (signedMul 15 2 (signedInv 15 (wordIterSquare 15 1 (2 ^ 0))), 4 - 0) = true :=
  isSignedLowOrderSolution_of_fork (N := 15) (t := 0) (curx := 1) (cury := 4)
    (μ := 2) (r₁ := 0) (r₂ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Non-vacuity and boundary exclusions for `SignedLowOrderHard` -/

-- Registered nonvacuity witness in `assumptions.md`: `SignedLowOrderHard` fails for `N = 15`.
example : ¬ SignedLowOrderHard (fun _ => PMF.pure 15) :=
  not_signedLowOrderHard_const_15

-- Distinct modulus witness (`N = 21`, signed unit `4` of order `3`: `4 ^ 3 = 64 ≡ 1 [MOD 21]`).
example : ¬ SignedLowOrderHard (fun _ => PMF.pure 21) :=
  not_signedLowOrderHard_of_witness (by decide : isSignedLowOrderSolution 21 (4, 3) = true)

-- Boundary exclusions: `-1` is quotiented away, `0` is non-unit, and `N ≤ 3` has trivial quotient.
example : isSignedLowOrderSolution 15 (14, 2) = false ∧
    isSignedLowOrderSolution 15 (0, 2) = false ∧
    isSignedLowOrderSolution 3 (2, 2) = false :=
  ⟨isSignedLowOrderSolution_neg_one 15 2,
   isSignedLowOrderSolution_zero 15 2,
   isSignedLowOrderSolution_le_three (by decide) (2, 2)⟩

/-! ### Concrete soundness instantiation and adaptive adversary client -/

/-- Adaptive PPT adversary that queries the Fiat–Shamir oracle at round `0` on claim `(1, 4)` with
midpoint `2` and outputs `[2, ofBits ans]` as a candidate 2-round proof. -/
private def adaptivePietrzakAdv : PietrzakFSAdversary := fun n N => do
  let q := encVdfChallengeQuery ⟨N, 0, 1, 4, 2⟩
  let ans ← List.take n <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)
  return (1, 4, ⟨[2, ofBits ans]⟩)

private theorem adaptivePietrzakAdv_ppt : adaptivePietrzakAdv.IsOraclePPT := by
  unfold PietrzakFSAdversary.IsOraclePPT adaptivePietrzakAdv
  let encIn := encProd encUnary encNat
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encNat := by fun_prop
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary := by fun_prop
  have hq : ComputableInPolyTime
      (fun p : ℕ × ℕ => encVdfChallengeQuery ⟨p.2, 0, 1, 4, 2⟩) encIn encBits :=
    ComputableInPolyTime.encoding_comp
      (encVdfChallengeQuery_mk_polyTime hN (.const 0) (.const 1) (.const 4) (.const 2))
  have hl : ComputableInPolyTime (fun ans : List Bool => [2, ofBits ans])
      encBits (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.const 2).prod
        ((ComputableInPolyTime.cons encNat).comp
          (ComputableInPolyTime.bitsToNat.prod (ComputableInPolyTime.const []))))
  have hret : ComputableInPolyTime
      (fun ans : List Bool => (1, 4, (⟨[2, ofBits ans]⟩ : VdfProof)))
      encBits (encProd encNat (encProd encNat encVdfProof)) :=
    (ComputableInPolyTime.const 1).prod
      ((ComputableInPolyTime.const 4).prod (encVdfProof_mk_polyTime hl))
  simpa only [bind_pure_comp] using (IsOraclePPTOn.query_take () hq hn).map hret

/-- Concrete soundness theorem for 2-round word Pietrzak VDF with `n`-bit challenges under
`SignedLowOrderHard`. -/
private theorem pietrzakFSSoundness_twoRounds (setup : ℕ → PMF ℕ)
    (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support,
      (encNat N).length ≤ cN * (n + 1) ^ dN) :
    PietrzakFSSoundness setup (fun _ => 2) id :=
  hHard.pietrzakFSSoundness_step_of_signedLowOrderHard hsetup
    (ComputableInPolyTime.const 2)
    (PolyBounded.of_forall_le 4 0 fun _ => by simp)
    ComputableInPolyTime.id'
    negligible_one_div_two_pow

example (setup : ℕ → PMF ℕ) (hHard : SignedLowOrderHard setup)
    (hsetup : ∃ cN dN : ℕ, ∀ n, ∀ N ∈ (setup n).support,
      (encNat N).length ≤ cN * (n + 1) ^ dN) :
    Negligible fun n =>
      Game.succProbability (pietrzakFSGame setup (fun _ => 2) id adaptivePietrzakAdv n) :=
  pietrzakFSSoundness_twoRounds setup hHard hsetup adaptivePietrzakAdv adaptivePietrzakAdv_ppt

-- Unconditional degenerate instantiation on `N = 3` (`SignedLowOrderHard` holds vacuously).
example : PietrzakFSSoundness (fun _ => PMF.pure 3) (fun _ => 2) id := by
  refine pietrzakFSSoundness_twoRounds (fun _ => PMF.pure 3)
    (signedLowOrderHard_const_le_three (by decide)) ⟨(encNat 3).length, 0, ?_⟩
  intro n N hN
  obtain rfl : N = 3 := by simpa using hN
  simp

end CslibFrontierTests.Crypto.PietrzakVDFSecurity
