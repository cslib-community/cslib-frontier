/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.WeakPRF.Concrete

/-!
# Concrete tests for weak PRFs and zero-patched PRFs

Exercises query-bounded PRF-to-weak-PRF transfer, `zeroPatch` concrete bounds, certified
query/PPT witnesses, and `Game.WithinQueries` refutations for:

* `CslibFrontier/Crypto/Computational/WeakPRF/Concrete.lean`
-/

public section

namespace Cslib.Tests.WeakPRFConcrete

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### PRF-to-weak-PRF transfer and separate PPT preservation -/

/-- `weakToPrfDistinguisher` preserves a concrete query bound `Q` pointwise and preserves
asymptotic `IsOraclePPT` separately; the pure query-bounded transfer inherits any
`Game.WithinQueries` PRF bound with `0` query inflation. -/
theorem weakPrf_transfer_checks
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id family adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Game.WithinQueries ε ∧
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Game.WithinQueries (fun n Q => (Q : ℝ≥0) / 2 ^ n + ε n Q) ∧
    (∀ adv, IsOraclePPT encBool adv → IsOraclePPT encBool (weakToPrfDistinguisher adv)) := by
  have hweak := weakPrf_indistinguishableWithin_withinQueries_of_prf hlen hprf
  refine ⟨hweak, ?_, fun _ => isOraclePPT_weakToPrfDistinguisher⟩
  exact weakPrf_zeroPatch_indistinguishableWithin (Q := fun _ Q => Q) (fun _ _ _ hq => hq) hweak

/-! ### Zero-patched PRF and MAC separations -/

/-- `zeroPatchPrfDistinguisher` makes at most `1` query, is uniformly strict oracle-PPT, achieves
exact advantage `7 / 8` against `zeroPatch (fun _ x => x)` at `n = 3`, and refutes
`Game.WithinQueries` indistinguishability below `7 / 8`; `zeroForger` makes `0` queries and refutes
`Game.WithinQueries` EUF-CMA security on `prfMAC (zeroPatch (fun _ x => x))` below `1`. -/
theorem weakPrf_zeroPatch_separation :
    (zeroPatchPrfDistinguisher 4 []).IsQueryBounded 1 ∧
    (zeroForger 4 []).IsQueryBounded 0 ∧
    IsOraclePPT encBool zeroPatchPrfDistinguisher ∧
    Game.advantage (ProbComp.eval (prfRealGame id (zeroPatch (fun _ x => x))
        zeroPatchPrfDistinguisher 3))
      (ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher 3)) = (7 / 8 : ℝ≥0) ∧
    ¬ Game.IndistinguishableWithin
        (fun adv k => ProbComp.eval (prfRealGame id (zeroPatch (fun _ x => x)) adv k))
        (fun adv k => ProbComp.eval (prfIdealGame id id adv k))
        Game.WithinQueries
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (fun adv k => ProbComp.eval ((prfMAC (zeroPatch (fun _ x => x))
          (computableInPolyTime_zeroPatch (by fun_prop))).eufCmaGame adv k))
        Game.WithinQueries
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨isQueryBounded_zeroPatchPrfDistinguisher 4 [], isQueryBounded_zeroForger 4 [],
    isOraclePPT_zeroPatchPrfDistinguisher, ?_, ?_, ?_⟩
  · rw [advantage_prf_zeroPatch_eq, ← NNReal.coe_inj,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  · refine not_prf_zeroPatch_indistinguishableWithin (fun _ x => x) (n := 3) (r := 1)
      (isQueryBounded_zeroPatchPrfDistinguisher 3 []) ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    norm_num
  · exact not_eufCma_prfMAC_zeroPatch_succWithin
      (computableInPolyTime_zeroPatch (by fun_prop)) (n := 3) (r := 0)
      (isQueryBounded_zeroForger 3 []) (by norm_num)

end Cslib.Tests.WeakPRFConcrete
