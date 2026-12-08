/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring.Concrete
import CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete
import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Concrete

/-!
# Boundary, `< 1` regime, and attack checks for OT combiners, `daBit`, and Beaver squaring

Standalone private test module verifying concrete `< 1` numerical regimes, parameter sharpness,
and degenerate-modulus boundaries not discharged by the polymorphic library theorems alone:

1. **OT combiners (`AtMostOneFaulty` boundary and `< 1 / 2` impossibility):** two-fault breakdown
   of `AtMostOneFaulty` on `Fin 3`, plus computable advantage-`1` real attacks (`ε = 1 / 2 < 1`)
   and `< 1 / 2` simulator impossibility (`ε = 1 / 3`) on `rcOfSCProtocol`,
   `senderBatchOTCombiner`, and `scOfRCProtocol`.
2. **`daBit` / `edaBit` (`< 1` flooding regime, `x < 2 ^ k` sharpness, wrap boundary):** tight
   `1 / 8 < 1 / 4 < 1` regime check over `ZMod 17`, sharpness of `x < 2 ^ k` at `x = 2 ^ 1 = 2`
   (`s = 0`, `q = 5`) hitting advantage `1`, and modular wrap-around at `x + 2 ^ len > q` (`q = 5`,
   `len = 2`, `x = 2`) returning `c = 0 < 4`.
3. **Beaver squaring (`< 1` regime, `q = 2` degenerate boundary, root-leak `< 1` refutation):**
   same-game `2 / 7` upper bound and `< 2 / 7` refutation on `squareSacrificeCheatGame 7 1 1`,
   exact `1 / 2 ≠ 2 / 2` degeneracy at `q = 2` (root collision `1 = -1 : ZMod 2`), and
   `randBitRootLeakDistinguisher` refuting `ε = 1 / 4 < 1 / 2 < 1` over `ZMod 7`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BeaverSquaring
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. OT combiner `< 1 / 2` simulator impossibility and `AtMostOneFaulty` boundary -/

/-- `AtMostOneFaulty` tolerates a single `.bothLeaky` fault on `Fin 3`, whereas two `.senderLeaky`
faults violate it. -/
example :
    AtMostOneFaulty (fun j : Fin 3 => if j = 0 then .bothLeaky else .ideal) ∧
    ¬ AtMostOneFaulty (fun j : Fin 3 => if j = 2 then .ideal else .senderLeaky) := by
  refine ⟨fun i j hij => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have h01 := h 0 1 (by decide)
    simp at h01

/-- Concrete `< 1 / 2` simulator impossibility (`ε = 1 / 3`) and `< 1` real-vs-real attack
(`ε = 1 / 2`) for `rcOfSCProtocol`, `senderBatchOTCombiner`, and `scOfRCProtocol`. -/
example :
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) I x)
        (fun _ (_ : Unit) D => D ≍ rcOfSCChoiceDistinguisher)
        (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => false))
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => true))
      (fun _ (_ : Unit) D => D = rcOfSCChoiceDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) I x)
        (fun _ (_ : Unit) D => D ≍ senderBatchUnchosenDistinguisher)
        (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ _ => 0))
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ bit => if bit then 1 else 0))
      (fun _ (_ : Unit) D => D = scOfRCUnchosenDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_indistinguishableWithin_rcOfSCProtocol
      (fun _ _ (_ : Unit) D => D ≍ rcOfSCChoiceDistinguisher)
      (fun _ _ => (1 / 3 : ℝ≥0)) (n₀ := 0) (r₀ := ()) HEq.rfl (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 0 () rcOfSCChoiceDistinguisher rfl (by
      rw [advantage_rcOfSCReal_extractChoice_eq_one]
      norm_num)
  · exact not_indistinguishableWithin_senderBatchOTCombiner (fun _ => .senderLeaky) rfl rfl
      (fun _ _ (_ : Unit) D => D ≍ senderBatchUnchosenDistinguisher)
      (fun _ _ => (1 / 3 : ℝ≥0)) (n₀ := 0) (r₀ := ()) HEq.rfl (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 0 () scOfRCUnchosenDistinguisher rfl (by
      rw [advantage_scOfRCReal_extractUnchosen_eq_one]
      norm_num)

/-! ### 2. `daBit`/`edaBit`: distinct-input `B2A` privacy, `< 1` regime, and wrap boundary -/

/-- External `module` usability check for `inputIndistinguishableWithin_b2aProtocol`: two distinct
3-party input tuples `x₀ ≠ x₁` over `ZMod 7` with identical `{0}`-input and equal sum achieve
`0`-error input indistinguishability without `[NeZero 3]`. -/
example :
    let x₀ : Fin 3 → ZMod 2 := fun i => if i = 1 then 1 else 0
    let x₁ : Fin 3 → ZMod 2 := fun i => if i = 2 then 1 else 0
    x₀ ≠ x₁ ∧
    Game.IndistinguishableWithin
      (jointRealGame (b2aProtocol 7 3) (daBitWorld 7 3) {0} x₀)
      (jointRealGame (b2aProtocol 7 3) (daBitWorld 7 3) {0} x₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro x₀ x₁
  refine ⟨fun h => by have := congrFun h 1; simp [x₀, x₁] at this,
    inputIndistinguishableWithin_b2aProtocol 7 3 {0} (by decide) _ (by ext i; fin_cases i; rfl)
      (by decide)⟩

/-- Over `ZMod 17` (`k = 1`, `s = 2`, `x = 1`), `1 / 8` tight advantage beats `(2 : ℝ≥0)⁻¹ ^ 2`,
both strictly `< 1`, while `ε = 1 / 16 < 1 / 8` is refuted via
`Game.IndistinguishableWithin.not_of_lt`. -/
example :
    ((1 : ℝ≥0) / (2 : ℝ≥0) ^ (1 + 2) < (2 : ℝ≥0)⁻¹ ^ 2) ∧
    ((2 : ℝ≥0)⁻¹ ^ 2 < 1) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 17 (1 + 2) 1)
      (edaBitMaskZeroGame 17 (1 + 2))
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 17 (1 + 2))
      (fun _ _ => (1 / 16 : ℝ≥0))) := by
  refine ⟨by norm_num, by norm_num, Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_⟩
  rw [advantage_floodRange_tight (q := 17) (len := 1 + 2) (x := 1) (by decide) (by decide)]
  norm_num

/-- Sharpness of `x < 2 ^ k` and the `x + 2 ^ len ≤ q` wrap boundary over `ZMod 5`:
- At `len = 1` (`k = 1`, `s = 0`), `x = 2 ^ 1 = 2` with `2 + 2 ≤ 5` already hits advantage `1`,
  refuting `ε = 1 / 2 < 1`.
- At `len = 2`, `x = 1` (`1 + 4 ≤ 5`) achieves exact `1 / 4 < 1` (refuting `1 / 5`), whereas `x = 2`
  (`2 + 4 > 5`) wraps `(2 : ZMod 5) + 3 = 0 < 4`, so `floodRangeDistinguisher 5 2` accepts on
  `r = fun _ => true`. -/
example :
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 1 2) (edaBitMaskZeroGame 5 1)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 1) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 2 1) (edaBitMaskZeroGame 5 2)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 2) (fun _ _ => (1 / 5 : ℝ≥0))) ∧
    floodRangeDistinguisher 5 2
      ((2 : ZMod 5) + bitsToZMod 5 (BitString.equivFin 2 |>.symm ⟨3, by decide⟩)) = pure true := by
  refine ⟨Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_, ?_⟩
  · rw [advantage_floodRange_noSlack (q := 5) (len := 1) (x := 2) (by decide) (by decide)]
    norm_num
  · rw [advantage_floodRange_tight (q := 5) (len := 2) (x := 1) (by decide) (by decide)]
    norm_num
  · exact congrArg pure (by decide)

/-! ### 3. Beaver squaring `< 1` regime, `q = 2` degeneracy, and root-leak `< 1` attack -/

/-- Same-game `2 / 7 < 1` soundness and `< 2 / 7` sharpness on `squareSacrificeCheatGame 7 1 1`,
first non-trivial `< 1` prime `2 / 3 < 1` at `q = 3`, and the `q = 2` root-collision boundary:
over `ZMod 2`, `-1 = 1`, so `squareSacrificeCheatGame 2 1 1 () 0` succeeds with exact probability
`1 / 2 ≠ (2 : ℝ≥0) / 2`. -/
example :
    ((2 : ℝ≥0) / 3 < 1) ∧
    ((2 : ℝ≥0) / 7 < 1) ∧
    Game.SuccWithin (squareSacrificeCheatGame 7 1 1) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 2 / 7) ∧
    (¬ Game.SuccWithin (squareSacrificeCheatGame 7 1 1)
      (fun _ (_ : Unit) A => A = ()) (fun _ _ => (1 / 7 : ℝ≥0))) ∧
    Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) = (1 / 2 : ℝ≥0) ∧
    Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) ≠ (2 / 2 : ℝ≥0) := by
  have h2 : Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) = (1 / 2 : ℝ≥0) := by
    rw [Game.succProbability, squareSacrificeCheatGame, squareSacrificePairGame, ProbComp.eval_bind,
      PMF.bind_apply, tsum_fintype]
    have hsum : (∑ t : ZMod 2, (ProbComp.eval (ProbComp.uniform (ZMod 2))) t *
        (ProbComp.eval (pure (decide (t * t * 1 = 1)))) true) = (2 : ℝ≥0∞)⁻¹ := by
      have h01 : (∑ t : ZMod 2, (ProbComp.eval (ProbComp.uniform (ZMod 2))) t *
          (ProbComp.eval (pure (decide (t * t * 1 = 1)))) true) =
          (ProbComp.eval (ProbComp.uniform (ZMod 2))) 0 *
            (ProbComp.eval (pure (decide ((0 : ZMod 2) * 0 * 1 = 1)))) true +
          (ProbComp.eval (ProbComp.uniform (ZMod 2))) 1 *
            (ProbComp.eval (pure (decide ((1 : ZMod 2) * 1 * 1 = 1)))) true :=
        Fin.sum_univ_two _
      rw [h01]
      simp [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.uniformOfFintype_apply,
        PMF.pure_apply, ZMod.card]
    rw [hsum]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  refine ⟨by norm_num, by norm_num, succWithin_squareSacrificeCheatGame (q := 7) (by decide) 1 _,
    Game.SuccWithin.not_of_lt 0 () () rfl ?_, h2, ?_⟩
  · rw [succProbability_squareSacrificeCheatGame_one (q := 7) (by decide)]
    norm_num
  · rw [h2]
    norm_num

/-- Concrete `< 1` root-leakage refutation over `ZMod 7` (`ε = 1 / 4 < 1 / 2 < 1`), contrasting
with `0`-error joint `(r², bit)` uniformity. -/
example :
    ((1 / 2 : ℝ≥0) < 1) ∧
    (¬ Game.IndistinguishableWithin (randBitRootLeakRealGame 7) (randBitRootLeakIdealGame 7)
      (fun _ (_ : Unit) D => D = randBitRootLeakDistinguisher 7) (fun _ _ => (1 / 4 : ℝ≥0))) := by
  refine ⟨by norm_num, Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_⟩
  rw [advantage_randBitRootLeakDistinguisher (q := 7)]
  norm_num

end CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring
