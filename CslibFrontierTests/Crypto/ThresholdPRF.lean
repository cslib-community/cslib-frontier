/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.ThresholdPRF

/-!
# Tests for Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

Non-vacuity witnesses for `Cslib.Crypto.Protocols.ThresholdPRF`:

1. **Chaum–Pedersen verified combination:** robust reconstruction against an arbitrary deviating
   share via `combine_eq_eval_of_verified_forks` over `(2, 3)` `ZMod 7` Shamir parameters.
2. **Finite-group ROM DDH-PRF reduction non-vacuity:** explicit adversary over `ZMod 7` (`g = 2`,
   `L = {0}`, `X = Fin 2`) querying both `.inl` and `.inr` oracles, satisfying
   `thresholdPRFAdvantage_le_ddhAdvantage_add`.
-/

public section

namespace CslibFrontierTests.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ThresholdPRF
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

/-- Verified threshold combination witness over `(2, 3)` `ZMod 7`:
`combine_eq_eval_of_verified_forks` reconstructs `5 • (3 : ZMod 7)` over `{0, 1}` even when party
`2` submits arbitrary `bad2`. -/
theorem zmod7_verified_forks :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let params7 : Shamir.Params (ZMod 7) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point := fun i : Fin 3 => (i.val : ZMod 7) + 1
        point_injective := by
          intro a b hab
          have hinj : ∀ x y : Fin 3,
              ((x.val : ZMod 7) + 1) = ((y.val : ZMod 7) + 1) → x.val = y.val := by
            decide +revert
          exact Fin.ext (hinj a b hab)
        point_nonzero := by decide +revert }
    ∀ (r : Shamir.Randomness params7) (bad2 : ZMod 7),
      Shamir.combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => Shamir.share params7 r 5 i • (3 : ZMod 7)) 2 bad2) =
        (5 : ZMod 7) • (3 : ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro params7 r bad2
  have hauth : Shamir.authorized params7 ({0, 1} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  refine combine_eq_eval_of_verified_forks (Equiv.refl (ZMod 7)).toEmbedding params7 r 5
    (by decide +revert : (2 : ZMod 7) ≠ 0) (3 : ZMod 7) hauth _ fun i hi => ?_
  have hne : i ≠ 2 := (by decide +revert : ∀ j ∈ ({0, 1} : Finset (Fin 3)), j ≠ 2) i hi
  refine ⟨(0, 0), 1, 2, Shamir.share params7 r 5 i, 2 * Shamir.share params7 r 5 i,
    by decide +revert, ?_, ?_⟩
  · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
      Function.Embedding.refl_apply, one_smul, zero_add, Function.update_of_ne hne, true_and]
  · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
      Function.Embedding.refl_apply, zero_add, Function.update_of_ne hne, mul_smul, true_and]

/-- Non-vacuity of `thresholdPRFAdvantage_le_ddhAdvantage_add` on `(params7, L = {0}, g = 2)`. -/
theorem zmod7_thresholdPRF_ddh_nonvacuous :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let params7 : Shamir.Params (ZMod 7) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point := fun i : Fin 3 => (i.val : ZMod 7) + 1
        point_injective := by
          intro a b hab
          have hinj : ∀ x y : Fin 3,
              ((x.val : ZMod 7) + 1) = ((y.val : ZMod 7) + 1) → x.val = y.val := by
            decide +revert
          exact Fin.ext (hinj a b hab)
        point_nonzero := by decide +revert }
    let adv7 : ThresholdPRFAdversary (q := 7) ({0} : Finset (Fin 3)) (Fin 2) (ZMod 7) :=
      fun σ vk => do
        let h0 ← Cslib.ProbOracleComp.query (.inl 0)
        let p0 ← Cslib.ProbOracleComp.query (.inr (0, 0))
        let p1 ← Cslib.ProbOracleComp.query (.inr (1, 0))
        return decide (vk 0 = σ ⟨0, by decide⟩ • (2 : ZMod 7) ∧
          p0 = σ ⟨0, by decide⟩ • h0 ∧ p1 ≠ 0)
    thresholdPRFAdvantage params7 ({0} : Finset (Fin 3)) (2 : ZMod 7) adv7 ≤
      ddhAdvantage 7 (2 : ZMod 7)
        (thresholdToDDH params7 ({0} : Finset (Fin 3)) (2 : ZMod 7) adv7) + 1 / (7 : ℝ≥0) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro params7 adv7
  exact thresholdPRFAdvantage_le_ddhAdvantage_add params7 (by decide +revert)
    (by decide +revert : (2 : ZMod 7) ≠ 0) (by simp [ZMod.card]) adv7

end CslibFrontierTests.Crypto.Protocols.ThresholdPRF
