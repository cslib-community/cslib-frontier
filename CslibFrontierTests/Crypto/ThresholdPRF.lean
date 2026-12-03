/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Protocols.ThresholdPRF

/-!
# Tests for Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

Concrete `decide` checks, Chaum–Pedersen fork-verification and generalized perturbation boundaries,
exponent-space Shamir interpolation (`simShareInExp` / `combine_simShareInExp`), non-vacuity of the
finite-group ROM DDH-PRF reduction (`thresholdPRFAdvantage_le_ddhAdvantage_add`), and negative
degenerate boundaries for `Cslib.Crypto.Protocols.ThresholdPRF`:

1. **Chaum–Pedersen verified combination & generalized perturbation:** accepting transcripts over
   `ZMod 7` certified by `decide`, robust reconstruction against arbitrary deviating shares via
   `combine_eq_eval_of_verified_forks`, and `combine_update_ne` on arbitrary `partials`.
2. **Exponent-space simulation (`simShareInExp`):** preserving subset coordinates
   (`simShareInExp_apply_mem`), matching `Shamir.share • h` (`simShareInExp_eq_share_smul`), and
   reconstructing arbitrary targets across authorized subsets (`combine_simShareInExp`).
3. **Finite-group ROM DDH-PRF reduction non-vacuity:** explicit adaptive adversary over `ZMod 7`
   (`g = 2`, `L = {0}`, `X = Fin 2`) querying both `.inl` and `.inr` oracles, satisfying
   `thresholdPRFAdvantage_le_ddhAdvantage_add`.
4. **Negative degenerate boundaries:** `g = 0` collapses verification keys while partial evaluations
   still diverge, and `H x = 0` collapses evaluations for distinct keys.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ThresholdPRF
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Distinct nonzero evaluation points `i ↦ i.val + 1` on `Fin n` in `ZMod q` when `n < q`. -/
def pointSucc (q n : ℕ) (i : Fin n) : ZMod q :=
  (i.val : ZMod q) + 1

/-- Shamir parameters `(2, 3)` (`threshold = 1`) over `ZMod 7` with points `1, 2, 3`. -/
noncomputable def params7 : Shamir.Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point := pointSucc 7 3
  point_injective := by
    have hinj : ∀ a b : Fin 3, pointSucc 7 3 a = pointSucc 7 3 b → a.val = b.val := by decide
    exact fun a b hab => Fin.ext (hinj a b hab)
  point_nonzero := by decide

/-- Sample hash output map `Fin 2 → ZMod 7` mapping `0 ↦ 3`, `1 ↦ 0` (degenerate zero slot). -/
def hMap7 : Fin 2 → ZMod 7
  | 0 => 3
  | 1 => 0

/-- Chaum–Pedersen fork verification, verified threshold combination, and generalized perturbation
over `ZMod 7`: concrete accepting transcripts for `g = 2`, `skShare = 4`, `(u = 3, vk = 1, y = 5)`
at challenges `1, 2` pass `decide`; `combine_eq_eval_of_verified_forks` reconstructs `5 * 3 = 1`
even when party `2` deviates; and perturbing any `partials` vector at `0` by `δ = 1` changes
`combine`. -/
theorem zmod7_verified_forks_and_perturbation (r : Shamir.Randomness params7) (bad2 : ZMod 7)
    (partials : Fin 3 → ZMod 7) :
    ((SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, (4 : ZMod 7) • (2 : ZMod 7), (5 : ZMod 7)) (2, 3) 1 5 ∧
      (SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, (4 : ZMod 7) • (2 : ZMod 7), (5 : ZMod 7)) (2, 3) 2 2) ∧
      combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => Shamir.share params7 r 5 i • hMap7 0) 2 bad2) =
        (5 : ZMod 7) • hMap7 0 ∧
      combine params7 ({0, 1} : Finset (Fin 3)) (Function.update partials 0 (partials 0 + 1)) ≠
        combine params7 ({0, 1} : Finset (Fin 3)) partials := by
  have hacc1 :
      (SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, (4 : ZMod 7) • (2 : ZMod 7), (5 : ZMod 7)) (2, 3) 1 5 := by
    rw [SigmaProtocol.chaumPedersen_accepts_iff]
    decide
  have hacc2 :
      (SigmaProtocol.chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (2 : ZMod 7)).Accepts
        (hMap7 0, (4 : ZMod 7) • (2 : ZMod 7), (5 : ZMod 7)) (2, 3) 2 2 := by
    rw [SigmaProtocol.chaumPedersen_accepts_iff]
    decide
  have hauth : Shamir.authorized params7 ({0, 1} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  have hcomb :
      combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => Shamir.share params7 r 5 i • hMap7 0) 2 bad2) =
        (5 : ZMod 7) • hMap7 0 := by
    refine combine_eq_eval_of_verified_forks (Equiv.refl (ZMod 7)).toEmbedding params7 r 5
      (by decide : (2 : ZMod 7) ≠ 0) (hMap7 0) hauth _ fun i hi => ?_
    have hne : i ≠ 2 := (by decide : ∀ j ∈ ({0, 1} : Finset (Fin 3)), j ≠ 2) i hi
    refine ⟨(0, 0), 1, 2, Shamir.share params7 r 5 i, 2 * Shamir.share params7 r 5 i,
      by decide, ?_, ?_⟩
    · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
        Function.Embedding.refl_apply, one_smul, zero_add, Function.update_of_ne hne,
        true_and]
    · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
        Function.Embedding.refl_apply, zero_add, Function.update_of_ne hne, mul_smul,
        true_and]
  exact ⟨⟨hacc1, hacc2⟩, hcomb,
    combine_update_ne params7 ({0, 1} : Finset (Fin 3)) partials
      (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) (by decide : (1 : ZMod 7) ≠ 0)⟩

/-- Exponent-space simulation check over `(2, 3)` `ZMod 7`: for `L = {0}`, `simShareInExp`
preserves party `0`'s element, matches honest Shamir shares `share • h`, and reconstructs arbitrary
ideal target `target` across `{0, 1}` and `{1, 2}`. -/
theorem zmod7_simShareInExp_concrete (r : Shamir.Randomness params7) (target : ZMod 7)
    (σ : ({0} : Finset (Fin 3)) → ZMod 7) (i : Fin 3) :
    simShareInExp params7 ({0} : Finset (Fin 3)) ((5 : ZMod 7) • hMap7 0)
        (fun l => Shamir.share params7 r 5 l.val • hMap7 0) i =
      Shamir.share params7 r 5 i • hMap7 0 ∧
      simShareInExp params7 ({0} : Finset (Fin 3)) target (fun l => σ l • hMap7 1) 0 =
        σ ⟨0, by decide⟩ • hMap7 1 ∧
      combine params7 ({0, 1} : Finset (Fin 3))
          (simShareInExp params7 ({0} : Finset (Fin 3)) target (fun l => σ l • hMap7 1)) =
        target ∧
      combine params7 ({1, 2} : Finset (Fin 3))
          (simShareInExp params7 ({0} : Finset (Fin 3)) target (fun l => σ l • hMap7 1)) =
        target := by
  have hL : ({0} : Finset (Fin 3)).card = params7.threshold := by decide
  have h01 : Shamir.authorized params7 ({0, 1} : Finset (Fin 3)) := by
    rw [Shamir.authorized]; decide
  have h12 : Shamir.authorized params7 ({1, 2} : Finset (Fin 3)) := by
    rw [Shamir.authorized]; decide
  exact ⟨simShareInExp_eq_share_smul params7 r 5 hL.ge (hMap7 0) i,
    simShareInExp_apply_mem params7 hL target (fun l => σ l • hMap7 1) ⟨0, by decide⟩,
    combine_simShareInExp params7 hL h01 target _,
    combine_simShareInExp params7 hL h12 target _⟩

/-- Sample adaptive finite-group ROM threshold-PRF adversary over `ZMod 7` querying both `.inl`
and `.inr` oracles and checking algebraic consistency against `vk 0`. -/
def queryAdv7 : ThresholdPRFAdversary (q := 7) ({0} : Finset (Fin 3)) (Fin 3) (Fin 2) (ZMod 7) :=
  fun σ vk => do
    let h0 ← Cslib.ProbOracleComp.query (.inl 0)
    let p0 ← Cslib.ProbOracleComp.query (.inr (0, 0))
    let p1 ← Cslib.ProbOracleComp.query (.inr (1, 0))
    return decide (vk 0 = σ ⟨0, by decide⟩ • (2 : ZMod 7) ∧ p0 = σ ⟨0, by decide⟩ • h0 ∧
      p1 ≠ 0)

/-- Non-vacuity of `thresholdPRFAdvantage_le_ddhAdvantage_add` on `(params7, L = {0}, g = 2)`. -/
theorem zmod7_thresholdPRF_ddh_nonvacuous :
    thresholdPRFAdvantage params7 ({0} : Finset (Fin 3)) (2 : ZMod 7) queryAdv7 ≤
      ddhAdvantage 7 (2 : ZMod 7)
        (thresholdToDDH params7 ({0} : Finset (Fin 3)) (2 : ZMod 7) queryAdv7) + 1 / (7 : ℝ≥0) :=
  thresholdPRFAdvantage_le_ddhAdvantage_add params7 (by decide) (by decide : (2 : ZMod 7) ≠ 0)
    (by simp [ZMod.card]) queryAdv7

/-- Negative degenerate boundaries over `ZMod 7`:
`g = 0` identifies verification keys `2 • 0 = 5 • 0` while partial evaluations `2 • 3 ≠ 5 • 3`
differ (witnessing why `g ≠ 0` is required in `combine_eq_eval_of_verified_forks` and
`thresholdPRFAdvantage_le_ddhAdvantage_add`), and `hMap7 1 = 0` collapses all evaluations to `0`
while distinct keys remain distinct on `g = 2`. -/
example :
    (2 : ZMod 7) • (0 : ZMod 7) = (5 : ZMod 7) • (0 : ZMod 7) ∧
      (2 : ZMod 7) • hMap7 0 ≠ (5 : ZMod 7) • hMap7 0 ∧
      (5 : ZMod 7) • hMap7 1 = 0 ∧
      (3 : ZMod 7) • hMap7 1 = 0 ∧
      (5 : ZMod 7) • (2 : ZMod 7) ≠ (3 : ZMod 7) • (2 : ZMod 7) := by
  decide

end CslibFrontierTests.Crypto.Protocols.ThresholdPRF
