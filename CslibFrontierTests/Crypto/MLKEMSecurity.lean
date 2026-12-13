/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for Asymptotic Idealized-K-PKE `MLKEMTransform` ROM IND-CCA2 Security

Instantiates `mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith` on the toy
parameter family `toyZeroFailParams` (`toyZeroFailParams_mlkemTransform_romINDCCA`), discharging
all computable, analytic, and negligibility hypotheses so only the two `DecisionModuleLWEWith`
assumptions remain. Note that `toyZeroFailParams` witnesses joint satisfiability of the
*non-hardness* hypotheses only: `DecisionModuleLWEWith` fails on `toyZeroFailParams` for odd `κ`
via `X = -1` evaluation with advantage `Ω(1 / κ)`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM
open Turing.MultiTapeTM
open scoped NNReal

namespace CslibFrontierTests.Crypto.MLKEMSecurity

private def toyZeroFailParams (κ : ℕ) : Params :=
  { n := κ + 2
    q := 16 * (κ + 2) + 32
    k := 1
    η₁ := 1
    η₂ := 1
    du := κ + 10
    dv := κ + 10 }

private instance (κ : ℕ) : NeZero (toyZeroFailParams κ).q :=
  ⟨by simp [toyZeroFailParams]⟩

private theorem toyZeroFailParams_roundDiv_eq_zero (κ : ℕ) :
    roundDiv (toyZeroFailParams κ).q (2 ^ ((toyZeroFailParams κ).du + 1)) = 0 ∧
      roundDiv (toyZeroFailParams κ).q (2 ^ ((toyZeroFailParams κ).dv + 1)) = 0 := by
  have hpow : 2 * (16 * (κ + 2) + 32) < 2 ^ (κ + 11) := by
    induction κ with
    | zero => decide
    | succ κ ih =>
      have : 2 * (16 * (κ + 1 + 2) + 32) ≤ 2 * (2 * (16 * (κ + 2) + 32)) := by omega
      calc 2 * (16 * (κ + 1 + 2) + 32)
          ≤ 2 * (2 * (16 * (κ + 2) + 32)) := this
        _ < 2 * 2 ^ (κ + 11) := by omega
        _ = 2 ^ (κ + 1 + 11) := by ring
  have hr : roundDiv (16 * (κ + 2) + 32) (2 ^ (κ + 11)) = 0 := by
    unfold roundDiv
    exact Nat.div_eq_of_lt (by omega)
  simp only [toyZeroFailParams]
  exact ⟨hr, hr⟩

theorem toyZeroFailParams_mlkemTransform_romINDCCA
    (hkey : DecisionModuleLWEWith (fun κ => (toyZeroFailParams κ).k)
      (fun κ => (toyZeroFailParams κ).k) (fun κ => (toyZeroFailParams κ).n)
      (fun κ => (toyZeroFailParams κ).q)
      (fun κ => cbdLaw (toyZeroFailParams κ).k (toyZeroFailParams κ).n
        (toyZeroFailParams κ).q (toyZeroFailParams κ).η₁)
      (fun κ => cbdLaw (toyZeroFailParams κ).k (toyZeroFailParams κ).n
        (toyZeroFailParams κ).q (toyZeroFailParams κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (toyZeroFailParams κ).k + 1)
      (fun κ => (toyZeroFailParams κ).k) (fun κ => (toyZeroFailParams κ).n)
      (fun κ => (toyZeroFailParams κ).q)
      (fun κ => cbdLaw (toyZeroFailParams κ).k (toyZeroFailParams κ).n
        (toyZeroFailParams κ).q (toyZeroFailParams κ).η₁)
      (fun κ => cbdLaw ((toyZeroFailParams κ).k + 1) (toyZeroFailParams κ).n
        (toyZeroFailParams κ).q (toyZeroFailParams κ).η₂)) :
    MLKEMROMINDCCA (kpke toyZeroFailParams) (fun _ _ => []) (fun _ => 0) (fun κ => κ)
      (fun κ => κ) := by
  refine mlkemTransform_kpkeIdealCoins_romINDCCA_of_decisionModuleLWEWith
    (P := toyZeroFailParams) (B := fun κ => 4 * κ + 15) (B₁ := fun κ => (κ : ℝ) + 1)
    (B₂ := fun κ => (κ : ℝ) + 1) (by fun_prop [toyZeroFailParams]) hkey hct
    (fun κ => by
      simp only [toyZeroFailParams]
      omega)
    (fun κ => by
      rw [(toyZeroFailParams_roundDiv_eq_zero κ).2]
      simp only [toyZeroFailParams]
      norm_cast
      omega)
    (fun κ => by positivity) (fun κ => by positivity)
    (fun κ _ => by
      simp only [toyZeroFailParams]
      push_cast
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    (fun κ _ => by
      rw [(toyZeroFailParams_roundDiv_eq_zero κ).1]
      simp only [toyZeroFailParams]
      push_cast
      rw [le_div_iff₀ (by positivity)]
      nlinarith)
    (ComputableInPolyTime.const []) (fun _ _ => rfl)
    ComputableInPolyTime.id' ComputableInPolyTime.id'
    (negligible_inv_two_pow_comp_of_le (f := fun κ => (toyZeroFailParams κ).n) fun κ => by
      dsimp only [toyZeroFailParams]
      omega)
    negligible_inv_two_pow

end CslibFrontierTests.Crypto.MLKEMSecurity
