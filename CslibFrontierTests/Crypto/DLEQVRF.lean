/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.DLEQVRF

/-!
# Tests for DLEQ-Based Verifiable Random Functions

Concrete `decide` checks, generator-bijection non-vacuity checks, and negative `g = 0` boundary
counterexamples for `Cslib.Crypto.Protocols.DLEQVRF`:

1. **Concrete Chaum–Pedersen DLEQ completeness, false-output unprovability, and generator
   bijection (`ZMod 7` and `ZMod 11`):** verifies the Fiat–Shamir prover-verifier response
   equations, checks via `decide` that a wrong output `γ' ≠ sk • u` allows no witness when `g ≠ 0`,
   and exhibits `Function.Bijective (fun c : ZMod 7 => c • (3 : ZMod 7))` for the DDH hypotheses.
2. **Negative `g = 0` boundary (`ZMod 7`):** shows that when `g = 0` and `u = 0` commitment
   unpredictability fails (`1` mass at `(0, 0) > 7⁻¹`), and when `g = 0` even for `u = 4 ≠ 0`
   distinct outputs `0` and `2` both allow valid Chaum–Pedersen forks.
-/

namespace CslibFrontierTests.Crypto.Protocols.DLEQVRF

open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

public section

/-- Concrete `ZMod 7` and `ZMod 11` prover-verifier completeness equations, absence of any witness
for a tampered output `γ' ≠ sk • u`, and bijectivity of `c ↦ c • 3` over `ZMod 7`. -/
theorem zmod7_and_zmod11_dleq_equations_and_soundness_decide :
    let ι7 := (Equiv.refl (ZMod 7)).toEmbedding
    let ι11 := (Equiv.refl (ZMod 11)).toEmbedding
    (chaumPedersen ι7 (3 : ZMod 7)).Accepts
        ((4 : ZMod 7), (5 : ZMod 7) • (3 : ZMod 7), (5 : ZMod 7) • (4 : ZMod 7))
        ((4 : ZMod 7) • (3 : ZMod 7), (4 : ZMod 7) • (4 : ZMod 7)) 2
        ((4 : ZMod 7) + (2 : ZMod 7) • (5 : ZMod 7)) ∧
      ¬ (∃ α : ZMod 7, α • (3 : ZMod 7) = (5 : ZMod 7) • (3 : ZMod 7) ∧ α • (4 : ZMod 7) = 2) ∧
      (chaumPedersen ι11 (2 : ZMod 11)).Accepts
        ((5 : ZMod 11), (7 : ZMod 11) • (2 : ZMod 11), (7 : ZMod 11) • (5 : ZMod 11))
        ((6 : ZMod 11) • (2 : ZMod 11), (6 : ZMod 11) • (5 : ZMod 11)) 4
        ((6 : ZMod 11) + (4 : ZMod 11) • (7 : ZMod 11)) ∧
      ¬ (∃ α : ZMod 11,
        α • (2 : ZMod 11) = (7 : ZMod 11) • (2 : ZMod 11) ∧ α • (5 : ZMod 11) = 3) ∧
      Function.Bijective (fun c : ZMod 7 => c • (3 : ZMod 7)) := by
  exact ⟨by decide, by decide, by decide, by decide,
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => by revert a b h; decide, rfl⟩⟩

/-- Negative `g = 0` boundary over `ZMod 7`: at `g = 0, u = 0`, commitment unpredictability fails
(`1` mass at `(0, 0) > 7⁻¹`), and even at `u = 4 ≠ 0`, `g = 0` lets distinct outputs `0` and `2`
both allow valid Chaum–Pedersen forks. -/
theorem negative_g_zero_breaks_unpredictability_and_uniqueness :
    ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).commit (5 : ZMod 7)
        (0, 0, 0)).map Prod.fst (0, 0) = 1 ∧
      ¬ ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).UnpredictableCommitments
        (fun β (u, v, w) => β • (0 : ZMod 7) = v ∧ β • u = w) (7 : ℝ≥0)⁻¹) ∧
      (((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 0) (0, 0) 0 0 ∧
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 0) (0, 0) 1 0) ∧
       ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 2) (0, 0) 0 0 ∧
        (chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).Accepts
          (4, 0, 2) (0, 0) 1 4)) := by
  have hmass :
      ((chaumPedersen (Equiv.refl (ZMod 7)).toEmbedding (0 : ZMod 7)).commit (5 : ZMod 7)
        (0, 0, 0)).map Prod.fst (0, 0) = 1 := by
    simpa [chaumPedersen, linear, PMF.map_comp, Function.comp_def,
      PMF.uniformOfFintype_apply] using ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  refine ⟨hmass, fun hunpred => ?_, by decide⟩
  have hle := hunpred (5 : ZMod 7) (0, 0, 0) ⟨rfl, rfl⟩ (0, 0)
  rw [hmass] at hle
  norm_num at hle

end

end CslibFrontierTests.Crypto.Protocols.DLEQVRF
