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

Concrete `decide` checks, Fiat–Shamir ROM proof verification and negative `g = 0` boundary checks,
and DDH pre-output / full-proof reduction tests for `Cslib.Crypto.Protocols.DLEQVRF`:

1. **Concrete Chaum–Pedersen DLEQ completeness and false-output unprovability (`ZMod 7` and
   `ZMod 11`):** verifies the Fiat–Shamir prover-verifier response equations and checks via `decide`
   that a wrong output `γ' ≠ sk • u` allows no witness when `g ≠ 0`.
2. **ROM completeness and `dleqVRFPreRealExperiment` / `dleqVRFToDDH` behavior (`ZMod 7`):**
   verifies `dleqVRF_fiatShamirNIZK_complete`,
   `advantage_dleqVRFPreReal_dleqVRFPreRandom_eq_ddhAdvantage` for `g = 3`, and `dleqVRFToDDH`
   under a concrete query-bounded distinguisher.
3. **Negative `g = 0` boundary (`ZMod 7`):** shows that when `g = 0` and `u = 0` commitment
   unpredictability fails (`1` mass at `(0, 0) > 7⁻¹`), and when `g = 0` even for `u = 4 ≠ 0`
   distinct outputs `0` and `2` both allow valid Chaum–Pedersen forks.
-/

namespace CslibFrontierTests.Crypto.Protocols.DLEQVRF

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Crypto.Protocols.DLEQVRF
open Cslib.Probability
open scoped ENNReal NNReal

public section

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Trivial query-bounded ROM distinguisher querying the random oracle once at `(u, pk, γ), prf.fst`
and accepting iff the verifier accepts. -/
@[expose] noncomputable def verifyROMDistinguisher (ι : ZMod 7 ↪ ZMod 7) (g : ZMod 7) :
    ZMod 7 → ZMod 7 → ZMod 7 → ((ZMod 7 × ZMod 7) × ZMod 7) →
      OracleComp (NIZKHashSpec (ZMod 7 × ZMod 7 × ZMod 7) (ZMod 7 × ZMod 7) (ZMod 7)) Bool :=
  fun pk u γ pf => fiatShamirNIZKVerify (chaumPedersen ι g) (u, pk, γ) pf

/-- Concrete `ZMod 7` and `ZMod 11` prover-verifier completeness equations and absence of any
witness for a tampered output `γ' ≠ sk • u`. -/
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
        α • (2 : ZMod 11) = (7 : ZMod 11) • (2 : ZMod 11) ∧ α • (5 : ZMod 11) = 3) := by
  decide

/-- Concrete lazy-ROM completeness and `dleqVRFPreRealExperiment` vs `dleqVRFPreRandomExperiment`
reduction over `ZMod 7` with `g = 3`, plus query-bounded verification of `verifyROMDistinguisher`.
-/
theorem zmod7_rom_completeness_and_ddh_reduction :
    let ι := (Equiv.refl (ZMod 7)).toEmbedding
    let g : ZMod 7 := 3
    let u : ZMod 7 := 4
    let sk : ZMod 7 := 5
    let D : ZMod 7 → ZMod 7 → ZMod 7 → ProbComp Bool := fun pk u' γ => return (pk * u' == γ)
    ((do
      let coins ← (chaumPedersen ι g).commit sk (u, sk • g, sk • u)
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle (ZMod 7))
        (fiatShamirNIZKProve (chaumPedersen ι g) sk (u, sk • g, sk • u) coins)).run
        [(((u, sk • g, sk • u), (0, 0)), 1)]
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle (ZMod 7))
        (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, sk • u) prf)).run cache'
      return acc) = PMF.pure true) ∧
      (Experiment.advantage (dleqVRFPreRealExperiment (q := 7) g D)
        (dleqVRFPreRandomExperiment (q := 7) g D) = ddhAdvantage 7 g D) ∧
      (Game.advantage (dleqVRFRealGame (q := 7) ι g (verifyROMDistinguisher ι g))
        (dleqVRFRandomGame (q := 7) ι g (verifyROMDistinguisher ι g)) : ℝ) ≤
        (1 + 1) / 7 +
          ddhAdvantage 7 g (dleqVRFToDDH (q := 7) ι g (verifyROMDistinguisher ι g)) := by
  refine ⟨dleqVRF_fiatShamirNIZK_complete (5 : ZMod 7) (4 : ZMod 7) _,
    advantage_dleqVRFPreReal_dleqVRFPreRandom_eq_ddhAdvantage
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h =>
        smul_left_injective (ZMod 7) (by decide) h, rfl⟩) _,
    ?_⟩
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    advantage_dleqVRFRealGame_randomGame_le (q := 7) (ZMod.card 7)
      (Equiv.refl (ZMod 7)).toEmbedding (g := (3 : ZMod 7)) (by decide)
      (verifyROMDistinguisher (Equiv.refl (ZMod 7)).toEmbedding 3) (Qro := 1)
      fun pk u γ pf => by
        simpa only [verifyROMDistinguisher, fiatShamirNIZKVerify, OracleComp.isCostBounded_map_iff]
          using OracleComp.IsCostBounded.query _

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
