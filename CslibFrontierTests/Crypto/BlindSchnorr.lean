/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BlindSchnorr

/-!
# Tests for Blind Schnorr signatures

Executable `decide` checks, concrete `PMF` instantiations, and negative boundary witnesses for
`Cslib.Crypto.Protocols.BlindSchnorr` over `ZMod 7` and `ZMod 11` (all fixtures hoisted to
`@[expose] def` with no `let` bindings in theorem types):

1. Honest round-trip verification over `ZMod 7` (exhaustive across all `49` blinding factors in
   `BlindFactor 7`) and `ZMod 11`, plus `verify_unblind_iff` and tampered-response rejection.
2. Explicit unique blinding-factor linking (`linkFactor` and `existsUnique_blindFactor_of_verify`)
   between a valid transcript `(R = 2, c' = 4, s' = 0)` and an unrelated valid signature
   `⟨6, 5⟩` over `ZMod 7`.
3. Exact `PMF` instantiations over `ZMod 7`: point masses `(49 : ℝ≥0∞)⁻¹` for `blindMap` and
   `(7 : ℝ≥0∞)⁻¹` for `blindChallenge`, plus `blindnessAdvantage_eq_zero` against a stateful
   selective-aborting malicious signer `selectiveAbortSigner7` (with executable checks verifying
   that it actually aborts at `c'₀ = 0` and succeeds at `c'₀ ≠ 0`).
4. Negative boundary witnesses: fixing `beta = 0` leaks `c' = H(R', m)` across messages; fixing
   `alpha = 0` leaks `s' = s` verbatim; and degenerate `g = 0` collapses `blindChallenge` to
   constant `0` for `negHash7`.
-/

public section

namespace CslibFrontierTests.Crypto.BlindSchnorr

open Cslib.Crypto Cslib.Crypto.Protocols.BlindSchnorr Cslib.Probability
open scoped ENNReal

/-- Challenge function on `ZMod 7` separating messages `0` and `1` by `3`. -/
@[expose] def hash7 (R : ZMod 7) (m : Fin 2) : ZMod 7 :=
  2 * R + 3 * (m.val : ZMod 7) + 1

/-- Challenge function on `ZMod 11`. -/
@[expose] def hash11 (R : ZMod 11) (m : Fin 2) : ZMod 11 :=
  3 * R + 5 * (m.val : ZMod 11) + 2

/-- Challenge function `R ↦ -R` witnessing loss of challenge uniformity when `g = 0`. -/
@[expose] def negHash7 (R : ZMod 7) (_ : Fin 2) : ZMod 7 :=
  -R

/-- Target valid signature `⟨6, 5⟩` on message `1` under `g = 1, pk = 3` in `ZMod 7`. -/
@[expose] def targetSig7 : Sig (ZMod 7) 7 :=
  ⟨6, 5⟩

/-- Sample blinding factor `⟨2, 5⟩` in `ZMod 7`. -/
@[expose] def bf7A : BlindFactor 7 :=
  ⟨2, 5⟩

/-- Sample blinding factor `⟨4, 1⟩` in `ZMod 7`. -/
@[expose] def bf7B : BlindFactor 7 :=
  ⟨4, 1⟩

/-- Sample blinding factor `⟨3, 8⟩` in `ZMod 11`. -/
@[expose] def bf11 : BlindFactor 11 :=
  ⟨3, 8⟩

/-- Round-2 response map of a stateful selective-aborting malicious signer over `ZMod 7`
(`x = 3, k₀ = 2, k₁ = 5`): aborts session 1 with a tampered response and flips `st := true`
whenever `c'₀ = 0`, and answers both sessions honestly otherwise. -/
@[expose] def selectiveAbortResp7 (_ : Bool) (c'₀ c'₁ : ZMod 7) : RespPair Bool 7 :=
  if c'₀ = 0 then
    ⟨true, honestResp 2 3 c'₀, honestResp 5 3 c'₁ + 1⟩
  else
    ⟨false, honestResp 2 3 c'₀, honestResp 5 3 c'₁⟩

/-- Stateful malicious two-message signer wrapping `selectiveAbortResp7`. -/
noncomputable def selectiveAbortSigner7 : BlindSigner Bool Bool (ZMod 7) 7 where
  commit := PMF.pure ⟨false, (2 : ZMod 7), (5 : ZMod 7)⟩
  respond st c'₀ c'₁ := PMF.pure (selectiveAbortResp7 st c'₀ c'₁)

/-- Honest Blind Schnorr completeness over `ZMod 7` (exhaustive across all blinding factors) and
`ZMod 11`, together with tampered-response rejection. -/
theorem honest_and_tampered_decide :
    (∀ (bf : BlindFactor 7) (m : Fin 2),
      verify (1 : ZMod 7) hash7 3 m
        (unblindSig 1 3 2 (honestResp 2 3 (blindChallenge hash7 1 3 2 m bf)) bf)) ∧
    verify (1 : ZMod 11) hash11 4 1
      (unblindSig 1 4 7 (honestResp 7 4 (blindChallenge hash11 1 4 7 1 bf11)) bf11) ∧
    ¬ verifyBlind (q := 7) (1 : ZMod 7) 3 2 4 1 ∧
    ¬ verify (1 : ZMod 7) hash7 3 0
      (unblindSig 1 3 2 (honestResp 2 3 (blindChallenge hash7 1 3 2 0 bf7A) + 1) bf7A) ∧
    ¬ verify (1 : ZMod 11) hash11 4 1
      (unblindSig 1 4 7 (honestResp 7 4 (blindChallenge hash11 1 4 7 1 bf11) + 1) bf11) := by
  decide

/-- Unique blinding-factor linking on `ZMod 7`: transcript `(R = 2, c' = 4, s' = 0)` and valid
signature `targetSig7 = ⟨6, 5⟩` on message `1` are linked uniquely by `⟨5, 2⟩`. -/
theorem unique_linkFactor_zmod7 :
    verifyBlind (q := 7) (1 : ZMod 7) 3 2 4 0 ∧
    verify (1 : ZMod 7) hash7 3 1 targetSig7 ∧
    linkFactor hash7 1 4 0 targetSig7 = ⟨5, 2⟩ ∧
    (∀ bf : BlindFactor 7,
      (blindNonce (1 : ZMod 7) 3 2 bf = targetSig7.R ∧
          blindChallenge hash7 1 3 2 1 bf = 4 ∧
          unblindResp 0 bf = targetSig7.s) ↔
        bf = ⟨5, 2⟩) := by
  decide

/-- Executable check that `selectiveAbortSigner7` aborts (`assembleOutput = none`) when `c'₀ = 0`
and releases two valid signatures when `c'₀ ≠ 0`. -/
theorem selectiveAbortSigner7_behavior_decide :
    assembleOutput (1 : ZMod 7) 3 2 5 0 3
      (selectiveAbortResp7 false 0 3).s'₀ (selectiveAbortResp7 false 0 3).s'₁
      bf7A bf7B false = none ∧
    (selectiveAbortResp7 false 0 3).st = true ∧
    (selectiveAbortResp7 false 1 3).st = false ∧
    assembleOutput (1 : ZMod 7) 3 2 5
      (blindChallenge hash7 1 3 2 0 bf7A) (blindChallenge hash7 1 3 5 1 bf7B)
      (selectiveAbortResp7 false
        (blindChallenge hash7 1 3 2 0 bf7A) (blindChallenge hash7 1 3 5 1 bf7B)).s'₀
      (selectiveAbortResp7 false
        (blindChallenge hash7 1 3 2 0 bf7A) (blindChallenge hash7 1 3 5 1 bf7B)).s'₁
      bf7A bf7B false ≠ none := by
  decide

/-- Negative boundary witnesses: fixing `beta = 0` exposes `c' = H(R', m)`, fixing `alpha = 0`
exposes `s' = s` verbatim, and `g = 0` collapses `blindChallenge negHash7` to constant `0`. -/
theorem negative_boundary_witnesses :
    (∀ α : ZMod 7,
      blindChallenge hash7 (1 : ZMod 7) 3 2 0 ⟨α, 0⟩ =
        hash7 (blindNonce 1 3 2 ⟨α, 0⟩) 0 ∧
      blindChallenge hash7 (1 : ZMod 7) 3 2 0 ⟨α, 0⟩ ≠
        hash7 (blindNonce 1 3 2 ⟨α, 0⟩) 1) ∧
    (∀ (β s'₀ s'₁ : ZMod 7),
      unblindResp s'₀ ⟨0, β⟩ = s'₀ ∧
      (s'₀ ≠ s'₁ → unblindResp s'₀ ⟨0, β⟩ ≠ unblindResp s'₁ ⟨0, β⟩)) ∧
    (∀ bf : BlindFactor 7,
      blindChallenge negHash7 (0 : ZMod 7) 1 0 0 bf = 0) := by
  decide

/-- Local primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Exact `PMF` instantiations over `ZMod 7`: joint mass `49⁻¹`, marginal challenge mass `7⁻¹`,
unique linking theorem, and zero distinguishing advantage against `selectiveAbortSigner7` for
every distinguisher `D`. -/
theorem pmf_uniformity_and_blindness_zmod7 (D : BlindnessView Bool (ZMod 7) 7 → PMF Bool) :
    (PMF.uniformOfFintype (BlindFactor 7)).map (blindMap hash7 (1 : ZMod 7) 3 2 0) ⟨6, 4⟩ =
      (49 : ℝ≥0∞)⁻¹ ∧
    (PMF.uniformOfFintype (BlindFactor 7)).map (blindChallenge hash7 (1 : ZMod 7) 3 2 0) 4 =
      (7 : ℝ≥0∞)⁻¹ ∧
    (∃! bf : BlindFactor 7,
      blindNonce (1 : ZMod 7) 3 2 bf = targetSig7.R ∧
        blindChallenge hash7 1 3 2 1 bf = 4 ∧
        unblindResp 0 bf = targetSig7.s) ∧
    Game.advantage
      (blindnessGame (1 : ZMod 7) hash7 3 0 1 selectiveAbortSigner7 D false)
      (blindnessGame (1 : ZMod 7) hash7 3 0 1 selectiveAbortSigner7 D true) = 0 := by
  have hg : (1 : ZMod 7) ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_blindMap_uniform hg hcard hash7 3 2 0, PMF.uniformOfFintype_apply]
    have hbo : Fintype.card (BlindOutput (ZMod 7) 7) = 49 := by
      rw [Fintype.card_congr (blindOutputEquiv (ZMod 7) 7), Fintype.card_prod, ZMod.card]
    rw [hbo]
    norm_num
  · rw [map_blindChallenge_uniform hg hcard hash7 3 2 0, PMF.uniformOfFintype_apply, ZMod.card]
    norm_num
  · exact existsUnique_blindFactor_of_verify (1 : ZMod 7) hash7 3 2 1 4 0 targetSig7
      (by decide) (by decide)
  · exact blindnessAdvantage_eq_zero (1 : ZMod 7) hg hcard hash7 3 0 1 selectiveAbortSigner7 D

end CslibFrontierTests.Crypto.BlindSchnorr
