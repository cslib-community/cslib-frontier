/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate.Concrete
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed.Concrete
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Tests for Bivariate and Packed Shamir Secret Sharing

Exercises `Bivariate.Concrete` and `Packed.Concrete` on `ZMod 5` and `ZMod 7` using ordinary
`import`s, confirming that external `module` callers can unfold exposed attackers under non-`True`
`Within` predicates and invoke both the general `rampGapSecretEval` break and non-tight ramp
parameters.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Tests

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly
open scoped NNReal

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `4`-party, threshold-`1` Shamir parameters over `ZMod 5`. -/
private def params45 : Params (ZMod 5) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- `5`-party, `2`-secret tight packed Shamir parameters over `ZMod 7` (`t = 1`, `d = 2`,
`paddingDim = 1`). -/
private def packedParams57 : PackedParams (ZMod 7) (Fin 2) (Fin 5) where
  privacyThreshold := 1
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint j := (j.val : ZMod 7)
  secretPoint_injective := by decide
  partyPoint i := (i.val + 2 : ZMod 7)
  partyPoint_injective := by decide
  disjoint_points := by decide

/-- `5`-party, `2`-secret non-tight packed Shamir parameters over `ZMod 7` (`t = 0`, `ℓ = 2`,
`d = 2`, so `t + ℓ = 2 < 3 = d + 1` and `paddingDim = 1`). -/
private def packedParams57NonTight : PackedParams (ZMod 7) (Fin 2) (Fin 5) where
  privacyThreshold := 0
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint j := (j.val : ZMod 7)
  secretPoint_injective := by decide
  partyPoint i := (i.val + 2 : ZMod 7)
  partyPoint_injective := by decide
  disjoint_points := by decide

/-! ### 1. Symmetric bivariate Shamir concrete tests (`ZMod 5`) -/

private theorem bivar_zmod5_2parties_nontrivialWithin_test :
    ¬ Game.IndistinguishableWithin
      (symBivarViewGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 2))
      (symBivarViewGame (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 4))
      (fun (n : ℕ) (_ : Unit)
        (D : BivarViewAdversary (fun _ => ZMod 5) (fun _ => Fin 4)
          (fun _ => ({0, 1} : Finset (Fin 4)))) =>
        ∀ v, ∃ b, D n v = pure b)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hsec
  have hw : ∀ v, ∃ b,
      symBivarReconstructDistinguisher (fun _ => params45)
        (fun _ => ({0, 1} : Finset (Fin 4))) (fun _ => 2) 0 v = pure b :=
    fun v => ⟨_, rfl⟩
  have hle := hsec 0 () _ hw
  rw [advantage_symBivarReconstruct (fun _ => params45) (fun _ => ({0, 1} : Finset (Fin 4)))
    (fun _ => 2) (fun _ => 4) (by decide) (by decide)] at hle
  have hle' : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hle
  norm_num at hle'

/-! ### 2. Packed Shamir concrete tests (`ZMod 7`, tight `t = 1` and non-tight `t = 0`) -/

/-- All-zero `2`-coordinate secret vector over `ZMod 7`. -/
private def packedSecret0 : Fin 2 → ZMod 7 := fun _ => 0

/-- Packed secret vector `(1, 0)` differing from `packedSecret0` solely at coordinate `0`. -/
private def packedSecret1 : Fin 2 → ZMod 7 := fun j => if j = 0 then 1 else 0

private theorem packed_zmod7_rampGap_general_advantage_test :
    Game.advantage
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0, 1} : Finset (Fin 5)))
        (fun _ => packedSecret0)
        (packedRampGapDistinguisher (fun _ => packedParams57) (fun _ => (0 : Fin 2))
          (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0)) 0)
      (packedShareViewGame (fun _ => packedParams57) (fun _ => ({0, 1} : Finset (Fin 5)))
        (fun _ => packedSecret1)
        (packedRampGapDistinguisher (fun _ => packedParams57) (fun _ => (0 : Fin 2))
          (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0)) 0) = 1 := by
  refine advantage_packedRampGap (fun _ => packedParams57) (fun _ => (0 : Fin 2))
    (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0) (fun _ => packedSecret1)
    (by decide) ?_
  have h0 : rampGapSecretEval packedParams57 0 ({0, 1} : Finset (Fin 5)) packedSecret0 = 0 := by
    simp [rampGapSecretEval, packedSecret0]
  have h1 : rampGapSecretEval packedParams57 0 ({0, 1} : Finset (Fin 5)) packedSecret1 = 1 := by
    simp [rampGapSecretEval, packedSecret1]
  rw [h0, h1]
  decide

private theorem packed_zmod7_rampGap_nontight_advantage_test :
    Game.advantage
      (packedShareViewGame (fun _ => packedParams57NonTight) (fun _ => ({0, 1} : Finset (Fin 5)))
        (fun _ => packedSecret0)
        (packedRampGapDistinguisher (fun _ => packedParams57NonTight) (fun _ => (0 : Fin 2))
          (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0)) 0)
      (packedShareViewGame (fun _ => packedParams57NonTight) (fun _ => ({0, 1} : Finset (Fin 5)))
        (fun _ => packedSecret1)
        (packedRampGapDistinguisher (fun _ => packedParams57NonTight) (fun _ => (0 : Fin 2))
          (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0)) 0) = 1 :=
  advantage_packedRampGap_singleCoord (fun _ => packedParams57NonTight) (fun _ => (0 : Fin 2))
    (fun _ => ({0, 1} : Finset (Fin 5))) (fun _ => packedSecret0) (fun _ => packedSecret1)
    (by decide) (by decide)
    (fun j hj => by fin_cases j <;> simp_all [packedSecret0, packedSecret1])

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Tests
