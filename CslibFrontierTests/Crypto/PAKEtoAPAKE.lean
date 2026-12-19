/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGORO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.ImpossibilityGRO
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.StolenVerifier

set_option linter.privateModule false

/-!
# Concrete non-vacuity and parameter witnesses for `PAKE-to-aPAKE` impossibilities

Exercises the public `PAKEtoAPAKE` API from an external `module` (without `import all`):
1. Exposed prefix-free hash-query encoding evaluation and domain-separation distinctness on
   colliding raw field concatenations.
2. Concrete `> 1/2` distinguishing-advantage witnesses at `κ = 128` against any `Polynomial.C 10`
   simulator for `UC.gRO`, `G_oRO` (`ObservableRO.obsResource`), and local stolen-verifier
   impersonation.
-/

section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKETests

open Polynomial
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
open scoped NNReal

/-! ### 1. Exposed domain-separated hash-query encoding witnesses -/

/-- `PAKEtoAPAKEHashQuery.encode` reduces cleanly from an external `module` without `import all`. -/
example :
    ({ uid := ⟨[true]⟩, salt := [false], pw := [] } : PAKEtoAPAKEHashQuery).encode =
      [true, true, false, true, false, false, false, true] :=
  rfl

/-- Two queries with identical raw bitstring concatenation `[true, false]` receive distinct
prefix-free encodings under `PAKEtoAPAKEHashQuery.encode`. -/
example :
    ({ uid := ⟨[true]⟩, salt := [false], pw := [] } : PAKEtoAPAKEHashQuery).encode ≠
      ({ uid := ⟨[true]⟩, salt := [], pw := [false] } : PAKEtoAPAKEHashQuery).encode :=
  PAKEtoAPAKEHashQuery.encode_injective.ne (by intro h; cases h)

/-! ### 2. Concrete `> 1/2` separation witnesses -/

/-- Concrete `UC.gRO` separation witness: at `κ = 128` and 128-bit RO outputs, any simulator with
budget `Polynomial.C 10` suffers distinguishing advantage strictly greater than `1/2`. -/
example
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (netSpec (List Bool) (List Bool)))
    (hS : S.PolyBounded (Polynomial.C 10)) :
    (1 / 2 : ℝ≥0) <
      gAdvantage (gRO (fun _ => 128))
        (pakeToApakeGROProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) S {0} groOfflineCheckEnv 128 [] := by
  have h := gAdvantage_pakeToApakeGRO_offlineCheck_ge
    (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) S hS 128 []
  simp only [Polynomial.eval_C] at h
  have hsmall : ((10 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 128 + (1 : ℝ≥0) / (2 : ℝ≥0) ^ 128 < 1 / 2 := by
    norm_num
  have hreal : ((1 / 2 : ℝ≥0) : ℝ) <
      (gAdvantage (gRO (fun _ => 128))
        (pakeToApakeGROProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) S {0} groOfflineCheckEnv 128 [] : ℝ) := by
    have hR := NNReal.coe_le_coe.mpr h
    have hsR := NNReal.coe_lt_coe.mpr hsmall
    push_cast at hR hsR ⊢
    linarith
  exact_mod_cast hreal

/-- Concrete `G_oRO` (`ObservableRO.obsResource`) separation witness: at `κ = 128` and 128-bit
outputs, any simulator with budget `Polynomial.C 10` suffers distinguishing advantage strictly
greater than `1/2`. -/
example
    (S : GlobalExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKEGlobalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKEGlobalNetR)
      (GOROSpec 128))
    (hS : S.PolyBounded (Polynomial.C 10)) :
    (1 / 2 : ℝ≥0) <
      gAdvantage (goroSetup 128)
        (pakeToApakeGOROProtocol 128 true (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) S {0} (goroOfflineCheckEnv 128) 128 [] := by
  have h := gAdvantage_pakeToApakeGORO_offlineCheck_ge 128 true
    (fun _ => 128) (fun _ => 128) (fun _ => 128) S hS 128 []
  simp only [Polynomial.eval_C] at h
  have hsmall : ((10 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 128 + (1 : ℝ≥0) / (2 : ℝ≥0) ^ 128 < 1 / 2 := by
    norm_num
  have hreal : ((1 / 2 : ℝ≥0) : ℝ) <
      (gAdvantage (goroSetup 128)
        (pakeToApakeGOROProtocol 128 true (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) S {0} (goroOfflineCheckEnv 128) 128 [] : ℝ) := by
    have hR := NNReal.coe_le_coe.mpr h
    have hsR := NNReal.coe_lt_coe.mpr hsmall
    push_cast at hR hsR ⊢
    linarith
  exact_mod_cast hreal

/-- Concrete stolen-verifier separation witness: at `κ = 128`, any local simulator with budget
`Polynomial.C 10` suffers distinguishing advantage strictly greater than `1/2` on `C = {1}`. -/
example
    (S : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool))
      (APAKEBackQ (List Bool)) APAKEBackR
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (hS : S.PolyBounded (Polynomial.C 10)) :
    (1 / 2 : ℝ≥0) <
      advantage
        (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toProtocol
        (dummyAdversary 2 _ _) S {1} stolenVerifierImpersonateEnv 128 [] := by
  have h := advantage_pakeToApakeLocal_stolenVerifier_ge
    (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128) S hS 128 []
  simp only [Polynomial.eval_C] at h
  have hsmall : ((4 * 10 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 128 < 1 / 2 := by norm_num
  have hreal : ((1 / 2 : ℝ≥0) : ℝ) <
      (advantage
        (pakeToApakeLocalProtocol (fun _ => 128) (fun _ => 128) (fun _ => 128) (fun _ => 128))
        (fapakeUniform (fun _ => 128)).toProtocol
        (dummyAdversary 2 _ _) S {1} stolenVerifierImpersonateEnv 128 [] : ℝ) := by
    have hR := NNReal.coe_le_coe.mpr h
    have hsR := NNReal.coe_lt_coe.mpr hsmall
    push_cast at hR hsR ⊢
    linarith
  exact_mod_cast hreal

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKETests

end
