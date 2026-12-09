/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.BBGHIBE.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

set_option linter.privateModule false

/-!
# Checked examples for `BBGHIBE` and `BBGHIBE.Concrete`

Concrete boundary, soundness-guard, and non-trivial adversary checks over the shared
`CslibFrontierTests.Crypto.Pairing.primePairing` fixture (`ZMod 11`):

* Soundness guard (`bbg_zero_component_collision`): `[2, 3, 0]` is rejected by `BBGValidID`, is
  not a prefix of `[2, 3]`, and still decrypts `[2, 3]` ciphertexts.
* Non-trivial winning selective-ID adversaries at `ℓ = 3` and the tight `ℓ = 1` boundary, each
  exercising a valid non-prefix key-extraction query, verifying the returned secret key decrypts a
  test ciphertext, extracting `m_b` from `mpk.g₂` and `mpk.u₁` on the symmetric self-pairing
  `primePairing`, and achieving exact `bbgSelectiveAdv = 1` so
  `1 ≤ lbdheAdvantage (sim false) + lbdheAdvantage (sim true)`.
-/

namespace CslibFrontierTests.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Crypto.BBGHIBE Cslib.Probability
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups

private abbrev d11 : PrimeDesc := ⟨11, by norm_num⟩

private noncomputable def sampleMSK11 : BBGMSK primePairing d11 3 :=
  ⟨2, 5, 9, ![3, 4, 6]⟩

/-- Witness for the nonzero-component soundness guard: `[2, 3, 0]` is rejected by `BBGValidID`,
is not a prefix of `[2, 3]`, and still decrypts `[2, 3]` ciphertexts if permitted. -/
example (r s m : ZMod 11) :
    ¬ BBGValidID (q := 11) 3 [2, 3, 0] ∧
      ¬ (([2, 3, 0] : List (ZMod 11)) <+: [2, 3]) ∧
      bbgDecrypt primePairing (bbgSecretKey primePairing sampleMSK11 [2, 3, 0] r)
        (bbgCiphertext primePairing (bbgMPKOf primePairing sampleMSK11) [2, 3] s m) = m :=
  ⟨fun h => h.2 0 (by simp) rfl,
    bbg_zero_component_collision primePairing sampleMSK11 [2, 3] r s m⟩

/-- Non-trivial selective-ID adversary on the symmetric self-pairing `primePairing` (`ZMod 11`,
`ℓ = 3`): commits to target `[2, 3]`, queries the key oracle on non-prefix `[2, 5]`, verifies the
returned secret key decrypts a test ciphertext for `[2, 5]`, and recovers
`m_b = c₂ - c₀ * e(g₂, u₁)`. -/
private noncomputable def winAdv11 : BBGSelectiveAdversary primePairing d11 3 where
  TargetState := Unit
  GuessState := BBGMPK primePairing d11 3 × Option (BBGSK primePairing d11)
  target := pure ([2, 3], ())
  choose _ mpk := do
    let skOpt ← ProbOracleComp.query ([2, 5] : List (ZMod 11))
    return ⟨(1 : ZMod 11), (2 : ZMod 11), (mpk, skOpt)⟩
  guess st ct :=
    let keyOk := match st.2 with
      | some sk =>
        decide (bbgDecrypt primePairing sk
          (bbgCiphertext primePairing st.1 [2, 5] (1 : ZMod 11) (4 : ZMod 11)) = (4 : ZMod 11))
      | none => false
    pure (keyOk && decide (ct.c₂ - ct.c₀ * primePairing.pair d11 st.1.g₂ st.1.u₁ = (2 : ZMod 11)))

/-- `winAdv11` achieves exact selective-ID advantage `1` on `primePairing` at `d11` (`ℓ = 3`),
witnessing a strictly positive LHS `1 ≤ lbdheAdvantage (sim false) + lbdheAdvantage (sim true)`. -/
example :
    bbgSelectiveAdv primePairing d11 3 winAdv11 = 1 ∧
      1 ≤ lbdheAdvantage primePairing d11 3
          (bbgSimDistinguisher primePairing d11 3 (by decide) winAdv11 false) +
        lbdheAdvantage primePairing d11 3
          (bbgSimDistinguisher primePairing d11 3 (by decide) winAdv11 true) := by
  have hgame (b : Bool) :
      ProbComp.eval (bbgSelectiveExperiment primePairing d11 3 winAdv11 b) = PMF.pure b := by
    have hvalidT : bbgValidIDBool (q := 11) 3 [2, 3] = true := by decide
    have hvalidQ : bbgValidIDBool (q := 11) 3 [2, 5] = true := by decide
    have hnp : ¬ (([2, 5] : List (ZMod 11)) <+: [2, 3]) := by decide
    simp only [bbgSelectiveExperiment, winAdv11, hvalidT, ↓reduceIte, bbgTypedHIBE,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm]
    have hor (α β δ : ZMod 11) (h : Fin 3 → ZMod 11) :
        ProbComp.eval (bbgRealKeyOracle primePairing d11 3 ⟨α, β, δ, h⟩ [2, 3] [2, 5]) =
        (ProbComp.eval (ProbComp.uniform (ZMod 11))).map
          (fun r => some (bbgSecretKey primePairing ⟨α, β, δ, h⟩ [2, 5] r)) := by
      simp only [bbgRealKeyOracle, hvalidQ, hnp, decide_false, Bool.not_false, Bool.and_self,
        ↓reduceIte, bbgTypedHIBE, pmf_norm]
    simp only [hor, pmf_norm]
    have hdec (α β δ : ZMod 11) (h : Fin 3 → ZMod 11) (r s : ZMod 11) :
        let msk : BBGMSK primePairing d11 3 := ⟨α, β, δ, h⟩
        let mpk := bbgMPKOf primePairing msk
        (decide (bbgDecrypt primePairing (bbgSecretKey primePairing msk [2, 5] r)
            (bbgCiphertext primePairing mpk [2, 5] 1 4) = 4) &&
          decide ((bbgCiphertext primePairing mpk [2, 3] s
              (if b then (2 : ZMod 11) else 1)).c₂ -
            (bbgCiphertext primePairing mpk [2, 3] s
              (if b then (2 : ZMod 11) else 1)).c₀ *
              primePairing.pair d11 mpk.g₂ mpk.u₁ = 2)) = b := by
      intro msk mpk
      rw [bbgDecrypt_ciphertext]
      simp only [bbgCiphertext, mpk, bbgMPKOf, primePairing, primeFields,
        PrimeOrderGroupFamily.self, smul_eq_mul, mul_one, add_sub_cancel_left, decide_true,
        Bool.true_and]
      cases b <;> decide
    simp only [hdec, PMF.bind_const]
  have hadv : bbgSelectiveAdv primePairing d11 3 winAdv11 = 1 := by
    rw [bbgSelectiveAdv, Experiment.advantage, hgame false, hgame true]
    simp [Game.advantage, Game.succProbability]
  exact ⟨hadv, hadv ▸ bbgSelectiveAdv_le_lbdheAdvantage primePairing d11 3 (by decide) winAdv11⟩

/-- Tight `ℓ = 1` depth boundary for `bbgSelectiveAdv_le_lbdheAdvantage`: adversary targeting `[2]`,
querying non-prefix `[5]`, verifying the returned key decrypts a `[5]` ciphertext, and recovering
`m_b = c₂ - c₀ * e(g₂, u₁)`. -/
private noncomputable def winAdv11Depth1 : BBGSelectiveAdversary primePairing d11 1 where
  TargetState := Unit
  GuessState := BBGMPK primePairing d11 1 × Option (BBGSK primePairing d11)
  target := pure ([2], ())
  choose _ mpk := do
    let skOpt ← ProbOracleComp.query ([5] : List (ZMod 11))
    return ⟨(1 : ZMod 11), (2 : ZMod 11), (mpk, skOpt)⟩
  guess st ct :=
    let keyOk := match st.2 with
      | some sk =>
        decide (bbgDecrypt primePairing sk
          (bbgCiphertext primePairing st.1 [5] (1 : ZMod 11) (4 : ZMod 11)) = (4 : ZMod 11))
      | none => false
    pure (keyOk && decide (ct.c₂ - ct.c₀ * primePairing.pair d11 st.1.g₂ st.1.u₁ = (2 : ZMod 11)))

example :
    bbgSelectiveAdv primePairing d11 1 winAdv11Depth1 = 1 ∧
      1 ≤ lbdheAdvantage primePairing d11 1
          (bbgSimDistinguisher primePairing d11 1 (by decide) winAdv11Depth1 false) +
        lbdheAdvantage primePairing d11 1
          (bbgSimDistinguisher primePairing d11 1 (by decide) winAdv11Depth1 true) := by
  have hgame (b : Bool) :
      ProbComp.eval (bbgSelectiveExperiment primePairing d11 1 winAdv11Depth1 b) = PMF.pure b := by
    have hvalidT : bbgValidIDBool (q := 11) 1 [2] = true := by decide
    have hvalidQ : bbgValidIDBool (q := 11) 1 [5] = true := by decide
    have hnp : ¬ (([5] : List (ZMod 11)) <+: [2]) := by decide
    simp only [bbgSelectiveExperiment, winAdv11Depth1, hvalidT, ↓reduceIte, bbgTypedHIBE,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pmf_norm]
    have hor (α β δ : ZMod 11) (h : Fin 1 → ZMod 11) :
        ProbComp.eval (bbgRealKeyOracle primePairing d11 1 ⟨α, β, δ, h⟩ [2] [5]) =
        (ProbComp.eval (ProbComp.uniform (ZMod 11))).map
          (fun r => some (bbgSecretKey primePairing ⟨α, β, δ, h⟩ [5] r)) := by
      simp only [bbgRealKeyOracle, hvalidQ, hnp, decide_false, Bool.not_false, Bool.and_self,
        ↓reduceIte, bbgTypedHIBE, pmf_norm]
    simp only [hor, pmf_norm]
    have hdec (α β δ : ZMod 11) (h : Fin 1 → ZMod 11) (r s : ZMod 11) :
        let msk : BBGMSK primePairing d11 1 := ⟨α, β, δ, h⟩
        let mpk := bbgMPKOf primePairing msk
        (decide (bbgDecrypt primePairing (bbgSecretKey primePairing msk [5] r)
            (bbgCiphertext primePairing mpk [5] 1 4) = 4) &&
          decide ((bbgCiphertext primePairing mpk [2] s
              (if b then (2 : ZMod 11) else 1)).c₂ -
            (bbgCiphertext primePairing mpk [2] s
              (if b then (2 : ZMod 11) else 1)).c₀ *
              primePairing.pair d11 mpk.g₂ mpk.u₁ = 2)) = b := by
      intro msk mpk
      rw [bbgDecrypt_ciphertext]
      simp only [bbgCiphertext, mpk, bbgMPKOf, primePairing, primeFields,
        PrimeOrderGroupFamily.self, smul_eq_mul, mul_one, add_sub_cancel_left, decide_true,
        Bool.true_and]
      cases b <;> decide
    simp only [hdec, PMF.bind_const]
  have hadv : bbgSelectiveAdv primePairing d11 1 winAdv11Depth1 = 1 := by
    rw [bbgSelectiveAdv, Experiment.advantage, hgame false, hgame true]
    simp [Game.advantage, Game.succProbability]
  exact ⟨hadv,
    hadv ▸ bbgSelectiveAdv_le_lbdheAdvantage primePairing d11 1 (by decide) winAdv11Depth1⟩

end CslibFrontierTests.Crypto.BBGHIBE
