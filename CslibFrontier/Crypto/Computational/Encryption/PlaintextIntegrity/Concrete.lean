/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PlaintextIntegrity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Plaintext-Integrity + CCA to Ciphertext-Integrity Bounds

Packages the reductions `ciToCCAAdversary` and `ciToRandEncForgeAdversary` from
`CslibFrontier/Crypto/Computational/Encryption/PlaintextIntegrity.lean` ([BonehShoup2023],
Exercise 9.15(b)) into resource-indexed `Game.SuccWithin` and `Game.IndistinguishableWithin`
bounds and concrete-to-asymptotic authenticated encryption bridges.

## Main results

* `Cslib.Crypto.SymmetricCipher.succWithin_ciGame_of_reduction_le`: conditional concrete step
  helper (`#5285`, `#11120`) packaging `succProbability_ciGame_le_encForge_add_indcca` into
  `Game.SuccWithin` over arbitrary `{Within}`.
* `Cslib.Crypto.SymmetricCipher.succWithin_ciGame_of_concrete`: resource-mapped concrete transfer
  from `Game.SuccWithin` on `encForgeGame` and `Game.IndistinguishableWithin` on `ccaGame` to
  `Game.SuccWithin` on `ciGame`.
* `Cslib.Crypto.SymmetricCipher.ciphertextIntegrity_of_concreteEncForge_indcca`,
  `Cslib.Crypto.SymmetricCipher.authenticatedEncryption_of_concrete`: concrete-to-asymptotic
  bridges recovering `CiphertextIntegrity` and `AuthenticatedEncryption`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Exercise 9.15(b) (printed p. 395).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace SymmetricCipher

/-- **Conditional concrete plaintext-integrity + CCA step helper** (`#5285`, `#11120`): packages
`succProbability_ciGame_le_encForge_add_indcca` into `Game.SuccWithin` over arbitrary `WithinCI`,
whenever `WithinCI n r adversary` implies `(adversary n []).IsQueryBounded (Q n)` and bounds the
plaintext-integrity and CCA reductions `ciToRandEncForgeAdversary` and `ciToCCAAdversary`. -/
theorem succWithin_ciGame_of_reduction_le {Resource : Type*} (E : SymmetricCipher)
    (ctBound Q : ℕ → ℕ) (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (WithinCI : ℕ → Resource → CIAdversary → Prop) (εEF εCCA : ℕ → Resource → ℝ≥0)
    (hq : ∀ n r adversary, WithinCI n r adversary → (adversary n []).IsQueryBounded (Q n))
    (hEF : ∀ n r adversary, WithinCI n r adversary →
      Game.succProbability
        (ProbComp.eval (E.encForgeGame (ciToRandEncForgeAdversary ctBound Q adversary) n)) ≤
        εEF n r)
    (hCCA : ∀ n r adversary, WithinCI n r adversary →
      Game.advantage
        (ProbComp.eval (E.ccaGame (ciToCCAAdversary ctBound Q adversary) false n))
        (ProbComp.eval (E.ccaGame (ciToCCAAdversary ctBound Q adversary) true n)) ≤ εCCA n r) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n)) WithinCI
      (fun n r => εEF n r + εCCA n r + (Q n : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
  intro n r adversary hw
  have hle := succProbability_ciGame_le_encForge_add_indcca E ctBound Q adversary n
    (hq n r adversary hw) (hctBound n)
  have hsum :
      (Game.succProbability
        (ProbComp.eval (E.encForgeGame (ciToRandEncForgeAdversary ctBound Q adversary) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (E.ccaGame (ciToCCAAdversary ctBound Q adversary) false n))
        (ProbComp.eval (E.ccaGame (ciToCCAAdversary ctBound Q adversary) true n)) : ℝ) +
      (Q n : ℝ) / (2 : ℝ) ^ n ≤
        ((εEF n r + εCCA n r + (Q n : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
    push_cast
    gcongr
    · exact hEF n r adversary hw
    · exact hCCA n r adversary hw
  exact NNReal.coe_le_coe.mp (hle.trans hsum)

/-- **Resource-mapped concrete transfer from `EncForge` and `INDCCA` to `CiphertextIntegrity`**:
transfers concrete `Game.SuccWithin` security on `encForgeGame` (over `WithinEF`) and
`Game.IndistinguishableWithin` security on `ccaGame` (over `WithinCCA`) to `Game.SuccWithin` on
`ciGame` along resource maps `mapEF` and `mapCCA`. -/
theorem succWithin_ciGame_of_concrete {ResCI ResEF ResCCA : Type*} (E : SymmetricCipher)
    (ctBound Q : ℕ → ℕ) (hctBound : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (WithinCI : ℕ → ResCI → CIAdversary → Prop)
    (WithinEF : ℕ → ResEF → CIAdversary → Prop)
    (WithinCCA : ℕ → ResCCA → CCAAdversary → Prop)
    (mapEF : ℕ → ResCI → ResEF) (mapCCA : ℕ → ResCI → ResCCA)
    (εEF : ℕ → ResEF → ℝ≥0) (εCCA : ℕ → ResCCA → ℝ≥0)
    (hq : ∀ n r adversary, WithinCI n r adversary → (adversary n []).IsQueryBounded (Q n))
    (hwithinEF : ∀ n r adversary, WithinCI n r adversary →
      WithinEF n (mapEF n r) (ciToRandEncForgeAdversary ctBound Q adversary))
    (hwithinCCA : ∀ n r adversary, WithinCI n r adversary →
      WithinCCA n (mapCCA n r) (ciToCCAAdversary ctBound Q adversary))
    (hEF : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      WithinEF εEF)
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      WithinCCA εCCA) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n)) WithinCI
      (fun n r => εEF n (mapEF n r) + εCCA n (mapCCA n r) + (Q n : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
  succWithin_ciGame_of_reduction_le E ctBound Q hctBound WithinCI
    (fun n r => εEF n (mapEF n r)) (fun n r => εCCA n (mapCCA n r)) hq
    (fun n r A hw => hEF n (mapEF n r) _ (hwithinEF n r A hw))
    (fun n r A hw => hCCA n (mapCCA n r) _ (hwithinCCA n r A hw))

/-- **Concrete-to-asymptotic ciphertext integrity from query-bounded `EncForge` and `INDCCA`**:
concrete `Game.WithinQueries` bounds on `encForgeGame` and `ccaGame` that remain negligible along
every polynomially bounded query schedule imply asymptotic `E.CiphertextIntegrity`. -/
theorem ciphertextIntegrity_of_concreteEncForge_indcca (E : SymmetricCipher)
    (εEF εCCA : ℕ → ℕ → ℝ≥0)
    (hEF : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      Game.WithinQueries εEF)
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      Game.WithinQueries εCCA)
    (hEFNeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εEF n (Q n)))
    (hCCANeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εCCA n (Q n))) :
    E.CiphertextIntegrity := by
  refine CiphertextIntegrity.of_negligible fun adversary hadv => ?_
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨Q, hQComp, hQPoly, hQ⟩ := hadv.exists_computable_queryBound
  obtain ⟨QEF, _, hQEFPoly, hQEF⟩ :=
    (isOraclePPT_ciToRandEncForgeAdversary hctBoundPoly hQComp hadv).exists_computable_queryBound
  obtain ⟨QCCA, _, hQCCAPoly, hQCCA⟩ :=
    (isOraclePPT_ciToCCAAdversary hctBoundPoly hQComp hadv).exists_computable_queryBound
  have hCI := succWithin_ciGame_of_reduction_le E ctBound Q hctBound
    (fun n (_ : Unit) A => A = adversary ∧ (A n []).IsQueryBounded (Q n))
    (fun n _ => εEF n (QEF n)) (fun n _ => εCCA n (QCCA n))
    (fun _ _ _ h => h.2)
    (fun n _ A h => h.1 ▸ hEF n (QEF n) _
      (by simpa only [Game.WithinQueries, List.length_nil, Nat.add_zero] using (hQEF n []).1))
    (fun n _ A h => h.1 ▸ hCCA n (QCCA n) _
      (by simpa only [Game.WithinQueries, List.length_nil, Nat.add_zero] using (hQCCA n []).1))
  have h1 := hEFNeg QEF hQEFPoly
  have h2 := hCCANeg QCCA hQCCAPoly
  have h3 : Negligible (fun n => (Q n : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hpow : Negligible (fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by negligible
    simpa only [mul_div_assoc', mul_one] using hpow.polynomiallyBounded_mul hQPoly
  refine negligible_of_le ((h1.add h2).add h3) fun n => ?_
  exact hCI n () adversary ⟨rfl, by simpa only [List.length_nil, Nat.add_zero] using (hQ n []).1⟩

/-- **Concrete-to-asymptotic authenticated encryption from query-bounded `INDCPA`, `EncForge`, and
`INDCCA`**. -/
theorem authenticatedEncryption_of_concrete (E : SymmetricCipher)
    (εCPA εEF εCCA : ℕ → ℕ → ℝ≥0)
    (hCPA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      Game.WithinQueries εCPA)
    (hEF : Game.SuccWithin (fun adversary n => ProbComp.eval (E.encForgeGame adversary n))
      Game.WithinQueries εEF)
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      Game.WithinQueries εCCA)
    (hCPANeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εCPA n (Q n)))
    (hEFNeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εEF n (Q n)))
    (hCCANeg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => εCCA n (Q n))) :
    E.AuthenticatedEncryption :=
  ⟨Game.Indistinguishable.of_queryBounded εCPA hCPA hCPANeg,
    ciphertextIntegrity_of_concreteEncForge_indcca E εEF εCCA hEF hCCA hEFNeg hCCANeg⟩

end SymmetricCipher

end Cslib.Crypto
