/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Concrete
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Concrete
public import CslibFrontier.Crypto.Computational.StrongRSA.Concrete

/-!
# Finite-modulus concrete checks for DCR, QR, and Strong RSA

Checked finite-modulus instantiations of the concrete distinguishing and inversion bounds proved in
`CslibFrontier/Crypto/Computational/CompositeResiduosity/Concrete.lean`,
`CslibFrontier/Crypto/Computational/QuadraticResiduosity/Concrete.lean`, and
`CslibFrontier/Crypto/Computational/StrongRSA/Concrete.lean`.

Every check uses explicit valid prime parameters (`(5, 7)` for balanced DCR/QR/RSA) with zero
vacuous or refutable premises.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ConcreteResiduosityStrongRsa

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- Valid balanced modulus `(5, 7)` (`N = 35`) for DCR checks. -/
def dcrDesc57 : BalancedModulus.Desc :=
  ⟨(5, 7), ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Constant DCR setup concentrated on `(5, 7)`. -/
noncomputable def dcrSetup57 : ℕ → PMF BalancedModulus.Desc :=
  fun _ => PMF.pure dcrDesc57

/-- Constant candidate factorizer returning `(5, 7)` for `35`. -/
def factors57 : ℕ → ℕ → ℕ × ℕ := fun _ _ => (5, 7)

/-- Checked finite DCR fixed-modulus advantage `1 - 1 / 35 = 34 / 35` and `IsPPTOn` refutation on
`dcrSetup57`. -/
example :
    dcrAdvantage dcrDesc57.modulus (dcrFiniteDistinguisher dcrDesc57) = 34 / 35 := by
  rw [dcrAdvantage_dcrFiniteDistinguisher]
  have hmod : dcrDesc57.modulus = 35 := rfl
  rw [hmod]
  exact NNReal.eq (by rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]; norm_num)

example :
    ¬ Game.IndistinguishableWithin (dcrRealGame dcrSetup57) (dcrRandomGame dcrSetup57)
      (fun _ (b : Bool) D => b = true ∧ D = dcrTotientDistinguisher factors57)
      (fun _ _ => 33 / 35) := by
  refine not_dcr_indistinguishableWithin_of_factors factors57 0 35 true
    (by decide)
    (fun d hd => by
      rw [dcrSetup57, PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    (fun d hd => by
      rw [dcrSetup57, PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ⟨rfl, rfl⟩
    (by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
      norm_num)

/-- Valid odd prime pair `(5, 7)` (`N = 35`) for QR and Jacobi-sign checks. -/
def qrDesc57 : ModulusDesc :=
  ⟨5, 7, by decide, by decide, by decide, by decide, by decide⟩

/-- Constant QR setup concentrated on `(5, 7)`. -/
noncomputable def qrSetup57 : ℕ → PMF ModulusDesc :=
  fun _ => PMF.pure qrDesc57

example :
    Game.advantage (jacobiPosGame qrSetup57 jacobiSignDistinguisher 0)
      (jacobiNegGame qrSetup57 jacobiSignDistinguisher 0) = 1 :=
  advantage_jacobiPos_jacobiNeg_jacobiSignDistinguisher qrSetup57 0

example :
    ¬ Game.IndistinguishableWithin (qrRealGame qrSetup57) (qrIdealGame qrSetup57)
      (fun _ (b : Bool) D => b = true ∧ D = qrFactorDistinguisher factors57)
      (fun _ _ => 1 / 2) := by
  refine not_qr_indistinguishableWithin_of_factors factors57 0 true
    (fun d hd => by rw [qrSetup57, PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ⟨rfl, rfl⟩
    (by norm_num)

/-- Valid RSA description `(5, 7)` with `e = 5`, `d = 5` (`N = 35`, `φ(35) = 24`) for Strong-RSA
checks. -/
def rsaDesc57 : RSADesc :=
  ⟨5, 7, 5, 5, by decide, by decide, by decide, by decide, by decide⟩

/-- Constant RSA key generator concentrated on `rsaDesc57`. -/
noncomputable def rsaGen57 : RSAGen :=
  fun _ => PMF.pure rsaDesc57

example :
    Game.succProbability
        (strongRSAGame (rsaUnitGUOSetup rsaGen57) strongRSATrivialOneAdversary 0) =
      1 / 24 := by
  rw [succProbability_strongRSAGame_trivialOne]
  have htot : rsaDesc57.modulus.totient = 24 := by decide
  rw [tsum_eq_single rsaDesc57 (fun desc hne => by simp [rsaGen57, hne])]
  simp only [rsaGen57, PMF.pure_apply, ↓reduceIte, one_mul, htot, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_natCast]
  norm_num

example :
    ¬ Game.SuccWithin (strongRSAGame (rsaGUOSetup rsaGen57))
      (fun _ (b : Bool) A => b = true ∧ A = rsaFactorAdversary (fun _ => (5, 7)))
      (fun _ _ => 1 / 2) := by
  refine not_strongRSA_succWithin_of_rsaFactors (fun _ => (5, 7)) 0 true
    (fun desc hd => by
      rw [rsaGen57, PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ⟨rfl, rfl⟩
    (by norm_num)

example :
    ¬ Game.SuccWithin (strongRSAGame (rsaUnitGUOSetup rsaGen57))
      (fun _ (b : Bool) A => b = true ∧ A = strongRSATrivialOneAdversary)
      (fun _ _ => 1 / 25) := by
  refine not_strongRSA_succWithin_of_trivialOne 0 24 true
    (fun desc hd => by
      rw [rsaGen57, PMF.support_pure, Set.mem_singleton_iff] at hd; subst hd; decide)
    ⟨rfl, rfl⟩
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteResiduosityStrongRsa
