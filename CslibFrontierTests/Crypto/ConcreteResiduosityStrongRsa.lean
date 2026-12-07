/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CompositeResiduosity.Concrete
import CslibFrontier.Crypto.Computational.QuadraticResiduosity
import CslibFrontier.Crypto.Computational.StrongRSA.Concrete
import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security checks for DCR, QR Jacobi nonemptiness, and Strong RSA

Private regression checks covering:
* exact `1 - 1 / 35 = 34 / 35` DCR fixed-modulus and `factorToDCR` advantage bounds together with
  arbitrary-`{Within}` `Game.IndistinguishableWithin.not_of_lt` refutation;
* `Nonempty (jacobiPosSet 5 7)` and `Nonempty (jacobiNegSet 5 7)` witnesses;
* `factoringToStrongRSA` efficiency and `succProbability_modulusFactoringGame_le_strongRSAGame`
  plus exact `1 / 24` `strongRSATrivialOneAdversary` success on `rsaGUOSetup` and the
  `p₀.modulus = 0` boundary for `succProbability_strongRSAGame_trivialOne_ge_of_base_one`.
-/

-- Private test module validating imports without exporting test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteResiduosityStrongRsa

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Valid balanced modulus `(5, 7)` (`N = 35`) for DCR checks. -/
private def dcrDesc57 : BalancedModulus.Desc :=
  ⟨(5, 7), ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Constant DCR setup concentrated on `(5, 7)`. -/
private noncomputable def dcrSetup57 : ℕ → PMF BalancedModulus.Desc :=
  fun _ => PMF.pure dcrDesc57

private theorem dcrSetup57_modulus_ge :
    ∀ d ∈ (dcrSetup57 0).support, 35 ≤ d.modulus := by
  intro d hd
  rw [dcrSetup57, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  decide

/-- Concrete `N = 35` (`(5, 7)`) DCR checks: fixed-modulus advantage `34 / 35`, exact
`factorToDCR` advantage `≥ 34 / 35`, unconditional `succProbability_dcrRandomGame_factorToDCR_le`
on non-factoring `(1, 1)`, and arbitrary-`{Within}` `Game.IndistinguishableWithin` refutation below
`34 / 35`. -/
theorem dcr_desc57_checks :
    dcrAdvantage dcrDesc57.modulus (dcrFiniteDistinguisher dcrDesc57) = 34 / 35 ∧
    Game.succProbability (dcrRandomGame dcrSetup57 (factorToDCR fun _ _ => pure (1, 1)) 0) ≤
      (35 : ℝ≥0)⁻¹ ∧
    (34 / 35 : ℝ≥0) ≤ Game.advantage
      (dcrRealGame dcrSetup57 (factorToDCR fun _ _ => pure (5, 7)) 0)
      (dcrRandomGame dcrSetup57 (factorToDCR fun _ _ => pure (5, 7)) 0) ∧
    ∀ {Resource : Type}
      {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
      {ε : ℕ → Resource → ℝ≥0} {r : Resource},
      Within 0 r (factorToDCR fun _ _ => pure (5, 7)) →
      ε 0 r < (34 / 35 : ℝ≥0) →
      ¬ Game.IndistinguishableWithin (dcrRealGame dcrSetup57) (dcrRandomGame dcrSetup57)
        Within ε := by
  have hfin : dcrAdvantage dcrDesc57.modulus (dcrFiniteDistinguisher dcrDesc57) = 34 / 35 := by
    rw [dcrAdvantage_dcrFiniteDistinguisher]
    have hmod : dcrDesc57.modulus = 35 := rfl
    rw [hmod]
    refine NNReal.eq ?_
    rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
    norm_num
  have hadv : (34 / 35 : ℝ≥0) ≤ Game.advantage
      (dcrRealGame dcrSetup57 (factorToDCR fun _ _ => pure (5, 7)) 0)
      (dcrRandomGame dcrSetup57 (factorToDCR fun _ _ => pure (5, 7)) 0) := by
    have hge := advantage_dcrGame_factorToDCR_ge dcrSetup57 (fun _ _ => pure (5, 7)) 0 35
      (by decide) dcrSetup57_modulus_ge
      (fun d hd ab hab => by
        rw [dcrSetup57, PMF.support_pure, Set.mem_singleton_iff] at hd
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hab
        subst hd hab
        decide)
    have hconst : (1 : ℝ≥0) - (35 : ℝ≥0)⁻¹ = 34 / 35 := by
      refine NNReal.eq ?_
      rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
      norm_num
    exact hconst ▸ hge
  refine ⟨hfin,
    succProbability_dcrRandomGame_factorToDCR_le dcrSetup57 (fun _ _ => pure (1, 1)) 0 35
      (by decide) dcrSetup57_modulus_ge,
    hadv, fun hW hlt => ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt 0 _ (factorToDCR fun _ _ => pure (5, 7)) hW
    (hlt.trans_le hadv)

/-- Valid odd prime pair `(5, 7)` (`N = 35`) for Jacobi nonemptiness checks. -/
private def qrDesc57 : ModulusDesc :=
  ⟨5, 7, by decide, by decide, by decide, by decide, by decide⟩

/-- Checks `Nonempty (jacobiPosSet 5 7)` and `Nonempty (jacobiNegSet 5 7)` together with explicit
witnesses `1` and `2` modulo `35`. -/
theorem qr_desc57_jacobi_nonempty :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    Nonempty (jacobiPosSet qrDesc57.p qrDesc57.q) ∧
    Nonempty (jacobiNegSet qrDesc57.p qrDesc57.q) ∧
    (1 : (ZMod (5 * 7))ˣ) ∈ jacobiPosSet 5 7 ∧
    (ZMod.unitOfCoprime 2 (by decide) : (ZMod (5 * 7))ˣ) ∈ jacobiNegSet 5 7 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · decide
  · decide

/-- Valid RSA description `(5, 7)` with `e = 5`, `d = 5` (`N = 35`, `φ(35) = 24`) for Strong-RSA
checks. -/
private def rsaDesc57 : RSADesc :=
  ⟨5, 7, 5, 5, by decide, by decide, by decide, by decide, by decide⟩

/-- Constant RSA key generator concentrated on `rsaDesc57`. -/
private noncomputable def rsaGen57 : RSAGen :=
  fun _ => PMF.pure rsaDesc57

/-- Concrete Strong-RSA checks at `(5, 7)` (`φ(35) = 24`) and at the `p₀.modulus = 0` boundary:
`(factoringToStrongRSA F).IsPPT`, factoring bound on `rsaGUOSetup rsaGen57`, exact `1 / 24`
guessing probability directly on `rsaGUOSetup rsaGen57`, arbitrary-`{Within}` `Game.SuccWithin`
refutation below `1 / 24`, and `p₀.modulus = 0` lower bound on `trivialOne_ge_of_base_one`. -/
theorem strong_rsa_desc57_and_zero_modulus_boundary :
    (factoringToStrongRSA (fun _ _ => pure (5, 7))).IsPPT ∧
    Game.succProbability (modulusFactoringGame (fun k => (rsaGen57 k).map RSADesc.modulus)
        (fun _ _ => pure (5, 7)) 0) ≤
      Game.succProbability (strongRSAGame (rsaGUOSetup rsaGen57)
        (factoringToStrongRSA fun _ _ => pure (5, 7)) 0) ∧
    Game.succProbability
      (strongRSAGame (rsaGUOSetup rsaGen57) strongRSATrivialOneAdversary 0) = 1 / 24 ∧
    (1 : ℝ≥0) ≤ Game.succProbability
      (strongRSAGame (fun _ => PMF.pure ⟨0, 1⟩) strongRSATrivialOneAdversary 0) ∧
    ∀ {Resource : Type} {Within : ℕ → Resource → StrongRSAAdversary → Prop}
      {ε : ℕ → Resource → ℝ≥0} {r : Resource},
      Within 0 r strongRSATrivialOneAdversary →
      ε 0 r < (1 / 24 : ℝ≥0) →
      ¬ Game.SuccWithin (strongRSAGame (rsaGUOSetup rsaGen57)) Within ε := by
  have hfacPPT : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun input : ℕ × ℕ => (pure (5, 7) : ProbComp (ℕ × ℕ))) :=
    (ComputableInPolyTime.const (5, 7)).isPPTOn
  have htriv : Game.succProbability
      (strongRSAGame (rsaGUOSetup rsaGen57) strongRSATrivialOneAdversary 0) = 1 / 24 := by
    rw [succProbability_strongRSAGame_trivialOne]
    have htot : rsaDesc57.modulus.totient = 24 := by decide
    rw [tsum_eq_single rsaDesc57 (fun desc hne => by simp [rsaGen57, hne])]
    simp only [rsaGen57, PMF.pure_apply, ↓reduceIte, one_mul, htot, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
    norm_num
  have hzero : (1 : ℝ≥0) ≤ Game.succProbability
      (strongRSAGame (fun _ => PMF.pure ⟨0, 1⟩) strongRSATrivialOneAdversary 0) := by
    simpa [PMF.pure_apply] using
      succProbability_strongRSAGame_trivialOne_ge_of_base_one (fun _ => PMF.pure ⟨0, 1⟩) 0
        ⟨0, 1⟩ (by rfl)
  refine ⟨isPPT_factoringToStrongRSA hfacPPT,
    succProbability_modulusFactoringGame_le_strongRSAGame rsaGen57 _ 0, htriv, hzero, ?_⟩
  intro _ _ _ r hW hlt hsucc
  exact not_lt_of_ge (htriv.symm.trans_le (hsucc 0 r strongRSATrivialOneAdversary hW)) hlt

end CslibFrontierTests.Crypto.ConcreteResiduosityStrongRsa
