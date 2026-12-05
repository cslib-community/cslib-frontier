/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.RabinFactoring.Concrete
public import CslibFrontier.Crypto.Computational.RSASignature.Concrete
public import CslibFrontier.Crypto.Computational.RSALeastSignificantBit.Concrete
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.NormNum

/-!
# Concrete security instantiations and non-vacuity checks for Rabin, RSA, and Hash hierarchies

Tests concrete numerical instantiations (2048-bit Rabin and RSA, 256-bit hash hierarchy),
non-vacuity witnesses (`BlumDesc` `21 = 3 * 7`, `RSADesc` `15 = 3 * 5` with unhashed and
multiplicative RSA signature attacks, `ignoreHeadBit` and `plantEasyBranch`), and
concrete-to-asymptotic recovery across:
* `CslibFrontier.Crypto.Computational.RabinFactoring.Concrete`
* `CslibFrontier.Crypto.Computational.RSASignature.Concrete`
* `CslibFrontier.Crypto.Computational.RSALeastSignificantBit.Concrete`
* `CslibFrontier.Crypto.Computational.SecondPreimageResistant.Concrete`
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteRsaRabinHash

open Cslib Cslib.Crypto Cslib.Crypto.RabinFactoring Cslib.Crypto.RSAConcrete
open Cslib.Crypto.RSABitConcrete Cslib.Crypto.HashHierarchy
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. RabinFactoring concrete 2048-bit instantiation and `N = 21` non-vacuity -/

/-- Minimal Blum modulus `21 = 3 * 7` witnessing non-vacuity of concrete factoring bounds. -/
def blum21 : BlumDesc where
  p := 3
  q := 7
  hp := by decide
  hq := by decide
  hpq := by decide
  hp3 := by decide
  hq3 := by decide

example : factoringInputLenBound (fun _ => 2048) 128 = 2305 := by
  decide

example : rabinInputLenBound (fun _ => 2048) 128 = 6402 := by
  decide

example : Game.succProbability
    (factoringGame (fun _ => PMF.pure blum21) (constBlumFactorizer blum21) 0) = 1 :=
  succProbability_factoringGame_constBlumFactorizer blum21 0

example : ¬ Game.SuccWithin (factoringGame (fun _ => PMF.pure blum21))
    (WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048)))
    (fun _ _ => (1 : ℝ≥0) / 2 ^ 128) :=
  not_succWithin_factoring_pure_lt_one blum21 (factoringInputLenBound (fun _ => 2048))
    (fun _ _ => by norm_num)

/-- Concrete 2048-bit Rabin security: `ε_fac ≤ 1 / 2 ^ 128` yields `≤ 3 / 2 ^ 128` for Rabin
inversion. -/
example (gen : BlumGen) (t : ℕ)
    (hfac : Game.SuccWithin (factoringGame gen)
      (WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048)))
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (A : ℕ → ℕ × ℕ → ProbComp ℕ)
    (hw₁ : WithinRabinTimeUpTo (rabinInputLenBound (fun _ => 2048)) 128 t A)
    (hw₂ : WithinFactoringTimeUpTo (factoringInputLenBound (fun _ => 2048)) 128 t
      (rabinToFactor A)) :
    Game.succProbability (rabinInversionGame gen A 128) ≤ (3 : ℝ≥0) / 2 ^ 128 := by
  have h := succWithin_rabinInversion_of_factoring gen
    (factoringInputLenBound (fun _ => 2048)) (rabinInputLenBound (fun _ => 2048)) hfac
    (fun _ r => r) 128 t A ⟨hw₁, hw₂⟩
  simpa only [mul_one_div] using h

/-! ### 2. RSA concrete 2048-bit instantiation, RSA LSB/Half quantitative bound, and `N = 15`
non-vacuity + unhashed/multiplicative RSA signature attacks -/

/-- Small RSA key `N = 15 = 3 * 5, φ(15) = 8, e = 3, d = 3` witnessing concrete attacks and
non-vacuity. -/
def rsa15 : RSADesc where
  p := 3
  q := 5
  e := 3
  d := 3
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

example : rsaInputLenBound (fun _ => 2048) (fun _ => 17) 128 = 10534 := by
  decide

example : Game.succProbability
    (rsaInversionGame (fun _ => PMF.pure rsa15) (trapdoorRSAInverter rsa15) 0) = 1 :=
  succProbability_rsaInversionGame_trapdoorRSAInverter rsa15 0

example : ¬ Game.SuccWithin (rsaInversionGame (fun _ => PMF.pure rsa15))
    (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)))
    (fun _ _ => (1 : ℝ≥0) / 2 ^ 128) :=
  not_succWithin_rsa_pure_lt_one rsa15 (rsaInputLenBound (fun _ => 2048) (fun _ => 17))
    (fun _ _ => by norm_num)

/-- Concrete unhashed RSA 0-query existential forgery achieves `1`. -/
example : Game.succProbability (ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment
    fun _ => unhashedRSAExistentialForger rsa15.publicKey (pure ⟨2, by decide⟩))) = 1 :=
  (succProbability_eufCma_unhashedRSAExistentialForger rsa15 (pure ⟨2, by decide⟩)).1

/-- Concrete unhashed RSA 1-query universal blinding forgery (`r = N - 1`) achieves `1`. -/
example : Game.succProbability (ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment
    fun _ => unhashedRSAUniversalForger rsa15.publicKey ⟨2, by decide⟩
      (pure (rsa15.modulus - 1)))) = 1 :=
  (succProbability_eufCma_unhashedRSAUniversalForger_sub_one rsa15 ⟨2, by decide⟩).1

/-- Concrete unhashed RSA 1-query uniform-unit blinding forgery on `m = 2` modulo `15` achieves
exact probability `1 - 1 / φ(15) = 7 / 8`. -/
example : Game.succProbability (ProbComp.eval ((unhashedRSASignature rsa15).eufCmaExperiment
    fun _ => unhashedRSAUniversalForger rsa15.publicKey ⟨2, by decide⟩
      ((fun u => (rsa15.unitResidue u : ℕ)) <$> ProbComp.uniform (ZMod rsa15.modulus)ˣ))) =
    (7 : ℝ≥0) / 8 := by
  rw [succProbability_eufCma_unhashedRSAUniversalForger_uniform rsa15 (by decide)]
  have hφ : Nat.totient rsa15.modulus = 8 := by decide
  rw [hφ]
  exact tsub_eq_of_eq_add (by apply NNReal.eq; norm_num)

/-- Concrete 2-query multiplicative forgery on `rsaSignature rsa15 id` with `m₁ = 2, m₂ = 3,
m₃ = 6` achieves exact probability `1`. -/
example : Game.succProbability (ProbComp.eval ((rsaSignature rsa15 id).eufCmaExperiment
    fun pk => rsaMultiplicativeForger pk 2 3 6)) = 1 :=
  (succProbability_eufCma_rsaMultiplicativeForger rsa15 id (m₁ := 2) (m₂ := 3) (m₃ := 6)
    (by decide) (by decide) (by decide)).1

/-- Concrete 2048-bit Unit-RSA → RSA statistical distance (`ℓ = 1024` gives `4 / 2^1024 =
1 / 2^1022`). -/
example (gen : RSAGen) (t : ℕ)
    (hunit : Game.SuccWithin (rsaUnitInversionGame gen)
      (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)))
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (hsize : ∀ n, ∀ desc ∈ (gen n).support, 1024 ≤ desc.p.size ∧ 1024 ≤ desc.q.size)
    (A : RSAInverter)
    (hw : WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)) 128 t A) :
    Game.succProbability (rsaInversionGame gen A 128) ≤
      (1 : ℝ≥0) / 2 ^ 128 + 1 / 2 ^ 1022 := by
  have h := succWithin_rsaInversion_of_unit_size gen (fun _ => 1024) hunit hsize 128 t A hw
  refine h.trans_eq ?_
  have hpow : (4 : ℝ≥0) / (2 : ℝ≥0) ^ 1024 = 1 / (2 : ℝ≥0) ^ 1022 := by
    rw [show (1024 : ℕ) = 2 + 1022 by decide, pow_add, show (4 : ℝ≥0) = (2 : ℝ≥0) ^ 2 by norm_num,
      div_mul_eq_div_div, div_self (by norm_num)]
  simp only [hpow]

/-- Concrete 2048-bit quantitative RSA LSB and Half-predicate bounds: under `ε_rsa = 1 / 2 ^ 128`
and odd 2048-bit moduli, average-case accuracy is strictly bounded by
`1 - (1 - 1 / 2 ^ 128) / 2048 < 1`. -/
example (gen : RSAGen) (t : ℕ)
    (hrsa : Game.SuccWithin (rsaInversionGame gen)
      (WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)))
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (hodd : ∀ n, ∀ desc ∈ (gen n).support, Odd desc.modulus ∧ desc.modulus.size ≤ 2048)
    (H : RSAPredictor)
    (hw₁ : WithinRSAPredictorTimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)) 128 t H)
    (hw₂ : WithinRSATimeUpTo (rsaInputLenBound (fun _ => 2048) (fun _ => 17)) 128 t
      (halfInverter H)) :
    Game.succProbability (rsaHalfGame gen H 128) ≤
      1 - (1 - (1 : ℝ≥0) / 2 ^ 128) / 2048 :=
  succWithin_rsaHalfGame_of_rsa gen (rsaInputLenBound (fun _ => 2048) (fun _ => 17))
    (fun _ => 2048) hrsa (fun _ => by decide) hodd (fun _ r => r) 128 t H ⟨hw₁, hw₂⟩

/-! ### 3. Hash hierarchy 256-bit concrete instantiations and separations -/

example : tcrFindInputLenBound (fun n => 2 * n) (fun n => n) 256 = 1794 := by
  decide

/-- Concrete 512→256-bit `SPR → OWF` bound: `2 ^ 256 / 2 ^ 512 = 1 / 2 ^ 256`. -/
example (f : List Bool → List Bool) (valid : ℕ → List Bool → Bool) (t : ℕ)
    (hlen : ∀ n (w : List Bool), w.length = n → (f w).length = n / 2)
    (hspr : Game.SuccWithin
      (fun A n => ProbComp.eval (secondPreimageGameOn f valid A n))
      (WithinSPRTimeUpTo id) (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (A : Inverter)
    (hw₁ : WithinOWFTimeUpTo (fun n => n / 2) 512 t A)
    (hw₂ : WithinSPRTimeUpTo id 512 t (inverterToSecondPreimage f A)) :
    Game.succProbability (ProbComp.eval (inversionGameOn f valid A 512)) ≤
      (1 : ℝ≥0) / 2 ^ 128 + 1 / 2 ^ 256 := by
  have h := succWithin_inversionOn_of_secondPreimageOn (outLen := fun n => n / 2) hlen
    id (fun n => n / 2) hspr (fun _ r => r) 512 t A ⟨hw₁, hw₂⟩
  refine h.trans_eq ?_
  have hpow : (2 : ℝ≥0) ^ (512 / 2) / (2 : ℝ≥0) ^ 512 = 1 / (2 : ℝ≥0) ^ 256 := by
    rw [show (512 / 2 : ℕ) = 256 by decide, show (512 : ℕ) = 256 + 256 by decide, pow_add,
      div_mul_eq_div_div, div_self (by positivity)]
  simp only [hpow]

/-- Concrete 256-bit `CRHF → OWF` bound at length `768 = 3 * 256`: adds `(1 / 2) ^ 256`. -/
example (H : List Bool → List Bool → List Bool) (t : ℕ)
    (hlen : ∀ key message, (H key message).length = key.length)
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo id) (fun _ _ => (1 : ℝ≥0) / 2 ^ 128))
    (A : Inverter)
    (hw₁ : WithinOWFTimeUpTo id 768 t A)
    (hw₂ : WithinCollisionTimeUpTo id 256 t (CollisionResistantToOneWay.finder H A 0)) :
    Game.succProbability
        (ProbComp.eval (inversionGame (CollisionResistantToOneWay.keyDigest H) A 768)) ≤
      (1 : ℝ≥0) / 2 ^ 128 + (1 / 2 : ℝ≥0) ^ 256 := by
  have h768 : (768 : ℕ) = 3 * 256 + 0 := by decide
  rw [h768]
  exact succWithin_inversion_keyDigest_of_collision hlen id id 0 (by decide) hcr
    (fun _ r => r) 256 t A ⟨h768 ▸ hw₁, hw₂⟩

/-- Concrete separation non-vacuity (`OWF ⇏ SPR`): `flipHeadBit` breaks `ignoreHeadBit f` with
exact probability `1`. -/
example (f : List Bool → List Bool) :
    Game.succProbability
      (ProbComp.eval
        (secondPreimageGameOn (ignoreHeadBit f) (fun _ _ => true)
          (fun _ w => pure (flipHeadBit w)) 256)) = 1 :=
  succProbability_secondPreimageOn_ignoreHeadBit_flipHeadBit f (fun _ _ => rfl)

/-- Concrete separation non-vacuity (`SPR ⇏ OWF` at bounded compression): `plantEasyBranch 4 H`
is inverted with probability at least `1 / 16` at length `256`. -/
example (H : List Bool → List Bool) :
    ((1 : ℝ≥0) / 16) ≤
      Game.succProbability
        (ProbComp.eval
          (inversionGameOn (plantEasyBranch 4 H) (fun _ _ => true)
            (easyBranchInverter 4) 256)) := by
  have h := le_succProbability_inversionOn_plantEasyBranch 4 H (valid := fun _ _ => true)
    (n := 256) (by decide) (fun _ _ => rfl)
  refine le_trans ?_ h
  norm_num

/-! ### 4. Concrete-to-asymptotic recovery smoke tests -/

example (gen : BlumGen)
    (hfac : Game.SuccWithin (factoringGame gen) WithinFactoringTime
      (fun n _ => (1 : ℝ≥0) / 2 ^ n)) :
    FactoringHard gen ∧ RabinOneWay gen :=
  ⟨factoringHard_of_withinFactoringTime hfac (fun _ _ _ => by
      simpa [one_div] using negligible_const_div_two_pow 1),
   rabinOneWay_of_withinFactoringTime hfac (fun _ _ _ => by
      simpa [one_div] using negligible_const_div_two_pow 1)⟩

example (gen : RSAGen)
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSATime
      (fun n _ => (1 : ℝ≥0) / 2 ^ n)) :
    RSAOneWay gen ∧ RSAUnitOneWay gen ∧ RSAKeyRecoveryHard gen ∧ TotientHard gen :=
  let hneg : ∀ T : ℕ → ℕ, Monotone T → PolynomiallyBounded T →
      Negligible (fun n => (1 : ℝ≥0) / 2 ^ n) := fun _ _ _ => by
    simpa [one_div] using negligible_const_div_two_pow 1
  ⟨rsaOneWay_of_withinRSATime hrsa hneg,
   rsaUnitOneWay_of_withinRSATime hrsa hneg,
   rsaKeyRecoveryHard_of_withinRSATime hrsa hneg,
   totientHard_of_withinRSATime hrsa hneg⟩

example (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      encHashPair encBits)
    (hlen : ∀ key message, (H key message).length = key.length)
    (hcr : Game.SuccWithin
      (fun A n => ProbComp.eval (collisionGame H (fun _ _ => true) A n))
      (WithinCollisionTimeUpTo id) (fun n _ => (1 : ℝ≥0) / 2 ^ n)) :
    SecondPreimageResistant (CollisionResistantToOneWay.keyDigest H) ∧
      OneWay (CollisionResistantToOneWay.keyDigest H) ∧
      TargetCollisionResistant id (fun _ k msg => H k msg) :=
  hashFamily_asymptotic_of_withinCollisionTimeUpTo hH hlen PolynomiallyBounded.id hcr
    (fun _ _ => by simpa [one_div] using negligible_const_div_two_pow 1)

end CslibFrontierTests.Crypto.ConcreteRsaRabinHash
