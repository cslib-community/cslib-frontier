/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Pairing.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum

/-!
# Checked tests for concrete pairing-based primitive security

Exercises `CslibFrontier.Crypto.Computational.Pairing.Concrete` over the toy prime-order
pairing `ZMod 7 × ZMod 7 → ZMod 7`, over arbitrary 256-bit BN/BLS-scale prime orders
`q ≥ 2 ^ 254`, and over a genuine `ℕ`-indexed growing family of primes `q n ≥ 2 ^ (n + 2)`:

1. Zero-error instantiations: Boneh–Franklin header uniformity, Dodis–Yampolskiy uniqueness and
   input/key output uniformity, Pointcheval–Sanders commitment hiding, signature unlinkability,
   and re-randomization verification invariance, and BBS+ / Boneh–Boyen signing completeness.
2. Concrete numerical bounds: `1 / 7` wrong-key Boneh–Franklin decryption, `1 / 6` Dodis–Yampolskiy
   and Boneh–Boyen prediction, `1 / 42` BBS+ signature prediction, and BN/BLS-scale bounds
   `2 ^ (-254)`, `2 ^ (-253)`, and `2 ^ (-507)`.
3. Non-vacuity: the degenerate generator, target, and blinding base refute every error below the
   trivial one; two distinct signatures without re-randomization are distinguishable; and an
   explicit Boneh–Boyen forger succeeds with probability `1`.
4. Growing-family asymptotic recovery: genuine `ℕ`-indexed prime family instantiating
   `indistinguishable_ibeWrongKeyFamilyGame` and `indistinguishable_vrfPredictFamilyGame` without
   vacuous fixed-type `Negligible` hypotheses.

Instantiated vs. assumed premises:
* The `ZMod 7` group/pairing parameters, non-degeneracy proofs, key/hash injectivity, degenerate
  refutation adversaries (`eqTest`, constant predictor, `bbForger7`), and the `growingPrime`
  negligibility proofs are fully instantiated (only universal keys/messages/adversary predicates
  remain free parameters).
* `bnBlsScale_bounds` discharges all three scheme bounds cleanly while keeping `{q : ℕ}`,
  `Fact q.Prime`, and `2 ^ 254 ≤ q` explicit for arbitrary BN/BLS-scale prime orders.
* The Boneh–Boyen split `example` instantiates the pairing `(mulPair 7)` and non-degeneracy, while
  leaving `keys` and forger `A` arbitrary (whereas `succProbability_bbForger7` instantiates both).
-/

public section

namespace CslibFrontierTests.Crypto.ConcretePairingPrimitives

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Crypto.PairingConcrete Cslib.Probability
open scoped NNReal ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Multiplication bilinear pairing `ZMod q →ₗ ZMod q →ₗ ZMod q`. -/
@[expose] noncomputable def mulPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q :=
  LinearMap.mul (ZMod q) (ZMod q)

/-! ### Boneh–Franklin -/

/-- Boneh–Franklin parameters over `ZMod q` with generator `g₁`. -/
@[expose] noncomputable def bfParams (q : ℕ) (g₁ : ZMod q) :
    BonehFranklinIBE.Params q (ZMod q) (ZMod q) (ZMod q) :=
  ⟨g₁, mulPair q⟩

/-- Zero-error header uniformity with `g₁ = 1`. -/
example (pk qid m : ZMod 7) :
    IndistinguishableWithin (sampleGame fun _ => ibeHeaderDist (bfParams 7 1) id pk qid m)
      (sampleGame fun _ => PMF.uniformOfFintype (ZMod 7)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  indistinguishableWithin_ibeHeader (bfParams 7 1) (ZMod.card 7) one_ne_zero id pk qid m _

/-- Asymptotic recovery of header uniformity for every adversary class. -/
example (pk qid m : ZMod 7) (Admissible : (ℕ → ZMod 7 → PMF Bool) → Prop) :
    Indistinguishable (sampleGame fun _ => ibeHeaderDist (bfParams 7 1) id pk qid m)
      (sampleGame fun _ => PMF.uniformOfFintype (ZMod 7)) Admissible :=
  indistinguishable_sampleGame_of_eq
    (fun _ => (bfParams 7 1).map_encrypt_u_uniform (ZMod.card 7) one_ne_zero id pk qid m)
    Admissible

/-- Non-vacuity: with `g₁ = 0` the zero-error header bound fails. -/
example (pk qid m : ZMod 7) :
    ¬ IndistinguishableWithin (sampleGame fun _ => ibeHeaderDist (bfParams 7 0) id pk qid m)
      (sampleGame fun _ => PMF.uniformOfFintype (ZMod 7)) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) := by
  refine not_indistinguishableWithin_ibeHeader_of_g₁_eq_zero (bfParams 7 0) rfl id pk qid m 0 ?_
  rw [ZMod.card]
  exact tsub_pos_of_lt (inv_lt_one_of_one_lt₀ (by norm_num))

/-- Wrong-key decryption over `ZMod 7` succeeds with probability at most `1 / 7`. -/
example (pk qid : ZMod 7) :
    SuccWithin (ibeWrongKeyGame (bfParams 7 1) id pk qid)
      (fun n (_ : Unit) A =>
        (bfParams 7 1).pair (bfParams 7 1).g₁ (A n).1 ≠ (bfParams 7 1).pair pk qid)
      (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  simpa using succWithin_ibeWrongKeyGame (bfParams 7 1) Function.injective_id pk qid

/-! ### Dodis–Yampolskiy -/

/-- Dodis–Yampolskiy parameters over `ZMod q` with generators `g₁` and `1`. -/
@[expose] noncomputable def dyParams (q : ℕ) (g₁ : ZMod q) :
    DodisYampolskiyVRF.Params q (ZMod q) (ZMod q) (ZMod q) :=
  ⟨mulPair q, g₁, 1⟩

theorem dy7_leftNondegenerate : (dyParams 7 1).LeftNondegenerate := fun a h => by
  simpa [dyParams, mulPair] using h

theorem dyParams_target (q : ℕ) : (dyParams q 1).target = 1 := by
  simp [DodisYampolskiyVRF.Params.target, dyParams, mulPair]

/-- Zero-error uniqueness for every key schedule. -/
example (s : ℕ → ZMod 7) :
    SuccWithin (vrfUniquenessGame (dyParams 7 1) s) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  succWithin_vrfUniquenessGame (dyParams 7 1) dy7_leftNondegenerate
    (by rw [dyParams_target]; decide) s _

/-- Zero-error VRF output uniformity over uniform admissible inputs. -/
example (s : ZMod 7) :
    IndistinguishableWithin (sampleGame fun _ => vrfInputValueDist (dyParams 7 1) s)
      (sampleGame fun _ => PMF.uniformOfFinset (dyParams 7 1).nonzeroTargetSpan
        (dyParams 7 1).nonzeroTargetSpan_nonempty)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_vrfInputValue (dyParams 7 1) (by rw [dyParams_target]; decide) s _

/-- Key-oblivious prediction over `ZMod 7` succeeds with probability at most `1 / 6`. -/
example (x : ZMod 7) :
    SuccWithin (vrfPredictGame (dyParams 7 1) x) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (6 : ℝ≥0)⁻¹) := by
  simpa using succWithin_vrfPredictGame (dyParams 7 1) (ZMod.card 7)
    (by rw [dyParams_target]; decide) x (fun _ (_ : Unit) _ => True)

/-- Non-vacuity: with degenerate target (`g₁ = 0`), no prediction error below `1` holds. -/
example (x : ZMod 7) :
    ¬ SuccWithin (vrfPredictGame (dyParams 7 0) x) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_vrfPredictGame_of_target_eq_zero (dyParams 7 0) (by
    simp [DodisYampolskiyVRF.Params.target, dyParams]) x 0 (by norm_num)

/-! ### Pointcheval–Sanders and BBS+ -/

/-- Pointcheval–Sanders parameters over `ZMod 7`. -/
@[expose] noncomputable def ps7 : PointchevalSandersSig.Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨1, mulPair 7⟩

/-- Zero-error Pointcheval–Sanders commitment hiding for two-slot messages. -/
example (y m₀ m₁ : Fin 2 → ZMod 7) :
    IndistinguishableWithin (sampleGame fun _ => psCommitDist (1 : ZMod 7) y m₀)
      (sampleGame fun _ => psCommitDist (1 : ZMod 7) y m₁) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  indistinguishableWithin_psCommit 1 y m₀ m₁ _

/-- Zero-error Pointcheval–Sanders signature unlinkability for two concrete honest signatures. -/
example (sk : PointchevalSandersSig.SecretKey 7 2) (m : Fin 2 → ZMod 7) :
    IndistinguishableWithin
      (sampleGame fun _ => psRerandDist (q := 7) (PointchevalSandersSig.sign sk m (1 : ZMod 7)))
      (sampleGame fun _ => psRerandDist (q := 7) (PointchevalSandersSig.sign sk m (2 : ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_psRerand ps7 (fun a h => by simpa [ps7, mulPair] using h)
    (g₁ := (1 : ZMod 7)) (fun a => ⟨a, by simp⟩) sk m
    (ps7.verify_sign sk m (by decide)) (ps7.verify_sign sk m (by decide)) _

/-- Zero-error Pointcheval–Sanders verification invariance under uniform re-randomization. -/
example (pk : PointchevalSandersSig.PublicKey (ZMod 7) 2) (m : Fin 2 → ZMod 7) :
    IndistinguishableWithin (psRerandVerifyGame ps7 pk m)
      (fun A n => PMF.pure (decide (ps7.Verify pk m (A n))))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  indistinguishableWithin_psRerandVerify ps7 pk m _

/-- Non-vacuity of re-randomization: two distinct fixed signatures are distinguished with
advantage `1`. -/
example :
    ¬ IndistinguishableWithin
      (sampleGame fun _ => PMF.pure (⟨1, 2⟩ : PointchevalSandersSig.Sig (ZMod 7)))
      (sampleGame fun _ => PMF.pure (⟨1, 3⟩ : PointchevalSandersSig.Sig (ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  classical
  refine not_indistinguishableWithin_sampleGame_of_lt (fun _ => ⟨1, 2⟩) 0 ?_
  have hne : (⟨1, 2⟩ : PointchevalSandersSig.Sig (ZMod 7)) ≠ ⟨1, 3⟩ := by
    intro h
    exact absurd (congrArg PointchevalSandersSig.Sig.σ₂ h) (by decide)
  simp only [PMF.pure_apply, ↓reduceIte, hne, ENNReal.toNNReal_one, ENNReal.toNNReal_zero,
    tsub_zero]
  norm_num

/-- BBS+ parameters over `ZMod q` with one message slot and blinding base `h₀`. -/
@[expose] noncomputable def bbsParams (q : ℕ) (h₀ : ZMod q) :
    BBSPlusSig.Params (ZMod q) (ZMod q) (ZMod q) q 1 :=
  ⟨1, h₀, fun _ => 1, 1, mulPair q⟩

/-- Zero-error BBS+ commitment hiding with `h₀ = 1`. -/
example (m₀ m₁ : Fin 1 → ZMod 7) :
    IndistinguishableWithin (sampleGame fun _ => bbsCommitDist (bbsParams 7 1) m₀)
      (sampleGame fun _ => bbsCommitDist (bbsParams 7 1) m₁) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 0) :=
  indistinguishableWithin_bbsCommit (bbsParams 7 1) one_ne_zero (ZMod.card 7) m₀ m₁ _

/-- Non-vacuity: with `h₀ = 0`, the messages `0` and `1` are distinguished with advantage `1`. -/
example :
    ¬ IndistinguishableWithin (sampleGame fun _ => bbsCommitDist (bbsParams 7 0) fun _ => 0)
      (sampleGame fun _ => bbsCommitDist (bbsParams 7 0) fun _ => 1)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_indistinguishableWithin_bbsCommit_of_h₀_eq_zero (bbsParams 7 0) rfl
    (by simp [BBSPlusSig.msgCommit, bbsParams]) 0 (by norm_num)

/-- Zero-error BBS+ probabilistic signing completeness over `ZMod 7`. -/
example (x : ZMod 7) :
    SuccWithin
      (supportFailGame (fun (A : ℕ → Fin 1 → ZMod 7) n =>
          BBSPlusSig.signDist (bbsParams 7 1) x (A n))
        (fun (A : ℕ → Fin 1 → ZMod 7) n sig =>
          decide (BBSPlusSig.Verify (bbsParams 7 1) (x • (bbsParams 7 1).g₂) (A n) sig)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_bbsSignVerifyFail (bbsParams 7 1) x _

/-- BBS+ signature prediction over `ZMod 7` succeeds with probability at most `1 / 42`. -/
example (x : ZMod 7) (m : Fin 1 → ZMod 7) :
    SuccWithin
      (predictFamilyGame (α := fun _ => BBSPlusSig.Sig (ZMod 7) 7) fun _ =>
        BBSPlusSig.signDist (bbsParams 7 1) x m)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (42 : ℝ≥0)⁻¹) := by
  simpa using succWithin_bbsSignPredict (bbsParams 7 1) x m (fun _ (_ : Unit) _ => True)

/-! ### Boneh–Boyen -/

/-- The forger that outputs the fixed signature `(5, 0)` on message `1` with an empty
transcript. -/
@[expose] noncomputable def bbForger7 : ℕ → ZMod 7 × ZMod 7 → PMF (BBForgeOut (ZMod 7) 7) :=
  fun _ _ => PMF.pure (∅, 1, ⟨5, 0⟩)

/-- Non-vacuity: on keys `(x, y) = (2, 3)` this forger succeeds with probability `1`, since
`5 * (2 + 1) = 1` in `ZMod 7`. -/
theorem succProbability_bbForger7 (n : ℕ) :
    succProbability (bbGame (bbForgeEvent (mulPair 7) 1 1) (1 : ZMod 7)
      (fun _ => PMF.pure (2, 3)) bbForger7 n) = 1 := by
  have hev : bbForgeEvent (mulPair 7) (1 : ZMod 7) 1 (2, 3) (∅, 1, ⟨5, 0⟩) = true := by
    simp only [bbForgeEvent, BonehBoyenSig.fullVerify, mulPair, LinearMap.mul_apply']
    decide
  simp [bbGame, bbJoint, bbForger7, PMF.pure_bind, PMF.pure_map, hev, succProbability,
    PMF.pure_apply]

/-- The forgery split applied to the toy pairing. -/
example (keys : ℕ → PMF (ZMod 7 × ZMod 7))
    (A : ℕ → ZMod 7 × ZMod 7 → PMF (BBForgeOut (ZMod 7) 7)) (n : ℕ) :
    succProbability (bbGame (bbForgeEvent (mulPair 7) 1 1) (1 : ZMod 7) keys A n) ≤
      succProbability (bbGame bbKeyRecEvent (1 : ZMod 7) keys A n) +
        succProbability (bbGame (bbSDHEvent 1) (1 : ZMod 7) keys A n) :=
  succProbability_bbForge_le (mulPair 7) 1 1 (by simp [mulPair]) (fun a h => by
    simpa [mulPair] using h) keys A n

theorem three_ne_zero_zmod7 : (3 : ZMod 7) ≠ 0 := by decide

/-- Zero-error Boneh–Boyen `fullSignProb` completeness over `ZMod 7`. -/
example (x : ZMod 7) :
    SuccWithin
      (supportFailGame (fun (A : ℕ → ZMod 7) n =>
          ProbComp.eval (BonehBoyenSig.fullSignProb (1 : ZMod 7) x 3 (A n) three_ne_zero_zmod7))
        (fun (A : ℕ → ZMod 7) n s =>
          decide (BonehBoyenSig.fullVerify (mulPair 7) 1 1 (x • (1 : ZMod 7)) (3 • (1 : ZMod 7))
            (A n) s)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  succWithin_bbFullSignVerifyFail (mulPair 7) 1 1 three_ne_zero_zmod7 _

/-- Boneh–Boyen `fullSignProb` prediction over `ZMod 7` succeeds with probability at most
`1 / 6`. -/
example (x m : ZMod 7) :
    SuccWithin
      (predictFamilyGame (α := fun _ => BonehBoyenSig.FullSig (ZMod 7) 7) fun _ =>
        ProbComp.eval (BonehBoyenSig.fullSignProb (1 : ZMod 7) x 3 m three_ne_zero_zmod7))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (6 : ℝ≥0)⁻¹) := by
  simpa using succWithin_bbFullSignPredict (1 : ZMod 7) (x := x) (y := 3) (m := m)
    three_ne_zero_zmod7 (fun _ (_ : Unit) _ => True)

/-! ### 256-bit BN/BLS-scale prime-order bounds -/

/-- Any BN/BLS-scale prime order `q ≥ 2 ^ 254` yields concrete bounds `≤ 2 ^ (-254)` for
Boneh–Franklin wrong-key decryption, `≤ 2 ^ (-253)` for Dodis–Yampolskiy VRF prediction, and
`≤ 2 ^ (-507)` for BBS+ signature prediction. -/
theorem bnBlsScale_bounds {q : ℕ} [Fact q.Prime] (hq : 2 ^ 254 ≤ q) (pk qid x : ZMod q)
    (m : Fin 1 → ZMod q) :
    SuccWithin (ibeWrongKeyGame (bfParams q 1) id pk qid)
      (fun n (_ : Unit) A =>
        (bfParams q 1).pair (bfParams q 1).g₁ (A n).1 ≠ (bfParams q 1).pair pk qid)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ 254) ∧
    SuccWithin (vrfPredictGame (dyParams q 1) x) (fun _ (_ : Unit) _ => True)
      (fun _ _ => (2⁻¹ : ℝ≥0) ^ 253) ∧
    SuccWithin
      (predictFamilyGame (α := fun _ => BBSPlusSig.Sig (ZMod q) q) fun _ =>
        BBSPlusSig.signDist (bbsParams q 1) x m)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (2⁻¹ : ℝ≥0) ^ 507) := by
  have hq1 : 2 ^ 253 ≤ q - 1 := by omega
  have hprod : 2 ^ 507 ≤ (q - 1) * q :=
    calc 2 ^ 507 = 2 ^ (253 + 254) := rfl
      _ = 2 ^ 253 * 2 ^ 254 := pow_add 2 253 254
      _ ≤ (q - 1) * q := Nat.mul_le_mul hq1 hq
  have hinv : ∀ {k m : ℕ}, 2 ^ k ≤ m → (m : ℝ≥0)⁻¹ ≤ (2⁻¹ : ℝ≥0) ^ k := fun {k m} hkm => by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hkm)
  refine ⟨?_, ?_, ?_⟩
  · exact fun n r A hw =>
      (succWithin_ibeWrongKeyGame (bfParams q 1) Function.injective_id pk qid n r A hw).trans
        (hinv hq)
  · exact fun n r A hw =>
      (succWithin_vrfPredictGame (dyParams q 1) (ZMod.card q)
        (by rw [dyParams_target]; exact one_ne_zero) x (fun _ (_ : Unit) _ => True) n r A hw).trans
        (hinv hq1)
  · exact fun n r A hw =>
      (succWithin_bbsSignPredict (bbsParams q 1) x m (fun _ (_ : Unit) _ => True) n r A hw).trans
        (hinv hprod)

/-! ### Genuine growing prime-family asymptotic recovery -/

/-- A prime order `q n ≥ 2 ^ (n + 2)` at security parameter `n`. -/
@[expose] noncomputable def growingPrime (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 ^ (n + 2)))

instance instFactGrowingPrime (n : ℕ) : Fact (growingPrime n).Prime :=
  ⟨(Nat.find_spec (Nat.exists_infinite_primes (2 ^ (n + 2)))).2⟩

theorem growingPrime_ge (n : ℕ) : 2 ^ (n + 2) ≤ growingPrime n :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 ^ (n + 2)))).1

theorem negligible_inv_growingPrime_sub_one :
    Negligible fun n => ((growingPrime n - 1 : ℕ) : ℝ≥0)⁻¹ := by
  refine negligible_of_le (negligible_geometric (ratio := (2⁻¹ : ℝ≥0)) (by norm_num)) fun n => ?_
  have hle : 2 ^ n ≤ growingPrime n - 1 := by
    have h := growingPrime_ge n
    have hpow : 2 ^ n + 1 ≤ 2 ^ (n + 2) := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have h4 : 2 ^ (n + 2) = 2 ^ n * 4 := by ring
      omega
    omega
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hle)

theorem negligible_inv_growingPrime : Negligible fun n => (growingPrime n : ℝ≥0)⁻¹ := by
  refine negligible_of_le negligible_inv_growingPrime_sub_one fun n => ?_
  exact inv_anti₀ (by exact_mod_cast Nat.sub_pos_of_lt (Fact.out : (growingPrime n).Prime).one_lt)
    (by exact_mod_cast Nat.sub_le (growingPrime n) 1)

/-- End-to-end asymptotic recovery over the growing prime family `growingPrime n`: both
Boneh–Franklin wrong-key decryption and Dodis–Yampolskiy key-oblivious VRF prediction are
negligible without any fixed-type vacuous hypothesis. -/
theorem growingPrime_asymptotic_recovery (pk qid x : ∀ n, ZMod (growingPrime n)) :
    Indistinguishable
      (ibeWrongKeyFamilyGame (fun n => bfParams (growingPrime n) 1) (fun _ => id) pk qid)
      (fun _ _ => PMF.pure false)
      (fun A => ∀ n, (bfParams (growingPrime n) 1).pair (bfParams (growingPrime n) 1).g₁ (A n).1 ≠
        (bfParams (growingPrime n) 1).pair (pk n) (qid n)) ∧
    Indistinguishable
      (predictFamilyGame fun n => vrfValueDist (dyParams (growingPrime n) 1) (x n))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  ⟨indistinguishable_ibeWrongKeyFamilyGame (fun n => bfParams (growingPrime n) 1)
      (fun _ => Function.injective_id) pk qid negligible_inv_growingPrime,
    indistinguishable_vrfPredictFamilyGame (fun n => dyParams (growingPrime n) 1)
      (fun n => ZMod.card (growingPrime n))
      (fun n => by rw [dyParams_target]; exact one_ne_zero) x
      negligible_inv_growingPrime_sub_one (fun _ => True)⟩

end CslibFrontierTests.Crypto.ConcretePairingPrimitives
