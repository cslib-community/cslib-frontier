/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Concrete
public import CslibFrontier.Crypto.Protocols.UOV.Concrete
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked tests and parameter instantiations for UOV and random-oracle KDF concrete security

Exercises `CslibFrontier.Crypto.Protocols.UOV.Concrete` and
`CslibFrontier.Crypto.Computational.KeyDerivation.RandomOracle.Concrete` on meaningful finite
parameters without `False` or refutable premises:

1. **UOV salted hash-and-sign & certified refutations (`ZMod 5`, `v = 2, o = 1` / `o = 2`)**:
   * `idealUOVSystem` bridge (`idealUOVSystem_toRawScheme`), `WithinPSDistinguisherQueries` transfer
     (`q_S = 3` independent of `q_H = 10`), `saltedRomWorld_succWithin_of_inv_le`, and
     `saltedEufCma_pureCoins_succWithin_of_inv_le` on a concrete pure-coin `(1, 1)`-forger with
     `Salt = Fin 64` (plus boundary comparison with degenerate `Salt = Unit`).
   * Certified `1`-query rescaling refutations (`not_succWithin_freshTarget_of_admits`,
     `not_succWithin_freshTarget_withinQueries`, `not_succWithin_zeroOpening_of_admits`,
     `not_succWithin_zeroOpening_withinQueries`) over explicit 3-variable `(v = 2, o = 1)` and
     4-variable `(v = 2, o = 2)` `centralMap` systems in `ZMod 5`, paired with the nonzero-tail
     boundary check (`rescale_ne_zeroOpening_of_tail_ne_zero`).
   * Certified `0`-query raw target EUF-CMA refutation (`not_succWithin_rawUovEufCma_of_admits`,
     `not_succWithin_rawUovEufCma_withinQueries`) on `idealRawScheme` over `ZMod 5`, `v = 2, o = 1`.
2. **Random-oracle KDF concrete transfers and matching `q`-query PPT sharpness attacks**:
   * Discharged-guessing PPT list transfer (`indistinguishableWithin_wordRO_of_listGuess_exact`
     and `indistinguishableWithin_wordRO_of_listGuess_add`) for `16`-bit secrets and `128`-bit
     digests (`q / 2 ^ 16` bound).
   * Discharged-guessing `q`-query singleton transfer
     (`indistinguishableWithin_bitStringWordRO_of_guess`) for `64`-bit prefix leak, `128`-bit
     hidden suffix, `128`-bit digests (`q = 2 ^ 40`, bound `< 2 / 2 ^ 88`).
   * Matching `16`-query PPT sharpness witness (`k = 8, m = 8, outLen = 128, q = 16`): upper bound
     `1 / 16 + 16 / 2 ^ 128` via `indistinguishableWithin_bitStringWordRO_of_guess`, and strict
     PPT lower-bound refutation `> 1 / 17` via `not_indistinguishableWithin_bitStringWordRO_ppt`
     and `candScanWordDistinguisher` (`isPPT_candScanWordDistinguisher`), plus isolated `m = 0`
     boundary.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteUovRoKdf

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.UOV Cslib.Crypto.UOV.HashAndSign
open Cslib.Crypto.KeyDerivation Turing.MultiTapeTM Matrix
open Cslib.Probability.PMF (uniformOfFintype)
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. UOV salted concrete transfer & certified `1`-query / `0`-query refutations -/

section UovTests

private noncomputable def testSaltSys (_n : ℕ) :=
  idealUOVSystem (ZMod 5) 2 1 (fun _ _ => pure none)

private noncomputable def constPureSaltedForger :
    ROMSignature.Forger (MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1)) Bool
      (Fin 64 × Option (Fin 3 → ZMod 5)) (Bool × Fin 64) (Fin 1 → ZMod 5) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ := do
    let _ ← OracleComp.query (.inl false)
    let _ ← OracleComp.query (.inr (true, 0))
    return (true, (0, some 0))

private theorem constPureSaltedForger_within :
    WithinDetSaltedForgerCalls
      (PK := fun _ => MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1))
      (M := fun _ => Bool) (Target := fun _ => Fin 1 → ZMod 5)
      (Preimage := fun _ => Fin 3 → ZMod 5) (Salt := fun _ => Fin 64)
      0 (1, 1) (fun _ => constPureSaltedForger) := by
  refine ⟨fun pk _ => ⟨?_, ?_⟩, (), rfl⟩
  · exact (((OracleComp.IsCostBounded.query (cost := ROMSignature.signingCost)
      (Sum.inl (false : Bool))).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := ROMSignature.signingCost)
        (Sum.inr ((true : Bool), (0 : Fin 64)))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost]))
  · exact (((OracleComp.IsCostBounded.query (cost := ROMSignature.hashCost)
      (Sum.inl (false : Bool))).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := ROMSignature.hashCost)
        (Sum.inr ((true : Bool), (0 : Fin 64)))).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost]))

/-- `saltedPSDistinguisher` converts `(3, 10)` forger budgets to a `3`-query `PS` budget. -/
example (n : ℕ)
    (forger : SaltedProbForgerFamily
      (fun _ => MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1))
      (fun _ => Bool) (fun _ => Fin 1 → ZMod 5)
      (fun _ => Fin 3 → ZMod 5) (fun _ => Fin 64))
    (hforger : WithinSaltedForgerCalls n (3, 10) forger) :
    WithinPSDistinguisherQueries n 3
      (fun m => saltedPSDistinguisher (testSaltSys m) (Fin 64) (forger m)) :=
  withinPSQueries_saltedPSDistinguisher testSaltSys hforger

/-- Concrete `(2, 4)` salted bound evaluation with `Salt = Fin 64` (and `idealUOVSystem` bridge). -/
example {εInv : ℕ → ℕ × ℕ → ℝ≥0} {εPS : ℕ → ℕ → ℝ≥0}
    (hInv : ∀ n r (forger : SaltedProbForgerFamily
        (fun _ => MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1))
        (fun _ => Bool) (fun _ => Fin 1 → ZMod 5)
        (fun _ => Fin 3 → ZMod 5) (fun _ => Fin 64)),
      WithinSaltedForgerCalls n r forger →
        Experiment.succProbability
          (Signature.targetExperiment (UOV.idealRawScheme (fun _ _ => pure none))
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (saltedInverter (testSaltSys n) (Fin 64) r.2 (forger n))) ≤ εInv n r)
    (hPS : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (psExperimentReal (testSaltSys n) (D n)))
      (fun D n => ProbComp.eval (psExperimentSim (testSaltSys n) (D n)))
      WithinPSDistinguisherQueries εPS)
    (forger : SaltedProbForgerFamily
      (fun _ => MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1))
      (fun _ => Bool) (fun _ => Fin 1 → ZMod 5)
      (fun _ => Fin 3 → ZMod 5) (fun _ => Fin 64))
    (hforger : WithinSaltedForgerCalls 0 (2, 4) forger) :
    Game.succProbability
        (ROMSignature.worldGame (saltedScheme (testSaltSys 0) (Fin 64)) (forger 0) eufCmaAccept) ≤
      5 * εInv 0 (2, 4) + εPS 0 2 + 9 / 64 := by
  have hInv' : ∀ n r (f : SaltedProbForgerFamily
      (fun _ => MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1))
      (fun _ => Bool) (fun _ => Fin 1 → ZMod 5)
      (fun _ => Fin 3 → ZMod 5) (fun _ => Fin 64)),
      WithinSaltedForgerCalls n r f →
        Experiment.succProbability
          (Signature.targetExperiment (testSaltSys n).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (saltedInverter (testSaltSys n) (Fin 64) r.2 (f n))) ≤ εInv n r := by
    intro n r f hf
    have hsc : (testSaltSys n).toRawScheme = UOV.idealRawScheme (fun _ _ => pure none) :=
      idealUOVSystem_toRawScheme (ZMod 5) 2 1 (fun _ _ => pure none)
    rw [hsc]
    exact hInv n r f hf
  have hsw := saltedRomWorld_succWithin_of_inv_le testSaltSys hInv' hPS 0 (2, 4) forger hforger
  simpa [div_eq_mul_inv, show (4 : ℝ≥0) + 1 = 5 by norm_num,
    show ((2 * 4 + Nat.choose 2 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 64) : ℝ≥0)⁻¹ = 9 * 64⁻¹ by
      norm_num [Nat.choose_two_right]] using hsw

/-- Concrete `(1, 1)` pure-coin `eufCmaGame` evaluation on `constPureSaltedForger`. -/
example {εInv : ℕ → ℕ × ℕ → ℝ≥0} {εPS : ℕ → ℕ → ℝ≥0}
    (hInv : ∀ n r (forger : SaltedProbForgerFamily
        (fun _ => MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1))
        (fun _ => Bool) (fun _ => Fin 1 → ZMod 5)
        (fun _ => Fin 3 → ZMod 5) (fun _ => Fin 64)),
      WithinSaltedForgerCalls n r forger →
        Experiment.succProbability
          (Signature.targetExperiment (testSaltSys n).toRawScheme
            (fun _ => ProbComp.uniform (Fin 1 → ZMod 5))
            (saltedInverter (testSaltSys n) (Fin 64) r.2 (forger n))) ≤ εInv n r)
    (hPS : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (psExperimentReal (testSaltSys n) (D n)))
      (fun D n => ProbComp.eval (psExperimentSim (testSaltSys n) (D n)))
      WithinPSDistinguisherQueries εPS) :
    Game.succProbability
        (ROMSignature.eufCmaGame (saltedScheme (testSaltSys 0) (Fin 64)) constPureSaltedForger) ≤
      2 * εInv 0 (1, 1) + εPS 0 1 + 1 / 64 := by
  have hsw := saltedEufCma_pureCoins_succWithin_of_inv_le testSaltSys hInv hPS
    0 (1, 1) (fun _ => constPureSaltedForger) constPureSaltedForger_within
  simpa [one_add_one_eq_two,
    show ((1 * 1 + Nat.choose 1 2 : ℕ) : ℝ≥0) * (Fintype.card (Fin 64) : ℝ≥0)⁻¹ = 1 / 64 by
      norm_num [Nat.choose_two_right, div_eq_mul_inv]] using hsw

/-- Boundary contrast: with `Salt = Unit`, a `(1, 1)`-forger incurs collision slack `1`. -/
example :
    (((1 * 1 + (1 : ℕ).choose 2 : ℕ) : ℝ≥0) * (Fintype.card Unit : ℝ≥0)⁻¹) = 1 := by
  norm_num

/-! #### Non-degenerate `(v = 2, o = 1)` and `(v = 2, o = 2)` UOV rescaling & raw refutations -/

private abbrev uovCoeff21 : Fin 1 → Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  fun _ i j => if i = 0 ∧ (j = 0 ∨ j = 2) then 1 else 0

private noncomputable def uovMap21 : MultivariateQuadraticMap (ZMod 5) (Fin 3) (Fin 1) :=
  centralMap 2 1 uovCoeff21

private noncomputable def uovOracle21 (t : Fin 1 → ZMod 5) : ProbComp (Fin 3 → ZMod 5) :=
  pure ![1, 0, t 0 - 1]

private theorem uovMap21_oracle_correct (t : Fin 1 → ZMod 5)
    (ans : Fin 3 → ZMod 5) (hans : ans ∈ (ProbComp.eval (uovOracle21 t)).support) :
    uovMap21 ans = t := by
  simp only [uovOracle21, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hans
  subst hans
  ext k
  have hof := MultivariateQuadraticMap.ofMatrices_apply
    (fun (k' : Fin 1) (i j : Fin 3) =>
      if i ≤ j ∧ i.val < 2 then if i = 0 ∧ (j = 0 ∨ j = 2) then (1 : ZMod 5) else 0 else 0)
    ![1, 0, t 0 - 1] k
  change (MultivariateQuadraticMap.ofMatrices
    (fun (k' : Fin 1) (i j : Fin 3) =>
      if i ≤ j ∧ i.val < 2 then if i = 0 ∧ (j = 0 ∨ j = 2) then (1 : ZMod 5) else 0 else 0))
    ![1, 0, t 0 - 1] k = t k
  rw [hof]
  fin_cases k
  simp [dotProduct, mulVec, Fin.sum_univ_three]

/-- `1`-query `WithinFreshTargetQueries` refutation on `(v = 2, o = 1)` `centralMap` (`ZMod 5`). -/
example :
    ¬ Game.SuccWithin
      (freshTargetGame (K := ZMod 5) (fun _ => uovMap21) (fun _ => ![1]) (fun _ => uovOracle21))
      WithinFreshTargetQueries (fun _ _ => 1 / 2) :=
  not_succWithin_freshTarget_withinQueries (K := ZMod 5) (fun _ => uovMap21) 2
    (by decide) (by decide) (fun _ => ![1]) (fun _ => uovOracle21)
    (n := 0) (q := 1) (by decide) (uovMap21_oracle_correct _) le_rfl (by norm_num)

/-- Arbitrary-`Within` refutation of `freshTargetGame` when `Within` admits the 1-query attacker. -/
example {Resource : Type}
    {Within : ℕ → Resource → RawTargetOracleAdversary (fun _ => Fin 3 → ZMod 5)
      (fun _ => Fin 1 → ZMod 5) → Prop}
    {r : Resource}
    (hA : Within 0 r (fun _ => rescaleAttack (2 : ZMod 5) (((2 : ZMod 5) * 2)⁻¹ • ![1]))) :
    ¬ Game.SuccWithin
      (freshTargetGame (K := ZMod 5) (fun _ => uovMap21) (fun _ => ![1]) (fun _ => uovOracle21))
      Within (fun _ _ => 9 / 10) :=
  not_succWithin_freshTarget_of_admits (K := ZMod 5) (fun _ => uovMap21) 2
    (by decide) (by decide) (fun _ => ![1]) (fun _ => uovOracle21)
    (by decide) (uovMap21_oracle_correct _) hA (by norm_num)

private abbrev uovCoeff22 : Fin 2 → Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  fun k i j =>
    if k = 0 then (if i = 0 ∧ (j = 0 ∨ j = 2) then 1 else 0)
    else (if i = 1 ∧ (j = 1 ∨ j = 3) then 1 else 0)

private def splitVec2ToPair :
    (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) × (Fin 1 → ZMod 5) where
  toFun z := (fun _ => z 0, fun _ => z 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def uovPairMap22 :
    QuadraticMap (ZMod 5) (Fin 4 → ZMod 5) ((Fin 1 → ZMod 5) × (Fin 1 → ZMod 5)) :=
  splitVec2ToPair.compQuadraticMap (centralMap 2 2 uovCoeff22)

private noncomputable def uovOracle22 (mt : (Fin 1 → ZMod 5) × (Fin 1 → ZMod 5)) :
    ProbComp (Fin 4 → ZMod 5) :=
  pure ![1, 1, mt.1 0 - 1, mt.2 0 - 1]

private theorem uovPairMap22_oracle_correct (m : Fin 1 → ZMod 5)
    (ans : Fin 4 → ZMod 5)
    (hans : ans ∈ (ProbComp.eval (uovOracle22 (m, (0 : Fin 1 → ZMod 5)))).support) :
    uovPairMap22 ans = structuredTarget id id m 0 := by
  simp only [uovOracle22, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hans
  subst hans
  ext k
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [uovPairMap22, splitVec2ToPair, structuredTarget, LinearMap.compQuadraticMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, id_eq, Pi.zero_apply, zero_add]
    have hof := MultivariateQuadraticMap.ofMatrices_apply
      (fun (k' : Fin 2) (i j : Fin 4) =>
        if i ≤ j ∧ i.val < 2 then
          if k' = 0 then (if i = 0 ∧ (j = 0 ∨ j = 2) then (1 : ZMod 5) else 0)
          else (if i = 1 ∧ (j = 1 ∨ j = 3) then (1 : ZMod 5) else 0)
        else 0)
      ![1, 1, m 0 - 1, (0 : Fin 1 → ZMod 5) 0 - 1] 0
    change (MultivariateQuadraticMap.ofMatrices
      (fun (k' : Fin 2) (i j : Fin 4) =>
        if i ≤ j ∧ i.val < 2 then
          if k' = 0 then (if i = 0 ∧ (j = 0 ∨ j = 2) then (1 : ZMod 5) else 0)
          else (if i = 1 ∧ (j = 1 ∨ j = 3) then (1 : ZMod 5) else 0)
        else 0))
      ![1, 1, m 0 - 1, (0 : Fin 1 → ZMod 5) 0 - 1] 0 = m 0
    rw [hof]
    simp [dotProduct, mulVec, Fin.sum_univ_four]
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp only [uovPairMap22, splitVec2ToPair, structuredTarget, LinearMap.compQuadraticMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, id_eq, Pi.zero_apply]
    have hof := MultivariateQuadraticMap.ofMatrices_apply
      (fun (k' : Fin 2) (i j : Fin 4) =>
        if i ≤ j ∧ i.val < 2 then
          if k' = 0 then (if i = 0 ∧ (j = 0 ∨ j = 2) then (1 : ZMod 5) else 0)
          else (if i = 1 ∧ (j = 1 ∨ j = 3) then (1 : ZMod 5) else 0)
        else 0)
      ![1, 1, m 0 - 1, (0 : Fin 1 → ZMod 5) 0 - 1] 1
    change (MultivariateQuadraticMap.ofMatrices
      (fun (k' : Fin 2) (i j : Fin 4) =>
        if i ≤ j ∧ i.val < 2 then
          if k' = 0 then (if i = 0 ∧ (j = 0 ∨ j = 2) then (1 : ZMod 5) else 0)
          else (if i = 1 ∧ (j = 1 ∨ j = 3) then (1 : ZMod 5) else 0)
        else 0))
      ![1, 1, m 0 - 1, (0 : Fin 1 → ZMod 5) 0 - 1] 1 = 0
    rw [hof]
    simp [dotProduct, mulVec, Fin.sum_univ_four]

/-- `1`-query `WithinZeroOpeningQueries` refutation on `(v = 2, o = 2)` `centralMap` in `ZMod 5`. -/
example :
    ¬ Game.SuccWithin
      (zeroOpeningGame (K := ZMod 5) (fun _ => uovPairMap22) (fun _ => id) (fun _ => id)
        (fun _ => ((2 : ZMod 5) * 2) • ![1]) (fun _ => uovOracle22))
      WithinZeroOpeningQueries (fun _ _ => 1 / 2) :=
  not_succWithin_zeroOpening_withinQueries (K := ZMod 5) (fun _ => uovPairMap22)
    (fun _ => id) (fun _ => id) (fun _ => rfl) (fun _ => rfl) 2 (by decide)
    (fun _ => ![1]) (fun _ => uovOracle22) (n := 0) (q := 1) (by decide)
    (uovPairMap22_oracle_correct _) le_rfl (by norm_num)

/-- Boundary witness: nonzero tail at zero (`fun _ => ![1]`) blocks fixed-`0` rescaling. -/
example (msg' : Fin 1 → ZMod 5) :
    uovPairMap22 ((2 : ZMod 5) • ![1, 1, 0, 0]) ≠
      structuredTarget (fun _ : Fin 1 → ZMod 5 => (0 : Fin 1 → ZMod 5)) (fun _ => ![1]) msg' 0 :=
  rescale_ne_zeroOpening_of_tail_ne_zero uovPairMap22 (fun _ => 0) (fun _ => ![1])
    (by decide) 2 (by decide) (answer := ![1, 1, 0, 0]) (message := ![1]) (by decide) msg'

/-- Certified `0`-query raw EUF-CMA refutation on `idealRawScheme` (`ZMod 5`, `v = 2, o = 1`). -/
example (derive : ∀ _n, IdealKeyMaterial (ZMod 5) 2 1 → (Fin 1 → ZMod 5) →
    ProbComp (Option (Fin 3 → ZMod 5))) :
    ¬ Game.SuccWithin
      (fun (A : RawUOVForgerFamily (fun _ => ZMod 5) (fun _ => 2) (fun _ => 1)) m =>
        ProbComp.eval ((idealRawScheme (derive m)).eufCmaExperiment (A m)))
      WithinRawUOVForgerQueries (fun _ _ => 1 / 2) :=
  not_succWithin_rawUovEufCma_withinQueries (fun _ => ZMod 5) (fun _ => 2) (fun _ => 1) derive
    (n := 0) (q := 0) (by norm_num)

end UovTests

/-! ### 2. Random-oracle KDF concrete transfers & matching `q`-query PPT sharpness checks -/

section RoKdfTests

/-- Any `q`-entry list-guessing adversary hits a uniform secret with probability at most
`q / |S|`. -/
theorem listGuessAdvantage_uniform_const_le {S : Type} [Fintype S] [DecidableEq S]
    [Nonempty S] (B : ListGuessAdversary Unit S) {q : ℕ}
    (hB : ∀ l ∈ (ProbComp.eval (B ())).support, l.length ≤ q) :
    listGuessAdvantage (uniformOfFintype S) (fun _ => ()) B ≤ q * (Fintype.card S : ℝ≥0)⁻¹ := by
  unfold listGuessAdvantage listGuessOutput Game.succProbability
  rw [PMF.bind_comm, ← ENNReal.toNNReal_natCast q, ← ENNReal.toNNReal_natCast (Fintype.card S),
    ← ENNReal.toNNReal_inv, ← ENNReal.toNNReal_mul]
  refine ENNReal.toNNReal_mono (by finiteness) ?_
  rw [PMF.bind_apply]
  nth_rw 1 [← one_mul ((q : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹),
    ← (ProbComp.eval (B ())).tsum_coe, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun l => ?_
  by_cases hl : ProbComp.eval (B ()) l = 0
  · simp [hl]
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
    have hmem := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le (α := S) l
    rw [one_div] at hmem
    refine hmem.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
    exact_mod_cast hB l ((PMF.mem_support_iff _ _).mpr hl)

/-- Discharged-guessing concrete list-guessing transfer on `16`-bit secrets, `128`-bit digests. -/
example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => Unit)) n =>
        roRealOutput (uniformOfFintype (BitString 16)) (fun _ => ())
          (toBitStringRODistinguisher (fun _ => 16) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => Unit)) n =>
        roIdealOutput (uniformOfFintype (BitString 16)) (fun _ => ())
          (toBitStringRODistinguisher (fun _ => 16) (fun _ => 128) D n))
      (WithinWordROQueriesPPT (fun _ => encUnit)
        (fun _ => uniformOfFintype (BitString 16)) (fun _ _ => ())
        (fun _ => encBitString 128) (fun _ => ProbComp.uniform (BitString 128)))
      (fun _ q => q * (1 / 2 ^ 16 : ℝ≥0)) := by
  have hdecS : ∀ (_n : ℕ) (w : List Bool) (s : BitString 16),
      (OracleCodec.bitString 16).decodeQuery ((), w) = some s ↔
        encBitString 16 s = w := fun _n w s => by
    simpa [OracleCodec.bitString, encBitString_apply] using
      (OracleCodec.bitString 16).decodeQuery_eq_some_iff ((), w) s
  have hisSome : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((OracleCodec.bitString 16).decodeQuery ((), p.2)).isSome)
      (encProd encUnary encBits) encBool :=
    (show ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length == 16)
      (encProd encUnary encBits) encBool by fun_prop).of_enc_eq fun p => congrArg encBool <| by
        by_cases h : p.2.length = 16 <;> simp [OracleCodec.bitString, h]
  have hsampleT_ppt : IsPPTOn encUnary encBits
      (fun _ => encBitString 128 <$> ProbComp.uniform (BitString 128)) :=
    (ComputableInPolyTime.const 128).uniformBitString
  have hList : Game.SuccWithin
      (fun (B : ListGuessFamilyAdversary (fun _ => Unit) (fun _ => BitString 16)) n =>
        listGuessOutput (uniformOfFintype (BitString 16)) (fun _ => ()) (B n))
      (WithinListGuessLengthPPT (fun _ => encUnit) (fun _ => encBitString 16)
        (fun _ => uniformOfFintype (BitString 16)) (fun _ _ => ()))
      (fun _ q => q * (1 / 2 ^ 16 : ℝ≥0)) := by
    intro n q B ⟨_, hlen⟩
    have hle := listGuessAdvantage_uniform_const_le (B n) (hlen (0 : BitString 16) (by simp))
    norm_num [Fintype.card_bool] at hle ⊢
    exact hle
  have hmain := indistinguishableWithin_wordRO_of_listGuess_add hdecS hisSome
    (fun _ => encBitString 128) (fun _ => ProbComp.uniform (BitString 128))
    hsampleT_ppt (εT := fun _ => 0) (fun _ => by simp [ProbComp.eval_uniform])
    (fun _ => uniformOfFintype (BitString 16)) (fun _ _ => ()) hList
  intro n q D hD
  simpa using hmain n q D hD

/-- Discharged-guessing concrete `q`-query singleton transfer on `(k = 64, m = 128)` BitStrings:
`q = 2 ^ 40` yields advantage `< 2 / 2 ^ 88`. -/
example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 64)) n =>
        roRealOutput (uniformOfFintype (BitString (64 + 128)))
          (Fin.take 64 (Nat.le_add_right 64 128))
          (toBitStringRODistinguisher (fun _ => 64 + 128) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 64)) n =>
        roIdealOutput (uniformOfFintype (BitString (64 + 128)))
          (Fin.take 64 (Nat.le_add_right 64 128))
          (toBitStringRODistinguisher (fun _ => 64 + 128) (fun _ => 128) D n))
      (WithinBitStringWordROQueriesPPT (fun _ => encBitString 64)
        (fun _ => 64 + 128) (fun _ => 128)
        (fun _ => uniformOfFintype (BitString (64 + 128)))
        (fun _ => Fin.take 64 (Nat.le_add_right 64 128)))
      (fun _ q => q * (1 / 2 ^ 128 : ℝ≥0) + q / 2 ^ 128) := by
  have hGuess : Game.SuccWithin
      (fun (A : GuessFamilyAdversary (fun _ => BitString 64) (fun _ => BitString (64 + 128))) n =>
        guessOutput (uniformOfFintype (BitString (64 + 128)))
          (Fin.take 64 (Nat.le_add_right 64 128)) (A n))
      (fun _ (_ : Unit)
        (A : GuessFamilyAdversary (fun _ => BitString 64) (fun _ => BitString (64 + 128))) =>
        A.IsPPT (fun _ => encBitString 64) (fun _ => encBitString (64 + 128)))
      (fun _ _ => 1 / 2 ^ 128) :=
    fun n _ A _ => guessAdvantage_uniformOfFintype_take_le 64 128 (A n)
  exact indistinguishableWithin_bitStringWordRO_of_guess
    (ComputableInPolyTime.const (64 + 128)) (ComputableInPolyTime.const 128)
    (ComputableInPolyTime.const 128) _ _ hGuess

/-- Matching `16`-query PPT sharpness witness (`k = 8, m = 8, outLen = 128, q = 16`):
upper bound `1 / 16 + 16 / 2 ^ 128`, matched by strict PPT `16`-query advantage `> 1 / 17`. -/
example :
    Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (WithinBitStringWordROQueriesPPT (fun _ => encBitString 8)
        (fun _ => 8 + 8) (fun _ => 128)
        (fun _ => uniformOfFintype (BitString (8 + 8)))
        (fun _ => Fin.take 8 (Nat.le_add_right 8 8)))
      (fun _ q => q * (1 / 2 ^ 8 : ℝ≥0) + q / 2 ^ 128) ∧
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 8)))
          (Fin.take 8 (Nat.le_add_right 8 8))
          (toBitStringRODistinguisher (fun _ => 8 + 8) (fun _ => 128) D n))
      (WithinBitStringWordROQueriesPPT (fun _ => encBitString 8)
        (fun _ => 8 + 8) (fun _ => 128)
        (fun _ => uniformOfFintype (BitString (8 + 8)))
        (fun _ => Fin.take 8 (Nat.le_add_right 8 8)))
      (fun _ _ => 1 / 17) := by
  refine ⟨indistinguishableWithin_bitStringWordRO_of_guess
    (ComputableInPolyTime.const (8 + 8)) (ComputableInPolyTime.const 128)
    (ComputableInPolyTime.const 128) _ _
    (fun n _ A _ => guessAdvantage_uniformOfFintype_take_le 8 8 (A n)), ?_⟩
  exact not_indistinguishableWithin_bitStringWordRO_ppt
    (k := fun _ => 8) (m := fun _ => 8) (outLen := fun _ => 128) (q := fun _ => 16)
    (ComputableInPolyTime.const 8) (ComputableInPolyTime.const 16)
    (n := 0) (by decide) (by norm_num)

/-- Boundary witness (`m = 0`): when all secret bits are leaked (`k = 8, m = 0`), a `1`-query PPT
distinguisher refutes any concrete advantage bound below `1 / 2`. -/
example :
    ¬ Game.IndistinguishableWithin
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roRealOutput (uniformOfFintype (BitString (8 + 0)))
          (Fin.take 8 (Nat.le_add_right 8 0))
          (toBitStringRODistinguisher (fun _ => 8 + 0) (fun _ => 128) D n))
      (fun (D : WordRODistinguisher (fun _ => BitString 8)) n =>
        roIdealOutput (uniformOfFintype (BitString (8 + 0)))
          (Fin.take 8 (Nat.le_add_right 8 0))
          (toBitStringRODistinguisher (fun _ => 8 + 0) (fun _ => 128) D n))
      (WithinBitStringWordROQueriesPPT (fun _ => encBitString 8)
        (fun _ => 8 + 0) (fun _ => 128)
        (fun _ => uniformOfFintype (BitString (8 + 0)))
        (fun _ => Fin.take 8 (Nat.le_add_right 8 0)))
      (fun _ _ => 1 / 2) :=
  not_indistinguishableWithin_bitStringWordRO_ppt
    (k := fun _ => 8) (m := fun _ => 0) (outLen := fun _ => 128) (q := fun _ => 1)
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 1)
    (n := 0) (by decide) (by norm_num)

end RoKdfTests

end CslibFrontierTests.Crypto.ConcreteUovRoKdf
