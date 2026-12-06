/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Concrete
import CslibFrontier.Crypto.Protocols.MAC.PolyEvalConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.NumberTheory.Bertrand

/-!
# Checked tests for concrete FO KEM, Carter–Wegman, Polynomial-Evaluation, and GHASH MACs

Exercises:
1. Concrete `saltedCorrBound` numerical check and non-trivial `#11067` query-making witness for
   `WithinROQueries` (`oneGHQueryROAdv` at `(1, 1)` vs `(0, 1)`).
2. Concrete non-vacuity refutations (`¬ Game.IndistinguishableWithin`) of `SpreadNecessity`
   (`byteIdPKE` on `BitString 8`) and `NoCheck` (`nibbleBitPKE` on `Fin 4 → Bool`, `BitString 8`
   keys).
3. Unconditional growing-family concrete `FO^⊥` and salted-FO `CORR` instantiations via
   `rareFailPKE`, plus non-trivial `#11067` query-making witnesses for `WithinROFullQueries` and
   `WithinSaltedQueries` plugged into `indistinguishableWithin_eagerIndCcaBotGame_simBotGame` and
   `indistinguishableWithin_salted_realHandler_simHandler`.
4. 128-bit concrete bounds for GCM/GHASH (`ℓ = 2 ^ 32`, `|N| = 2 ^ 128`, `Q = 2 ^ 32`, plus
   `Q = 0` boundary), Poly1305-scale prime field (`|F| = 2 ^ 130 - 5`, `ℓ = 2 ^ 20`), concrete
   `ZMod 17` `PolynomialEvaluation.hash` instantiations via `succWithin_oneTime_polyEvalHash` and
   `succWithin_randomNonceStrong_polyEvalHash`, and masked-DUF `forgeExperiment` instantiation via
   `succWithin_forgeExperiment_add_uniform_of_duf`.
5. Concrete MAC refutations (`¬ Game.SuccWithin`) for zero-query guessing (`BitString 8`),
   constant-difference nonce forgery over `ZMod 17`, unpadded raw GHASH over `ZMod 17`, and
   `constantTermHash` / `fixedTopHash` / `ascendingHash` broken length encodings over `ZMod 17`,
   plus a non-trivial `#11067` 2-query witness for `WithinRandomNonceQueries`.
6. Unconditional growing-family asymptotic recovery instantiations for `ghashBits` (over
   `BinaryField (n + 8)`) and `PolynomialEvaluation.hash` (over Bertrand primes `p n > 2 ^ (n+1)`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFoKemCarterWegman

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal NNReal

/-! ### Section 1: Concrete FO Bounds and `WithinROQueries` Witness -/

-- Concrete 128-bit salted-FO correctness boundary (`δ = 2^(-140)`, `qRO = 2^40`, `qD = 2^30`):
-- `(2^40 + 2^30) * 2^(-140) < 2^(-99)`.
example : saltedCorrBound ((2 : ℝ≥0) ^ (-140 : ℤ)) (2 ^ 40) (2 ^ 30) < (2 : ℝ≥0) ^ (-99 : ℤ) := by
  rw [saltedCorrBound]
  norm_num

-- Non-trivial query-making `WithinROQueries` witness (`1` `G` query + `1` `H` query).
private def oneGHQueryROAdv : ROAdversary Unit (BitString 8) Unit (BitString 8) (BitString 8) :=
  fun ch => do
    let _ ← OracleComp.query (ROQuery.G 0)
    let _ ← OracleComp.query (ROQuery.H (false, 0, ch.ct))
    return true

example (n : ℕ) :
    WithinROQueries n (1, 1) (fun _ => oneGHQueryROAdv) ∧
      ¬ WithinROQueries n (0, 1) (fun _ => oneGHQueryROAdv) := by
  refine ⟨fun ch => ⟨?_, ?_⟩, fun hq => ?_⟩
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString 8))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString 8), ch.ct))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString 8))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString 8), ch.ct))).bind
        fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · have hg := (OracleComp.IsCostBounded.liftBind_iff.mp (hq ⟨(), 0, 0⟩).1).1
    simp [ROQuery.gCost] at hg

/-! ### Section 2: Concrete FO Non-Vacuity Refutations (`SpreadNecessity` and `NoCheck`) -/

private noncomputable def byteIdPKE :
    ExplicitCoinPKE Unit Unit (BitString 8) Unit (BitString 8) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

-- Without `γ`-spreadness, `probeDecapsAdv` at `(0, 0, 1)` refutes any bound `< 255 / 256`.
private theorem not_indistinguishableWithin_byteId_unspread (b : Bool) :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ _ : ℕ, ROAdversary Unit (BitString 8) Unit (Option (BitString 8)) (BitString 8))
        k => (unspreadScheme byteIdPKE 0 (ProbComp.uniform (BitString 8))
          (ProbComp.uniform (BitString 8))).eagerIndCcaBotGame (A k) b)
      (fun A k => ProbComp.eval ((unspreadScheme byteIdPKE 0 (ProbComp.uniform (BitString 8))
        (ProbComp.uniform (BitString 8))).simBotGame (A k) b))
      WithinROFullQueries
      (fun _ _ => (254 : ℝ≥0) / 256) := by
  refine not_indistinguishableWithin_unspreadScheme_bot
    (P := fun _ => byteIdPKE) (m₀ := fun _ => 0)
    (sampleMsg := fun _ => ProbComp.uniform (BitString 8))
    (sampleKey := fun _ => ProbComp.uniform (BitString 8))
    (fun _ => ProbComp.eval_uniform _) b (n := 0) ?_
  rw [BitString.card]
  norm_num

private noncomputable def nibbleBitPKE :
    ExplicitCoinPKE Unit Unit (Fin 4 → Bool) Unit (Fin 4 → Bool) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

-- Dropping the `T` re-encryption check allows `leakAdv` at `(0, 5)` to refute `< 251 / 256`.
private theorem not_indistinguishableWithin_nibble_noCheck :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ _ : ℕ, ROAdversary Unit (Fin 4 → Bool) Unit
        ((Fin 4 → Bool) × Option (Fin 4)) (BitString 8)) k =>
        (⟨leakyPKE nibbleBitPKE, ProbComp.uniform (Fin 4 → Bool),
          ProbComp.uniform (BitString 8)⟩ :
          Scheme Unit Unit (Fin 4 → Bool) Unit
            ((Fin 4 → Bool) × Option (Fin 4)) (BitString 8)).eagerNoCheckGame (A k) false)
      (fun A k =>
        (⟨leakyPKE nibbleBitPKE, ProbComp.uniform (Fin 4 → Bool),
          ProbComp.uniform (BitString 8)⟩ :
          Scheme Unit Unit (Fin 4 → Bool) Unit
            ((Fin 4 → Bool) × Option (Fin 4)) (BitString 8)).eagerNoCheckGame (A k) true)
      WithinROQueries
      (fun _ _ => (250 : ℝ≥0) / 256) := by
  refine not_indistinguishableWithin_leakyPKE_noCheck
    (PK := fun _ => Unit) (SK := fun _ => Unit) (R := fun _ => Unit)
    (CT := fun _ => Fin 4 → Bool) (K := fun _ => BitString 8) (k := fun _ => 4)
    (P := fun _ => nibbleBitPKE) (sampleMsg := fun _ => ProbComp.uniform (Fin 4 → Bool))
    (sampleKey := fun _ => ProbComp.uniform (BitString 8))
    (fun _ => ProbComp.eval_uniform _) (fun _ _ _ _ _ _ _ => rfl) (n := 0) ?_
  rw [BitString.card]
  norm_num

/-! ### Section 3: Unconditional Growing-Family FO Instantiations and Witnesses -/

-- Growing PKE family with exact `2 ^ (-n)` decryption failure (`r = 0` fails decryption) and exact
-- `n`-spreadness (ciphertext `(m, r)` determines `r` uniquely).
private noncomputable def rareFailPKE (n : ℕ) :
    ExplicitCoinPKE Unit Unit (BitString n) (BitString n) (BitString n × BitString n) where
  keyGen := pure ((), ())
  sampleCoins := ProbComp.uniform (BitString n)
  encDet _ m r := (m, r)
  dec _ c := if c.2 = 0 then none else some c.1

private theorem rareFailPKE_deltaCorrect (n : ℕ) :
    (rareFailPKE n).DeltaCorrect (((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) := by
  have hmsg : ∀ m : BitString n, (rareFailPKE n).msgFailProb () () m = ((2 : ℝ) ^ n)⁻¹ := by
    intro m
    have hset : {r : BitString n |
        (rareFailPKE n).dec () ((rareFailPKE n).encDet () m r) ≠ some m} = {0} := by
      ext r
      by_cases hr : r = 0 <;> simp [rareFailPKE, hr]
    rw [ExplicitCoinPKE.msgFailProb, hset, PMF.toOuterMeasure_apply_singleton, rareFailPKE,
      ProbComp.eval_uniform, PMF.uniformOfFintype_apply, BitString.card]
    simp
  have hmax : (rareFailPKE n).keyPairMaxFailProb () () = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [ExplicitCoinPKE.keyPairMaxFailProb, hmsg, Finset.sup'_const]
  rw [ExplicitCoinPKE.DeltaCorrect]
  have hkey : (rareFailPKE n).keyGen = pure ((), ()) := rfl
  rw [hkey, ProbComp.expect_pure]
  dsimp only
  rw [hmax, ENNReal.toReal_ofReal (by positivity)]
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, le_refl]

private theorem rareFailPKE_gammaSpread (n : ℕ) : (rareFailPKE n).GammaSpread (n : ℝ) := by
  intro pk sk _ m c
  have hsub : {r : BitString n | (rareFailPKE n).encDet pk m r = c}.Subsingleton := by
    intro r₁ h₁ r₂ h₂
    have heq : (m, r₁) = (m, r₂) := h₁.trans h₂.symm
    exact congrArg Prod.snd heq
  have hpow : (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rcases hsub.eq_empty_or_singleton with h | ⟨r, h⟩
  · rw [h, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · rw [h, hpow, PMF.toOuterMeasure_apply_singleton, rareFailPKE, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply, BitString.card]
    simp

private noncomputable def rareFailScheme (n : ℕ) :
    Scheme Unit Unit (BitString n) (BitString n) (BitString n × BitString n) (BitString n) where
  pke := rareFailPKE n
  sampleMsg := ProbComp.uniform (BitString n)
  sampleKey := ProbComp.uniform (BitString n)

private noncomputable def rareFailSaltedScheme (n : ℕ) :
    Salted.Scheme Unit Unit (BitString n) (BitString n) (BitString n × BitString n)
      Unit Unit Unit Unit Unit where
  pke := rareFailPKE n
  sampleKey := ProbComp.uniform Unit
  jointPrefix _ := ()
  rejectionPrefix _ := ()
  rejectionSecret _ := ()

-- Unconditional concrete `FO^⊥` CVO + correctness hop on `rareFailScheme`.
example :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, ROAdversary Unit (BitString k) (BitString k)
        (BitString k × BitString k) (BitString k)) n =>
        (rareFailScheme n).eagerIndCcaBotGame (A n) false)
      (fun A n => ProbComp.eval ((rareFailScheme n).simBotGame (A n) false))
      WithinROFullQueries
      (fun n (qG, qH, qD) =>
        ((qG + qH + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ + (qD : ℝ≥0) * (2 : ℝ≥0) ^ (-(n : ℝ))) :=
  indistinguishableWithin_eagerIndCcaBotGame_simBotGame rareFailScheme rareFailPKE_deltaCorrect
    rareFailPKE_gammaSpread false

-- Non-trivial query-making `WithinROFullQueries` witness (`1` `G`, `1` `H`, `1` `decaps`) applied
-- to `rareFailScheme` via `indistinguishableWithin_eagerIndCcaBotGame_simBotGame`.
private def rareFailROAdv (n : ℕ) :
    ROAdversary Unit (BitString n) (BitString n) (BitString n × BitString n) (BitString n) :=
  fun ch => do
    let _ ← OracleComp.query (ROQuery.G 0)
    let _ ← OracleComp.query (ROQuery.H (false, 0, ch.ct))
    let _ ← OracleComp.query (ROQuery.decaps (0, 0))
    return true

private theorem withinROFullQueries_rareFailROAdv (n : ℕ) :
    WithinROFullQueries n (1, 1, 1) rareFailROAdv ∧
      ¬ WithinROFullQueries n (1, 1, 0) rareFailROAdv := by
  refine ⟨⟨fun ch => ⟨?_, ?_⟩, fun ch => ?_⟩, fun hq => ?_⟩
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString n))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString n), ch.ct))).bind fun _ =>
        (OracleComp.IsCostBounded.query (ROQuery.decaps ((0, 0) : BitString n × BitString n))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString n))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString n), ch.ct))).bind fun _ =>
        (OracleComp.IsCostBounded.query (ROQuery.decaps ((0, 0) : BitString n × BitString n))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G (0 : BitString n))).bind fun _ =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, (0 : BitString n), ch.ct))).bind fun _ =>
        (OracleComp.IsCostBounded.query (ROQuery.decaps ((0, 0) : BitString n × BitString n))).bind
          fun _ => OracleComp.IsCostBounded.pure true 0).mono (by simp)
  · have hq0 := (OracleComp.IsCostBounded.liftBind_iff.mp (hq.2 ⟨(), (0, 0), 0⟩)).2 0
    have hq1 := (OracleComp.IsCostBounded.liftBind_iff.mp hq0).2 0
    have hq2 := (OracleComp.IsCostBounded.liftBind_iff.mp hq1).1
    simp [ROQuery.dCost] at hq2

example (n : ℕ) :
    Game.advantage
        ((rareFailScheme n).eagerIndCcaBotGame (rareFailROAdv n) false)
        (ProbComp.eval ((rareFailScheme n).simBotGame (rareFailROAdv n) false)) ≤
      (3 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ + (2 : ℝ≥0) ^ (-(n : ℝ)) := by
  simpa using indistinguishableWithin_eagerIndCcaBotGame_simBotGame rareFailScheme
    rareFailPKE_deltaCorrect rareFailPKE_gammaSpread false n (1, 1, 1) rareFailROAdv
    (withinROFullQueries_rareFailROAdv n).1

-- Non-trivial query-making `WithinSaltedQueries` witness (`1` joint query + `1` decaps query)
-- applied to `rareFailSaltedScheme` via `indistinguishableWithin_salted_realHandler_simHandler`.
private noncomputable def rareFailSaltedAdv (n : ℕ) :
    Salted.RandomizedAdversary Unit Unit (BitString n) Unit Unit Unit
      (BitString n × BitString n) Unit (BitString n) where
  Coins := Unit
  coins := pure ()
  run _ ch := do
    let _ ← OracleComp.query
      (Salted.Query.joint (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
        (RejectPrefix := Unit) (Sigma := Unit) (CT := BitString n × BitString n) ⟨(), 0, ()⟩)
    let _ ← OracleComp.query
      (Salted.Query.decaps (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
        (RejectPrefix := Unit) (Sigma := Unit) ch.ct)
    return true

private theorem withinSaltedQueries_rareFailSaltedAdv (n : ℕ) :
    WithinSaltedQueries n (1, 1) rareFailSaltedAdv ∧
      ¬ WithinSaltedQueries n (0, 1) rareFailSaltedAdv := by
  let jq := Salted.Query.joint (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
    (RejectPrefix := Unit) (Sigma := Unit) (CT := BitString n × BitString n) ⟨(), 0, ()⟩
  refine ⟨fun _ ch => ⟨?_, ?_⟩, fun hq => ?_⟩
  · let dq := Salted.Query.decaps (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
      (RejectPrefix := Unit) (Sigma := Unit) ch.ct
    exact ((OracleComp.IsCostBounded.query jq).bind fun _ =>
      (OracleComp.IsCostBounded.query dq).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0).mono (by simp [jq, dq])
  · let dq := Salted.Query.decaps (JointPrefix := Unit) (M := BitString n) (Salt := Unit)
      (RejectPrefix := Unit) (Sigma := Unit) ch.ct
    exact ((OracleComp.IsCostBounded.query jq).bind fun _ =>
      (OracleComp.IsCostBounded.query dq).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0).mono (by simp [jq, dq])
  · have hq0 := (OracleComp.IsCostBounded.liftBind_iff.mp
      (hq () ⟨(), ⟨(0, 0), ()⟩, ()⟩).1).1
    simp at hq0

example (n : ℕ) :
    Game.advantage
        ((rareFailSaltedScheme n).randomizedRealHandlerGame
          (fun _ => pure (⟨(0, 0), ()⟩, ())) (rareFailSaltedAdv n))
        ((rareFailSaltedScheme n).randomizedSimHandlerGame
          (fun _ => pure (⟨(0, 0), ()⟩, ())) (rareFailSaltedAdv n)) ≤
      saltedCorrBound (((2 : ℝ≥0) ^ n)⁻¹) 1 1 :=
  indistinguishableWithin_salted_realHandler_simHandler
    (PK := fun _ => Unit) (SK := fun _ => Unit) (M := BitString) (R := BitString)
    (CT := fun k => BitString k × BitString k) (JointPrefix := fun _ => Unit)
    (Salt := fun _ => Unit) (RejectPrefix := fun _ => Unit) (Sigma := fun _ => Unit)
    (K := fun _ => Unit) rareFailSaltedScheme (fun _ _ => pure (⟨(0, 0), ()⟩, ()))
    rareFailPKE_deltaCorrect n (1, 1) rareFailSaltedAdv
    (withinSaltedQueries_rareFailSaltedAdv n).1

-- Unconditional growing-family asymptotic recovery for the salted-FO `CORR` hop on
-- `rareFailSaltedScheme` (`δ n = 2^(-n)` negligible).
example :
    Game.Indistinguishable
      (fun (A : ∀ k, Salted.RandomizedAdversary Unit Unit (BitString k) Unit Unit Unit
        (BitString k × BitString k) Unit (BitString k)) n =>
        (rareFailSaltedScheme n).randomizedRealHandlerGame
          (fun _ => pure (⟨(0, 0), ()⟩, ())) (A n))
      (fun A n =>
        (rareFailSaltedScheme n).randomizedSimHandlerGame
          (fun _ => pure (⟨(0, 0), ()⟩, ())) (A n))
      (fun A => ∃ qRO qD : ℕ → ℕ, PolynomiallyBounded qRO ∧ PolynomiallyBounded qD ∧
        ∀ᶠ n in Filter.atTop, (A n).QueryBounded (qRO n) (qD n)) :=
  indistinguishable_salted_realHandler_simHandler_of_negligible
    (PK := fun _ => Unit) (SK := fun _ => Unit) (M := BitString) (R := BitString)
    (CT := fun k => BitString k × BitString k) (JointPrefix := fun _ => Unit)
    (Salt := fun _ => Unit) (RejectPrefix := fun _ => Unit) (Sigma := fun _ => Unit)
    (K := fun _ => Unit) rareFailSaltedScheme (fun _ _ => pure (⟨(0, 0), ()⟩, ()))
    rareFailPKE_deltaCorrect negligible_inv_two_pow

/-! ### Section 4: Concrete 128-Bit GCM, Poly1305, `ZMod 17`, and Masked-DUF Bounds -/

private theorem gcmHashInput_injective {X : Type} (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64) :
    Function.Injective (fun x => gcmHashInput (d x) (c x)) := by
  intro x x' h
  obtain ⟨hdl, hcl⟩ := gcmLengthBlock_inj (hd x) (hc x) (hd x') (hc x')
    (by simpa [gcmHashInput] using congrArg (·.getLastD 0) h)
  obtain ⟨h1, h2⟩ := List.append_inj (List.append_inj_left' h rfl)
    (by simp [length_gcmBlocks, hdl])
  exact hinj x x' (gcmBlocks_inj hdl h1) (gcmBlocks_inj hcl h2)

private theorem gcmHashInput_length_eq_of_getLastD {X : Type} (d c : X → List Bool)
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64) (x x' : X)
    (h : (gcmHashInput (d x) (c x)).getLastD 0 =
      (gcmHashInput (d x') (c x')).getLastD 0) :
    (gcmHashInput (d x) (c x)).length = (gcmHashInput (d x') (c x')).length := by
  obtain ⟨hdl, hcl⟩ := gcmLengthBlock_inj (hd x) (hc x) (hd x') (hc x')
    (by simpa [gcmHashInput] using h)
  simp [length_gcmHashInput, hdl, hcl]

-- 128-bit GCM (`ℓ = 2^32`, `|N| = 2^128`, `Q = 2^32`):
-- nonce-based bound is `2^(-96)`, randomized-nonce sharp bound is `< 2^(-64)`.
example {X : Type} [DecidableEq X] (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ 2 ^ 32)
    (A₁ : NonceForger X (BitString 128) (BitString 128))
    (A₂ : RandomNonceForger X (BitString 128) (BitString 128))
    (hq : ∀ s, (A₂.forge s).IsQueryBounded (2 ^ 32)) :
    Game.succProbability
      (nonceStrongGame (PMF.uniformOfFintype (BitString 128))
        (fun k x => ghashBits (BinaryField.equivBits (by norm_num)) k
          (gcmHashInput (d x) (c x))) A₁) ≤ (2 : ℝ≥0) ^ (-96 : ℤ) ∧
    Game.succProbability
      (randomNonceStrongGame (PMF.uniformOfFintype (BitString 128))
        (fun k x => ghashBits (BinaryField.equivBits (by norm_num)) k
          (gcmHashInput (d x) (c x))) A₂) < (2 : ℝ≥0) ^ (-64 : ℤ) := by
  have h1 := succWithin_nonceStrong_ghashBits (F := fun _ => BinaryField 128) (X := fun _ => X)
    (N := fun _ => BitString 128) (fun _ => 128) (fun _ => 2 ^ 32)
    (fun _ => BinaryField.equivBits (by norm_num)) (fun _ x => gcmHashInput (d x) (c x))
    (fun _ => gcmHashInput_injective d c hinj hd hc)
    (fun _ => gcmHashInput_length_eq_of_getLastD d c hd hc) (fun _ => hlen) 0 () (fun _ => A₁)
    trivial
  have h2 := succWithin_randomNonceStrong_ghashBits (F := fun _ => BinaryField 128)
    (X := fun _ => X) (N := fun _ => BitString 128) (fun _ => 128) (fun _ => 2 ^ 32)
    (fun _ => BinaryField.equivBits (by norm_num)) (fun _ x => gcmHashInput (d x) (c x))
    (fun _ => gcmHashInput_injective d c hinj hd hc)
    (fun _ => gcmHashInput_length_eq_of_getLastD d c hd hc) (fun _ => hlen) 0 (2 ^ 32)
    (fun _ => A₂) hq
  dsimp only [randomNonceSharpBound] at h1 h2
  rw [BitString.card, Nat.choose_two_right] at h2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  have hmax : max (((2 : ℝ≥0) ^ 32) / (2 : ℝ≥0) ^ 128) ((2 : ℝ≥0) ^ 128)⁻¹ =
      (2 : ℝ≥0) ^ 32 / (2 : ℝ≥0) ^ 128 := by
    rw [← one_div]
    exact max_eq_left (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have h1' : (2 : ℝ≥0) ^ 32 / (2 : ℝ≥0) ^ 128 = (2 : ℝ≥0) ^ (-96 : ℤ) := by norm_num
  rw [hmax, h1'] at h1
  rw [hmax] at h2
  norm_num at h2
  exact ⟨h1, h2.trans_lt (by norm_num)⟩

-- Zero-query randomized-nonce GCM boundary (`Q = 0`): `ℓ / 2^128` against any 0-query forger.
example {X : Type} [DecidableEq X] (d c : X → List Bool)
    (hinj : ∀ x x', d x = d x' → c x = c x' → x = x')
    (hd : ∀ x, (d x).length < 2 ^ 64) (hc : ∀ x, (c x).length < 2 ^ 64)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlen : ∀ x, (gcmHashInput (d x) (c x)).length ≤ ℓ)
    (A : RandomNonceForger X (BitString 128) (BitString 128))
    (hq : ∀ s, (A.forge s).IsQueryBounded 0) :
    Game.succProbability
      (randomNonceStrongGame (PMF.uniformOfFintype (BitString 128))
        (fun k x => ghashBits (BinaryField.equivBits (by norm_num)) k
          (gcmHashInput (d x) (c x))) A) ≤ (ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128 := by
  have h := succWithin_randomNonceStrong_ghashBits (F := fun _ => BinaryField 128)
    (X := fun _ => X) (N := fun _ => BitString 128) (fun _ => 128) (fun _ => ℓ)
    (fun _ => BinaryField.equivBits (by norm_num)) (fun _ x => gcmHashInput (d x) (c x))
    (fun _ => gcmHashInput_injective d c hinj hd hc)
    (fun _ => gcmHashInput_length_eq_of_getLastD d c hd hc) (fun _ => hlen) 0 0 (fun _ => A) hq
  dsimp only [randomNonceSharpBound] at h
  simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, zero_add, Nat.cast_pow,
    Nat.cast_ofNat] at h
  have hmax : max ((ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128) ((2 : ℝ≥0) ^ 128)⁻¹ =
      (ℓ : ℝ≥0) / (2 : ℝ≥0) ^ 128 := by
    refine max_eq_left ?_
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hℓ) (by positivity)
  rwa [hmax] at h

-- Poly1305-scale prime field `ZMod p` (`p = 2^130 - 5`, `ℓ = 2^20`, `Q = 2^30`):
-- `succWithin_oneTime_polyEvalHash` gives `< 2^(-109)` and
-- `succWithin_randomNonceStrong_polyEvalHash` with 128-bit nonces gives `< 2^(-68)`.
example {p : ℕ} [Fact (Nat.Prime p)] (hp : p = 2 ^ 130 - 5)
    (A₁ : OneTimeForger (PolynomialEvaluation.Message (ZMod p) (2 ^ 20)) (ZMod p))
    (A₂ : RandomNonceForger (PolynomialEvaluation.Message (ZMod p) (2 ^ 20)) (BitString 128)
      (ZMod p))
    (hq : ∀ s, (A₂.forge s).IsQueryBounded (2 ^ 30)) :
    Game.succProbability
      (oneTimeGame (PMF.uniformOfFintype (ZMod p))
        (PolynomialEvaluation.hash (fun d : Fin (2 ^ 20) => (d.val : ZMod p))) A₁) <
        (2 : ℝ≥0) ^ (-109 : ℤ) ∧
    Game.succProbability
      (randomNonceStrongGame (PMF.uniformOfFintype (ZMod p))
        (PolynomialEvaluation.hash (fun d : Fin (2 ^ 20) => (d.val : ZMod p))) A₂) <
        (2 : ℝ≥0) ^ (-68 : ℤ) := by
  have henc : Function.Injective (fun d : Fin (2 ^ 20) => (d.val : ZMod p)) := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    have ha : a.val < p := lt_trans a.isLt (by omega)
    have hb : b.val < p := lt_trans b.isLt (by omega)
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact Fin.ext hval
  have h1 := succWithin_oneTime_polyEvalHash (F := fun _ => ZMod p) (fun _ => 2 ^ 20)
    (fun _ d => (d.val : ZMod p)) (fun _ => henc) 0 () (fun _ => A₁) trivial
  have h2 := succWithin_randomNonceStrong_polyEvalHash (F := fun _ => ZMod p)
    (N := fun _ => BitString 128) (fun _ => 2 ^ 20)
    (fun _ d => (d.val : ZMod p)) (fun _ => henc) 0 (2 ^ 30) (fun _ => A₂) hq
  dsimp only at h1 h2
  rw [ZMod.card] at h1 h2
  have hlt1 : ((2 ^ 20 : ℕ) : ℝ≥0) / (p : ℝ≥0) < (2 : ℝ≥0) ^ (-109 : ℤ) := by
    rw [hp]
    norm_num
  have hlt2 : randomNonceSharpBound (Fintype.card (BitString 128)) p
      (((2 ^ 20 : ℕ) : ℝ≥0) / (p : ℝ≥0)) (2 ^ 30) < (2 : ℝ≥0) ^ (-68 : ℤ) := by
    rw [hp, BitString.card, randomNonceSharpBound, Nat.choose_two_right]
    have hmax : max (((2 ^ 20 : ℕ) : ℝ≥0) / ((2 ^ 130 - 5 : ℕ) : ℝ≥0))
        ((2 ^ 130 - 5 : ℕ) : ℝ≥0)⁻¹ =
        ((2 ^ 20 : ℕ) : ℝ≥0) / ((2 ^ 130 - 5 : ℕ) : ℝ≥0) :=
      max_eq_left (by rw [← one_div]; gcongr; norm_num)
    rw [hmax]
    norm_num
  exact ⟨h1.trans_lt hlt1, h2.trans_lt hlt2⟩

private theorem fact_prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
attribute [local instance] fact_prime17

-- Concrete parameter-free prime field instantiation (`ZMod 17`, `ℓ = 8`, `N = BitString 8`,
-- `Q = 4`): `oneTimeGame` is at most `8 / 17` and `randomNonceStrongGame` is at most
-- `4.choose 2 / 256 + 8 / 17`.
example (A₁ : OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 8) (ZMod 17))
    (A₂ : RandomNonceForger (PolynomialEvaluation.Message (ZMod 17) 8) (BitString 8) (ZMod 17))
    (hq : ∀ s, (A₂.forge s).IsQueryBounded 4) :
    Game.succProbability
      (oneTimeGame (PMF.uniformOfFintype (ZMod 17))
        (PolynomialEvaluation.hash (fun d : Fin 8 => (d.val : ZMod 17))) A₁) ≤
        (8 : ℝ≥0) / 17 ∧
    Game.succProbability
      (randomNonceStrongGame (PMF.uniformOfFintype (ZMod 17))
        (PolynomialEvaluation.hash (fun d : Fin 8 => (d.val : ZMod 17))) A₂) ≤
        ((4 : ℕ).choose 2 : ℝ≥0) / 256 + (8 : ℝ≥0) / 17 := by
  have henc : Function.Injective (fun d : Fin 8 => (d.val : ZMod 17)) := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    have ha : a.val < 17 := lt_trans a.isLt (by omega)
    have hb : b.val < 17 := lt_trans b.isLt (by omega)
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact Fin.ext hval
  have h1 := succWithin_oneTime_polyEvalHash (F := fun _ => ZMod 17) (fun _ => 8)
    (fun _ d => (d.val : ZMod 17)) (fun _ => henc) 0 () (fun _ => A₁) trivial
  have h2 := succWithin_randomNonceStrong_polyEvalHash (F := fun _ => ZMod 17)
    (N := fun _ => BitString 8) (fun _ => 8)
    (fun _ d => (d.val : ZMod 17)) (fun _ => henc) 0 4 (fun _ => A₂) hq
  dsimp only at h1 h2
  rw [ZMod.card] at h1 h2
  rw [BitString.card, randomNonceSharpBound] at h2
  norm_num at h1 h2
  have hmax : max ((8 : ℝ≥0) / 17) ((1 : ℝ≥0) / 17) = (8 : ℝ≥0) / 17 :=
    max_eq_left (by gcongr; norm_num)
  rw [hmax] at h2
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

-- Concrete masked-DUF `forgeExperiment` instantiation via
-- `succWithin_forgeExperiment_add_uniform_of_duf` on `PolynomialEvaluation.hash`.
example
    (A : Unit → ProbOracleComp
      (fun _ : PolynomialEvaluation.Message (ZMod 17) 2 => ZMod 17)
      (PolynomialEvaluation.Message (ZMod 17) 2 × ZMod 17)) :
    let H : ZMod 17 → PolynomialEvaluation.Message (ZMod 17) 2 → ZMod 17 :=
      PolynomialEvaluation.hash (fun d : Fin 2 => (d.val : ZMod 17))
    Game.succProbability
      (ProbComp.eval (forgeExperiment (((), ·) <$> ProbComp.uniform (ZMod 17 × ZMod 17))
        (Signer.ofSign (fun (key : ZMod 17 × ZMod 17) m => pure (H key.1 m + key.2))).oneTime
        (fun _ (key : ZMod 17 × ZMod 17) m t => decide (H key.1 m + key.2 = t))
        freshPair A)) ≤ (2 : ℝ≥0) / 17 := by
  have henc : Function.Injective (fun d : Fin 2 => (d.val : ZMod 17)) := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    have ha : a.val < 17 := lt_trans a.isLt (by omega)
    have hb : b.val < 17 := lt_trans b.isLt (by omega)
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact Fin.ext hval
  have hduf : IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 17))
      (PolynomialEvaluation.hash (fun d : Fin 2 => (d.val : ZMod 17)))
      (((2 : ℝ≥0) / 17 : ℝ≥0) : ℝ≥0∞) := by
    simpa [ZMod.card, ENNReal.coe_div] using PolynomialEvaluation.isDeltaUniversalHash_hash henc
  have _ : Nontrivial (PolynomialEvaluation.Message (ZMod 17) 2) :=
    ⟨⟨⟨[], by decide⟩, ⟨[0], by decide⟩, by simp⟩⟩
  exact succWithin_forgeExperiment_add_uniform_of_duf
    (K := fun _ => ZMod 17) (M := fun _ => PolynomialEvaluation.Message (ZMod 17) 2)
    (Y := fun _ => ZMod 17)
    (fun _ => PolynomialEvaluation.hash (fun d : Fin 2 => (d.val : ZMod 17)))
    (fun _ => hduf) 0 () (fun _ => A) trivial

/-! ### Section 5: Concrete MAC Refutations and `WithinRandomNonceQueries` Witness -/

-- Zero-query tightness (`1 / 256` on `BitString 8`): refutes any bound `< 1 / 256`.
private theorem not_succWithin_zeroQuery_byte :
    ¬ Game.SuccWithin
      (fun (F : ∀ _ : ℕ, PMF (BitString 8 × BitString 8)) k =>
        zeroQueryGame (PMF.uniformOfFintype (BitString 8)) (fun key m => key + m) (F k))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (257 : ℝ≥0)⁻¹) := by
  refine not_succWithin_zeroQueryGame_of_lt
    (K := fun _ => BitString 8) (M := fun _ => BitString 8) (Y := fun _ => BitString 8)
    (fun _ => PMF.uniformOfFintype (BitString 8)) (fun _ key m => key + m) (n := 0) ?_
  rw [BitString.card]
  norm_num

-- Non-trivial `#11067` 2-query `WithinRandomNonceQueries` witness over `ZMod 17` (`ℓ = 8`,
-- `N = BitString 8`), tight at `Q = 2` (cannot fit `Q = 1`), and plugged into
-- `succWithin_randomNonceStrong_polyEvalHash` (`≤ 2.choose 2 / 256 + 8 / 17`).
private noncomputable def sampleRandomNonceWitness :
    RandomNonceForger (PolynomialEvaluation.Message (ZMod 17) 8) (BitString 8) (ZMod 17) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let p₀ ← OracleComp.query
      (spec := fun _ : PolynomialEvaluation.Message (ZMod 17) 8 => BitString 8 × ZMod 17)
      ⟨[0], by decide⟩
    let p₁ ← OracleComp.query
      (spec := fun _ : PolynomialEvaluation.Message (ZMod 17) 8 => BitString 8 × ZMod 17)
      ⟨[1], by decide⟩
    return ((⟨[2], by decide⟩, p₀.1), p₀.2 + p₁.2)

private theorem withinRandomNonceQueries_sampleWitness :
    WithinRandomNonceQueries 0 2 (fun _ => sampleRandomNonceWitness) ∧
      ¬ WithinRandomNonceQueries 0 1 (fun _ => sampleRandomNonceWitness) := by
  refine ⟨fun _ => .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0, fun hq => ?_⟩
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hq ())).2 (0, 0)
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).1
  omega

example :
    Game.succProbability
      (randomNonceStrongGame (PMF.uniformOfFintype (ZMod 17))
        (PolynomialEvaluation.hash (fun d : Fin 8 => (d.val : ZMod 17)))
        sampleRandomNonceWitness) ≤ ((2 : ℕ).choose 2 : ℝ≥0) / 256 + (8 : ℝ≥0) / 17 := by
  have henc : Function.Injective (fun d : Fin 8 => (d.val : ZMod 17)) := by
    intro a b hab
    have hval := congrArg ZMod.val hab
    have ha : a.val < 17 := lt_trans a.isLt (by omega)
    have hb : b.val < 17 := lt_trans b.isLt (by omega)
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact Fin.ext hval
  have h := succWithin_randomNonceStrong_polyEvalHash (F := fun _ => ZMod 17)
    (N := fun _ => BitString 8) (fun _ => 8) (fun _ d => (d.val : ZMod 17)) (fun _ => henc)
    0 2 (fun _ => sampleRandomNonceWitness) withinRandomNonceQueries_sampleWitness.1
  dsimp only [randomNonceSharpBound] at h
  rw [ZMod.card, BitString.card] at h
  norm_num at h
  have hmax : max ((8 : ℝ≥0) / 17) ((1 : ℝ≥0) / 17) = (8 : ℝ≥0) / 17 :=
    max_eq_left (by gcongr; norm_num)
  rw [hmax] at h
  norm_num at h ⊢
  exact h

-- Constant-difference nonce MAC over `ZMod 17` (`hash k m := k + m`): `m₀ = 0, m₁ = 1` gives
-- difference `1`, refuting `nonceFnHandler` `Game.SuccWithin` for every bound `< 1`.
private theorem not_succWithin_zmod17_shiftHash :
    ¬ Game.SuccWithin
      (fun (F : ∀ _ : ℕ, NonceForger (ZMod 17) (ZMod 17) (ZMod 17)) k =>
        (PMF.uniformOfFintype (ZMod 17)).bind fun key =>
          (PMF.uniformOfFintype (ZMod 17 → ZMod 17)).bind fun rf => ((F k).coins).bind fun s =>
            ((OracleComp.interpret (nonceFnHandler (fun k m => k + m) key rf)
              ((F k).forge s)).run []).bind fun res =>
                PMF.pure (checkNonceSUF (fun k m => k + m) key rf res.2 res.1))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (16 : ℝ≥0) / 17) :=
  not_succWithin_nonceFn_of_constDiff (K := fun _ => ZMod 17) (M := fun _ => ZMod 17)
    (N := fun _ => ZMod 17) (Y := fun _ => ZMod 17)
    (fun _ => PMF.uniformOfFintype (ZMod 17)) (fun _ => PMF.uniformOfFintype (ZMod 17 → ZMod 17))
    (fun _ k m => k + m) (n := 0) (0 : ZMod 17) (1 : ZMod 17) (by decide) (0 : ZMod 17)
    (1 : ZMod 17) (fun k => by ring) (by norm_num)

-- Raw unpadded GHASH over `ZMod 17` (`ℓ = 2`): `[]` vs `[0]` collides under every key (`< 1`
-- refuted).
private theorem not_succWithin_rawGhash_zmod17 :
    ¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger {z : List (ZMod 17) // z.length ≤ 2} (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (fun key (z : {z : List (ZMod 17) // z.length ≤ 2}) => ghash key z.val) (A k))
      (fun _ (_ : Unit) _ => True)
      (fun _ _ => (2 : ℝ≥0) / 17) :=
  not_succWithin_oneTime_ghash_raw (F := fun _ => ZMod 17) (fun _ => 2) (n := 0) (by omega)
    (by norm_num)

-- Broken polynomial layouts over `ZMod 17` (`ℓ = 4`, `e 1 = 0`) refute `< 1` for
-- `constantTermHash`, `fixedTopHash`, and `ascendingHash`.
private def brokenLenCode : Fin 4 → ZMod 17
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3

private theorem not_succWithin_polyLayouts_zmod17 :
    (¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 4) (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (PolynomialEvaluation.constantTermHash brokenLenCode) (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0) / 17)) ∧
    (¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 4) (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (PolynomialEvaluation.fixedTopHash brokenLenCode) (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0) / 17)) ∧
    (¬ Game.SuccWithin
      (fun (A : ∀ _ : ℕ, OneTimeForger (PolynomialEvaluation.Message (ZMod 17) 4) (ZMod 17)) k =>
        oneTimeGame (PMF.uniformOfFintype (ZMod 17))
          (PolynomialEvaluation.ascendingHash brokenLenCode) (A k))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (4 : ℝ≥0) / 17)) :=
  ⟨not_succWithin_oneTime_constantTermHash (F := fun _ => ZMod 17) (fun _ => 4) (fun _ => by omega)
      (fun _ => brokenLenCode) (n := 0) (by omega) (by norm_num),
   not_succWithin_oneTime_fixedTopHash_zeroLen (F := fun _ => ZMod 17) (fun _ => 4)
      (fun _ => by omega) (fun _ => brokenLenCode) (n := 0) (by omega) rfl (by norm_num),
   not_succWithin_oneTime_ascendingHash_zeroLen (F := fun _ => ZMod 17) (fun _ => 4)
      (fun _ => by omega) (fun _ => brokenLenCode) (n := 0) (by omega) rfl (by norm_num)⟩

/-! ### Section 6: Unconditional Growing-Family Asymptotic Recoveries (`ghashBits` & `PolyEval`) -/

-- Bertrand primes `2 ^ (n + 1) < p n ≤ 2 ^ (n + 2)` giving unconditional prime-field family
-- `ZMod (p n)` for growing-family polynomial evaluation MAC security.
private noncomputable def bertrandPrime (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (2 ^ (n + 1)) (pow_ne_zero _ two_ne_zero))

private theorem bertrandPrime_lt (n : ℕ) : 2 ^ (n + 1) < bertrandPrime n :=
  (Classical.choose_spec
    (Nat.exists_prime_lt_and_le_two_mul (2 ^ (n + 1)) (pow_ne_zero _ two_ne_zero))).2.1

private theorem bertrandPrime_prime (n : ℕ) : (bertrandPrime n).Prime :=
  (Classical.choose_spec
    (Nat.exists_prime_lt_and_le_two_mul (2 ^ (n + 1)) (pow_ne_zero _ two_ne_zero))).1

private theorem fact_bertrandPrime (n : ℕ) : Fact (bertrandPrime n).Prime :=
  ⟨bertrandPrime_prime n⟩
attribute [local instance] fact_bertrandPrime

private noncomputable def bertrandLenCode (n : ℕ) (d : Fin (n + 1)) : ZMod (bertrandPrime n) :=
  (d.val : ZMod (bertrandPrime n))

private theorem bertrandLenCode_injective (n : ℕ) :
    Function.Injective (bertrandLenCode n) := by
  intro a b hab
  have ha : a.val < bertrandPrime n :=
    lt_trans a.isLt (lt_of_le_of_lt (Nat.le_of_lt Nat.lt_two_pow_self) (bertrandPrime_lt n))
  have hb : b.val < bertrandPrime n :=
    lt_trans b.isLt (lt_of_le_of_lt (Nat.le_of_lt Nat.lt_two_pow_self) (bertrandPrime_lt n))
  have hval := congrArg ZMod.val hab
  simp only [bertrandLenCode, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  exact Fin.ext hval

-- Unconditional growing-family asymptotic recovery for randomized-nonce polynomial evaluation MAC
-- over `ZMod (bertrandPrime n)` with `(2 * n + 2)`-bit random nonces (`ℓ n = n + 1`).
example :
    Game.Indistinguishable
      (fun (A : ∀ k, RandomNonceForger
          (PolynomialEvaluation.Message (ZMod (bertrandPrime k)) (k + 1))
          (BitString (2 * k + 2)) (ZMod (bertrandPrime k))) n =>
        randomNonceStrongGame (PMF.uniformOfFintype (ZMod (bertrandPrime n)))
          (PolynomialEvaluation.hash (bertrandLenCode n)) (A n))
      (fun _ _ => PMF.pure false)
      (fun A => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, WithinRandomNonceQueries n (Q n) A) := by
  have hN : Negligible fun n => (Fintype.card (BitString (2 * n + 2)) : ℝ≥0)⁻¹ := by
    refine negligible_of_le negligible_inv_two_pow fun n => ?_
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hF : Negligible fun n => (Fintype.card (ZMod (bertrandPrime n)) : ℝ≥0)⁻¹ := by
    refine negligible_of_le negligible_inv_two_pow fun n => ?_
    rw [ZMod.card]
    have hle : (2 ^ n : ℝ≥0) ≤ bertrandPrime n := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        (le_of_lt (bertrandPrime_lt n))
    exact inv_anti₀ (by positivity) hle
  exact indistinguishable_randomNonceStrong_polyEvalHash_of_negligible
    (F := fun n => ZMod (bertrandPrime n)) (N := fun n => BitString (2 * n + 2))
    (fun n => n + 1) (PolynomiallyBounded.id.add (.const 1))
    bertrandLenCode bertrandLenCode_injective hN hF

-- Unconditional growing-family asymptotic recovery for nonce-based `ghashBits` over
-- `BinaryField (n + 8)` on fixed-length `(n + 1)`-block inputs (`w n = n + 8`, `ℓ n = n + 1`).
example :
    Game.Indistinguishable
      (fun (A : ∀ k, NonceForger {z : List (BitString (k + 8)) // z.length = k + 1}
        (BitString (k + 8)) (BitString (k + 8))) n =>
        nonceStrongGame (PMF.uniformOfFintype (BitString (n + 8)))
          (fun key x => ghashBits (BinaryField.equivBits (by omega)) key x.val) (A n))
      (fun _ _ => PMF.pure false)
      (fun _ => True) := by
  refine indistinguishable_nonceStrong_ghashBits_of_negligible
    (F := fun n => BinaryField (n + 8))
    (X := fun n => {z : List (BitString (n + 8)) // z.length = n + 1})
    (N := fun n => BitString (n + 8))
    (fun n => n + 8) (fun n => n + 1) (PolynomiallyBounded.id.add (.const 1))
    ?_ (fun n => BinaryField.equivBits (by omega)) (fun _ x => x.val)
    (fun _ => Subtype.val_injective)
    (fun _ x x' _ => x.property.trans x'.property.symm)
    (fun _ x => x.property.le)
  refine negligible_of_le negligible_inv_two_pow fun n => ?_
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end CslibFrontierTests.Crypto.ConcreteFoKemCarterWegman
