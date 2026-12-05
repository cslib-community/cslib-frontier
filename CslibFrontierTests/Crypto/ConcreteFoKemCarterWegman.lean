/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Concrete
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Concrete
import CslibFrontier.Crypto.Protocols.MAC.PolyEvalConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-!
# Checked tests for concrete FO KEM, Carter–Wegman, Polynomial-Evaluation, and GHASH MACs

Exercises:
1. 128-bit concrete numerical parameters and boundary checks for `foNotBotBound`, `foBotBound`,
   `foNotBotOwBound`, `foBotOwBound`, and `saltedCorrBound`.
2. Concrete non-vacuity refutations (`¬ Game.IndistinguishableWithin`) of `SpreadNecessity`
   (`byteIdPKE` on `BitString 8`) and `NoCheck` (`nibbleBitPKE` on `Fin 4 → Bool`, `BitString 8`
   keys).
3. Unconditional growing-family concrete `FO^⊥` and salted-FO `CORR` instantiations via
   `rareFailPKE`, plus an abstract `WordPKE` conditional reduction helper (`FO^⊥`) test
   explicitly separating instantiated and assumed premises.
4. 128-bit concrete bounds for GCM/GHASH (`ℓ = 2 ^ 32`, `|N| = 2 ^ 128`, `Q = 2 ^ 32`, plus
   `Q = 0` boundary), Poly1305-scale prime field (`|F| = 2 ^ 130 - 5`, `ℓ = 2 ^ 20`) and
   concrete `ZMod 257` `PolynomialEvaluation.hash` instantiations via
   `succWithin_oneTime_polyEvalHash` and `succWithin_randomNonceStrong_polyEvalHash`, and
   `linearHashRandomMAC` / `linearHashNonceMAC` (`n = 128`, `Q = 2 ^ 40`, `εPrf = 2 ^ (-128)`).
5. Concrete MAC refutations (`¬ Game.SuccWithin`) for zero-query guessing (`BitString 8`),
   zero-entropy singleton nonce collisions (`Q = 2`), constant-difference nonce forgery over
   `ZMod 17`, unpadded raw GHASH over `ZMod 17`, and `constantTermHash` / `fixedTopHash` /
   `ascendingHash` broken length encodings over `ZMod 17`.
6. Unconditional growing-family asymptotic recovery instantiations for `ghashBits` (over
   `BinaryField (n + 8)`) and `PolynomialEvaluation.hash` (over Bertrand primes `p n > 2 ^ (n+1)`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFoKemCarterWegman

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal NNReal

/-! ### Section 1: Concrete 128-Bit FO KEM Bounds and Boundary Checks -/

-- 128-bit parameters with `|M| = 2^256`, `qG = qH = 2^40`, `qD = 2^30`, `δ = 2^(-140)`, `γ = 160`,
-- and `εCpa = 2^(-128)`: `foNotBotBound < 2^(-97)` and `foBotBound < 2^(-97)`.
example :
    foNotBotBound (2 ^ 256) ((2 : ℝ≥0) ^ (-140 : ℤ)) ((2 : ℝ≥0) ^ (-128 : ℤ))
      (2 ^ 40) (2 ^ 40) < (2 : ℝ≥0) ^ (-97 : ℤ) := by
  unfold foNotBotBound
  norm_num

example :
    foBotBound (2 ^ 256) ((2 : ℝ≥0) ^ (-140 : ℤ)) 160 ((2 : ℝ≥0) ^ (-128 : ℤ))
      (2 ^ 40) (2 ^ 40) (2 ^ 30) < (2 : ℝ≥0) ^ (-97 : ℤ) := by
  rw [foBotBound, ← NNReal.coe_lt_coe]
  push_cast
  have hrpow : (2 : ℝ) ^ (-(160 : ℝ)) = (2 : ℝ) ^ (-160 : ℤ) := by norm_num
  rw [hrpow]
  norm_num

-- Higher correctness/spread margin (`δ = 2^(-170)`, `γ = 200`) gives `< 2^(-126)` overall.
example :
    foBotBound (2 ^ 256) ((2 : ℝ≥0) ^ (-170 : ℤ)) 200 ((2 : ℝ≥0) ^ (-128 : ℤ))
      (2 ^ 40) (2 ^ 40) (2 ^ 30) < (2 : ℝ≥0) ^ (-126 : ℤ) := by
  rw [foBotBound, ← NNReal.coe_lt_coe]
  push_cast
  have hrpow : (2 : ℝ) ^ (-(200 : ℝ)) = (2 : ℝ) ^ (-200 : ℤ) := by norm_num
  rw [hrpow]
  norm_num

-- Salted FO `CORR` hop (`(qRO + qD) * δ`) at `qRO = 2^40, qD = 2^30, δ = 2^(-140)` is `< 2^(-99)`.
example :
    saltedCorrBound ((2 : ℝ≥0) ^ (-140 : ℤ)) (2 ^ 40) (2 ^ 30) < (2 : ℝ≥0) ^ (-99 : ℤ) := by
  unfold saltedCorrBound
  norm_num

-- Zero-query boundary (`qG = qH = qD = 0`, `δ = 0`) simplifies every FO error surface to `2 * ε`.
example (εCpa : ℝ≥0) :
    foNotBotBound (2 ^ 256) 0 εCpa 0 0 = 2 * εCpa ∧
    foNotBotOwBound (2 ^ 256) 0 εCpa 0 0 = 2 * εCpa ∧
    foBotBound (2 ^ 256) 0 160 εCpa 0 0 0 = 2 * εCpa ∧
    foBotOwBound 0 160 εCpa 0 0 0 = 2 * εCpa := by
  simp [foNotBotBound, foNotBotOwBound, foBotBound, foBotOwBound]

/-! ### Section 2: Concrete FO Non-Vacuity Refutations (`SpreadNecessity` and `NoCheck`) -/

private noncomputable def byteIdPKE :
    ExplicitCoinPKE Unit Unit (BitString 8) Unit (BitString 8) where
  keyGen := pure ((), ())
  sampleCoins := pure ()
  encDet _ m _ := m
  dec _ c := some c

-- Without `γ`-spreadness, `probeDecapsAdv` at `(0, 0, 1)` refutes any bound `< 255 / 256`.
theorem not_indistinguishableWithin_byteId_unspread (b : Bool) :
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
theorem not_indistinguishableWithin_nibble_noCheck :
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

/-! ### Section 3: Unconditional Growing-Family FO Instantiations & Word FO Conditional Transfer -/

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
        ∀ n, (A n).QueryBounded (qRO n) (qD n)) :=
  indistinguishable_salted_realHandler_simHandler_of_negligible
    (PK := fun _ => Unit) (SK := fun _ => Unit) (M := BitString) (R := BitString)
    (CT := fun k => BitString k × BitString k) (JointPrefix := fun _ => Unit)
    (Salt := fun _ => Unit) (RejectPrefix := fun _ => Unit) (Sigma := fun _ => Unit)
    (K := fun _ => Unit) rareFailSaltedScheme (fun _ _ => pure (⟨(0, 0), ()⟩, ()))
    rareFailPKE_deltaCorrect negligible_inv_two_pow

-- Word-level `WordPKE` `FO^⊥` conditional reduction helper and schedule extraction over an
-- abstract non-leaking `P : WordPKE` (`ctLen := P.ctLen` covers all `P.CiphertextFits`
-- challenge ciphertexts; `pkLen` and `stateLen` cap generated public keys and saved `(pk, m₁)`
-- states).
-- * Instantiated: the `FO^⊥` concrete reduction step helper
--   `WordPKE.indistinguishableWithin_romIndCcaBotGameWord_of_reduction_le` and schedule extractor
--   `WordPKE.IsEfficient.exists_withinWordFOBotReduction` at ciphertext cap `P.ctLen`.
-- * Assumed: PKE component efficiency `hP`, `hfit`, `hδ`, `hγ`, `keyLen` polynomial time,
--   IND-CPA bound `hcpa` over `WithinWordCPATimeUpTo pkLen stateLen P.ctLen`, and adversary `hA`.
example {P : WordPKE} (hP : P.IsEfficient) (hfit : P.CiphertextFits)
    {keyLen pkLen stateLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpk : PolynomiallyBounded pkLen) (hstate : PolynomiallyBounded stateLen)
    (hct : PolynomiallyBounded P.ctLen)
    {δ : ℕ → ℝ≥0} {γ : ℕ → ℝ} (hδ : P.DeltaCorrect δ) (hγ : P.GammaSpread γ)
    {εCpa : ℕ → WordPKE.WordCPATime → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun B n =>
        ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt B false n))
      (fun B n =>
        ProbComp.eval (Encryption.gameOn P.IsMessagePair P.keyGen P.encrypt B true n))
      (WordPKE.WithinWordCPATimeUpTo pkLen stateLen P.ctLen) εCpa)
    {A : ℕ → List Bool → WordOracleComp CCAOp Bool} (hA : IsOraclePPT encBool A) :
    (Game.IndistinguishableWithin
      (fun A' n => ProbComp.eval (P.romIndCcaBotGameWord keyLen A' false n))
      (fun A' n => ProbComp.eval (P.romIndCcaBotGameWord keyLen A' true n))
      (WordPKE.WithinWordFOBotReduction P keyLen pkLen stateLen P.ctLen)
      (fun n b =>
        foBotBound (2 ^ P.msgLen n) (δ n) (γ n) (εCpa n b.toCPATime)
          b.queries b.queries b.queries)) ∧
    (∃ T₁ T₂ q : ℕ → ℕ, PolynomiallyBounded T₁ ∧ PolynomiallyBounded T₂ ∧
      PolynomiallyBounded q ∧
      ∀ n, WordPKE.WithinWordFOBotReduction P keyLen pkLen stateLen P.ctLen n
        ⟨T₁ n, T₂ n, q n⟩ A) :=
  ⟨WordPKE.indistinguishableWithin_romIndCcaBotGameWord_of_reduction_le P keyLen hδ hγ hcpa,
   hP.exists_withinWordFOBotReduction hkeyLen hfit hpk hstate hct hA⟩

/-! ### Section 4: Concrete 128-Bit GCM, Poly1305, and Linear-Hash Carter–Wegman Bounds -/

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
  have h1 := succWithin_nonceStrong_ghashBits_gcmHashInput (F := BinaryField 128)
    (N := BitString 128) (ℓ := 2 ^ 32) (by norm_num) (BinaryField.equivBits (by norm_num))
    d c hinj hd hc hlen 0 () A₁ trivial
  have h2 := succWithin_randomNonceStrong_ghashBits_gcmHashInput (F := BinaryField 128)
    (N := BitString 128) (ℓ := 2 ^ 32) (by norm_num) (BinaryField.equivBits (by norm_num))
    d c hinj hd hc hlen 0 (2 ^ 32) A₂ hq
  have hcard : Fintype.card (BitString 128) = 2 ^ 128 := BitString.card
  have hlt2 : ((2 ^ 32).choose 2 : ℝ≥0) / (Fintype.card (BitString 128) : ℝ≥0) +
      ((2 ^ 32 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 128 < (2 : ℝ≥0) ^ (-64 : ℤ) := by
    rw [hcard, Nat.choose_two_right]
    norm_num
  refine ⟨h1.trans_eq ?_, h2.trans_lt hlt2⟩
  norm_num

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
  simpa only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, zero_add] using
    succWithin_randomNonceStrong_ghashBits_gcmHashInput (F := BinaryField 128)
      (N := BitString 128) hℓ (BinaryField.equivBits (by norm_num)) d c hinj hd hc hlen 0 0 A hq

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

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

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

-- 128-bit `linearHashRandomMAC` and `linearHashNonceMAC` bounds at `Q = 2^40, εPrf = 2^(-128)`:
example :
    carterWegmanRandomBound 128 (2 ^ 40) ((2 : ℝ≥0) ^ (-128 : ℤ)) ((2 : ℝ≥0) ^ (-128 : ℤ)) <
      (2 : ℝ≥0) ^ (-48 : ℤ) ∧
    carterWegmanNonceBound 128 ((2 : ℝ≥0) ^ (-128 : ℤ)) ((2 : ℝ≥0) ^ (-128 : ℤ)) <
      (2 : ℝ≥0) ^ (-126 : ℤ) := by
  unfold carterWegmanRandomBound carterWegmanNonceBound
  norm_num

private theorem msgLen_add8_polyTime :
    ComputableInPolyTime (fun n : ℕ => n + 8) encUnary encUnary := by fun_prop

-- Conditional reduction step helper instantiation for `linearHashRandomMAC` and
-- `linearHashNonceMAC` at `msgLen n := n + 8`.
example {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2) (encProd encBits encBits) encBits)
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((linearHashRandomMAC (fun n => n + 8) family
          msgLen_add8_polyTime hfamily).sufCmaGame adversary n))
      (WithinRandomNonceMACReduction (fun n => n + 8)
        (fun k => BitString.sampleList (k * (k + 8))) BitString.LinearHash.wordHash)
      (fun n b =>
        carterWegmanRandomBound n b.signQueries (((2 : ℝ≥0) ^ n)⁻¹)
          (εPrf n (b.prfTime, b.prfQueries))) ∧
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((linearHashNonceMAC (fun n => n + 8) family
          msgLen_add8_polyTime hfamily).sufCmaGame adversary n))
      (WithinNonceMACReduction (fun n => n + 8) (fun k => BitString.sampleList (k * (k + 8)))
        BitString.LinearHash.wordHash)
      (fun n b =>
        carterWegmanNonceBound n (((2 : ℝ≥0) ^ n)⁻¹) (εPrf n (b.prfTime, b.prfQueries))) :=
  ⟨succWithin_linearHashRandomMAC_sufCma_of_reduction_le msgLen_add8_polyTime hfamily hprf,
   succWithin_linearHashNonceMAC_sufCma_of_reduction_le msgLen_add8_polyTime hfamily hprf⟩

/-! ### Section 5: Concrete MAC Refutations (`¬ Game.SuccWithin`) -/

-- Zero-query tightness (`1 / 256` on `BitString 8`): refutes any bound `< 1 / 256`.
theorem not_succWithin_zeroQuery_byte :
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

-- Zero-entropy singleton nonce space (`Unit`): `Q = 2` draws collide with probability `1`,
-- refuting any bound `< 1`.
theorem not_succWithin_singleton_nonceCollision :
    ¬ Game.SuccWithin
      (fun (prog : ℕ → ProbComp (List Unit)) k =>
        (ProbComp.eval (prog k)).map fun nonces => !decide nonces.Nodup)
      (fun _ Q prog => ∀ k, ∀ nonces ∈ (ProbComp.eval (prog k)).support, nonces.length = Q)
      (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_nonceCollision_singleton (n := 0) (by norm_num)

-- Constant-difference nonce MAC over `ZMod 17` (`hash k m := k + m`): `m₀ = 0, m₁ = 1` gives
-- difference `1`, refuting `nonceFnHandler` `Game.SuccWithin` for every bound `< 1`.
theorem not_succWithin_zmod17_shiftHash :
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
theorem not_succWithin_rawGhash_zmod17 :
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

theorem not_succWithin_polyLayouts_zmod17 :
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

private local instance (n : ℕ) : Fact (bertrandPrime n).Prime := ⟨bertrandPrime_prime n⟩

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
