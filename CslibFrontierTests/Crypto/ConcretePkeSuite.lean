/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CramerShoup.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete tests for finite-control PKE transfers and Cramer–Shoup reduction steps

Standalone private regression suite (`-- upstream: local-only (tests)`, zero public imports, zero
exported declarations) exercising:

* Ciphertext-reading two-stage adversaries `gmFirstBitAdv`, `paillierFirstBitAdv`, and
  `csFirstBitAdv` whose guessing stage inspects `ct.getD 0 false`, satisfying `WithinStageControl`,
  `WithinStageControlUpTo` with distinct `(choose, guess)` budgets, and a checked
  `WithinCramerShoupControlResources` witness (`q1 = 0`, `q2 = 0`, polynomially bounded `ddh` and
  `collision` profiles via `isPPT_cramerShoupMsgToDDHDistinguisher`,
  `isPPTOn_cramerShoupMsgToCollisionFinder`, and `exists_withinControlProfile_of_isPPTOn`).
* Generator/group-order scaling checks on `gmScaleGen` (matching `(127, 131)` through `n = 6`),
  `paillierScaleGen` (matching the 7-bit balanced pair `(113, 127)` through `n = 7`), and
  `schnorrScaleDesc` (matching `(359, 179)` through `n = 8` and `≥ 2 ^ n` thereafter), plus their
  concrete `< 1` statistical tails (`3 / 16`, `5 / 64`, `2 / 179 + 29 / 128`).
* Abstract-`{ε}` finite-control `< 1` regime evaluations (`≤ 7 / 16 < 1`, `≤ 21 / 64 < 1`, and
  `≤ 1 / 4 + 2 / 179 + 29 / 128 < 1` for `n ≥ n₀`) over abstract setups/generators and
  polynomially negligible `{ε}`, covering both `ControlProfile` and input-covering
  `StageControlBudgets` transfers (`indcpaControlWithin_textbookGoldwasserMicali`,
  `indcpaControlWithin_upTo_textbookGoldwasserMicali`, `indcpaControlWithin_paillier`,
  `indcpaControlWithin_upTo_paillier`, `indcca2ControlWithin_cramerShoup_of_reduction_le`, and
  `indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le`).
* Finite-control `#5285` non-vacuity: zero-state rejections across `ComputesInControlTimeOn`,
  `WithinQRControl`, `WithinDCRControl`, `WithinDDHControl`, `WithinCollisionControl`, and
  `WithinStageControl`, plus concrete refutation of `WithinQRControl` security at `1 / 2` on a fixed
  modulus via `factorToQR` and `Game.IndistinguishableWithin.not_of_lt`.
* Asymptotic recovery smoke checks (`indcpa_textbookGoldwasserMicali_of_controlWithin`,
  `quadraticResiduosityHard_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`,
  `dcr_of_controlWithin`, `ddh_of_controlWithin`, `collisionResistantForOn_of_controlWithin`)
  against abstract polynomially negligible `{ε}`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePkeSuite

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared numeric and modulus-scaling fixtures -/

private theorem size_eq_seven {m : ℕ} (h₁ : 2 ^ 6 ≤ m) (h₂ : m < 2 ^ 7) : m.size = 7 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

private theorem eventually_le_one_div_of_negligible {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    {k : ℕ} (hk : 0 < k) : ∃ N : ℕ, ∀ n ≥ N, ε n ≤ 1 / (k : ℝ≥0) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hε.eventually_le_inv_polynomial (.const k) fun _ => hk)
  refine ⟨N, fun n hn => NNReal.coe_le_coe.mp ?_⟩
  simpa using hN n hn

/-- Explicit odd prime pair `(127, 131)` with bit lengths `7` and `8`. -/
private def d127 : ModulusDesc where
  p := 127
  q := 131
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by norm_num
  two_lt_p := by norm_num
  two_lt_q := by norm_num

/-- Unconditional large odd prime pair with `k ≤ p.size` and `k ≤ q.size`. -/
private noncomputable def bigGmModulus (k : ℕ) : ModulusDesc :=
  let p := Classical.choose (Nat.exists_infinite_primes (max 3 (2 ^ k)))
  let hp := Classical.choose_spec (Nat.exists_infinite_primes (max 3 (2 ^ k)))
  let q := Classical.choose (Nat.exists_infinite_primes (p + 1))
  let hq := Classical.choose_spec (Nat.exists_infinite_primes (p + 1))
  { p := p
    q := q
    prime_p := hp.2
    prime_q := hq.2
    ne_pq := by have := hq.1; omega
    two_lt_p := by have := hp.1; omega
    two_lt_q := by have := hp.1; have := hq.1; omega }

/-- Scaling modulus generator matching `(127, 131)` through `n = 6` and growing thereafter. -/
private noncomputable def gmScaleGen (k : ℕ) : ProbComp ModulusDesc :=
  if k ≤ 6 then pure d127 else pure (bigGmModulus k)

private theorem gmScaleGen_size (k : ℕ) :
    ∀ d ∈ (ProbComp.eval (gmScaleGen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size := by
  intro d hd
  by_cases hk : k ≤ 6
  · simp only [gmScaleGen, hk, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    refine ⟨le_trans hk (Nat.lt_size.mpr (by dsimp [d127]; norm_num)).le,
      le_trans hk (Nat.lt_size.mpr (by dsimp [d127]; norm_num)).le⟩
  · simp only [gmScaleGen, hk, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    dsimp only [bigGmModulus]
    have hp := (Classical.choose_spec (Nat.exists_infinite_primes (max 3 (2 ^ k)))).1
    have hq := (Classical.choose_spec
      (Nat.exists_infinite_primes
        (Classical.choose (Nat.exists_infinite_primes (max 3 (2 ^ k))) + 1))).1
    exact ⟨(Nat.lt_size.mpr (le_trans (le_max_right 3 (2 ^ k)) hp)).le,
      (Nat.lt_size.mpr (le_trans (le_max_right 3 (2 ^ k)) (by omega))).le⟩

/-- Valid 7-bit balanced prime pair `(113, 127)` for Paillier checks. -/
private def d113_127 : BalancedModulus.Desc :=
  ⟨(113, 127), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (size_eq_seven (by norm_num) (by norm_num)).trans
      (size_eq_seven (by norm_num) (by norm_num)).symm⟩⟩

private theorem d113_127_size : d113_127.p.size = 7 ∧ d113_127.q.size = 7 :=
  ⟨size_eq_seven (by dsimp [d113_127]; norm_num) (by dsimp [d113_127]; norm_num),
    size_eq_seven (by dsimp [d113_127]; norm_num) (by dsimp [d113_127]; norm_num)⟩

/-- Scaling balanced-modulus generator matching `d113_127` through `n = 7` and delegating larger
parameters to `bigGen`. -/
private def paillierScaleGen (bigGen : ℕ → ProbComp BalancedModulus.Desc) (k : ℕ) :
    ProbComp BalancedModulus.Desc :=
  if k ≤ 7 then pure d113_127 else bigGen k

private theorem paillierScaleGen_size {bigGen : ℕ → ProbComp BalancedModulus.Desc}
    (hbig : ∀ k > 7, ∀ d ∈ (ProbComp.eval (bigGen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size)
    (k : ℕ) :
    ∀ d ∈ (ProbComp.eval (paillierScaleGen bigGen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size := by
  intro d hd
  by_cases hk : k ≤ 7
  · simp only [paillierScaleGen, hk, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨hk.trans d113_127_size.1.le, hk.trans d113_127_size.2.le⟩
  · simp only [paillierScaleGen, hk, ↓reduceIte] at hd
    exact hbig k (by omega) d hd

/-- Schnorr subgroup of prime order `179` in `(ZMod 359)ˣ`, generated by `2`. -/
private def d359 : schnorrGroups.Desc :=
  ⟨(359, 179, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩⟩

/-- Scaling Schnorr group family matching `d359` through `n = 8` and `bigD` thereafter. -/
private def schnorrScaleDesc (bigD : ℕ → schnorrGroups.Desc) (k : ℕ) : schnorrGroups.Desc :=
  if k ≤ 8 then d359 else bigD k

/-- Order lower bound for `schnorrScaleDesc`: `179` through `n = 8` and `2 ^ k` thereafter. -/
private def schnorrScaleOrder (k : ℕ) : ℕ :=
  if k ≤ 8 then 179 else 2 ^ k

private theorem schnorrScaleOrder_pos (k : ℕ) : 0 < schnorrScaleOrder k := by
  by_cases hk : k ≤ 8 <;> simp [schnorrScaleOrder, hk]

private theorem schnorrScaleOrder_ge_179 (k : ℕ) : 179 ≤ schnorrScaleOrder k := by
  by_cases hk : k ≤ 8
  · simp [schnorrScaleOrder, hk]
  · have hpow : 179 ≤ 2 ^ k := by
      calc 179 ≤ 2 ^ 9 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
    simpa [schnorrScaleOrder, hk] using hpow

private theorem schnorrScaleOrder_le {bigD : ℕ → schnorrGroups.Desc}
    (hbig : ∀ k > 8, 2 ^ k ≤ schnorrGroups.order (bigD k)) (k : ℕ) :
    schnorrScaleOrder k ≤ schnorrGroups.order (schnorrScaleDesc bigD k) := by
  by_cases hk : k ≤ 8
  · simp [schnorrScaleOrder, schnorrScaleDesc, hk, d359, schnorrGroups]
  · simp only [schnorrScaleOrder, schnorrScaleDesc, hk, ↓reduceIte]
    exact hbig k (by omega)

/-! ### Ciphertext-reading two-stage callers with distinct `(choose, guess)` budgets -/

/-- Canonical ciphertext-first-bit adversary emitting fixed distinct challenge messages `(m₀, m₁)`
and outputting `ct.getD 0 false` in `guess`. -/
private def firstBitAdv {Msg : Type} (m₀ m₁ : Msg) : Encryption.AdversaryOf Msg where
  choose _ _ := pure ((m₀, m₁), [])
  guess _ _ ct := pure (ct.getD 0 false)

private abbrev gmFirstBitAdv : Encryption.Adversary :=
  firstBitAdv false true

private abbrev paillierFirstBitAdv : Encryption.AdversaryOf ℕ :=
  firstBitAdv 0 1

private theorem firstBitAdv_ct_sensitive :
    gmFirstBitAdv.guess 0 [] [true] = pure true ∧
      gmFirstBitAdv.guess 0 [] [false] = pure false ∧
      paillierFirstBitAdv.guess 0 [] [true] = pure true ∧
      paillierFirstBitAdv.guess 0 [] [false] = pure false :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem firstBitAdv_stageControl {Msg : Type} (encMsg : Msg ↪ List Bool) (m₀ m₁ : Msg) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      B.choose.tapes ≠ B.guess.tapes ∧ B.choose.states ≠ B.guess.states ∧
      (∀ n, Encryption.WithinStageControl encMsg n B (firstBitAdv m₀ m₁)) ∧
      ∀ (c d : ℕ) {maxLen : ℕ → ℕ}, PolynomiallyBounded maxLen →
        ∃ (makeBudget : ℕ → Encryption.StageControlBudgets),
          (∀ n, (makeBudget n).choose.tapes ≠ (makeBudget n).guess.tapes ∧
            (makeBudget n).choose.states ≠ (makeBudget n).guess.states ∧
            (makeBudget n).choose.tapes = (makeBudget 0).choose.tapes ∧
            (makeBudget n).guess.tapes = (makeBudget 0).guess.tapes ∧
            (makeBudget n).choose.states = (makeBudget 0).choose.states ∧
            (makeBudget n).guess.states = (makeBudget 0).guess.states ∧
            Encryption.WithinStageControlUpTo encMsg
              (fun k => gluePoly c d (maxLen k))
              (fun k tC => Encryption.stageGuessControlLen c d tC (maxLen k))
              n (makeBudget n) (firstBitAdv m₀ m₁)) ∧
          ∀ kGlue sGlue, PolynomiallyBounded fun n =>
            (Encryption.twoStageWrapperControlBudget kGlue sGlue c d (makeBudget n)
              (maxLen n)).steps := by
  have hchoose : ComputableInPolyTime
      (fun _ : ℕ × List Bool => ((m₀, m₁), ([] : List Bool)))
      (encProd encUnary encBits) (Encryption.encChoiceOut encMsg) :=
    ComputableInPolyTime.const _
  have hguess : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2.getD 0 false)
      Encryption.encGuessInput encBool := by
    fun_prop
  obtain ⟨t₁, s₁, c₁, d₁, -, -, hc₁⟩ := exists_pure_controlTime hchoose
  obtain ⟨t₂, s₂, c₂, d₂, -, -, hc₂⟩ := exists_pure_controlTime hguess
  let bChoose : ControlProfile := ⟨t₁, s₁, gluePoly c₁ d₁⟩
  let bGuess : ControlProfile := ⟨t₁ + t₂ + 1, s₁ + s₂ + 1, gluePoly c₂ d₂⟩
  have hc₂' := hc₂.mono (tapes₂ := t₁ + t₂ + 1) (states₂ := s₁ + s₂ + 1)
    (by omega) (by omega) fun _ => le_rfl
  have hsub : ∀ n, Encryption.WithinStageControl encMsg n ⟨bChoose, bGuess⟩
      (firstBitAdv m₀ m₁) := fun _ => ⟨hc₁, hc₂'⟩
  refine ⟨⟨bChoose, bGuess⟩, polynomiallyBounded_gluePoly c₁ d₁,
    polynomiallyBounded_gluePoly c₂ d₂,
    by dsimp [bChoose, bGuess]; omega, by dsimp [bChoose, bGuess]; omega, hsub,
    fun c d {maxLen} hmax => ?_⟩
  let makeBudget : ℕ → Encryption.StageControlBudgets := fun n =>
    let bc : StageControlBudget := ⟨t₁, s₁, gluePoly c₁ d₁ (gluePoly c d (maxLen n))⟩
    let bg : StageControlBudget :=
      ⟨t₁ + t₂ + 1, s₁ + s₂ + 1,
        gluePoly c₂ d₂ (Encryption.stageGuessControlLen c d bc.steps (maxLen n))⟩
    ⟨bc, bg⟩
  refine ⟨makeBudget, fun n => ⟨by dsimp [makeBudget]; omega, by dsimp [makeBudget]; omega,
    rfl, rfl, rfl, rfl,
    ⟨gluePoly c₁ d₁, fun m hm => gluePoly_mono le_rfl le_rfl hm, hc₁⟩,
    ⟨gluePoly c₂ d₂, fun m hm => gluePoly_mono le_rfl le_rfl hm, hc₂'⟩⟩, fun kGlue sGlue => ?_⟩
  have hgm : PolynomiallyBounded (fun n => gluePoly c d (maxLen n)) :=
    (polynomiallyBounded_gluePoly c d).comp hmax
  have hcS : PolynomiallyBounded (fun n => (makeBudget n).choose.steps) :=
    (polynomiallyBounded_gluePoly c₁ d₁).comp hgm
  have hstep1 : PolynomiallyBounded fun n =>
      Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps) (maxLen n) := by
    simp only [Encryption.twoStageStep1, stepEnvelope_const]
    exact (((PolynomiallyBounded.const 3).mul hgm).add hcS).add (.const 4)
  have hs1 : PolynomiallyBounded (fun n => seqTime
      (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps))
      (fun k => 2 * gluePoly c d k) (maxLen n)) := by
    simp only [seqTime]
    exact (((PolynomiallyBounded.const 2).mul hstep1).add
      ((PolynomiallyBounded.const 2).mul ((polynomiallyBounded_gluePoly c d).comp hstep1))).add
      (.const 4)
  have hgS : PolynomiallyBounded (fun n => (makeBudget n).guess.steps) := by
    dsimp only [makeBudget, Encryption.stageGuessControlLen]
    exact (polynomiallyBounded_gluePoly c₂ d₂).comp ((polynomiallyBounded_gluePoly c d).comp hs1)
  have hstep2 : PolynomiallyBounded (fun n =>
      Encryption.twoStageStep1 c d (fun _ => (makeBudget n).guess.steps)
        (seqTime (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps))
          (fun k => 2 * gluePoly c d k) (maxLen n))) := by
    simp only [Encryption.twoStageStep1, stepEnvelope_const]
    exact (((PolynomiallyBounded.const 3).mul
      ((polynomiallyBounded_gluePoly c d).comp hs1)).add hgS).add (.const 4)
  have hs12 : PolynomiallyBounded (fun n => seqTime
      (seqTime (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).choose.steps))
        (fun k => 2 * gluePoly c d k))
      (Encryption.twoStageStep1 c d (fun _ => (makeBudget n).guess.steps)) (maxLen n)) := by
    simp only [seqTime]
    exact (((PolynomiallyBounded.const 2).mul hs1).add hstep2).add (.const 4)
  have hwrap : PolynomiallyBounded fun n =>
      (Encryption.twoStageWrapperControlBudget kGlue sGlue c d (makeBudget n)
        (maxLen n)).steps := by
    simp only [Encryption.twoStageWrapperControlBudget, Encryption.twoStageWrapperSteps, seqTime]
    exact (((PolynomiallyBounded.const 2).mul hs12).add
      ((polynomiallyBounded_gluePoly c d).comp hs12)).add (.const 4)
  exact hwrap

/-! ### Checked `WithinCramerShoupControlResources` witness -/

/-- Ciphertext-first-bit 1CCA adversary making zero decryption queries (`q1 = 0`, `q2 = 0`). -/
private def csFirstBitAdv : Encryption.WordCCA2Adversary where
  choose _ _ := pure (([], []), [])
  guess _ _ ct := pure (ct.getD 0 false)

private theorem csFirstBitAdv_ct_sensitive :
    csFirstBitAdv.guess 0 [] [true] = pure true ∧
      csFirstBitAdv.guess 0 [] [false] = pure false :=
  ⟨rfl, rfl⟩

/-- Keyed test hash on `schnorrGroups.withKey` appending the hash key and message tuple. -/
private def csTestHash : schnorrGroups.withKey.Desc × List Bool → List Bool :=
  fun ((_, hk), x) => hk ++ x

private theorem computableInPolyTime_csTestHash :
    ComputableInPolyTime csTestHash (encProd schnorrGroups.withKey.encDesc encBits) encBits :=
  ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _)

private theorem csFirstBitAdv_isPPT : csFirstBitAdv.IsPPT := by
  refine ⟨(ComputableInPolyTime.const (([], []), [])).isOraclePPTOn.isOraclePPT, ?_⟩
  have hguess : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => x.2.2.getD 0 false)
      Encryption.encGuessInput encBool := by
    fun_prop
  exact hguess.isOraclePPTOn

private theorem csFirstBitAdv_honestBounds (setup : ℕ → PMF schnorrGroups.withKey.Desc)
    (H : schnorrGroups.withKey.Desc × List Bool → List Bool) (n : ℕ) :
    schnorrGroups.withKey.HonestPhase1QueryBound setup csFirstBitAdv.toADUnit n 0 ∧
      schnorrGroups.withKey.HonestPhase2QueryBound false (fun _ => []) setup H
        (schnorrGroups.isElemWithKey SchnorrGroup.isElem) csFirstBitAdv.toADUnit n 0 := by
  refine ⟨fun _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .pure _ 0⟩
  simp only [Encryption.CCA2AdversaryOf.toADUnit, csFirstBitAdv, ProbOracleComp.IsQueryBounded,
    OracleComp.isCostBounded_map_iff]
  exact .pure _ 0

private def combineControlProfile (a b : ControlProfile) : ControlProfile where
  tapes := a.tapes + b.tapes
  states := a.states + b.states
  profile m := a.profile m + b.profile m

private theorem csFirstBitAdv_withinCramerShoup
    {H : schnorrGroups.withKey.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd schnorrGroups.withKey.encDesc encBits) encBits) :
    ∃ r : PrimeOrderGroupFamily.CramerShoupControlResources,
      r.q1 = 0 ∧ r.q2 = 0 ∧
      PolynomiallyBounded r.ddh.profile ∧ PolynomiallyBounded r.collision.profile ∧
      ∀ setup n,
        schnorrGroups.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
          setup H (schnorrGroups.isElemWithKey SchnorrGroup.isElem) n r csFirstBitAdv.toADUnit := by
  have hencMsg : ComputableInPolyTime
      (Prod.snd : schnorrGroups.withKey.Desc × List Bool → List Bool)
      (encProd schnorrGroups.withKey.encDesc encBits) encBits :=
    ComputableInPolyTime.snd _ _
  have hencAD : ComputableInPolyTime (fun _ : schnorrGroups.withKey.Desc × Unit => ([] : List Bool))
      (encProd schnorrGroups.withKey.encDesc (encFinEnum Unit)) encBits :=
    .const []
  have hisElem := schnorrGroups.computableInPolyTime_isElemWithKey
    SchnorrGroup.computableInPolyTime_isElem
  have hA := csFirstBitAdv_isPPT.toADUnit
  have hDDH (bit : Bool) := schnorrGroups.withKey.isPPT_cramerShoupMsgToDDHDistinguisher false
    hencMsg hencAD hH hisElem hA bit
  have hCR (bit : Bool) := schnorrGroups.withKey.isPPTOn_cramerShoupMsgToCollisionFinder false
    hencMsg hencAD hH hisElem hA bit
  obtain ⟨bD0, hbD0, hwD0⟩ := exists_withinControlProfile_of_isPPTOn (hDDH false)
  obtain ⟨bD1, hbD1, hwD1⟩ := exists_withinControlProfile_of_isPPTOn (hDDH true)
  obtain ⟨bC0, hbC0, hwC0⟩ := exists_withinControlProfile_of_isPPTOn (hCR false)
  obtain ⟨bC1, hbC1, hwC1⟩ := exists_withinControlProfile_of_isPPTOn (hCR true)
  let r : PrimeOrderGroupFamily.CramerShoupControlResources :=
    ⟨0, 0, combineControlProfile bD0 bD1, combineControlProfile bC0 bC1⟩
  refine ⟨r, rfl, rfl, hbD0.add hbD1, hbC0.add hbC1, fun setup n => ?_⟩
  have hq := csFirstBitAdv_honestBounds setup H n
  refine ⟨hq.1, hq.2, fun bit => ?_, fun bit => ?_⟩
  · cases bit
    · exact (hwD0 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]
    · exact (hwD1 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]
  · cases bit
    · exact (hwC0 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]
    · exact (hwC1 n).mono (by dsimp [r, combineControlProfile]; omega)
        (by dsimp [r, combineControlProfile]; omega) fun _ => by simp [r, combineControlProfile]

/-! ### Scaling fixture checks and abstract-`{ε}` `< 1` regime evaluations -/

/-- Concrete scaling-generator checks (`gmScaleGen`, `paillierScaleGen`, `schnorrScaleDesc`) and
exact `< 1` statistical tails (`n ≥ 6`, `n ≥ 7`, `n ≥ 8`). -/
private theorem scale_fixtures_tails_lt_one
    {bigGen : ℕ → ProbComp BalancedModulus.Desc}
    (hbigP : ∀ k > 7, ∀ d ∈ (ProbComp.eval (bigGen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size)
    {bigD : ℕ → schnorrGroups.Desc}
    (hbigD : ∀ k > 8, 2 ^ k ≤ schnorrGroups.order (bigD k)) :
    (∀ k, ∀ d ∈ (ProbComp.eval (gmScaleGen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size) ∧
      (∀ k, ∀ d ∈ (ProbComp.eval (paillierScaleGen bigGen k)).support,
        k ≤ d.p.size ∧ k ≤ d.q.size) ∧
      (∀ k, 0 < schnorrScaleOrder k ∧
        schnorrScaleOrder k ≤ schnorrGroups.order (schnorrScaleDesc bigD k)) ∧
      (∀ n ≥ 6, (12 : ℝ≥0) / 2 ^ n ≤ 3 / 16 ∧ (3 / 16 : ℝ≥0) < 1) ∧
      (∀ n ≥ 7, (10 : ℝ≥0) / 2 ^ n ≤ 5 / 64 ∧ (5 / 64 : ℝ≥0) < 1) ∧
      (∀ n ≥ 8, (2 : ℝ≥0) / schnorrScaleOrder n + 58 / 2 ^ n ≤ 2 / 179 + 29 / 128 ∧
        (2 : ℝ≥0) / 179 + 29 / 128 < 1) := by
  refine ⟨gmScaleGen_size, paillierScaleGen_size hbigP,
    fun k => ⟨schnorrScaleOrder_pos k, schnorrScaleOrder_le hbigD k⟩, ?_, ?_, ?_⟩
  · intro n hn
    have hpow : (2 ^ 6 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    refine ⟨?_, by norm_num⟩
    calc (12 : ℝ≥0) / 2 ^ n ≤ 12 / 2 ^ 6 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 3 / 16 := by norm_num
  · intro n hn
    have hpow : (2 ^ 7 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    refine ⟨?_, by norm_num⟩
    calc (10 : ℝ≥0) / 2 ^ n ≤ 10 / 2 ^ 7 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 5 / 64 := by norm_num
  · intro n hn
    have hpow : (2 ^ 8 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hge : (179 : ℝ≥0) ≤ (schnorrScaleOrder n : ℝ≥0) :=
      Nat.cast_le.mpr (schnorrScaleOrder_ge_179 n)
    have h1 : (2 : ℝ≥0) / (schnorrScaleOrder n : ℝ≥0) ≤ 2 / 179 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
    have h2 : (58 : ℝ≥0) / 2 ^ n ≤ 29 / 128 := by
      calc (58 : ℝ≥0) / 2 ^ n ≤ 58 / 2 ^ 8 := div_le_div_of_nonneg_left (by norm_num)
            (by norm_num) hpow
        _ = 29 / 128 := by norm_num
    exact ⟨add_le_add h1 h2, by norm_num⟩

/-- Textbook Goldwasser–Micali finite-control `< 1` evaluation (`≤ 7 / 16 < 1` for `n ≥ n₀ ≥ 6`)
for ciphertext-reading `gmFirstBitAdv` under an abstract negligible `{ε}`. -/
private theorem gm_concrete_lt_one {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible (fun n => ε n b))
    (hQR : Game.IndistinguishableWithin
      (fun D k => qrRealGame (fun j => ProbComp.eval (gen j)) D k)
      (fun D k => qrIdealGame (fun j => ProbComp.eval (gen j)) D k)
      GoldwasserMicali.WithinQRControl ε) :
    ∃ n₀ ≥ 6, ∀ n ≥ n₀,
      Encryption.advantage
          (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
            GoldwasserMicali.encrypt gmFirstBitAdv) n ≤ 7 / 16 ∧
        (7 / 16 : ℝ≥0) < 1 := by
  obtain ⟨k₁, s₁, c₁, d₁, hprof⟩ :=
    GoldwasserMicali.indcpaControlWithin_textbookGoldwasserMicali hsize hQR
  obtain ⟨B, hbC, hbG, -, -, hB, -⟩ := firstBitAdv_stageControl encBool false true
  have hnegProf : Negligible fun n =>
      ε n (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) :=
    hneg _ (Encryption.polynomiallyBounded_twoStageWrapperSteps hbC hbG)
  obtain ⟨N, hN⟩ := eventually_le_one_div_of_negligible hnegProf (k := 8) (by decide)
  refine ⟨max 6 N, le_max_left _ _, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := (le_max_left 6 N).trans hn
  have hle := hprof n B gmFirstBitAdv (hB n)
  have hε := hN n ((le_max_right 6 N).trans hn)
  have h12 : (12 : ℝ≥0) / 2 ^ n ≤ 3 / 16 := by
    have hpow : (2 ^ 6 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn6
    calc (12 : ℝ≥0) / 2 ^ n ≤ 12 / 2 ^ 6 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 3 / 16 := by norm_num
  have hbound : 2 * ε n (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) +
      12 / 2 ^ n ≤ 7 / 16 := by
    have hhalf : 2 * ε n (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) ≤ 1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 3 / 16 := add_le_add hhalf h12
      _ = 7 / 16 := by norm_num
  exact ⟨hle.trans hbound, by norm_num⟩

/-- Length-capped scalar Goldwasser–Micali `< 1` evaluation (`≤ 7 / 16 < 1` for `n ≥ n₀ ≥ 6`)
under an abstract negligible `{ε}` and input-covering `maxLen`. -/
private theorem gm_upTo_concrete_lt_one {gen : ℕ → ProbComp ModulusDesc}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (_hcover : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y < d.modulus,
      (encQRInput (n, d.modulus, y)).length ≤ maxLen n)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hneg : ∀ tapes states (steps : ℕ → ℕ), PolynomiallyBounded steps →
      Negligible (fun n => ε n ⟨tapes, states, steps n⟩))
    (hQRUpTo : Game.IndistinguishableWithin
      (fun D k => qrRealGame (fun j => ProbComp.eval (gen j)) D k)
      (fun D k => qrIdealGame (fun j => ProbComp.eval (gen j)) D k)
      (fun k b D => WithinControlProfileUpTo encQRInput encBool maxLen k b
        fun x => D x.1 x.2)
      ε) :
    ∃ n₀ ≥ 6, ∀ n ≥ n₀,
      Encryption.advantage
          (Encryption.game (GoldwasserMicali.textbookKeyGen gen)
            GoldwasserMicali.encrypt gmFirstBitAdv) n ≤ 7 / 16 ∧
        (7 / 16 : ℝ≥0) < 1 := by
  obtain ⟨k₂, s₂, c₂, d₂, hup⟩ :=
    GoldwasserMicali.indcpaControlWithin_upTo_textbookGoldwasserMicali hsize hQRUpTo
  obtain ⟨-, -, -, -, -, -, hmake⟩ := firstBitAdv_stageControl encBool false true
  obtain ⟨makeBudget, hBud, hpolyBud⟩ := hmake c₂ d₂ hmax
  have hnegBud : Negligible fun n =>
      ε n (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) := by
    have hEq :
        (fun n => ε n
          (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n))) =
        fun n => ε n
          ⟨(makeBudget 0).choose.tapes + (makeBudget 0).guess.tapes + k₂,
            (makeBudget 0).choose.states + (makeBudget 0).guess.states + s₂,
            (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n)
              (maxLen n)).steps⟩ := by
      funext n
      exact congrArg (ε n) (by
        simp only [Encryption.twoStageWrapperControlBudget, (hBud n).2.2.1, (hBud n).2.2.2.1,
          (hBud n).2.2.2.2.1, (hBud n).2.2.2.2.2.1])
    rw [hEq]
    exact hneg ((makeBudget 0).choose.tapes + (makeBudget 0).guess.tapes + k₂)
      ((makeBudget 0).choose.states + (makeBudget 0).guess.states + s₂) _ (hpolyBud k₂ s₂)
  obtain ⟨N, hN⟩ := eventually_le_one_div_of_negligible hnegBud (k := 8) (by decide)
  refine ⟨max 6 N, le_max_left _ _, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := (le_max_left 6 N).trans hn
  have hle := hup n (makeBudget n) gmFirstBitAdv (hBud n).2.2.2.2.2.2
  have hε := hN n ((le_max_right 6 N).trans hn)
  have h12 : (12 : ℝ≥0) / 2 ^ n ≤ 3 / 16 := by
    have hpow : (2 ^ 6 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn6
    calc (12 : ℝ≥0) / 2 ^ n ≤ 12 / 2 ^ 6 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 3 / 16 := by norm_num
  have hbound : 2 * ε n
      (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) +
      12 / 2 ^ n ≤ 7 / 16 := by
    have hhalf : 2 * ε n
        (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) ≤
        1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 3 / 16 := add_le_add hhalf h12
      _ = 7 / 16 := by norm_num
  exact ⟨hle.trans hbound, by norm_num⟩

/-- Paillier finite-control `< 1` evaluation (`≤ 21 / 64 < 1` for `n ≥ n₀ ≥ 7`) for
`paillierFirstBitAdv` under an abstract negligible `{ε}`. -/
private theorem paillier_concrete_lt_one {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible (fun n => ε n b))
    (hDCR : Game.IndistinguishableWithin
      (dcrRealGame fun k => ProbComp.eval (gen k))
      (dcrRandomGame fun k => ProbComp.eval (gen k))
      Paillier.WithinDCRControl ε) :
    ∃ n₀ ≥ 7, ∀ n ≥ n₀,
      Encryption.advantage
          (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
            Paillier.encrypt paillierFirstBitAdv) n ≤ 21 / 64 ∧
        (21 / 64 : ℝ≥0) < 1 := by
  obtain ⟨k₁, s₁, c₁, d₁, hprof⟩ := Paillier.indcpaControlWithin_paillier hsize hDCR
  obtain ⟨B, hbC, hbG, -, -, hB, -⟩ := firstBitAdv_stageControl encNat 0 1
  have hnegProf : Negligible fun n =>
      ε n (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) :=
    hneg _ (Encryption.polynomiallyBounded_twoStageWrapperSteps hbC hbG)
  obtain ⟨N, hN⟩ := eventually_le_one_div_of_negligible hnegProf (k := 8) (by decide)
  refine ⟨max 7 N, le_max_left _ _, fun n hn => ?_⟩
  have hn7 : 7 ≤ n := (le_max_left 7 N).trans hn
  have hle := hprof n B paillierFirstBitAdv (hB n)
  have hε := hN n ((le_max_right 7 N).trans hn)
  have h10 : (10 : ℝ≥0) / 2 ^ n ≤ 5 / 64 := by
    have hpow : (2 ^ 7 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn7
    calc (10 : ℝ≥0) / 2 ^ n ≤ 10 / 2 ^ 7 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 5 / 64 := by norm_num
  have hbound : 2 * ε n (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) +
      10 / 2 ^ n ≤ 21 / 64 := by
    have hhalf : 2 * ε n (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) ≤ 1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 5 / 64 := add_le_add hhalf h10
      _ = 21 / 64 := by norm_num
  exact ⟨hle.trans hbound, by norm_num⟩

/-- Length-capped scalar Paillier `< 1` evaluation (`≤ 21 / 64 < 1` for `n ≥ n₀ ≥ 7`) under an
abstract negligible `{ε}` and input-covering `maxLen`. -/
private theorem paillier_upTo_concrete_lt_one {gen : ℕ → ProbComp BalancedModulus.Desc}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (_hcover : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y < d.modulus ^ 2,
      (encModulusChallengeInput (n, d.modulus, y)).length ≤ maxLen n)
    {ε : ℕ → StageControlBudget → ℝ≥0}
    (hneg : ∀ tapes states (steps : ℕ → ℕ), PolynomiallyBounded steps →
      Negligible (fun n => ε n ⟨tapes, states, steps n⟩))
    (hDCRUpTo : Game.IndistinguishableWithin
      (dcrRealGame fun k => ProbComp.eval (gen k))
      (dcrRandomGame fun k => ProbComp.eval (gen k))
      (fun k b D => WithinControlProfileUpTo encModulusChallengeInput encBool maxLen k b
        fun x => D x.1 x.2)
      ε) :
    ∃ n₀ ≥ 7, ∀ n ≥ n₀,
      Encryption.advantage
          (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen)
            Paillier.encrypt paillierFirstBitAdv) n ≤ 21 / 64 ∧
        (21 / 64 : ℝ≥0) < 1 := by
  obtain ⟨k₂, s₂, c₂, d₂, hup⟩ := Paillier.indcpaControlWithin_upTo_paillier hsize hDCRUpTo
  obtain ⟨-, -, -, -, -, -, hmake⟩ := firstBitAdv_stageControl encNat 0 1
  obtain ⟨makeBudget, hBud, hpolyBud⟩ := hmake c₂ d₂ hmax
  have hnegBud : Negligible fun n =>
      ε n (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) := by
    have hEq :
        (fun n => ε n
          (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n))) =
        fun n => ε n
          ⟨(makeBudget 0).choose.tapes + (makeBudget 0).guess.tapes + k₂,
            (makeBudget 0).choose.states + (makeBudget 0).guess.states + s₂,
            (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n)
              (maxLen n)).steps⟩ := by
      funext n
      exact congrArg (ε n) (by
        simp only [Encryption.twoStageWrapperControlBudget, (hBud n).2.2.1, (hBud n).2.2.2.1,
          (hBud n).2.2.2.2.1, (hBud n).2.2.2.2.2.1])
    rw [hEq]
    exact hneg ((makeBudget 0).choose.tapes + (makeBudget 0).guess.tapes + k₂)
      ((makeBudget 0).choose.states + (makeBudget 0).guess.states + s₂) _ (hpolyBud k₂ s₂)
  obtain ⟨N, hN⟩ := eventually_le_one_div_of_negligible hnegBud (k := 8) (by decide)
  refine ⟨max 7 N, le_max_left _ _, fun n hn => ?_⟩
  have hn7 : 7 ≤ n := (le_max_left 7 N).trans hn
  have hle := hup n (makeBudget n) paillierFirstBitAdv (hBud n).2.2.2.2.2.2
  have hε := hN n ((le_max_right 7 N).trans hn)
  have h10 : (10 : ℝ≥0) / 2 ^ n ≤ 5 / 64 := by
    have hpow : (2 ^ 7 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn7
    calc (10 : ℝ≥0) / 2 ^ n ≤ 10 / 2 ^ 7 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 5 / 64 := by norm_num
  have hbound : 2 * ε n
      (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) +
      10 / 2 ^ n ≤ 21 / 64 := by
    have hhalf : 2 * ε n
        (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) ≤
        1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 5 / 64 := add_le_add hhalf h10
      _ = 21 / 64 := by norm_num
  exact ⟨hle.trans hbound, by norm_num⟩

/-- Cramer–Shoup finite-control `< 1` evaluation
(`indcca2ControlWithin_cramerShoup_of_reduction_le`)
over an abstract group family schedule `d` (`179 ≤ m n ≤ order (d n)`), keyed hash `csTestHash`,
`SchnorrGroup.isElem`, checked witness `csFirstBitAdv`, and abstract negligible `{εDDH, εCR}`. -/
private theorem cramerShoup_concrete_lt_one {d : ℕ → schnorrGroups.Desc}
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm179 : ∀ n, 179 ≤ m n)
    (hm : ∀ n, m n ≤ schnorrGroups.order (d n))
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εDDH n b))
    (hnegCR : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εCR n b))
    (hDDHWithKey : Game.IndistinguishableWithin
      (schnorrGroups.withKey.ddhRealGame (schnorrGroups.withKeySetup (fun n => PMF.pure (d n)) id))
      (schnorrGroups.withKey.ddhRandomGame
        (schnorrGroups.withKeySetup (fun n => PMF.pure (d n)) id))
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups.withKey) εDDH)
    (hCR : Game.SuccWithin
      (collisionGameFor (schnorrGroups.withKeySetup (fun n => PMF.pure (d n)) id)
        (schnorrGroups.withKey.cramerShoupHashMod csTestHash)
        fun _ => schnorrGroups.withKey.isCramerShoupHashInput false
          (schnorrGroups.isElemWithKey SchnorrGroup.isElem))
      (WithinCollisionControl schnorrGroups.withKey.encDesc) εCR) :
    ∃ n₀ ≥ 8, ∀ n ≥ n₀,
      Game.advantage
          (ProbComp.eval (Encryption.cca2GameOn
            (schnorrGroups.cramerShoupValid SchnorrGroup.isElem d)
            encBits (schnorrGroups.cramerShoupKeyGenProb d id)
            (schnorrGroups.cramerShoupEncryptProb csTestHash d)
            (schnorrGroups.cramerShoupDecryptOpt csTestHash SchnorrGroup.isElem d)
            csFirstBitAdv false n))
          (ProbComp.eval (Encryption.cca2GameOn
            (schnorrGroups.cramerShoupValid SchnorrGroup.isElem d)
            encBits (schnorrGroups.cramerShoupKeyGenProb d id)
            (schnorrGroups.cramerShoupEncryptProb csTestHash d)
            (schnorrGroups.cramerShoupDecryptOpt csTestHash SchnorrGroup.isElem d)
            csFirstBitAdv true n)) ≤
          (1 : ℝ≥0) / 4 + 2 / 179 + 29 / 128 ∧
        (1 : ℝ≥0) / 4 + 2 / 179 + 29 / 128 < 1 := by
  have hdirect := schnorrGroups.indcca2ControlWithin_cramerShoup_of_reduction_le
    SchnorrGroup.isElem_eq_true_iff d id hDDHWithKey hCR hm0 hm
  obtain ⟨r, hq1, hq2, hrDDH, hrCR, hWithin⟩ :=
    csFirstBitAdv_withinCramerShoup computableInPolyTime_csTestHash
  have hnegDDH' : Negligible fun n => εDDH n r.ddh := hnegDDH _ hrDDH
  have hnegCR' : Negligible fun n => εCR n r.collision := hnegCR _ hrCR
  obtain ⟨N₁, hN₁⟩ := eventually_le_one_div_of_negligible hnegDDH' (k := 16) (by decide)
  obtain ⟨N₂, hN₂⟩ := eventually_le_one_div_of_negligible hnegCR' (k := 16) (by decide)
  refine ⟨max 8 (max N₁ N₂), le_max_left _ _, fun n hn => ?_⟩
  have hn8 : 8 ≤ n := (le_max_left 8 _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right 8 _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right 8 _).trans hn)
  have hA := hWithin (schnorrGroups.withKeySetup (fun n => PMF.pure (d n)) id) n
  have hle := hdirect n r csFirstBitAdv hA
  have hmDiv : ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) ≤ 2 / 179 := by
    simp only [hq1, hq2]
    have hge : (179 : ℝ≥0) ≤ (m n : ℝ≥0) := Nat.cast_le.mpr (hm179 n)
    calc ((2 * 0 + 2 * 0 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0)
        = (2 : ℝ≥0) / (m n : ℝ≥0) := by norm_num
      _ ≤ 2 / 179 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
  have h58 : (58 : ℝ≥0) / 2 ^ n ≤ 29 / 128 := by
    have hpow : (2 ^ 8 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn8
    calc (58 : ℝ≥0) / 2 ^ n ≤ 58 / 2 ^ 8 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 29 / 128 := by norm_num
  have hCRle : εCR n r.collision ≤ 1 / (16 : ℝ≥0) := by simpa using hN₂ n hnN₂
  have hDle : εDDH n r.ddh ≤ 1 / (16 : ℝ≥0) := by simpa using hN₁ n hnN₁
  have hbound : PrimeOrderGroupFamily.cramerShoupConcreteBound εDDH εCR m n r ≤
      1 / 4 + 2 / 179 + 29 / 128 := by
    dsimp only [PrimeOrderGroupFamily.cramerShoupConcreteBound]
    calc _ ≤ 2 * (1 / (16 : ℝ≥0)) + 2 * (1 / (16 : ℝ≥0)) + 2 / 179 + 29 / 128 := by gcongr
      _ = 1 / 4 + 2 / 179 + 29 / 128 := by norm_num
  exact ⟨hle.trans hbound, by norm_num⟩

/-- Cramer–Shoup finite-control `< 1` evaluation
(`indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le`) from base-group DDH over an abstract
group family schedule `d` (`179 ≤ m n ≤ order (d n)`) and abstract negligible `{εDDH, εCR}`. -/
private theorem cramerShoup_baseDDH_concrete_lt_one {d : ℕ → schnorrGroups.Desc}
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm179 : ∀ n, 179 ≤ m n)
    (hm : ∀ n, m n ≤ schnorrGroups.order (d n))
    {εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εDDH n b))
    (hnegCR : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εCR n b))
    (hDDH : Game.IndistinguishableWithin (schnorrGroups.ddhRealGame fun n => PMF.pure (d n))
      (schnorrGroups.ddhRandomGame fun n => PMF.pure (d n))
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups) εDDH)
    (hCR : Game.SuccWithin
      (collisionGameFor (schnorrGroups.withKeySetup (fun n => PMF.pure (d n)) id)
        (schnorrGroups.withKey.cramerShoupHashMod csTestHash)
        fun _ => schnorrGroups.withKey.isCramerShoupHashInput false
          (schnorrGroups.isElemWithKey SchnorrGroup.isElem))
      (WithinCollisionControl schnorrGroups.withKey.encDesc) εCR) :
    ∃ n₀ ≥ 8, ∀ n ≥ n₀,
      Game.advantage
          (ProbComp.eval (Encryption.cca2GameOn
            (schnorrGroups.cramerShoupValid SchnorrGroup.isElem d)
            encBits (schnorrGroups.cramerShoupKeyGenProb d id)
            (schnorrGroups.cramerShoupEncryptProb csTestHash d)
            (schnorrGroups.cramerShoupDecryptOpt csTestHash SchnorrGroup.isElem d)
            csFirstBitAdv false n))
          (ProbComp.eval (Encryption.cca2GameOn
            (schnorrGroups.cramerShoupValid SchnorrGroup.isElem d)
            encBits (schnorrGroups.cramerShoupKeyGenProb d id)
            (schnorrGroups.cramerShoupEncryptProb csTestHash d)
            (schnorrGroups.cramerShoupDecryptOpt csTestHash SchnorrGroup.isElem d)
            csFirstBitAdv true n)) ≤
          (1 : ℝ≥0) / 4 + 2 / 179 + 29 / 128 ∧
        (1 : ℝ≥0) / 4 + 2 / 179 + 29 / 128 < 1 := by
  have hkeyLen : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  obtain ⟨kGlue, sGlue, c, dGlue, hbase⟩ :=
    schnorrGroups.indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le
      SchnorrGroup.isElem_eq_true_iff d hkeyLen hDDH hCR hm0 hm
  obtain ⟨r, hq1, hq2, hrDDH, hrCR, hWithin⟩ :=
    csFirstBitAdv_withinCramerShoup computableInPolyTime_csTestHash
  have hnegBase : Negligible fun n =>
      εDDH n (PrimeOrderGroupFamily.ddhSampleKeyControlProfile kGlue sGlue c dGlue r.ddh) :=
    hnegDDH _ (PrimeOrderGroupFamily.polynomiallyBounded_ddhSampleKeySteps hrDDH)
  have hnegCR' : Negligible fun n => εCR n r.collision := hnegCR _ hrCR
  obtain ⟨N₁, hN₁⟩ := eventually_le_one_div_of_negligible hnegBase (k := 16) (by decide)
  obtain ⟨N₂, hN₂⟩ := eventually_le_one_div_of_negligible hnegCR' (k := 16) (by decide)
  refine ⟨max 8 (max N₁ N₂), le_max_left _ _, fun n hn => ?_⟩
  have hn8 : 8 ≤ n := (le_max_left 8 _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right 8 _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right 8 _).trans hn)
  have hA := hWithin (schnorrGroups.withKeySetup (fun n => PMF.pure (d n)) id) n
  have hle := hbase n r csFirstBitAdv hA
  have hmDiv : ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0) ≤ 2 / 179 := by
    simp only [hq1, hq2]
    have hge : (179 : ℝ≥0) ≤ (m n : ℝ≥0) := Nat.cast_le.mpr (hm179 n)
    calc ((2 * 0 + 2 * 0 + 2 : ℕ) : ℝ≥0) / (m n : ℝ≥0)
        = (2 : ℝ≥0) / (m n : ℝ≥0) := by norm_num
      _ ≤ 2 / 179 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
  have h58 : (58 : ℝ≥0) / 2 ^ n ≤ 29 / 128 := by
    have hpow : (2 ^ 8 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn8
    calc (58 : ℝ≥0) / 2 ^ n ≤ 58 / 2 ^ 8 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 29 / 128 := by norm_num
  have hCRle : εCR n r.collision ≤ 1 / (16 : ℝ≥0) := by simpa using hN₂ n hnN₂
  have hDle :
      εDDH n (PrimeOrderGroupFamily.ddhSampleKeyControlProfile kGlue sGlue c dGlue r.ddh) ≤
        1 / (16 : ℝ≥0) := by simpa using hN₁ n hnN₁
  have hbound : PrimeOrderGroupFamily.cramerShoupConcreteBound
      (fun n B => εDDH n (PrimeOrderGroupFamily.ddhSampleKeyControlProfile kGlue sGlue c dGlue B))
      εCR m n r ≤ 1 / 4 + 2 / 179 + 29 / 128 := by
    dsimp only [PrimeOrderGroupFamily.cramerShoupConcreteBound]
    calc _ ≤ 2 * (1 / (16 : ℝ≥0)) + 2 * (1 / (16 : ℝ≥0)) + 2 / 179 + 29 / 128 := by gcongr
      _ = 1 / 4 + 2 / 179 + 29 / 128 := by norm_num
  exact ⟨hle.trans hbound, by norm_num⟩

/-! ### Finite-control `#5285` non-vacuity and sharp refutation -/

/-- Zero control states cannot satisfy `ComputesInControlTimeOn`, `WithinQRControl`,
`WithinDCRControl`, `WithinDDHControl`, `WithinCollisionControl`, or `WithinStageControl`. -/
private theorem zero_states_nonvacuity
    {α β Param : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (encParam : Param ↪ List Bool) (t : α → ℕ) (prog : α → ProbComp β)
    (b : ControlProfile) (hb : b.states = 0)
    (n : ℕ) (Dqr : ℕ → ℕ × ℕ → ProbComp Bool) (Ddcr : ℕ → ℕ × ℕ → ProbComp Bool)
    (Dddh : schnorrGroups.DDHDistinguisher) (finder : CollisionFinderFor Param)
    (B : Encryption.StageControlProfile) (hB : B.choose.states = 0)
    (adv : Encryption.Adversary) :
    ¬ ComputesInControlTimeOn input output b.tapes 0 t prog ∧
      ¬ GoldwasserMicali.WithinQRControl n b Dqr ∧
      ¬ Paillier.WithinDCRControl n b Ddcr ∧
      ¬ PrimeOrderGroupFamily.WithinDDHControl schnorrGroups n b Dddh ∧
      ¬ WithinCollisionControl encParam n b finder ∧
      ¬ Encryption.WithinStageControl encBool n B adv :=
  ⟨not_computesInControlTimeOn_zero_states,
    fun h => by rw [GoldwasserMicali.WithinQRControl, WithinControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun h => by rw [Paillier.WithinDCRControl, WithinControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun h => by rw [PrimeOrderGroupFamily.WithinDDHControl, WithinControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun h => by rw [WithinCollisionControl, WithinControlProfile, hb] at h
                exact not_computesInControlTimeOn_zero_states h,
    fun ⟨h, _⟩ => by rw [WithinControlProfile, hB] at h
                     exact not_computesInControlTimeOn_zero_states h⟩

/-- Fixed modulus `d127` breaks finite-control `WithinQRControl` security at threshold `1 / 2` via
`factorToQR` and `Game.IndistinguishableWithin.not_of_lt`. -/
private theorem qrControlWithin_not_indistinguishableWithin_half :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n, GoldwasserMicali.WithinQRControl n b
        (factorToQR fun _ _ => pure (d127.p, d127.q))) ∧
      ¬ Game.IndistinguishableWithin (qrRealGame fun _ => PMF.pure d127)
        (qrIdealGame fun _ => PMF.pure d127) GoldwasserMicali.WithinQRControl
        (fun _ _ => 1 / 2) := by
  have hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat)
      (fun _ => (pure (d127.p, d127.q) : ProbComp (ℕ × ℕ))) :=
    (ComputableInPolyTime.const (d127.p, d127.q)).isPPTOn
  have hppt : IsPPTOn encQRInput encBool
      (fun x => factorToQR (fun _ _ => pure (d127.p, d127.q)) x.1 x.2) :=
    isPPTOn_factorToQR hF
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hppt
  refine ⟨b, hb, hw, Game.IndistinguishableWithin.not_of_lt 0 b
    (factorToQR fun _ _ => pure (d127.p, d127.q)) (hw 0) ?_⟩
  rw [advantage_qrGame_factorToQR]
  have hev : modulusFactoringGame (fun _ => (PMF.pure d127).map ModulusDesc.modulus)
      (fun _ _ => pure (d127.p, d127.q)) 0 = PMF.pure true := by
    simp [modulusFactoringGame, ModulusDesc.modulus, d127.prime_p.one_lt, d127.prime_q.one_lt]
  rw [hev]
  have hsucc : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  rw [hsucc]
  norm_num

/-! ### Asymptotic recovery smoke checks along abstract `{ε}` -/

private theorem asymptotic_recovery_smoke_checks
    {genGm : ℕ → ProbComp ModulusDesc}
    {genPaillier : ℕ → ProbComp BalancedModulus.Desc}
    {setupGroup : ℕ → PMF schnorrGroups.Desc}
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {setupCR : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d} {valid : ℕ → Param → List Bool → Bool}
    {εQR εDCR εDDH εCR : ℕ → ControlProfile → ℝ≥0}
    (hnegQR : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εQR n b))
    (hnegDCR : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εDCR n b))
    (hnegDDH : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εDDH n b))
    (hnegCR : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible (fun n => εCR n b))
    (hsizeGm : ∀ n, ∀ d ∈ (ProbComp.eval (genGm n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin (qrRealGame fun k => ProbComp.eval (genGm k))
      (qrIdealGame fun k => ProbComp.eval (genGm k))
      GoldwasserMicali.WithinQRControl εQR)
    (hsizeP : ∀ n, ∀ d ∈ (ProbComp.eval (genPaillier n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (genPaillier n))
      (dcrRandomGame fun n => ProbComp.eval (genPaillier n))
      Paillier.WithinDCRControl εDCR)
    (hDDH : Game.IndistinguishableWithin (schnorrGroups.ddhRealGame setupGroup)
      (schnorrGroups.ddhRandomGame setupGroup)
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups) εDDH)
    (hCR : Game.SuccWithin (collisionGameFor setupCR H valid)
      (WithinCollisionControl encParam) εCR) :
    Encryption.INDCPA (GoldwasserMicali.textbookKeyGen genGm) GoldwasserMicali.encrypt ∧
      QuadraticResiduosityHard (fun k => ProbComp.eval (genGm k)) ∧
      Encryption.INDCPAOn Paillier.validMessages encNat (Paillier.keyGen genPaillier)
        Paillier.encrypt ∧
      DCR (fun n => ProbComp.eval (genPaillier n)) ∧
      schnorrGroups.DDH setupGroup ∧
      CollisionResistantForOn encParam setupCR H valid :=
  ⟨GoldwasserMicali.indcpa_textbookGoldwasserMicali_of_controlWithin hsizeGm hQR hnegQR,
    GoldwasserMicali.quadraticResiduosityHard_of_controlWithin hQR hnegQR,
    Paillier.indcpaOn_paillier_of_controlWithin hsizeP hDCR hnegDCR,
    Paillier.dcr_of_controlWithin hDCR hnegDCR,
    PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hnegDDH,
    collisionResistantForOn_of_controlWithin hCR hnegCR⟩

end CslibFrontierTests.Crypto.ConcretePkeSuite
