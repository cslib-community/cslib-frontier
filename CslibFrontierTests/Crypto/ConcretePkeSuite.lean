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
* Resource-dependent decaying error surfaces `controlDecaySurface` and `stageBudgetDecaySurface`,
  vanishing on polynomially bounded profiles while reaching `≥ 1` whenever a caller's profile or
  budget allows exponential `2 ^ n` resources.
* Concrete `< 1` regime evaluations:
  * textbook Goldwasser–Micali (`indcpaControlWithin_textbookGoldwasserMicali`,
    `indcpaControlWithin_upTo_textbookGoldwasserMicali`) on `gmScaleGen` (matching `(127, 131)`
    through `n = 6` and growing thereafter), reaching advantage `≤ 7 / 16 < 1` for `n ≥ n₀`;
  * Paillier (`indcpaControlWithin_paillier`, `indcpaControlWithin_upTo_paillier`) on
    `paillierScaleGen` (matching the 7-bit balanced pair `(113, 127)` through `n = 7` and growing
    thereafter), reaching advantage `≤ 21 / 64 < 1` for `n ≥ n₀`;
  * Multiplicative Cramer–Shoup (`indcca2ControlWithin_cramerShoup_of_reduction_le`,
    `indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le`) on `schnorrScaleDesc` (matching
    `(359, 179)` through `n = 8` and growing order `≥ 2 ^ n` thereafter) with keyed hash
    `csTestHash`, `SchnorrGroup.isElem`, and checked witness `csFirstBitAdv`, reaching advantage
    `≤ 1 / 4 + 2 / 179 + 29 / 128 < 1` for `n ≥ n₀`.
* Finite-control `#5285` non-vacuity: zero-state rejections across `ComputesInControlTimeOn`,
  `WithinQRControl`, `WithinDCRControl`, `WithinDDHControl`, `WithinCollisionControl`, and
  `WithinStageControl`, plus concrete refutation of `WithinQRControl` security at `1 / 2` on a fixed
  modulus via `factorToQR` and `Game.IndistinguishableWithin.not_of_lt`.
* Asymptotic recovery smoke checks (`indcpa_textbookGoldwasserMicali_of_controlWithin`,
  `quadraticResiduosityHard_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`,
  `dcr_of_controlWithin`, `ddh_of_controlWithin`, `collisionResistantForOn_of_controlWithin`)
  against `controlDecaySurface`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePkeSuite

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared numeric, modulus, and resource-surface fixtures -/

private theorem size_eq_seven {m : ℕ} (h₁ : 2 ^ 6 ≤ m) (h₂ : m < 2 ^ 7) : m.size = 7 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

/-- Resource-dependent finite-control error surface growing linearly in `(tapes, states, profile n)`
and decaying exponentially in `n`. -/
private noncomputable def controlDecaySurface (n : ℕ) (b : ControlProfile) : ℝ≥0 :=
  ((b.tapes + b.states + b.profile n : ℕ) : ℝ≥0) / 2 ^ n

private theorem negligible_controlDecaySurface (b : ControlProfile)
    (hb : PolynomiallyBounded b.profile) :
    Negligible (fun n => controlDecaySurface n b) :=
  ((PolynomiallyBounded.const (b.tapes + b.states)).add hb).negligible_div_two_pow

/-- Scalar budget counterpart to `controlDecaySurface`. -/
private noncomputable def stageBudgetDecaySurface (n : ℕ) (b : StageControlBudget) : ℝ≥0 :=
  ((b.tapes + b.states + b.steps : ℕ) : ℝ≥0) / 2 ^ n

private theorem negligible_stageBudgetDecaySurface {tapes states : ℕ} {steps : ℕ → ℕ}
    (hsteps : PolynomiallyBounded steps) :
    Negligible (fun n => stageBudgetDecaySurface n ⟨tapes, states, steps n⟩) :=
  ((PolynomiallyBounded.const (tapes + states)).add hsteps).negligible_div_two_pow

private theorem one_le_controlDecaySurface {n : ℕ} {b : ControlProfile}
    (h : 2 ^ n ≤ b.tapes + b.states + b.profile n) :
    (1 : ℝ≥0) ≤ controlDecaySurface n b := by
  have hcast : ((2 ^ n : ℕ) : ℝ≥0) ≤ ((b.tapes + b.states + b.profile n : ℕ) : ℝ≥0) :=
    Nat.cast_le.mpr h
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  rw [controlDecaySurface, le_div_iff₀ hpos, one_mul]
  simpa using hcast

private theorem one_le_stageBudgetDecaySurface {n : ℕ} {b : StageControlBudget}
    (h : 2 ^ n ≤ b.tapes + b.states + b.steps) :
    (1 : ℝ≥0) ≤ stageBudgetDecaySurface n b := by
  have hcast : ((2 ^ n : ℕ) : ℝ≥0) ≤ ((b.tapes + b.states + b.steps : ℕ) : ℝ≥0) :=
    Nat.cast_le.mpr h
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  rw [stageBudgetDecaySurface, le_div_iff₀ hpos, one_mul]
  simpa using hcast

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
            Encryption.WithinStageControlUpTo encMsg
              (fun k => gluePoly c d (maxLen k))
              (fun k tC => Encryption.stageGuessControlLen c d tC (maxLen k))
              n (makeBudget n) (firstBitAdv m₀ m₁)) ∧
          ∀ kGlue sGlue, Negligible fun n => stageBudgetDecaySurface n
            (Encryption.twoStageWrapperControlBudget kGlue sGlue c d (makeBudget n)
              (maxLen n)) := by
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
  simpa [Encryption.twoStageWrapperControlBudget, makeBudget] using
    negligible_stageBudgetDecaySurface hwrap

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

/-! ### Concrete `< 1` regime evaluations -/

/-- Textbook Goldwasser–Micali concrete `< 1` regime evaluation along `controlDecaySurface` and
`stageBudgetDecaySurface` on `gmScaleGen` (`(127, 131)` through `n = 6`), obtaining advantage
`≤ 7 / 16 < 1` for all `n ≥ n₀` (`n₀ ≥ 6`) on ciphertext-reading `gmFirstBitAdv`. -/
private theorem gm_concrete_lt_one {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    (hQR : Game.IndistinguishableWithin
      (fun D k => qrRealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      (fun D k => qrIdealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      GoldwasserMicali.WithinQRControl controlDecaySurface)
    (hQRUpTo : Game.IndistinguishableWithin
      (fun D k => qrRealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      (fun D k => qrIdealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      (fun k b D => WithinControlProfileUpTo encQRInput encBool maxLen k b
        fun x => D x.1 x.2)
      stageBudgetDecaySurface) :
    ∃ n₀ ≥ 6, ∀ n ≥ n₀,
      Encryption.advantage
          (Encryption.game (GoldwasserMicali.textbookKeyGen gmScaleGen)
            GoldwasserMicali.encrypt gmFirstBitAdv) n ≤ 7 / 16 ∧
        (7 / 16 : ℝ≥0) < 1 := by
  obtain ⟨k₁, s₁, c₁, d₁, hprof⟩ :=
    GoldwasserMicali.indcpaControlWithin_textbookGoldwasserMicali gmScaleGen_size hQR
  obtain ⟨k₂, s₂, c₂, d₂, hup⟩ :=
    GoldwasserMicali.indcpaControlWithin_upTo_textbookGoldwasserMicali gmScaleGen_size hQRUpTo
  obtain ⟨B, hbC, hbG, -, -, hB, hmake⟩ := firstBitAdv_stageControl encBool false true
  obtain ⟨makeBudget, hBud, hnegBud⟩ := hmake c₂ d₂ hmax
  have hnegProf : Negligible fun n => controlDecaySurface n
      (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) :=
    negligible_controlDecaySurface _ (Encryption.polynomiallyBounded_twoStageWrapperSteps hbC hbG)
  obtain ⟨N₁, hN₁⟩ := eventually_le_one_div_of_negligible hnegProf (k := 8) (by decide)
  obtain ⟨N₂, hN₂⟩ := eventually_le_one_div_of_negligible (hnegBud k₂ s₂) (k := 8) (by decide)
  refine ⟨max 6 (max N₁ N₂), le_max_left _ _, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := (le_max_left 6 (max N₁ N₂)).trans hn
  have hle₁ := hprof n B gmFirstBitAdv (hB n)
  have hle₂ := hup n (makeBudget n) gmFirstBitAdv (hBud n).2.2
  have h12 : (12 : ℝ≥0) / 2 ^ n ≤ 3 / 16 := by
    have hpow : (2 ^ 6 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn6
    calc (12 : ℝ≥0) / 2 ^ n ≤ 12 / 2 ^ 6 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 3 / 16 := by norm_num
  have hbound₁ : 2 * controlDecaySurface n
      (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) + 12 / 2 ^ n ≤ 7 / 16 := by
    have hε := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 6 _).trans hn))
    have hhalf : 2 * controlDecaySurface n
        (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) ≤ 1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 3 / 16 := add_le_add hhalf h12
      _ = 7 / 16 := by norm_num
  have hbound₂ : 2 * stageBudgetDecaySurface n
      (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) +
      12 / 2 ^ n ≤ 7 / 16 := by
    have hε := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right 6 _).trans hn))
    have hhalf : 2 * stageBudgetDecaySurface n
        (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) ≤
        1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 3 / 16 := add_le_add hhalf h12
      _ = 7 / 16 := by norm_num
  have _ := hle₂.trans hbound₂
  exact ⟨hle₁.trans hbound₁, by norm_num⟩

/-- Paillier concrete `< 1` regime evaluation along `controlDecaySurface` and
`stageBudgetDecaySurface` on `paillierScaleGen bigGen` (matching `d113_127` through `n = 7`),
obtaining advantage `≤ 21 / 64 < 1` for all `n ≥ n₀` (`n₀ ≥ 7`) on `paillierFirstBitAdv`. -/
private theorem paillier_concrete_lt_one {bigGen : ℕ → ProbComp BalancedModulus.Desc}
    {maxLen : ℕ → ℕ} (hmax : PolynomiallyBounded maxLen)
    (hbig : ∀ k > 7, ∀ d ∈ (ProbComp.eval (bigGen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin
      (dcrRealGame fun k => ProbComp.eval (paillierScaleGen bigGen k))
      (dcrRandomGame fun k => ProbComp.eval (paillierScaleGen bigGen k))
      Paillier.WithinDCRControl controlDecaySurface)
    (hDCRUpTo : Game.IndistinguishableWithin
      (dcrRealGame fun k => ProbComp.eval (paillierScaleGen bigGen k))
      (dcrRandomGame fun k => ProbComp.eval (paillierScaleGen bigGen k))
      (fun k b D => WithinControlProfileUpTo encModulusChallengeInput encBool maxLen k b
        fun x => D x.1 x.2)
      stageBudgetDecaySurface) :
    ∃ n₀ ≥ 7, ∀ n ≥ n₀,
      Encryption.advantage
          (Encryption.gameOn Paillier.validMessages (Paillier.keyGen (paillierScaleGen bigGen))
            Paillier.encrypt paillierFirstBitAdv) n ≤ 21 / 64 ∧
        (21 / 64 : ℝ≥0) < 1 := by
  have hsize := paillierScaleGen_size hbig
  obtain ⟨k₁, s₁, c₁, d₁, hprof⟩ := Paillier.indcpaControlWithin_paillier hsize hDCR
  obtain ⟨k₂, s₂, c₂, d₂, hup⟩ := Paillier.indcpaControlWithin_upTo_paillier hsize hDCRUpTo
  obtain ⟨B, hbC, hbG, -, -, hB, hmake⟩ := firstBitAdv_stageControl encNat 0 1
  obtain ⟨makeBudget, hBud, hnegBud⟩ := hmake c₂ d₂ hmax
  have hnegProf : Negligible fun n => controlDecaySurface n
      (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) :=
    negligible_controlDecaySurface _ (Encryption.polynomiallyBounded_twoStageWrapperSteps hbC hbG)
  obtain ⟨N₁, hN₁⟩ := eventually_le_one_div_of_negligible hnegProf (k := 8) (by decide)
  obtain ⟨N₂, hN₂⟩ := eventually_le_one_div_of_negligible (hnegBud k₂ s₂) (k := 8) (by decide)
  refine ⟨max 7 (max N₁ N₂), le_max_left _ _, fun n hn => ?_⟩
  have hn7 : 7 ≤ n := (le_max_left 7 (max N₁ N₂)).trans hn
  have hle₁ := hprof n B paillierFirstBitAdv (hB n)
  have hle₂ := hup n (makeBudget n) paillierFirstBitAdv (hBud n).2.2
  have h10 : (10 : ℝ≥0) / 2 ^ n ≤ 5 / 64 := by
    have hpow : (2 ^ 7 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn7
    calc (10 : ℝ≥0) / 2 ^ n ≤ 10 / 2 ^ 7 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 5 / 64 := by norm_num
  have hbound₁ : 2 * controlDecaySurface n
      (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) + 10 / 2 ^ n ≤ 21 / 64 := by
    have hε := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 7 _).trans hn))
    have hhalf : 2 * controlDecaySurface n
        (Encryption.twoStageWrapperControlProfile k₁ s₁ c₁ d₁ B) ≤ 1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 5 / 64 := add_le_add hhalf h10
      _ = 21 / 64 := by norm_num
  have hbound₂ : 2 * stageBudgetDecaySurface n
      (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) +
      10 / 2 ^ n ≤ 21 / 64 := by
    have hε := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right 7 _).trans hn))
    have hhalf : 2 * stageBudgetDecaySurface n
        (Encryption.twoStageWrapperControlBudget k₂ s₂ c₂ d₂ (makeBudget n) (maxLen n)) ≤
        1 / 4 := by
      calc _ ≤ 2 * (1 / (8 : ℝ≥0)) := mul_le_mul_of_nonneg_left hε zero_le
        _ = 1 / 4 := by norm_num
    calc _ ≤ 1 / 4 + 5 / 64 := add_le_add hhalf h10
      _ = 21 / 64 := by norm_num
  have _ := hle₂.trans hbound₂
  exact ⟨hle₁.trans hbound₁, by norm_num⟩

/-- Cramer–Shoup concrete `< 1` regime evaluation along `controlDecaySurface` on
`schnorrScaleDesc bigD` (matching `d359` through `n = 8` and growing order `≥ 2 ^ n` thereafter),
with explicit keyed hash `csTestHash`, `SchnorrGroup.isElem`, and checked witness `csFirstBitAdv`,
exercising both `of_reduction_le` and `of_baseDDH_reduction_le`. -/
private theorem cramerShoup_concrete_lt_one {bigD : ℕ → schnorrGroups.Desc}
    (hbig : ∀ k > 8, 2 ^ k ≤ schnorrGroups.order (bigD k))
    (hDDH : Game.IndistinguishableWithin
      (schnorrGroups.ddhRealGame fun n => PMF.pure (schnorrScaleDesc bigD n))
      (schnorrGroups.ddhRandomGame fun n => PMF.pure (schnorrScaleDesc bigD n))
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups) controlDecaySurface)
    (hDDHWithKey : Game.IndistinguishableWithin
      (schnorrGroups.withKey.ddhRealGame
        (schnorrGroups.withKeySetup (fun n => PMF.pure (schnorrScaleDesc bigD n)) id))
      (schnorrGroups.withKey.ddhRandomGame
        (schnorrGroups.withKeySetup (fun n => PMF.pure (schnorrScaleDesc bigD n)) id))
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups.withKey) controlDecaySurface)
    (hCR : Game.SuccWithin
      (collisionGameFor
        (schnorrGroups.withKeySetup (fun n => PMF.pure (schnorrScaleDesc bigD n)) id)
        (schnorrGroups.withKey.cramerShoupHashMod csTestHash)
        fun _ => schnorrGroups.withKey.isCramerShoupHashInput false
          (schnorrGroups.isElemWithKey SchnorrGroup.isElem))
      (WithinCollisionControl schnorrGroups.withKey.encDesc) controlDecaySurface) :
    ∃ n₀ ≥ 8, ∀ n ≥ n₀,
      Game.advantage
          (ProbComp.eval (Encryption.cca2GameOn
            (schnorrGroups.cramerShoupValid SchnorrGroup.isElem (schnorrScaleDesc bigD))
            encBits (schnorrGroups.cramerShoupKeyGenProb (schnorrScaleDesc bigD) id)
            (schnorrGroups.cramerShoupEncryptProb csTestHash (schnorrScaleDesc bigD))
            (schnorrGroups.cramerShoupDecryptOpt csTestHash SchnorrGroup.isElem
              (schnorrScaleDesc bigD))
            csFirstBitAdv false n))
          (ProbComp.eval (Encryption.cca2GameOn
            (schnorrGroups.cramerShoupValid SchnorrGroup.isElem (schnorrScaleDesc bigD))
            encBits (schnorrGroups.cramerShoupKeyGenProb (schnorrScaleDesc bigD) id)
            (schnorrGroups.cramerShoupEncryptProb csTestHash (schnorrScaleDesc bigD))
            (schnorrGroups.cramerShoupDecryptOpt csTestHash SchnorrGroup.isElem
              (schnorrScaleDesc bigD))
            csFirstBitAdv true n)) ≤
          (1 : ℝ≥0) / 4 + 2 / 179 + 29 / 128 ∧
        (1 : ℝ≥0) / 4 + 2 / 179 + 29 / 128 < 1 := by
  have hkeyLen : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hm := schnorrScaleOrder_le hbig
  have hdirect := schnorrGroups.indcca2ControlWithin_cramerShoup_of_reduction_le
    SchnorrGroup.isElem_eq_true_iff (schnorrScaleDesc bigD) id hDDHWithKey hCR
    schnorrScaleOrder_pos hm
  obtain ⟨kGlue, sGlue, c, dGlue, hbase⟩ :=
    schnorrGroups.indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le
      SchnorrGroup.isElem_eq_true_iff (schnorrScaleDesc bigD) hkeyLen hDDH hCR
      schnorrScaleOrder_pos hm
  obtain ⟨r, hq1, hq2, hrDDH, hrCR, hWithin⟩ :=
    csFirstBitAdv_withinCramerShoup computableInPolyTime_csTestHash
  have hnegDDH : Negligible fun n => controlDecaySurface n r.ddh :=
    negligible_controlDecaySurface _ hrDDH
  have hnegCR : Negligible fun n => controlDecaySurface n r.collision :=
    negligible_controlDecaySurface _ hrCR
  have hnegBase : Negligible fun n => controlDecaySurface n
      (PrimeOrderGroupFamily.ddhSampleKeyControlProfile kGlue sGlue c dGlue r.ddh) :=
    negligible_controlDecaySurface _
      (PrimeOrderGroupFamily.polynomiallyBounded_ddhSampleKeySteps hrDDH)
  obtain ⟨N₁, hN₁⟩ := eventually_le_one_div_of_negligible hnegDDH (k := 16) (by decide)
  obtain ⟨N₂, hN₂⟩ := eventually_le_one_div_of_negligible hnegCR (k := 16) (by decide)
  obtain ⟨N₃, hN₃⟩ := eventually_le_one_div_of_negligible hnegBase (k := 16) (by decide)
  refine ⟨max 8 (max N₁ (max N₂ N₃)), le_max_left _ _, fun n hn => ?_⟩
  have hn8 : 8 ≤ n := (le_max_left 8 _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right 8 _).trans hn)
  have hnN₂ : N₂ ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 8 _).trans hn))
  have hnN₃ : N₃ ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 8 _).trans hn))
  have hA := hWithin
    (schnorrGroups.withKeySetup (fun n => PMF.pure (schnorrScaleDesc bigD n)) id) n
  have hle₁ := hdirect n r csFirstBitAdv hA
  have hle₂ := hbase n r csFirstBitAdv hA
  have hmDiv : ((2 * r.q1 + 2 * r.q2 + 2 : ℕ) : ℝ≥0) / (schnorrScaleOrder n : ℝ≥0) ≤ 2 / 179 := by
    simp only [hq1, hq2]
    have hge : (179 : ℝ≥0) ≤ (schnorrScaleOrder n : ℝ≥0) :=
      Nat.cast_le.mpr (schnorrScaleOrder_ge_179 n)
    calc ((2 * 0 + 2 * 0 + 2 : ℕ) : ℝ≥0) / (schnorrScaleOrder n : ℝ≥0)
        = (2 : ℝ≥0) / (schnorrScaleOrder n : ℝ≥0) := by norm_num
      _ ≤ 2 / 179 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
  have h58 : (58 : ℝ≥0) / 2 ^ n ≤ 29 / 128 := by
    have hpow : (2 ^ 8 : ℝ≥0) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn8
    calc (58 : ℝ≥0) / 2 ^ n ≤ 58 / 2 ^ 8 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) hpow
      _ = 29 / 128 := by norm_num
  have hCRle : controlDecaySurface n r.collision ≤ 1 / (16 : ℝ≥0) := by simpa using hN₂ n hnN₂
  have hbound₁ : PrimeOrderGroupFamily.cramerShoupConcreteBound
      controlDecaySurface controlDecaySurface schnorrScaleOrder n r ≤
      1 / 4 + 2 / 179 + 29 / 128 := by
    have hDle : controlDecaySurface n r.ddh ≤ 1 / (16 : ℝ≥0) := by simpa using hN₁ n hnN₁
    dsimp only [PrimeOrderGroupFamily.cramerShoupConcreteBound]
    calc _ ≤ 2 * (1 / (16 : ℝ≥0)) + 2 * (1 / (16 : ℝ≥0)) + 2 / 179 + 29 / 128 := by gcongr
      _ = 1 / 4 + 2 / 179 + 29 / 128 := by norm_num
  have hbound₂ : PrimeOrderGroupFamily.cramerShoupConcreteBound
      (fun n B => controlDecaySurface n
        (PrimeOrderGroupFamily.ddhSampleKeyControlProfile kGlue sGlue c dGlue B))
      controlDecaySurface schnorrScaleOrder n r ≤
      1 / 4 + 2 / 179 + 29 / 128 := by
    have hDle : controlDecaySurface n
        (PrimeOrderGroupFamily.ddhSampleKeyControlProfile kGlue sGlue c dGlue r.ddh) ≤
        1 / (16 : ℝ≥0) := by simpa using hN₃ n hnN₃
    dsimp only [PrimeOrderGroupFamily.cramerShoupConcreteBound]
    calc _ ≤ 2 * (1 / (16 : ℝ≥0)) + 2 * (1 / (16 : ℝ≥0)) + 2 / 179 + 29 / 128 := by gcongr
      _ = 1 / 4 + 2 / 179 + 29 / 128 := by norm_num
  have _ := hle₂.trans hbound₂
  exact ⟨hle₁.trans hbound₁, by norm_num⟩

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
    (adv : Encryption.Adversary)
    {bLarge : ControlProfile} (hlarge : 2 ^ 6 ≤ bLarge.tapes + bLarge.states + bLarge.profile 6)
    {sb : StageControlBudget} (hbigB : 2 ^ 7 ≤ sb.tapes + sb.states + sb.steps) :
    ¬ ComputesInControlTimeOn input output b.tapes 0 t prog ∧
      ¬ GoldwasserMicali.WithinQRControl n b Dqr ∧
      ¬ Paillier.WithinDCRControl n b Ddcr ∧
      ¬ PrimeOrderGroupFamily.WithinDDHControl schnorrGroups n b Dddh ∧
      ¬ WithinCollisionControl encParam n b finder ∧
      ¬ Encryption.WithinStageControl encBool n B adv ∧
      (1 : ℝ≥0) ≤ controlDecaySurface 6 bLarge ∧
      (1 : ℝ≥0) ≤ stageBudgetDecaySurface 7 sb :=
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
                     exact not_computesInControlTimeOn_zero_states h,
    one_le_controlDecaySurface hlarge,
    one_le_stageBudgetDecaySurface hbigB⟩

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

/-! ### Asymptotic recovery smoke checks along `controlDecaySurface` -/

private theorem asymptotic_recovery_smoke_checks
    {genGm : ℕ → ProbComp ModulusDesc}
    {genPaillier : ℕ → ProbComp BalancedModulus.Desc}
    {setupGroup : ℕ → PMF schnorrGroups.Desc}
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {setupCR : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d} {valid : ℕ → Param → List Bool → Bool}
    (hsizeGm : ∀ n, ∀ d ∈ (ProbComp.eval (genGm n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin (qrRealGame fun k => ProbComp.eval (genGm k))
      (qrIdealGame fun k => ProbComp.eval (genGm k))
      GoldwasserMicali.WithinQRControl controlDecaySurface)
    (hsizeP : ∀ n, ∀ d ∈ (ProbComp.eval (genPaillier n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun n => ProbComp.eval (genPaillier n))
      (dcrRandomGame fun n => ProbComp.eval (genPaillier n))
      Paillier.WithinDCRControl controlDecaySurface)
    (hDDH : Game.IndistinguishableWithin (schnorrGroups.ddhRealGame setupGroup)
      (schnorrGroups.ddhRandomGame setupGroup)
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups) controlDecaySurface)
    (hCR : Game.SuccWithin (collisionGameFor setupCR H valid)
      (WithinCollisionControl encParam) controlDecaySurface) :
    Encryption.INDCPA (GoldwasserMicali.textbookKeyGen genGm) GoldwasserMicali.encrypt ∧
      QuadraticResiduosityHard (fun k => ProbComp.eval (genGm k)) ∧
      Encryption.INDCPAOn Paillier.validMessages encNat (Paillier.keyGen genPaillier)
        Paillier.encrypt ∧
      DCR (fun n => ProbComp.eval (genPaillier n)) ∧
      schnorrGroups.DDH setupGroup ∧
      CollisionResistantForOn encParam setupCR H valid :=
  ⟨GoldwasserMicali.indcpa_textbookGoldwasserMicali_of_controlWithin hsizeGm hQR
      negligible_controlDecaySurface,
    GoldwasserMicali.quadraticResiduosityHard_of_controlWithin hQR
      negligible_controlDecaySurface,
    Paillier.indcpaOn_paillier_of_controlWithin hsizeP hDCR negligible_controlDecaySurface,
    Paillier.dcr_of_controlWithin hDCR negligible_controlDecaySurface,
    PrimeOrderGroupFamily.ddh_of_controlWithin hDDH negligible_controlDecaySurface,
    collisionResistantForOn_of_controlWithin hCR negligible_controlDecaySurface⟩

end CslibFrontierTests.Crypto.ConcretePkeSuite
