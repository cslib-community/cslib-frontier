/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CramerShoup.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen.Concrete
import CslibFrontier.Crypto.Computational.Paillier.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete tests for finite-control PKE transfers and Cramer–Shoup reduction steps

Standalone private regression suite (`-- upstream: local-only (tests)`, zero public imports, zero
exported declarations) exercising:

* Ciphertext-reading two-stage adversaries `gmFirstBitAdv` and `paillierFirstBitAdv` whose guessing
  stage inspects the first bit of `ct`, satisfying `WithinStageControl` and `WithinStageControlUpTo`
  with strictly distinct `(choose, guess)` budgets.
* Concrete `< 1` regime evaluations:
  * textbook Goldwasser–Micali (`indcpaControlWithin_textbookGoldwasserMicali`,
    `indcpaControlWithin_upTo_textbookGoldwasserMicali`) at `n = 6` on `(127, 131)` with `ε = 1/8`
    and advantage `≤ 7 / 16 < 1`;
  * Paillier (`indcpaControlWithin_paillier`, `indcpaControlWithin_upTo_paillier`) with a valid
    7-bit balanced prime pair `(113, 127)` and `n = 7`, `ε = 1/8` giving advantage `≤ 21 / 64 < 1`;
  * Multiplicative Cramer–Shoup (`indcca2ControlWithin_cramerShoup_of_reduction_le`,
    `indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le`) on the Schnorr subgroup of order
    `179` modulo `359` at `n = 8`, `q1 = 1`, `q2 = 1`, `εDDH = 1/16`, `εCR = 1/16` giving
    advantage `< 1`.
* Finite-control `#5285` non-vacuity: zero-state rejections across `ComputesInControlTimeOn`,
  `WithinQRControl`, `WithinDCRControl`, `WithinDDHControl`, `WithinCollisionControl`, and
  `WithinStageControl`, plus concrete refutation of `WithinQRControl` security at `1 / 2` on a fixed
  modulus via `factorToQR` and `Game.IndistinguishableWithin.not_of_lt`.
* Asymptotic recovery smoke checks (`indcpa_textbookGoldwasserMicali_of_controlWithin`,
  `quadraticResiduosityHard_of_controlWithin`, `indcpaOn_paillier_of_controlWithin`,
  `dcr_of_controlWithin`, `ddh_of_controlWithin`, `collisionResistantForOn_of_controlWithin`)
  against a nontrivial `(tapes, states, profile n)` error surface.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePkeSuite

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared numeric and modulus fixtures -/

private theorem pow_two_le_imp_le_size {k p : ℕ} (h : 2 ^ k ≤ p) : k ≤ p.size := by
  have hlt : 2 ^ k < 2 ^ p.size := lt_of_le_of_lt h (Nat.lt_size_self p)
  exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp hlt).le

private theorem size_eq_seven {m : ℕ} (h₁ : 2 ^ 6 ≤ m) (h₂ : m < 2 ^ 7) : m.size = 7 :=
  le_antisymm (Nat.size_le.mpr h₂) (Nat.lt_size.mpr h₁)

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
    refine ⟨le_trans hk (pow_two_le_imp_le_size (k := 6) (by dsimp [d127]; norm_num)),
      le_trans hk (pow_two_le_imp_le_size (k := 6) (by dsimp [d127]; norm_num))⟩
  · simp only [gmScaleGen, hk, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hd
    subst hd
    dsimp only [bigGmModulus]
    have hp := (Classical.choose_spec (Nat.exists_infinite_primes (max 3 (2 ^ k)))).1
    have hq := (Classical.choose_spec
      (Nat.exists_infinite_primes
        (Classical.choose (Nat.exists_infinite_primes (max 3 (2 ^ k))) + 1))).1
    exact ⟨pow_two_le_imp_le_size (le_trans (le_max_right 3 (2 ^ k)) hp),
      pow_two_le_imp_le_size (le_trans (le_max_right 3 (2 ^ k)) (by omega))⟩

/-- Valid 7-bit balanced prime pair `(113, 127)` for Paillier checks. -/
private def d113_127 : BalancedModulus.Desc :=
  ⟨(113, 127), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (size_eq_seven (by norm_num) (by norm_num)).trans
      (size_eq_seven (by norm_num) (by norm_num)).symm⟩⟩

private theorem d113_127_size : d113_127.p.size = 7 ∧ d113_127.q.size = 7 :=
  ⟨size_eq_seven (by dsimp [d113_127]; norm_num) (by dsimp [d113_127]; norm_num),
    size_eq_seven (by dsimp [d113_127]; norm_num) (by dsimp [d113_127]; norm_num)⟩

/-- Schnorr subgroup of prime order `179` in `(ZMod 359)ˣ`, generated by `2`. -/
private def d359 : schnorrGroups.Desc :=
  ⟨(359, 179, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private def d359Fam : ℕ → schnorrGroups.Desc := fun _ => d359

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

private theorem firstBitAdv_stageControl {Msg : Type} (encMsg : Msg ↪ List Bool) (m₀ m₁ : Msg)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) :
    ∃ B : Encryption.StageControlProfile,
      B.choose.tapes ≠ B.guess.tapes ∧ B.choose.states ≠ B.guess.states ∧
      (∀ n, Encryption.WithinStageControl encMsg n B (firstBitAdv m₀ m₁)) ∧
      ∃ (makeBudget : ℕ → Encryption.StageControlBudgets),
        ∀ n, (makeBudget n).choose.tapes ≠ (makeBudget n).guess.tapes ∧
          (makeBudget n).choose.states ≠ (makeBudget n).guess.states ∧
          Encryption.WithinStageControlUpTo encMsg chooseLen guessLen n (makeBudget n)
            (firstBitAdv m₀ m₁) := by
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
  let makeBudget : ℕ → Encryption.StageControlBudgets := fun n =>
    let bc : StageControlBudget := ⟨t₁, s₁, gluePoly c₁ d₁ (chooseLen n)⟩
    let bg : StageControlBudget :=
      ⟨t₁ + t₂ + 1, s₁ + s₂ + 1, gluePoly c₂ d₂ (guessLen n bc.steps)⟩
    ⟨bc, bg⟩
  refine ⟨⟨bChoose, bGuess⟩, by dsimp [bChoose, bGuess]; omega, by dsimp [bChoose, bGuess]; omega,
    hsub, makeBudget, fun n => ?_⟩
  refine ⟨by dsimp [makeBudget]; omega, by dsimp [makeBudget]; omega,
    ⟨gluePoly c₁ d₁, fun m hm => gluePoly_mono le_rfl le_rfl hm, hc₁⟩,
    ⟨gluePoly c₂ d₂, fun m hm => gluePoly_mono le_rfl le_rfl hm, hc₂'⟩⟩

/-! ### Concrete `< 1` regime evaluations -/

/-- Textbook Goldwasser–Micali concrete `< 1` evaluations (`WithinStageControl` and scalar
`WithinStageControlUpTo`) at `n = 6` on `gmScaleGen` (`(127, 131)` at `n = 6`), obtaining
advantage `≤ 7 / 16 < 1` on ciphertext-reading `gmFirstBitAdv`. -/
private theorem gm_concrete_lt_one_n6 {maxLen : ℕ → ℕ}
    (hQR : Game.IndistinguishableWithin
      (fun D k => qrRealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      (fun D k => qrIdealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      GoldwasserMicali.WithinQRControl (fun _ _ => 1 / 8))
    (hQRUpTo : Game.IndistinguishableWithin
      (fun D k => qrRealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      (fun D k => qrIdealGame (fun j => ProbComp.eval (gmScaleGen j)) D k)
      (fun k b D => WithinControlProfileUpTo encQRInput encBool maxLen k b
        fun x => D x.1 x.2)
      (fun _ _ => 1 / 8)) :
    Encryption.advantage
        (Encryption.game (GoldwasserMicali.textbookKeyGen gmScaleGen)
          GoldwasserMicali.encrypt gmFirstBitAdv) 6 ≤ 7 / 16 ∧
      (7 / 16 : ℝ≥0) < 1 := by
  obtain ⟨_, _, _, _, hprof⟩ :=
    GoldwasserMicali.indcpaControlWithin_textbookGoldwasserMicali gmScaleGen_size hQR
  obtain ⟨_, _, c, d, hup⟩ :=
    GoldwasserMicali.indcpaControlWithin_upTo_textbookGoldwasserMicali gmScaleGen_size hQRUpTo
  obtain ⟨B, -, -, hB, makeBudget, hBud⟩ := firstBitAdv_stageControl encBool false true
    (fun k => gluePoly c d (maxLen k))
    (fun k tC => Encryption.stageGuessControlLen c d tC (maxLen k))
  have hle₁ := hprof 6 B gmFirstBitAdv (hB 6)
  have hle₂ := hup 6 (makeBudget 6) gmFirstBitAdv (hBud 6).2.2
  have hnum : 2 * ((1 : ℝ≥0) / 8) + 12 / 2 ^ 6 = 7 / 16 := by norm_num
  have _ : Encryption.advantage
      (Encryption.game (GoldwasserMicali.textbookKeyGen gmScaleGen)
        GoldwasserMicali.encrypt gmFirstBitAdv) 6 ≤ 7 / 16 :=
    hle₂.trans hnum.le
  exact ⟨hle₁.trans hnum.le, by norm_num⟩

/-- Paillier concrete `< 1` evaluations (`WithinStageControl` and `WithinStageControlUpTo`) at
`n = 7` (matching the 7-bit balanced primes `d113_127`), obtaining advantage `≤ 21 / 64 < 1` on
ciphertext-reading `paillierFirstBitAdv`. -/
private theorem paillier_concrete_lt_one_n7 {gen : ℕ → ProbComp BalancedModulus.Desc}
    {maxLen : ℕ → ℕ}
    (hsize : ∀ k, ∀ d ∈ (ProbComp.eval (gen k)).support, k ≤ d.p.size ∧ k ≤ d.q.size)
    (hDCR : Game.IndistinguishableWithin (dcrRealGame fun k => ProbComp.eval (gen k))
      (dcrRandomGame fun k => ProbComp.eval (gen k)) Paillier.WithinDCRControl
      (fun _ _ => 1 / 8))
    (hDCRUpTo : Game.IndistinguishableWithin (dcrRealGame fun k => ProbComp.eval (gen k))
      (dcrRandomGame fun k => ProbComp.eval (gen k))
      (fun k b D => WithinControlProfileUpTo encModulusChallengeInput encBool maxLen k b
        fun x => D x.1 x.2)
      (fun _ _ => 1 / 8)) :
    Encryption.advantage
        (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt
          paillierFirstBitAdv) 7 ≤ 21 / 64 ∧
      (21 / 64 : ℝ≥0) < 1 := by
  obtain ⟨_, _, _, _, hprof⟩ := Paillier.indcpaControlWithin_paillier hsize hDCR
  obtain ⟨_, _, c, d, hup⟩ := Paillier.indcpaControlWithin_upTo_paillier hsize hDCRUpTo
  obtain ⟨B, -, -, hB, makeBudget, hBud⟩ := firstBitAdv_stageControl encNat 0 1
    (fun k => gluePoly c d (maxLen k))
    (fun k tC => Encryption.stageGuessControlLen c d tC (maxLen k))
  have hle₁ := hprof 7 B paillierFirstBitAdv (hB 7)
  have hle₂ := hup 7 (makeBudget 7) paillierFirstBitAdv (hBud 7).2.2
  have hnum : 2 * ((1 : ℝ≥0) / 8) + 10 / 2 ^ 7 = 21 / 64 := by norm_num
  have _ : Encryption.advantage
      (Encryption.gameOn Paillier.validMessages (Paillier.keyGen gen) Paillier.encrypt
        paillierFirstBitAdv) 7 ≤ 21 / 64 :=
    hle₂.trans hnum.le
  exact ⟨hle₁.trans hnum.le, by norm_num⟩

/-- Cramer–Shoup concrete `< 1` evaluation at `n = 8` on the Schnorr subgroup `d359` (`q = 179`),
`q1 = q2 = 1`, `εDDH = 1 / 16`, `εCR = 1 / 16`, exercising both `of_reduction_le` and
`of_baseDDH_reduction_le`. -/
private theorem cramerShoup_concrete_lt_one_n8
    {H : schnorrGroups.withKey.Desc × List Bool → List Bool}
    {isElem : schnorrGroups.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (schnorrGroups.encode d))
    (hkeyLen : ComputableInPolyTime (fun _ : ℕ => 8) encUnary encUnary)
    (hDDH : Game.IndistinguishableWithin (schnorrGroups.ddhRealGame (fun _ => PMF.pure d359))
      (schnorrGroups.ddhRandomGame (fun _ => PMF.pure d359))
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups) (fun _ _ => 1 / 16))
    (hDDHWithKey : Game.IndistinguishableWithin
      (schnorrGroups.withKey.ddhRealGame
        (schnorrGroups.withKeySetup (fun _ => PMF.pure d359) (fun _ => 8)))
      (schnorrGroups.withKey.ddhRandomGame
        (schnorrGroups.withKeySetup (fun _ => PMF.pure d359) (fun _ => 8)))
      (PrimeOrderGroupFamily.WithinDDHControl schnorrGroups.withKey) (fun _ _ => 1 / 16))
    (hCR : Game.SuccWithin
      (collisionGameFor (schnorrGroups.withKeySetup (fun _ => PMF.pure d359) (fun _ => 8))
        (schnorrGroups.withKey.cramerShoupHashMod H)
        fun _ => schnorrGroups.withKey.isCramerShoupHashInput false
          (schnorrGroups.isElemWithKey isElem))
      (WithinCollisionControl schnorrGroups.withKey.encDesc) (fun _ _ => 1 / 16))
    (adversary : Encryption.WordCCA2Adversary)
    (r : PrimeOrderGroupFamily.CramerShoupControlResources)
    (hq1 : r.q1 = 1) (hq2 : r.q2 = 1)
    (hA : schnorrGroups.withKey.WithinCramerShoupControlResources false Prod.snd (fun _ => [])
      (schnorrGroups.withKeySetup (fun _ => PMF.pure d359) (fun _ => 8)) H
      (schnorrGroups.isElemWithKey isElem) 8 r adversary.toADUnit) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2GameOn (schnorrGroups.cramerShoupValid isElem d359Fam)
          encBits (schnorrGroups.cramerShoupKeyGenProb d359Fam (fun _ => 8))
          (schnorrGroups.cramerShoupEncryptProb H d359Fam)
          (schnorrGroups.cramerShoupDecryptOpt H isElem d359Fam) adversary false 8))
        (ProbComp.eval (Encryption.cca2GameOn (schnorrGroups.cramerShoupValid isElem d359Fam)
          encBits (schnorrGroups.cramerShoupKeyGenProb d359Fam (fun _ => 8))
          (schnorrGroups.cramerShoupEncryptProb H d359Fam)
          (schnorrGroups.cramerShoupDecryptOpt H isElem d359Fam) adversary true 8)) ≤
        (1 : ℝ≥0) / 4 + 6 / 179 + 29 / 128 ∧
      (1 : ℝ≥0) / 4 + 6 / 179 + 29 / 128 < 1 := by
  have hm0 : ∀ _n : ℕ, (0 : ℕ) < 179 := fun _ => by decide
  have hm : ∀ n : ℕ, 179 ≤ schnorrGroups.order (d359Fam n) := fun _ => le_rfl
  have hdirect := schnorrGroups.indcca2ControlWithin_cramerShoup_of_reduction_le hmem d359Fam
    (fun _ => 8) hDDHWithKey hCR hm0 hm
  obtain ⟨_, _, _, _, hbase⟩ :=
    schnorrGroups.indcca2ControlWithin_cramerShoup_of_baseDDH_reduction_le hmem d359Fam hkeyLen hDDH
      hCR hm0 hm
  have hle₁ := hdirect 8 r adversary hA
  have hle₂ := hbase 8 r adversary hA
  have hnum : PrimeOrderGroupFamily.cramerShoupConcreteBound
      (fun _ _ => (1 : ℝ≥0) / 16) (fun _ _ => 1 / 16) (fun _ => 179) 8 r =
      1 / 4 + 6 / 179 + 29 / 128 := by
    simp only [PrimeOrderGroupFamily.cramerShoupConcreteBound, hq1, hq2]
    norm_num
  have _ : Game.advantage _ _ ≤ (1 : ℝ≥0) / 4 + 6 / 179 + 29 / 128 := hle₂.trans hnum.le
  exact ⟨hle₁.trans hnum.le, by norm_num⟩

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

/-! ### Asymptotic recovery smoke checks along resource-dependent surfaces -/

private noncomputable def controlDecaySurface (n : ℕ) (b : ControlProfile) : ℝ≥0 :=
  ((b.tapes + b.states + b.profile n : ℕ) : ℝ≥0) / 2 ^ n

private theorem negligible_controlDecaySurface (b : ControlProfile)
    (hb : PolynomiallyBounded b.profile) :
    Negligible (fun n => controlDecaySurface n b) :=
  ((PolynomiallyBounded.const (b.tapes + b.states)).add hb).negligible_div_two_pow

private theorem asymptotic_recovery_smoke_checks
    {genGm : ℕ → ProbComp ModulusDesc}
    {genPaillier : ℕ → ProbComp BalancedModulus.Desc}
    {setupGroup : ℕ → PMF schnorrGroups.Desc}
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool} {setupCR : ℕ → PMF Param}
    {H : (d : Param) → List Bool → Digest d} {valid : ℕ → Param → List Bool → Bool}
    (hsizeGm : ∀ n, ∀ d ∈ (ProbComp.eval (genGm n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : Game.IndistinguishableWithin
      (fun D n => qrRealGame (fun k => ProbComp.eval (genGm k)) D n)
      (fun D n => qrIdealGame (fun k => ProbComp.eval (genGm k)) D n)
      GoldwasserMicali.WithinQRControl controlDecaySurface)
    (hQRSetup : Game.IndistinguishableWithin (qrRealGame fun k => ProbComp.eval (genGm k))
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
    GoldwasserMicali.quadraticResiduosityHard_of_controlWithin hQRSetup
      negligible_controlDecaySurface,
    Paillier.indcpaOn_paillier_of_controlWithin hsizeP hDCR negligible_controlDecaySurface,
    Paillier.dcr_of_controlWithin hDCR negligible_controlDecaySurface,
    PrimeOrderGroupFamily.ddh_of_controlWithin hDDH negligible_controlDecaySurface,
    collisionResistantForOn_of_controlWithin hCR negligible_controlDecaySurface⟩

end CslibFrontierTests.Crypto.ConcretePkeSuite
