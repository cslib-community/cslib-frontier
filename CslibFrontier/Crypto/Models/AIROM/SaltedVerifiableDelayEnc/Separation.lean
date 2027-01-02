/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableDelayEnc.Bounds
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unsalted Separation, Closed `T = 1` Witnesses, and Tightness Attacks

Establishes three kinds of witnesses for salted random-oracle verifiable delay encryption:

1. **Unsalted (`Salt = Unit`) preprocessing attacks** using zero online random-oracle queries:
   `unsaltedVdeLRAdversary` stores `x0 |-> H2((), x_d)` in `S` bits whenever `2 ^ (|X| * mLen) <=
   2 ^ S` and achieves exact left-vs-right advantage `1` and real-vs-ideal advantage
   `1 - 1 / 2 ^ mLen`; `unsaltedVdeSolveAdversary` stores `x0 |-> x_d` whenever
   `|X| ^ |X| <= 2 ^ S` and wins `saltedVdeSolveGame` with exact probability `1`.
2. **Concrete salted-vs-unsalted separations** with non-zero online queries (`d = 2`, `T = 1`):
   `salted_vs_unsalted_vde_lr_separation` (`= 1` unsalted vs `< 1 / 4` salted) and
   `salted_vs_unsalted_vde_solve_separation` (`= 1` unsalted vs `< 1 / 4` salted).
3. **Tightness negative witnesses** proving that `T2 <= d` and `T < d` are exact even with salt
   and `S = 0`: `saltedVdeSeqSolveAdversary` wins `Solve` with probability `1` at `T = d`,
   `saltedVdeSeqKeyAdversary` wins `Key` with probability `1` at `T = d + 1`, and
   `saltedVdeSeqLRAdversary` achieves LR advantage `1` at `(T1, T2) = (0, d + 1)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.unsaltedVdeLRAdversary`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.unsaltedVdeSolveAdversary`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeSeqLRAdversary`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeSeqSolveAdversary`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeSeqKeyAdversary`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.advantage_unsaltedVdeLR_eq_one`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.advantage_unsaltedVdeRealIdeal_eq`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.succProbability_unsaltedVdeSolve_eq_one`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.salted_vs_unsalted_vde_lr_separation`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.salted_vs_unsalted_vde_solve_separation`.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.advantage_saltedVdeSeqLR_eq_one`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.succProbability_saltedVdeSeqSolve_eq_one`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.succProbability_saltedVdeSeqKey_eq_one`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted (`Salt = Unit`) Zero-Query Preprocessing Attacks -/

/-- Zero-query preprocessing adversary against unsalted (`Salt = Unit`) verifiable delay
encryption: stores the mask table `x0 |-> H2((), x_d)` in `S` advice bits, chooses messages
`(0, 1)` (differing at bit `0`), and decrypts in stage 2 with zero oracle queries. -/
public noncomputable def unsaltedVdeLRAdversary {X : Type} [Fintype X] [DecidableEq X]
    {mLen d S : ℕ} (hm : 1 ≤ mLen)
    (hS : Fintype.card (X → BitString mLen) ≤ 2 ^ S) :
    VdeAdversary Unit X Unit mLen d S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS
      (fun x0 => vdeH2 H () (vdeChain H () x0 d le_rfl))
  online σ inp :=
    open scoped Classical in
    match inp with
    | none =>
      let m1 : BitString mLen := fun i => decide (i.val = 0)
      pure (.inl (((fun _ => false), m1), ()))
    | some (_, ct) =>
      let tbl := Function.invFun (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS) σ
      let m' := ct.body + tbl ct.seed
      pure (.inr (m' ⟨0, hm⟩))

/-- `unsaltedVdeLRAdversary` makes `(0, 0)` online random-oracle queries. -/
public theorem isQueryBoundedTwo_unsaltedVdeLRAdversary {X : Type} [Fintype X]
    [DecidableEq X]
    {mLen d S : ℕ} (hm : 1 ≤ mLen)
    (hS : Fintype.card (X → BitString mLen) ≤ 2 ^ S) :
    (unsaltedVdeLRAdversary (d := d) hm hS).IsQueryBoundedTwo 0 0 :=
  fun _ => ⟨.pure _ 0, fun _ _ => .pure _ 0⟩

/-- **Unsalted LR IND-CPA break.** Without salt (`Salt = Unit`), `unsaltedVdeLRAdversary` achieves
exact left-vs-right advantage `1` with zero online queries whenever
`|X -> BitString mLen| <= 2 ^ S`. -/
public theorem advantage_unsaltedVdeLR_eq_one {X : Type} [Fintype X] [Nonempty X]
    [DecidableEq X]
    {mLen d S : ℕ} (hm : 1 ≤ mLen)
    (hS : Fintype.card (X → BitString mLen) ≤ 2 ^ S) :
    Game.advantage (saltedVdeLRGame false d (unsaltedVdeLRAdversary hm hS))
      (saltedVdeLRGame true d (unsaltedVdeLRAdversary hm hS)) = 1 := by
  have hgame : ∀ side : Bool,
      saltedVdeLRGame side d (unsaltedVdeLRAdversary hm hS) = PMF.pure side := by
    intro side
    unfold saltedVdeLRGame airomGame saltedVdeLRExp saltedVdeStage2 unsaltedVdeLRAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_pure, run_sample, run_vdeEncryptM, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS)
        (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS
          (fun x => vdeH2 H () (vdeChain H () x d le_rfl))) =
        fun x => vdeH2 H () (vdeChain H () x d le_rfl) :=
      Function.leftInverse_invFun
        (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS).injective _
    simp only [vdeEncrypt, hinv, BitString.add_cancel_right]
    cases side <;> simp
  rw [hgame false, hgame true]
  simp [Game.advantage, Game.succProbability]

/-- **Unsalted real-vs-ideal IND$-CPA break.** Without salt (`Salt = Unit`),
`unsaltedVdeLRAdversary` achieves exact real-vs-ideal advantage `1 / 2` (matching `1 - 1 / 2` on
bit `0`) with zero online queries. -/
public theorem advantage_unsaltedVdeRealIdeal_eq {X : Type} [Fintype X] [Nonempty X]
    [DecidableEq X]
    {mLen d S : ℕ} (hm : 1 ≤ mLen)
    (hS : Fintype.card (X → BitString mLen) ≤ 2 ^ S) :
    Game.advantage (saltedVdeLRGame false d (unsaltedVdeLRAdversary hm hS))
      (saltedVdeIdealGame d (unsaltedVdeLRAdversary hm hS)) = 1 / 2 := by
  have hR : saltedVdeLRGame false d (unsaltedVdeLRAdversary hm hS) = PMF.pure false := by
    unfold saltedVdeLRGame airomGame saltedVdeLRExp saltedVdeStage2 unsaltedVdeLRAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_pure, run_sample, run_vdeEncryptM, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun x0 _ =>
      ?_).trans (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS)
        (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS
          (fun x => vdeH2 H () (vdeChain H () x d le_rfl))) =
        fun x => vdeH2 H () (vdeChain H () x d le_rfl) :=
      Function.leftInverse_invFun
        (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS).injective _
    simp only [vdeEncrypt, hinv, Pi.add_apply]
    change PMF.pure (false + vdeH2 H () (vdeChain H () x0 d le_rfl) ⟨0, hm⟩ +
      vdeH2 H () (vdeChain H () x0 d le_rfl) ⟨0, hm⟩) = PMF.pure false
    cases vdeH2 H () (vdeChain H () x0 d le_rfl) ⟨0, hm⟩ <;> rfl
  have hI : Game.succProbability (saltedVdeIdealGame d (unsaltedVdeLRAdversary hm hS)) = 1 / 2 := by
    have hpmf : saltedVdeIdealGame d (unsaltedVdeLRAdversary hm hS) =
        (PMF.uniformOfFintype Bool) := by
      unfold saltedVdeIdealGame airomGame saltedVdeIdealExp saltedVdeStage2 unsaltedVdeLRAdversary
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
        fun H _ => ?_).trans (PMF.bind_const _ _)
      simp only [run_bind, run_pure, run_sample, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
        fun _ _ => ?_).trans (PMF.bind_const _ _)
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.uniformOfFintype Bool)
        fun x0 _ => ?_).trans (PMF.bind_const _ _)
      let tbl := Function.invFun (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS)
        (BitString.fintypeEncodingOfCardLe (X → BitString mLen) hS
          (fun x => vdeH2 H () (vdeChain H () x d le_rfl)))
      let p : PMF Bool := (PMF.uniformOfFintype (BitString mLen)).bind fun r =>
        PMF.pure ((r + tbl x0) ⟨0, hm⟩)
      have hsym : p true = p false := by
        dsimp only [p]
        simp only [PMF.bind_apply]
        let mask : BitString mLen := fun i => decide (i.val = 0)
        rw [← Equiv.tsum_eq (Equiv.addRight mask)]
        refine tsum_congr fun r => ?_
        simp only [PMF.uniformOfFintype_apply, Equiv.coe_addRight, PMF.pure_apply]
        have hflip : ((r + mask) + tbl x0) ⟨0, hm⟩ = !((r + tbl x0) ⟨0, hm⟩) := by
          change ((r ⟨0, hm⟩) + true) + tbl x0 ⟨0, hm⟩ = !((r ⟨0, hm⟩) + tbl x0 ⟨0, hm⟩)
          cases r ⟨0, hm⟩ <;> cases tbl x0 ⟨0, hm⟩ <;> decide
        rw [hflip]
        cases (r + tbl x0) ⟨0, hm⟩ <;> simp
      have hsum : p true + p false = 1 := by
        have ht := p.tsum_coe
        rwa [tsum_fintype, Fintype.sum_bool] at ht
      have h2 : (2 : ENNReal) * p true = 1 := by simpa [two_mul, ← hsym] using hsum
      have hpt : p true = 2⁻¹ := by
        have h := congrArg (fun x : ENNReal => (2 : ENNReal)⁻¹ * x) h2
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
          mul_one] at h
        exact h
      exact PMF.ext fun b => by
        change p b = PMF.uniformOfFintype Bool b
        cases b
        · rw [← hsym, hpt]; simp [PMF.uniformOfFintype_apply]
        · rw [hpt]; simp [PMF.uniformOfFintype_apply]
    rw [Game.succProbability, hpmf]
    simp [PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
  apply NNReal.coe_injective
  rw [Game.coe_advantage, Game.coe_succProbability, hR, show Pr[PMF.pure false] = (0 : ℝ) by simp,
    hI]
  norm_num

/-- Zero-query preprocessing adversary against unsalted (`Salt = Unit`) `Solve`: stores the
endpoint map `x0 |-> vdeChain H () x0 d` in `S` advice bits whenever `|X -> X| <= 2 ^ S`. -/
public noncomputable def unsaltedVdeSolveAdversary {X : Type} [Fintype X] [Nonempty X]
    [DecidableEq X]
    {mLen d S : ℕ} (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    AIROMAdversary (VdeDomain Unit X d) (VdeRange X mLen) S (Unit × X) X where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (X → X) hS (fun x0 => vdeChain H () x0 d le_rfl)
  online σ inp :=
    open scoped Classical in
    let tbl := Function.invFun (BitString.fintypeEncodingOfCardLe (X → X) hS) σ
    pure (tbl inp.2)

/-- `unsaltedVdeSolveAdversary` makes zero online random-oracle queries. -/
public theorem isQueryBounded_unsaltedVdeSolveAdversary {X : Type} [Fintype X] [Nonempty X]
    [DecidableEq X]
    {mLen d S : ℕ} (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    (unsaltedVdeSolveAdversary (mLen := mLen) (d := d) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted `Solve` break.** Without salt (`Salt = Unit`), `unsaltedVdeSolveAdversary` wins
`saltedVdeSolveGame d` with exact probability `1` using zero online queries. -/
public theorem succProbability_unsaltedVdeSolve_eq_one {X : Type} [Fintype X] [Nonempty X]
    [DecidableEq X]
    {mLen d S : ℕ} (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    Game.succProbability (saltedVdeSolveGame d
      (unsaltedVdeSolveAdversary (mLen := mLen) hS)) = 1 := by
  have hgame : saltedVdeSolveGame d (unsaltedVdeSolveAdversary (mLen := mLen) hS) =
      PMF.pure true := by
    unfold saltedVdeSolveGame airomGame saltedVdeSolveExp unsaltedVdeSolveAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_vdeChainM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (X → X) hS)
        (BitString.fintypeEncodingOfCardLe (X → X) hS (fun x => vdeChain H () x d le_rfl)) =
        fun x => vdeChain H () x d le_rfl :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (X → X) hS).injective _
    simp [hinv]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witnesses (`d = 2`, `T = 1`) -/

/-- **Salted vs. Unsalted LR IND-CPA Separation.** On `X = BitString 5`, `mLen = 1`, `d = 2`,
`S = 32`: unsalted (`Salt = Unit`) VDE is broken with exact LR advantage `1` at `(0, 0)` queries,
whereas every `(32, (0, 1))`-`AI-ROM` adversary against salted VDE (`Salt = BitString 17`) has
advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_vde_lr_separation :
    (∃ (hS : Fintype.card (BitString 5 → BitString 1) ≤ 2 ^ 32),
      (unsaltedVdeLRAdversary (d := 2) le_rfl hS).IsQueryBoundedTwo 0 0 ∧
      Game.advantage (saltedVdeLRGame false 2 (unsaltedVdeLRAdversary (d := 2) le_rfl hS))
        (saltedVdeLRGame true 2 (unsaltedVdeLRAdversary (d := 2) le_rfl hS)) = 1) ∧
    (∀ {State : Type} (A : VdeAdversary (BitString 17) (BitString 5) State 1 2 32),
      A.IsQueryBoundedTwo 0 1 →
      (Game.advantage (saltedVdeLRGame false 2 A) (saltedVdeLRGame true 2 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 5 → BitString 1) ≤ 2 ^ 32 := by
      simp [BitString]
    exact ⟨hS, isQueryBoundedTwo_unsaltedVdeLRAdversary le_rfl hS,
      advantage_unsaltedVdeLR_eq_one le_rfl hS⟩
  · intro State A hA
    have h := airom_saltedVdeLR_le (P := 6000) (slack := 4) A hA (by decide) (by decide)
      (by norm_num)
    have hSalt : Fintype.card (BitString 17) = 2 ^ 17 := by simp [BitString]
    have hX : Fintype.card (BitString 5) = 2 ^ 5 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    rw [hSalt, hX, h2pow] at h
    have hlog_bd : 2 * Real.log 2 * ((32 : ℝ) + 4) * ((2 * max 0 1 + 2 + 1 : ℕ) : ℝ) / 6000 ≤
        2 * 1 * 36 * 5 / 6000 := by
      norm_num
      linarith
    have hnum : (6000 : ℝ) / ((2 ^ 17 : ℕ) : ℝ) +
        (2 * (0 : ℝ) / ((2 ^ 17 : ℕ) : ℝ) + 2 * (1 : ℝ) / ((2 ^ 5 : ℕ) : ℝ)) +
        2 * 1 * 36 * 5 / 6000 + 1 / 16 < 1 / 4 := by norm_num
    simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h
    refine lt_of_le_of_lt h ?_
    calc (6000 : ℝ) / ((2 ^ 17 : ℕ) : ℝ) +
            (2 * (0 : ℝ) / ((2 ^ 17 : ℕ) : ℝ) + 2 * (1 : ℝ) / ((2 ^ 5 : ℕ) : ℝ)) +
            2 * Real.log 2 * ((32 : ℝ) + 4) * ((2 * max 0 1 + 2 + 1 : ℕ) : ℝ) / 6000 +
          1 / 16
        ≤ (6000 : ℝ) / ((2 ^ 17 : ℕ) : ℝ) +
            (2 * (0 : ℝ) / ((2 ^ 17 : ℕ) : ℝ) + 2 * (1 : ℝ) / ((2 ^ 5 : ℕ) : ℝ)) +
            2 * 1 * 36 * 5 / 6000 + 1 / 16 := by linarith
      _ < 1 / 4 := hnum

/-- **Salted vs. Unsalted `Solve` Separation.** On `X = BitString 5`, `mLen = 1`, `d = 2`,
`S = 160`: unsalted (`Salt = Unit`) `Solve` is broken with exact probability `1` at `0` queries,
whereas every `(160, 1)`-`AI-ROM` adversary against salted `Solve` (`Salt = BitString 16`) succeeds
with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_vde_solve_separation :
    (∃ (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedVdeSolveAdversary (mLen := 1) (d := 2) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedVdeSolveGame 2
        (unsaltedVdeSolveAdversary (mLen := 1) (d := 2) hS)) = 1) ∧
    (∀ (A : AIROMAdversary (VdeDomain (BitString 16) (BitString 5) 2)
        (VdeRange (BitString 5) 1) 160 (BitString 16 × BitString 5) (BitString 5)),
      A.IsQueryBounded 1 →
      (Game.succProbability (saltedVdeSolveGame 2 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul]
      norm_num
    exact ⟨hS, isQueryBounded_unsaltedVdeSolveAdversary hS,
      succProbability_unsaltedVdeSolve_eq_one hS⟩
  · intro A hA
    have h := airom_saltedVdeSolve_le_two (P := 495) (slack := 5) A hA (by decide)
      (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hX : Fintype.card (BitString 5) = 2 ^ 5 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hX, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Tightness Attacks (`T = d` for `Solve`, `T = d + 1` for `Key` and `LR`) -/

/-- Sequential `S = 0` adversary making `(0, d + 1)` queries to decrypt the challenge ciphertext
and achieve exact LR advantage `1` even with salt. -/
public noncomputable def saltedVdeSeqLRAdversary (Salt X : Type) {mLen d : ℕ} (hm : 1 ≤ mLen) :
    VdeAdversary Salt X Unit mLen d 0 where
  preprocess _ := Fin.elim0
  online _ inp :=
    match inp with
    | none => pure (.inl (((fun _ => false), fun i => decide (i.val = 0)), ()))
    | some (_, ct) => do
      let xd ← vdeChainM ct.salt ct.seed d le_rfl
      let r ← ProbOracleComp.query (ct.salt, Sum.inr xd)
      let m' := ct.body + r.2
      pure (.inr (m' ⟨0, hm⟩))

/-- `saltedVdeSeqLRAdversary` makes `(0, d + 1)` queries. -/
public theorem isQueryBoundedTwo_saltedVdeSeqLRAdversary (Salt X : Type) {mLen d : ℕ}
    (hm : 1 ≤ mLen) :
    (saltedVdeSeqLRAdversary Salt X (d := d) hm).IsQueryBoundedTwo 0 (d + 1) :=
  fun _ => ⟨.pure _ 0, fun _ ct =>
    ((isQueryBounded_vdeChainM ct.salt ct.seed d le_rfl).bind fun xd =>
      (IsQueryBounded.query (ct.salt, Sum.inr xd)).bind fun _ => .pure _ 0).mono (by omega)⟩

/-- **Tightness of `T2 <= d` for LR IND-CPA.** At `T2 = d + 1`, `saltedVdeSeqLRAdversary` achieves
exact advantage `1` even with salt and `S = 0`. -/
public theorem advantage_saltedVdeSeqLR_eq_one {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] {mLen d : ℕ} (hm : 1 ≤ mLen) :
    Game.advantage (saltedVdeLRGame false d (saltedVdeSeqLRAdversary Salt X hm))
      (saltedVdeLRGame true d (saltedVdeSeqLRAdversary Salt X hm)) = 1 := by
  have hgame : ∀ side : Bool,
      saltedVdeLRGame side d (saltedVdeSeqLRAdversary Salt X hm) = PMF.pure side := by
    intro side
    unfold saltedVdeLRGame airomGame saltedVdeLRExp saltedVdeStage2 saltedVdeSeqLRAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_pure, run_sample, run_vdeEncryptM, run_vdeChainM, run_query,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure side) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [vdeEncrypt, vdeH2, BitString.add_cancel_right]
    cases side <;> simp
  rw [hgame false, hgame true]
  simp [Game.advantage, Game.succProbability]

/-- Sequential `S = 0` adversary making `d` queries to win `saltedVdeSolveGame d` with exact
probability `1` even with salt. -/
public noncomputable def saltedVdeSeqSolveAdversary (Salt X : Type) (mLen d : ℕ) :
    AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) 0 (Salt × X) X where
  preprocess _ := Fin.elim0
  online _ inp := vdeChainM inp.1 inp.2 d le_rfl

/-- `saltedVdeSeqSolveAdversary` makes at most `d` queries. -/
public theorem isQueryBounded_saltedVdeSeqSolveAdversary (Salt X : Type) (mLen d : ℕ) :
    (saltedVdeSeqSolveAdversary Salt X mLen d).IsQueryBounded d :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => isQueryBounded_vdeChainM inp.1 inp.2 d le_rfl

/-- **Tightness of `T < d` for `Solve`.** At `T = d`, `saltedVdeSeqSolveAdversary` wins with exact
probability `1` even with salt and `S = 0`. -/
public theorem succProbability_saltedVdeSeqSolve_eq_one {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] {mLen d : ℕ} :
    Game.succProbability (saltedVdeSolveGame d (saltedVdeSeqSolveAdversary Salt X mLen d)) = 1 := by
  have hgame : saltedVdeSolveGame d (saltedVdeSeqSolveAdversary Salt X mLen d) = PMF.pure true := by
    unfold saltedVdeSolveGame airomGame saltedVdeSolveExp saltedVdeSeqSolveAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_vdeChainM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- Sequential `S = 0` adversary making `d + 1` queries to win `saltedVdeKeyGame d` with exact
probability `1` even with salt. -/
public noncomputable def saltedVdeSeqKeyAdversary (Salt X : Type) (mLen d : ℕ) :
    AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) 0 (Salt × X) (BitString mLen) where
  preprocess _ := Fin.elim0
  online _ inp := do
    let xd ← vdeChainM inp.1 inp.2 d le_rfl
    let r ← ProbOracleComp.query (inp.1, Sum.inr xd)
    return r.2

/-- `saltedVdeSeqKeyAdversary` makes at most `d + 1` queries. -/
public theorem isQueryBounded_saltedVdeSeqKeyAdversary (Salt X : Type) (mLen d : ℕ) :
    (saltedVdeSeqKeyAdversary Salt X mLen d).IsQueryBounded (d + 1) :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp =>
    ((isQueryBounded_vdeChainM inp.1 inp.2 d le_rfl).bind fun xd =>
      (IsQueryBounded.query (inp.1, Sum.inr xd)).bind fun r => .pure r.2 0).mono (by omega)

/-- **Tightness of `T <= d` for `Key`.** At `T = d + 1`, `saltedVdeSeqKeyAdversary` wins with exact
probability `1` even with salt and `S = 0`. -/
public theorem succProbability_saltedVdeSeqKey_eq_one {Salt X : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] {mLen d : ℕ} :
    Game.succProbability (saltedVdeKeyGame d (saltedVdeSeqKeyAdversary Salt X mLen d)) = 1 := by
  have hgame : saltedVdeKeyGame d (saltedVdeSeqKeyAdversary Salt X mLen d) = PMF.pure true := by
    unfold saltedVdeKeyGame airomGame saltedVdeKeyExp saltedVdeSeqKeyAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, run_vdeChainM, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Closed `T = 1` Non-Vacuity and Negative Witnesses -/

private example :
    let O : BitFixingOracle (VdeDomain (BitString 8) (BitString 8) 2)
        (VdeRange (BitString 8) 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => (fun _ => false, fun _ => false) }
    let B : VdeOnline (BitString 8) (BitString 8) Unit 8 2 := fun inp =>
      match inp with
      | none => pure (.inl (((fun _ => false), fun _ => true), ()))
      | some (_, ct) => do
        let r ← ProbOracleComp.query (ct.salt, Sum.inl (⟨0, by decide⟩, ct.seed))
        pure (.inr (r.2 ⟨0, by decide⟩))
    (Game.advantage (bfromGame O (saltedVdeLRExp false 2) B)
      (bfromGame O (saltedVdeLRExp true 2) B) : ℝ) < 1 / 16 := by
  intro O B
  have hB : B.IsQueryBoundedTwo 0 1 := ⟨.pure _ 0, fun _ ct =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0⟩
  have h := bfrom_saltedVdeLR_le O B hB (by decide)
  have hS : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hS] at h
  exact lt_of_le_of_lt h (by norm_num)

private example :
    let A : VdeAdversary (BitString 8) (BitString 8) Unit 8 2 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ inp =>
          match inp with
          | none => pure (.inl (((fun _ => false), fun _ => true), ()))
          | some (_, ct) => do
            let r ← ProbOracleComp.query (ct.salt, Sum.inl (⟨0, by decide⟩, ct.seed))
            pure (.inr (r.2 ⟨0, by decide⟩)) }
    (Game.advantage (saltedVdeLRGame false 2 A) (saltedVdeIdealGame 2 A) : ℝ) < 1 / 64 := by
  intro A
  have hA : A.IsQueryBoundedTwo 0 1 := fun _ => ⟨.pure _ 0, fun _ ct =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0⟩
  have h := airom_saltedVdeRealIdeal_zero_le A hA (by decide)
  have hS : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hS] at h
  exact lt_of_le_of_lt h (by norm_num)

private example :
    let A : AIROMAdversary (VdeDomain (BitString 8) (BitString 8) 2)
        (VdeRange (BitString 8) 8) 0 (BitString 8 × BitString 8) (BitString 8) :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ inp => do
          let r ← ProbOracleComp.query (inp.1, Sum.inl (⟨0, by decide⟩, inp.2))
          return r.1 }
    (Game.succProbability (saltedVdeSolveGame 2 A) : ℝ) < 1 / 64 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := airom_saltedVdeSolve_zero_le A hA (by decide)
  have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hX] at h
  exact lt_of_le_of_lt h (by norm_num)

private example :
    let A : AIROMAdversary (VdeDomain (BitString 8) (BitString 8) 1)
        (VdeRange (BitString 8) 8) 0 (BitString 8 × BitString 8) (BitString 8) :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ inp => do
          let r ← ProbOracleComp.query (inp.1, Sum.inl (⟨0, by decide⟩, inp.2))
          return r.2 }
    (Game.succProbability (saltedVdeKeyGame 1 A) : ℝ) < 1 / 64 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := airom_saltedVdeKey_zero_le A hA le_rfl
  have hX : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hX] at h
  exact lt_of_le_of_lt h (by norm_num)

private example :
    Negligible (fun n => Game.advantage
      (saltedVdeLRGame false (n + 1)
        (A := (⟨fun _ => Fin.elim0, fun _ inp =>
          match inp with
          | none => pure (.inl (((fun _ => false), fun _ => true), ()))
          | some (_, _) => pure (.inr false)⟩ :
          VdeAdversary (BitString n) (BitString n) Unit n (n + 1) 0)))
      (saltedVdeLRGame true (n + 1)
        (A := (⟨fun _ => Fin.elim0, fun _ inp =>
          match inp with
          | none => pure (.inl (((fun _ => false), fun _ => true), ()))
          | some (_, _) => pure (.inr false)⟩ :
          VdeAdversary (BitString n) (BitString n) Unit n (n + 1) 0)))) :=
  negligible_airom_saltedVdeLR (T₁ := fun _ => 0) (T₂ := fun _ => 0)
    (.const 0) (.const 0) ((PolynomiallyBounded.id).add (.const 1))
    (by simpa only [Nat.cast_zero, zero_div] using negligible_zero)
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun _ => Nat.zero_le _) _
    (fun _ _ => ⟨.pure _ 0, fun _ _ => .pure _ 0⟩)

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
