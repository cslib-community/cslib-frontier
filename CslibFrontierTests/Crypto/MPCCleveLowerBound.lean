/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.CleveLowerBound
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Checked examples for `CleveLowerBound`

Concrete non-vacuity, regime, tightness, and boundary witnesses for abstract `TwoPartyCoinFlip`
backup tables and the causal `PrefixBackup` bridge for `MPC.Protocol 2 noOracleSpec`:

* A 2-message sequential XOR coin flip sending both sampled bits in the clear (`honestProb = 1 / 2`,
  `disagreeProb = 0`, explicit bias `1 / 4` against the non-trivial lower bound `1 / 10 ∈ (0, 1)`).
* An unbalanced 2-message AND coin flip (`honestProb = 1 / 4`, `disagreeProb = 0`, lower bound
  `1 / 20`, actual bias `1 / 4`).
* A noisy 2-message approximate-agreement XOR protocol (`honestProb = 1 / 2`,
  `disagreeProb = 1 / 4`, `ε = 1 / 4`-consistent, half-bias lower bound `1 / 20 ∈ (0, 1)` vs.
  explicit bias `1 / 8`).
* A tight `0`-message approximate-agreement witness (`honestProb = 3 / 4 = 1 - disagreeProb`,
  `disagreeProb = 1 / 4`, achieving exact equality in `cleve_zero_round_bound` and
  `cleve_exists_half_biasing_abort`).
* Independent fair coins at `r = 0` (`honestProb = 1 / 2`, `disagreeProb = 1 / 2`) achieving zero
  bias against every strategy, witnessing sharpness of `δ < 1 / 2` / `δ < p < 1 - δ`.
* Constant-output protocols (`p = 0` and `p = 1`) showing the `δ < p` and `p < 1 - δ` hypotheses
  of `not_exists_perfectly_fair_twoParty_coinFlip` are essential, plus the `r = 0` boundary.
* The 2-message sequential XOR example realized as `MPC.Protocol 2 noOracleSpec` with
  `PrefixBackup` over both `Bool` coins and infinite-type `List Bool` coins (exercising the
  finite-support `ofProbComp` bridge without `[Finite (Coins i)]`).
* A self-message schedule boundary showing `hneq` is needed to rule out sender fallback changes
  under `PrefixBackup.step_const_of_ne_receiver`.
-/

namespace CslibFrontierTests.Crypto.MPCCleveLowerBound

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Probability.PMF

private noncomputable def seqXorCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun (c₀, _) => c₀, fun (c₀, _) => c₀, fun (c₀, c₁) => c₀ ^^ c₁]
  out₁ := ![fun (_, c₁) => c₁, fun (c₀, c₁) => c₀ ^^ c₁, fun (c₀, c₁) => c₀ ^^ c₁]
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

private theorem uniform_bool_prod_toReal (c : Bool × Bool) :
    (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal = 1 / 4 := by
  rw [ENNReal.toReal_mul]
  simp
  norm_num

/-- A 2-message sequential XOR exchange sending both sampled bits in the clear achieves
`honestProb = 1 / 2`, `disagreeProb = 0`, and explicit fail-stop bias `1 / 4` vs. the non-trivial
lower bound `1 / (4 * 2 + 2) = 1 / 10 ∈ (0, 1)`. -/
example :
    seqXorCoinFlip.honestProb = 1 / 2 ∧
      seqXorCoinFlip.disagreeProb = 0 ∧
      seqXorCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 ∧
      (0 : ℝ) < 1 / (4 * 2 + 2) ∧
      (1 : ℝ) / (4 * 2 + 2) ≤ seqXorCoinFlip.honestBias (.condAbort 1 false) ∧
      seqXorCoinFlip.honestBias (.condAbort 1 false) < 1 := by
  have hprob : seqXorCoinFlip.honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : Bool × Bool,
      (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
        (if c.1 ^^ c.2 then 1 else 0) = 1 / 2
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have hdis : seqXorCoinFlip.disagreeProb = 0 :=
    seqXorCoinFlip.disagreeProb_eq_zero_of_agreement fun _ _ _ _ => rfl
  have habort : seqXorCoinFlip.abortProb (.condAbort 1 false) = 3 / 4 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : Bool × Bool,
      (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
        (if (if (c.1 ^^ c.2) = false then c.1 else c.1 ^^ c.2) then 1 else 0) = 3 / 4
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have hbias : seqXorCoinFlip.honestBias (.condAbort 1 false) = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestBias_eq, habort, hprob]
    norm_num
  exact ⟨hprob, hdis, hbias, by norm_num, by rw [hbias]; norm_num, by rw [hbias]; norm_num⟩

private noncomputable def andCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun _ => false, fun _ => false, fun (c₀, c₁) => c₀ && c₁]
  out₁ := ![fun (_, c₁) => c₁, fun (c₀, c₁) => c₀ && c₁, fun (c₀, c₁) => c₀ && c₁]
  out₀_zero_indep := ⟨fun _ => false, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

/-- Unbalanced 2-message AND protocol (`honestProb = 1 / 4`): lower bound is `1 / 20 ∈ (0, 1)`
and initial abort by party `0` induces bias `1 / 4`. -/
example :
    andCoinFlip.honestProb = 1 / 4 ∧
      (1 - |2 * andCoinFlip.honestProb - 1|) / (4 * 2 + 2 : ℝ) = 1 / 20 ∧
      andCoinFlip.honestBias (.abortInitial 0) = 1 / 4 := by
  have hprob : andCoinFlip.honestProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : Bool × Bool,
      (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
        (if c.1 && c.2 then 1 else 0) = 1 / 4
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
  have habort : andCoinFlip.abortProb (.abortInitial 0) = 1 / 2 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : Bool × Bool,
      (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
        (if c.2 then 1 else 0) = 1 / 2
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  refine ⟨hprob, by rw [hprob]; norm_num, ?_⟩
  rw [TwoPartyCoinFlip.honestBias_eq, habort, hprob]
  norm_num

private noncomputable def noisyXorCoinFlip : TwoPartyCoinFlip 2 where
  Coins₀ := Bool × Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype (Bool × Bool)
  coins₁ := uniformOfFintype Bool
  sender := ![0, 1]
  out₀ := ![fun ((c₀, _), _) => c₀, fun ((c₀, _), _) => c₀,
    fun ((c₀, e), c₁) => if e && c₀ then !(c₀ ^^ c₁) else c₀ ^^ c₁]
  out₁ := ![fun (_, c₁) => c₁, fun ((c₀, _), c₁) => c₀ ^^ c₁, fun ((c₀, _), c₁) => c₀ ^^ c₁]
  out₀_zero_indep := ⟨fun (c₀, _) => c₀, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const t hs c := by
    fin_cases t
    · rfl
    · simp at hs
  out₁_step_const t hs c := by
    fin_cases t
    · simp at hs
    · rfl

private theorem uniform_pair_bool_toReal (c : (Bool × Bool) × Bool) :
    (uniformOfFintype (Bool × Bool) c.1 * uniformOfFintype Bool c.2).toReal = 1 / 8 := by
  rw [ENNReal.toReal_mul]
  simp
  norm_num

/-- Approximate-agreement 2-message noisy XOR witness: `honestProb = 1 / 2`,
`disagreeProb = 1 / 4` (so `1 / 4`-consistent with `Pr[out₀ = out₁] = 3 / 4`), Cleve half-bias
lower bound `(1 / 2 - 1 / 4) / (2 * 2 + 1) = 1 / 20 ∈ (0, 1)`, and explicit bias `1 / 8`. -/
example :
    noisyXorCoinFlip.honestProb = 1 / 2 ∧
      noisyXorCoinFlip.disagreeProb = 1 / 4 ∧
      (1 / 2 - noisyXorCoinFlip.disagreeProb) / (2 * 2 + 1 : ℝ) = 1 / 20 ∧
      |noisyXorCoinFlip.abortProb (.condAbort 1 false) - 1 / 2| = 1 / 8 := by
  have hprob : noisyXorCoinFlip.honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : (Bool × Bool) × Bool,
      (uniformOfFintype (Bool × Bool) c.1 * uniformOfFintype Bool c.2).toReal *
        (if (if c.1.2 && c.1.1 then !(c.1.1 ^^ c.2) else c.1.1 ^^ c.2) then 1 else 0) = 1 / 2
    simp_rw [uniform_pair_bool_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have hdis : noisyXorCoinFlip.disagreeProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : (Bool × Bool) × Bool,
      (uniformOfFintype (Bool × Bool) c.1 * uniformOfFintype Bool c.2).toReal *
        (if (if c.1.2 && c.1.1 then !(c.1.1 ^^ c.2) else c.1.1 ^^ c.2) ≠ (c.1.1 ^^ c.2)
          then 1 else 0) = 1 / 4
    simp_rw [uniform_pair_bool_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have habort : noisyXorCoinFlip.abortProb (.condAbort 1 false) = 5 / 8 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : (Bool × Bool) × Bool,
      (uniformOfFintype (Bool × Bool) c.1 * uniformOfFintype Bool c.2).toReal *
        (if (if (c.1.1 ^^ c.2) = false then c.1.1
          else if c.1.2 && c.1.1 then !(c.1.1 ^^ c.2) else c.1.1 ^^ c.2) then 1 else 0) = 5 / 8
    simp_rw [uniform_pair_bool_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  refine ⟨hprob, hdis, by rw [hdis]; norm_num, ?_⟩
  rw [habort]
  norm_num

private noncomputable def tightZeroRoundFlip : TwoPartyCoinFlip 0 where
  Coins₀ := Bool × Bool
  Coins₁ := Unit
  coins₀ := uniformOfFintype (Bool × Bool)
  coins₁ := PMF.pure ()
  sender t := t.elim0
  out₀ _ c := c.1.1 || c.1.2
  out₁ _ _ := true
  out₀_zero_indep := ⟨fun c₀ => c₀.1 || c₀.2, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => true, fun _ _ => rfl⟩
  out₀_step_const t := t.elim0
  out₁_step_const t := t.elim0

/-- Tightness witness at `r = 0` with approximate agreement (`disagreeProb = 1 / 4`):
`honestProb = 3 / 4 = 1 - disagreeProb` achieves exact equality in `cleve_zero_round_bound`, and
`.abortInitial 1` achieves exact equality `(1 / 2 - 1 / 4) / (2 * 0 + 1) = 1 / 4` in
`cleve_exists_half_biasing_abort`. -/
example :
    tightZeroRoundFlip.honestProb = 3 / 4 ∧
      tightZeroRoundFlip.disagreeProb = 1 / 4 ∧
      tightZeroRoundFlip.honestProb = 1 - tightZeroRoundFlip.disagreeProb ∧
      (1 / 2 - tightZeroRoundFlip.disagreeProb) / (2 * 0 + 1 : ℝ) =
        |tightZeroRoundFlip.abortProb (.abortInitial 1) - 1 / 2| := by
  have hmass (c : (Bool × Bool) × Unit) :
      (uniformOfFintype (Bool × Bool) c.1 * PMF.pure () c.2).toReal = 1 / 4 := by
    rw [ENNReal.toReal_mul]
    simp
  have hprob : tightZeroRoundFlip.honestProb = 3 / 4 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : (Bool × Bool) × Unit,
      (uniformOfFintype (Bool × Bool) c.1 * PMF.pure () c.2).toReal *
        (if c.1.1 || c.1.2 then 1 else 0) = 3 / 4
    simp_rw [hmass]
    simp [Fintype.sum_prod_type]
    norm_num
  have hdis : tightZeroRoundFlip.disagreeProb = 1 / 4 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : (Bool × Bool) × Unit,
      (uniformOfFintype (Bool × Bool) c.1 * PMF.pure () c.2).toReal *
        (if (c.1.1 || c.1.2) ≠ true then 1 else 0) = 1 / 4
    simp_rw [hmass]
    simp [Fintype.sum_prod_type]
  have habort : tightZeroRoundFlip.abortProb (.abortInitial 1) = 3 / 4 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    rw [TwoPartyCoinFlip.honestProb_eq] at hprob
    exact hprob
  refine ⟨hprob, hdis, by linarith, ?_⟩
  rw [hdis, habort]
  norm_num

private noncomputable def indepFairCoinFlip (r : ℕ) : TwoPartyCoinFlip r where
  Coins₀ := Bool
  Coins₁ := Bool
  coins₀ := uniformOfFintype Bool
  coins₁ := uniformOfFintype Bool
  sender _ := 0
  out₀ _ c := c.1
  out₁ _ c := c.2
  out₀_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨id, fun _ _ => rfl⟩
  out₀_step_const _ _ _ := rfl
  out₁_step_const _ _ _ := rfl

/-- Sharpness boundary at `disagreeProb = 1 / 2` (`ε = 0`): independent fair coins achieve
`honestProb = 1 / 2`, `disagreeProb = 1 / 2`, and zero bias (both relative to `honestProb` and
relative to `1 / 2`) against every fail-stop strategy, showing `δ < 1 / 2` / `δ < p < 1 - δ`
cannot be weakened to `≤`. -/
example (r : ℕ) :
    (indepFairCoinFlip r).honestProb = 1 / 2 ∧
      (indepFairCoinFlip r).disagreeProb = 1 / 2 ∧
      ∀ strat : AbortStrategy r,
        (indepFairCoinFlip r).honestBias strat = 0 ∧
          |(indepFairCoinFlip r).abortProb strat - 1 / 2| = 0 := by
  have hprob : (indepFairCoinFlip r).honestProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : Bool × Bool,
      (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
        (if c.1 then 1 else 0) = 1 / 2
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have hprob₁ :
      ∑ c : Bool × Bool,
        (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
          (if c.2 then 1 else 0) = 1 / 2 := by
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have hdis : (indepFairCoinFlip r).disagreeProb = 1 / 2 := by
    rw [TwoPartyCoinFlip.disagreeProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    change ∑ c : Bool × Bool,
      (uniformOfFintype Bool c.1 * uniformOfFintype Bool c.2).toReal *
        (if c.1 ≠ c.2 then 1 else 0) = 1 / 2
    simp_rw [uniform_bool_prod_toReal]
    simp [Fintype.sum_prod_type]
    norm_num
  have habort (strat : AbortStrategy r) : (indepFairCoinFlip r).abortProb strat = 1 / 2 := by
    rw [TwoPartyCoinFlip.abortProb_eq]
    simp_rw [TwoPartyCoinFlip.jointCoins_apply]
    cases strat with
    | abortInitial corrupt =>
      fin_cases corrupt
      · exact hprob₁
      · rw [TwoPartyCoinFlip.honestProb_eq] at hprob
        simp_rw [TwoPartyCoinFlip.jointCoins_apply] at hprob
        exact hprob
    | condAbort t trigger =>
      refine (Finset.sum_congr rfl fun c _ => ?_).trans hprob₁
      dsimp only [TwoPartyCoinFlip.abortOut, indepFairCoinFlip]
      simp only [↓reduceIte, ite_self]
      rfl
  refine ⟨hprob, hdis, fun strat => ?_⟩
  rw [TwoPartyCoinFlip.honestBias_eq, habort strat, hprob]
  norm_num

private noncomputable def constCoinFlip (r : ℕ) (b : Bool) : TwoPartyCoinFlip r where
  Coins₀ := Unit
  Coins₁ := Unit
  coins₀ := PMF.pure ()
  coins₁ := PMF.pure ()
  sender _ := 0
  out₀ _ _ := b
  out₁ _ _ := b
  out₀_zero_indep := ⟨fun _ => b, fun _ _ => rfl⟩
  out₁_zero_indep := ⟨fun _ => b, fun _ _ => rfl⟩
  out₀_step_const _ _ _ := rfl
  out₁_step_const _ _ _ := rfl

private theorem constCoinFlip_abortOut (r : ℕ) (b : Bool) (strat : AbortStrategy r)
    (c : Unit × Unit) :
    (constCoinFlip r b).abortOut strat c = b := by
  cases strat with
  | abortInitial corrupt =>
    fin_cases corrupt <;> rfl
  | condAbort t trigger =>
    dsimp only [TwoPartyCoinFlip.abortOut, constCoinFlip]
    split_ifs <;> rfl

/-- Boundary witnesses for `not_exists_perfectly_fair_twoParty_coinFlip`: at `p = 0` and `p = 1`,
constant-output protocols achieve zero bias against every fail-stop strategy (including `r = 0`).
-/
example (r : ℕ) :
    ((constCoinFlip r false).honestProb = 0 ∧
      ∀ strat, (constCoinFlip r false).honestBias strat = 0) ∧
    ((constCoinFlip r true).honestProb = 1 ∧
      ∀ strat, (constCoinFlip r true).honestBias strat = 0) := by
  have hzero (b : Bool) (strat : AbortStrategy r) :
      (constCoinFlip r b).honestBias strat = 0 := by
    rw [TwoPartyCoinFlip.honestBias_eq, TwoPartyCoinFlip.abortProb_eq,
      TwoPartyCoinFlip.honestProb_eq]
    have hsum : ∑ c, ((constCoinFlip r b).jointCoins c).toReal *
          (if (constCoinFlip r b).abortOut strat c then 1 else 0) =
        ∑ c, ((constCoinFlip r b).jointCoins c).toReal *
          (if (constCoinFlip r b).out₀ (Fin.last r) c then 1 else 0) :=
      Finset.sum_congr rfl fun c _ => by
        rw [constCoinFlip_abortOut r b strat c]
        rfl
    rw [hsum, sub_self, abs_zero]
  have hf : (constCoinFlip r false).honestProb = 0 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simp [constCoinFlip]
  have ht : (constCoinFlip r true).honestProb = 1 := by
    rw [TwoPartyCoinFlip.honestProb_eq]
    simpa [constCoinFlip] using sum_toReal (constCoinFlip r true).jointCoins
  exact ⟨⟨hf, hzero false⟩, ⟨ht, hzero true⟩⟩

private abbrev seqXorSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 Bool, .message 1 0 Bool]

private noncomputable def seqXorMpcProtocol :
    Protocol 2 noOracleSpec seqXorSchedule (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins _ := ProbComp.uniform Bool
  steps :=
    .message (fun (_, c₀) => c₀)
      (.message (fun ((_, c₁), _) => c₁)
        (.done fun i st =>
          match i with
          | 0 =>
            let (((_, c₀), _), r₁) := st
            c₀ ^^ r₁ rfl
          | 1 =>
            let (((_, c₁), r₀), _) := st
            r₀ rfl ^^ c₁))

private def seqXorPrefixBackup : PrefixBackup seqXorMpcProtocol where
  eval i t v :=
    match i, t, v with
    | 0, ⟨0, _⟩, v => v.coins
    | 0, ⟨1, _⟩, v => v.coins
    | 0, ⟨2, _⟩, v =>
      let (_, r₁, ()) := v.received
      v.coins ^^ r₁ rfl
    | 1, ⟨0, _⟩, v => v.coins
    | 1, ⟨1, _⟩, v =>
      let (r₀, ()) := v.received
      r₀ rfl ^^ v.coins
    | 1, ⟨2, _⟩, v =>
      let (r₀, _, ()) := v.received
      r₀ rfl ^^ v.coins
  step_const_of_ne_receiver i t v hne := by
    fin_cases i <;> fin_cases t
    · rfl
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · rfl
  final_eq i v := by
    fin_cases i <;> rfl

/-- Concrete `MPC.Protocol 2 noOracleSpec` witness via a 2-message sequential XOR protocol sending
both sampled bits in the clear: no self-messages, `disagreeProb = 0`, honest output probability
`1 / 2`, and post-abort bias `1 / 4` on the evaluated view law. -/
example :
    ∃ hneq : ∀ t : Fin seqXorSchedule.length,
        roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t),
      (twoPartyCoinFlipOfMpcProtocol seqXorMpcProtocol seqXorPrefixBackup hneq).honestProb =
          1 / 2 ∧
        (twoPartyCoinFlipOfMpcProtocol seqXorMpcProtocol seqXorPrefixBackup hneq).disagreeProb =
          0 ∧
        |(((seqXorMpcProtocol.evalWith noOracleWorld (fun _ => ())).map
            fun res =>
              seqXorPrefixBackup.abortOutOfViews (.condAbort 1 false) res.1) true).toReal -
          1 / 2| = 1 / 4 := by
  have hneq : ∀ t : Fin seqXorSchedule.length,
      roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t) := by
    intro t
    fin_cases t <;> decide
  have heval : seqXorMpcProtocol.evalWith noOracleWorld (fun _ => ()) =
      (uniformOfFintype Bool).bind fun c₀ =>
        (uniformOfFintype Bool).map fun c₁ =>
          let coins : (i : Fin 2) → Bool := Fin.cons c₀ (Fin.cons c₁ fun i => i.elim0)
          let r0 : (i : Fin 2) → (Round.message (spec := noOracleSpec) 0 1 Bool).Received i :=
            Round.deliverMessage c₀
          let r1 : (i : Fin 2) → (Round.message (spec := noOracleSpec) 1 0 Bool).Received i :=
            Round.deliverMessage c₁
          let views : (i : Fin 2) → PartyView (fun _ => Unit) (fun _ => Bool) seqXorSchedule i :=
            fun i => ⟨(), coins i, (r0 i, r1 i, ())⟩
          (views, fun i => seqXorMpcProtocol.outputOfView i (views i)) := by
    rw [Protocol.evalWith_eq]
    simp only [seqXorMpcProtocol, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_uniform, Steps.evalWith_message, Steps.evalWith_done, pmf_norm]
    rfl
  let P := twoPartyCoinFlipOfMpcProtocol seqXorMpcProtocol seqXorPrefixBackup hneq
  have hprob : P.honestProb = 1 / 2 := by
    rw [honestProb_twoPartyCoinFlipOfMpcProtocol, heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = (c₀ ^^ c₁) then (uniformOfFintype Bool c₁).toReal else 0) = 1 / 2
    simp
    norm_num
  have hdis : P.disagreeProb = 0 := by
    rw [disagreeProb_twoPartyCoinFlipOfMpcProtocol, heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = decide (c₀ ^^ c₁ ≠ c₀ ^^ c₁) then
        (uniformOfFintype Bool c₁).toReal else 0) = 0
    simp
  have habort : (((seqXorMpcProtocol.evalWith noOracleWorld (fun _ => ())).map
      fun res => seqXorPrefixBackup.abortOutOfViews (.condAbort 1 false) res.1) true).toReal =
      3 / 4 := by
    rw [heval, PMF.map_bind, bind_apply_toReal]
    simp_rw [PMF.map_comp, map_apply_toReal]
    change ∑ c₀ : Bool, (uniformOfFintype Bool c₀).toReal *
      ∑ c₁ : Bool, (if true = (if (c₀ ^^ c₁) = false then c₀ else c₀ ^^ c₁) then
        (uniformOfFintype Bool c₁).toReal else 0) = 3 / 4
    simp
    norm_num
  refine ⟨hneq, hprob, hdis, ?_⟩
  rw [habort]
  norm_num

private noncomputable def seqXorListCoinsProtocol :
    Protocol 2 noOracleSpec seqXorSchedule (fun _ => Unit) (fun _ => List Bool) (fun _ => Bool)
    where
  sampleCoins _ := (fun b => [b]) <$> ProbComp.uniform Bool
  steps :=
    .message (fun (_, c₀) => c₀.headD false)
      (.message (fun ((_, c₁), _) => c₁.headD false)
        (.done fun i st =>
          match i with
          | 0 =>
            let (((_, c₀), _), r₁) := st
            c₀.headD false ^^ r₁ rfl
          | 1 =>
            let (((_, c₁), r₀), _) := st
            r₀ rfl ^^ c₁.headD false))

private def seqXorListCoinsBackup : PrefixBackup seqXorListCoinsProtocol where
  eval i t v :=
    match i, t, v with
    | 0, ⟨0, _⟩, v => v.coins.headD false
    | 0, ⟨1, _⟩, v => v.coins.headD false
    | 0, ⟨2, _⟩, v =>
      let (_, r₁, ()) := v.received
      v.coins.headD false ^^ r₁ rfl
    | 1, ⟨0, _⟩, v => v.coins.headD false
    | 1, ⟨1, _⟩, v =>
      let (r₀, ()) := v.received
      r₀ rfl ^^ v.coins.headD false
    | 1, ⟨2, _⟩, v =>
      let (r₀, _, ()) := v.received
      r₀ rfl ^^ v.coins.headD false
  step_const_of_ne_receiver i t v hne := by
    fin_cases i <;> fin_cases t
    · rfl
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · rfl
  final_eq i v := by
    fin_cases i <;> rfl

/-- Infinite coin-type (`List Bool`) witness exercising `mpc_cleve_exists_half_biasing_abort`
without `[Finite (Coins i)]`: the lower bound holds directly on `ProbComp (List Bool)`. -/
example :
    ∃ strat : AbortStrategy seqXorSchedule.length,
      let eval := seqXorListCoinsProtocol.evalWith noOracleWorld (fun _ => ())
      let agree := ((eval.map fun res => decide (res.2 0 = res.2 1)) true).toReal
      (agree - 1 / 2) / (2 * seqXorSchedule.length + 1 : ℝ) ≤
        |((eval.map fun res => seqXorListCoinsBackup.abortOutOfViews strat res.1) true).toReal -
          1 / 2| := by
  have hneq : ∀ t : Fin seqXorSchedule.length,
      roundSender (seqXorSchedule.get t) ≠ roundReceiver (seqXorSchedule.get t) := by
    intro t
    fin_cases t <;> decide
  exact mpc_cleve_exists_half_biasing_abort seqXorListCoinsProtocol seqXorListCoinsBackup hneq

private abbrev selfMsgSchedule : Schedule 2 noOracleSpec :=
  [.message 0 0 Bool]

private noncomputable def selfMsgProtocol :
    Protocol 2 noOracleSpec selfMsgSchedule (fun _ => Unit) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := .message (fun _ => false) (.done fun _ _ => true)

/-- Boundary witness for the self-message guard `hneq`: on `[.message 0 0 Bool]`,
`roundSender = roundReceiver = 0`, so `PrefixBackup.step_const_of_ne_receiver` does not prevent
party `0`'s fallback bit from jumping from `false` to `true` across its own send round. -/
example :
    ∃ backup : PrefixBackup selfMsgProtocol,
      roundSender (selfMsgSchedule.get 0) = roundReceiver (selfMsgSchedule.get 0) ∧
        backup.eval 0 0 ⟨(), (), ()⟩ = false ∧
        backup.eval 0 1 ⟨(), (), (fun _ => false, ())⟩ = true := by
  refine ⟨{
    eval := fun i t _ =>
      match i, t with
      | 0, ⟨0, _⟩ => false
      | _, _ => true
    step_const_of_ne_receiver := fun i t _ hne => by
      fin_cases i <;> fin_cases t
      · exact (hne rfl).elim
      · rfl
    final_eq := fun i _ => by
      fin_cases i <;> rfl
  }, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.MPCCleveLowerBound
