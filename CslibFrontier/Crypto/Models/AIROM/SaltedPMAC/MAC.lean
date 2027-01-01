/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Random-Oracle PMAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for bounded-length salted random-oracle PMAC in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM` via a PRF-to-MAC reduction from `bfrom_saltedPmacPRF_le`, together with an
asymptotic `Negligible` corollary.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.bfrom_saltedPmacMac_le`: unconditional `(P, T)`-`BF-ROM` EUF-CMA
  bound `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 / 2 ^ m + 1 / 2 ^ m` for all
  `P, q, T, m, L : Nat`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacMac_le_two`: multiplicative-factor-2 `AI-ROM`
  bound when `(S + slack) * ((q + 1) * (T + L + 1)) <= P` (also handling `P = 0` when `S = 0`
  and `slack <= 0`).
* `Cslib.Crypto.AIROM.SaltedPMAC.negligible_airom_saltedPmacMac`: asymptotic `Negligible` EUF-CMA
  security for polynomially bounded `(q, T, L)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n <= |K n|`, and `n <= m n`.
-/

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### PRF-to-MAC Reduction -/

section Reduction

variable {Salt K State : Type} {m L : ℕ}

private abbrev MacPrfState (State : Type) (m L : ℕ) : Type :=
  (ℕ × List (PMACMsg m L) × State) ⊕ (List (PMACMsg m L) × PMACMsg m L × BitString m)

private noncomputable def macLoopWith (a : Salt)
    (f : PMACMsg m L → ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ℕ → List (PMACMsg m L) → Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (msg, t) =>
      let t' ← f msg
      return decide (msg ∉ log ∧ t' = t)
    | Sum.inl (msg, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f msg
        macLoopWith a f B r' (msg :: log) (some (st', t))

private noncomputable def macToPrfAdv (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    Salt × Option (MacPrfState State m L × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × MacPrfState State m L) ⊕ Bool)
  | (_, some (Sum.inr (log, msg, t), t')) => pure (Sum.inr (decide (msg ∉ log ∧ t' = t)))
  | (a, none) => do
    match ← B (a, none) with
    | Sum.inr (msg, t) => return Sum.inl (msg, Sum.inr ([], msg, t))
    | Sum.inl (msg, st') =>
      match q with
      | 0 => return Sum.inr false
      | q' + 1 => return Sum.inl (msg, Sum.inl (q', [msg], st'))
  | (a, some (Sum.inl (r, log, st), t0)) => do
    match ← B (a, some (st, t0)) with
    | Sum.inr (msg, t) => return Sum.inl (msg, Sum.inr (log, msg, t))
    | Sum.inl (msg, st') =>
      match r with
      | 0 => return Sum.inr false
      | r' + 1 => return Sum.inl (msg, Sum.inl (r', msg :: log, st'))

private theorem isQueryBounded_macToPrfAdv {T : ℕ} (q : ℕ)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (macToPrfAdv q B c).IsQueryBounded T := by
  rintro ⟨a, _ | ⟨⟨r, log, st⟩ | ⟨log, msg, t⟩, t0⟩⟩
  · refine ((hB (a, none)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases q <;> exact .pure _ 0
  · refine ((hB (a, some (st, t0))).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr _ => exact .pure _ 0
    | inl _ => cases r <;> exact .pure _ 0
  · exact .pure _ T

private theorem pmacLoop_macToPrfAdv_aux (q : ℕ) (a : Salt)
    (f : PMACMsg m L → ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ∀ (r : ℕ) (log : List (PMACMsg m L)) (st : State) (t0 : BitString m),
      pmacLoop a f (macToPrfAdv q B) (r + 1) (some (Sum.inl (r, log, st), t0)) =
        macLoopWith a f B r log (some (st, t0))
  | 0, log, st, t0 => by
    unfold pmacLoop macToPrfAdv macLoopWith
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inl _ => simp
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [pmacLoop]
      simp
  | r' + 1, log, st, t0 => by
    unfold pmacLoop macToPrfAdv macLoopWith
    simp only [bind_assoc]
    refine congrArg (B (a, some (st, t0)) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inl p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t => ?_)
      exact pmacLoop_macToPrfAdv_aux q a f B r' (p.1 :: log) p.2 t
    | inr p =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
      rw [pmacLoop]
      simp

private theorem pmacLoop_macToPrfAdv_init (q : ℕ) (a : Salt)
    (f : PMACMsg m L → ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    pmacLoop a f (macToPrfAdv q B) (q + 1) none = macLoopWith a f B q [] none := by
  unfold pmacLoop macToPrfAdv macLoopWith
  simp only [bind_assoc]
  refine congrArg (B (a, none) >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr p =>
    simp only [pure_bind]
    refine congrArg (f p.1 >>= ·) (funext fun t' => ?_)
    rw [pmacLoop]
    simp
  | inl p =>
    cases q with
    | zero => simp
    | succ q' =>
      simp only [pure_bind]
      refine congrArg (f p.1 >>= ·) (funext fun t => ?_)
      exact pmacLoop_macToPrfAdv_aux (q' + 1) a f B q' [p.1] p.2 t

private theorem saltedPmacMacLoop_eq_macLoopWith (a : Salt) (k : K)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ∀ (r : ℕ) (log : List (PMACMsg m L)) (st : Option (State × BitString m)),
      saltedPmacMacLoop a k B r log st = macLoopWith a (saltedPmacEvalM a k) B r log st
  | r, log, st => by
    unfold saltedPmacMacLoop macLoopWith
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr p => simp
    | inl p =>
      cases r with
      | zero => rfl
      | succ r' =>
        exact congrArg (saltedPmacEvalM a k p.1 >>= ·) (funext fun t =>
          saltedPmacMacLoop_eq_macLoopWith a k B r' (p.1 :: log) (some (p.2, t)))

private theorem eval_macLoopWith_rf_eq_blind
    (H₀ : PMACDomain Salt K m L → BitString m) (a : Salt) (rf : PMACMsg m L → BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ∀ (r : ℕ) (log : List (PMACMsg m L)) (st : Option (State × BitString m)),
      ProbComp.eval ((macLoopWith a (fun msg => pure (rf msg)) B r log st).run
          fun x => pure (H₀ x)) =
        ProbComp.eval ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x)) r log st).run
          fun msg => pure (rf msg))
  | 0, log, st => by
    unfold macLoopWith blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp <;> simp [run_query, run_pure]
  | r' + 1, log, st => by
    unfold macLoopWith blindMacLoop
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr p => simp [run_query, run_pure]
    | inl p =>
      simp only [pure_bind]
      exact eval_macLoopWith_rf_eq_blind H₀ a rf B r' (p.1 :: log) (some (p.2, rf p.1))

end Reduction

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K State : Type} {m L : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]

/-- **BF-ROM Salted RO PMAC EUF-CMA Bound.** Derived via PRF-to-MAC reduction from
`bfrom_saltedPmacPRF_le`. Holds unconditionally for all `P, q, T, m, L : Nat`
(including `P = 0`, `q = 0`, `T = 0`, `m = 0`, and `L = 0`). -/
public theorem bfrom_saltedPmacMac_le {P q T : ℕ}
    (O : BitFixingOracle (PMACDomain Salt K m L) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.succProbability (bfromGame O (saltedPmacMacExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m +
        1 / (2 : ℝ) ^ m := by
  classical
  have hreal_eq : bfromGame O (saltedPmacMacExp q) B =
      bfromGame O (saltedPmacRealExp (q + 1)) (macToPrfAdv q B) := by
    simp only [bfromGame, evalAgainstOracle, saltedPmacMacExp, saltedPmacRealExp,
      saltedPmacRealLoop, saltedPmacMacLoop_eq_macLoopWith, pmacLoop_macToPrfAdv_init]
  have hrand_le : (Game.succProbability
      (bfromGame O (saltedPmacRandExp (q + 1)) (macToPrfAdv q B)) : ℝ) ≤
      1 / (2 : ℝ) ^ m := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine Probability.PMF.sum_mul_le O.toPMF _ (1 / (2 : ℝ) ^ m) fun H₀ => ?_
    simp only [saltedPmacRandExp, saltedPmacRandLoop, pmacLoop_macToPrfAdv_init, run_bind,
      run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ => 1 / (2 : ℝ) ^ m) fun a _ => ?_)
        (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)).trans_eq ?_
    · simp_rw [eval_macLoopWith_rf_eq_blind H₀ a _ B q [] none]
      have hcb := cylinderAcc_blindMacLoop_le (M := PMACMsg m L) (R := BitString m)
        (fun s => (B (a, s)).run fun x => pure (H₀ x)) q [] none (fun _ => 0)
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, List.toFinset_nil,
        Finset.card_empty, pow_zero, div_one, mul_one, BitString.card, Nat.cast_pow,
        Nat.cast_ofNat] using hcb
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)), one_mul]
  have hprf := bfrom_saltedPmacPRF_le (q := q + 1) O (macToPrfAdv q B)
    (isQueryBounded_macToPrfAdv q hB)
  rw [Game.coe_advantage] at hprf
  rw [hreal_eq]
  linarith [(le_abs_self _).trans hprf, hrand_le]

/-- **AI-ROM Salted RO PMAC EUF-CMA Bound.** Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedPmacMac_le {S q T P : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPmacMacGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m +
            1 / (2 : ℝ) ^ m) +
        (2 : ℝ) ^ (-slack) :=
  open scoped Classical in
  airom_to_bfrom_search_of_le (saltedPmacMacExp q) (fun _ hB => isQueryBounded_saltedPmacMacExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedPmacMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted RO PMAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + L + 1) <= P`.** Holds for arbitrary `slack : Real` and handles
`P = 0` when `S = 0` and `slack <= 0`. -/
public theorem airom_saltedPmacMac_le_two {S q T P : ℕ}
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPmacMacGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m +
            1 / (2 : ℝ) ^ m) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < (((q + 1) * (T + L + 1) : ℕ) : ℝ) := by positivity
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le :
        Real.exp
          (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp
              (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 1) : ℕ) : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (airom_saltedPmacMac_le A hA hP hslack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)
  · have h1 : (Game.succProbability (saltedPmacMacGame q A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith [show (0 : ℝ) ≤ 2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m) by positivity]

end MainBounds

private theorem mac_negl_step {Salt K State : Type} {m L S q T n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (hKn : 2 ^ n ≤ Fintype.card K) (hmn : n ≤ m)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedPmacMacGame q A) : ℝ) ≤
      (2 * ((q + 1) * (T + L + 1)) : ℕ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      (2 * ((q + 1) * (T + L + 1) * (n + 1) + (q + 2) * T + (q + 1) * (q + 1) + 1) : ℕ) /
        (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P : ℕ := (S + (n + 1)) * ((q + 1) * (T + L + 1))
  have hb := airom_saltedPmacMac_le_two A hA ((n + 1 : ℕ) : ℝ) (P := P) (by
    dsimp only [P]
    push_cast
    rfl)
  have hSK_ge : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hm_pow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hmn
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((q + 1) * (T + L + 1) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (((q + 1) * (T + L + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [show (P : ℝ) = (((q + 1) * (T + L + 1) : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      dsimp only [P]
      push_cast
      ring, mul_div_assoc, add_div, mul_add, mul_div_assoc]
    gcongr
  have ht2 : (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hKn
  have hch : (q + 1).choose 2 ≤ (q + 1) * (q + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : ((q + 1).choose 2 : ℝ) / (2 : ℝ) ^ m ≤
      (((q + 1) * (q + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_pow)
  have ht4 : 1 / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ n := by gcongr
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  push_cast at hb ht1 ht2 ht3 ⊢
  linarith [ht1, ht2, ht3, ht4, show (2 : ℝ) * (((q : ℝ) + 1) * ((T : ℝ) + (L : ℝ) + 1) *
      ((n : ℝ) + 1) + ((q : ℝ) + 2) * (T : ℝ) + ((q : ℝ) + 1) * ((q : ℝ) + 1) + 1) /
      (2 : ℝ) ^ n = 2 * (((q : ℝ) + 1) * ((T : ℝ) + (L : ℝ) + 1) * ((n : ℝ) + 1) / (2 : ℝ) ^ n +
        ((q : ℝ) + 2) * (T : ℝ) / (2 : ℝ) ^ n +
        ((q : ℝ) + 1) * ((q : ℝ) + 1) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) by ring]

/-- **Asymptotic `AI-ROM` Salted RO PMAC EUF-CMA Security.** Requires no separate lower bound on
`|Salt n|` beyond `Nonempty (Salt n)`; accepts `S n = 0` with `Salt n = Unit` as well as canonical
`Salt n = K n = BitString n`, `m n = n`, `S n <= 2 ^ n`. -/
public theorem negligible_airom_saltedPmacMac
    {Salt K State : ℕ → Type} {m L S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (PMACDomain (Salt n) (K n) (m n) (L n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n)))
      ((PMACMsg (m n) (L n) × State n) ⊕ (PMACMsg (m n) (L n) × BitString (m n))))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedPmacMacGame (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + L n + 1))
  let p2 : ℕ → ℕ := fun n =>
    2 * ((q n + 1) * (T n + L n + 1) * (n + 1) + (q n + 2) * T n + (q n + 1) * (q n + 1) + 1)
  have hp1 : PolynomiallyBounded p1 :=
    (PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul ((hT.add hL).add (.const 1)))
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      (((((hq.add (.const 1)).mul ((hT.add hL).add (.const 1))).mul
          (PolynomiallyBounded.id.add (.const 1))).add ((hq.add (.const 2)).mul hT)).add
        (((hq.add (.const 1)).mul (hq.add (.const 1))).add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedPmacMacGame (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hm, hA] with n hKn hmn hAn
    exact mac_negl_step hKn hmn (A n) hAn
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedPMAC
