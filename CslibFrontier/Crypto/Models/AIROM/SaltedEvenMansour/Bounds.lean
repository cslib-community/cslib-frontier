/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Engine
import CslibFrontier.Foundations.Analysis.SpecialFunctions.CeilSqrtBalance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `AI-ROM`, Two-Key, and Asymptotic PRF Bounds for Salted Even-Mansour

This module lifts `bfrom_saltedEM_le` from `SaltedEvenMansour.Engine` to:

* General (`P >= 1`, arbitrary `slack > 0`) and balanced square-root `(S, T)`-`AI-ROM` bounds
  for single-key salted Even-Mansour (`airom_saltedEM_le`, `airom_saltedEM_sqrt_le`).
* Two-key salted Even-Mansour `H(a, x + k1) + k2` via the reparameterization `k2 = k1 + c` and
  `shiftAdv c` (`bfrom_saltedTwoKeyEM_le`, `airom_saltedTwoKeyEM_le`).
* Asymptotic `Negligible` corollaries (`negligible_airom_saltedEM`,
  `negligible_airom_saltedTwoKeyEM`) under `Filter.Eventually` hypotheses.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedEvenMansour

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `AI-ROM` Single-Key Bounds -/

/-- **AI-ROM Salted Single-Key Even-Mansour PRF Bound (general `P >= 1`).** -/
theorem airom_saltedEM_le {Salt State : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {m S q T P : ℕ}
    (A : AIROMAdversary (Salt × BitString m) (BitString m) S
      (Salt × Option (State × BitString m)) ((BitString m × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedEMRealGame q A) (saltedEMIdealGame q A) : ℝ) ≤
      (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedEMRealExp q) (saltedEMIdealExp q)
    (fun _ hB => isQueryBounded_saltedEMRealExp hB)
    (fun _ hB => isQueryBounded_saltedEMIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedEM_le O (A.online σ) (hA.online_bounded σ)

private theorem saltedPrfLoop_zero {Salt State : Type} {m : ℕ} (a : Salt)
    (reply : BitString m →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    (st : Option (State × BitString m)) :
    AdaptivePRF.saltedPrfLoop a reply B 0 st = B (a, st) >>= fun resp => match resp with
      | Sum.inr b => pure b
      | Sum.inl _ => pure false := by
  unfold AdaptivePRF.saltedPrfLoop
  congr 1
  funext resp
  cases resp <;> rfl

private theorem airom_saltedEM_sqrt_of_le {Salt : Type} [Fintype Salt] [Nonempty Salt]
    {m S q T : ℕ} {adv slack : ℝ} (hslack : 0 < slack)
    (hq0 : q = 0 → adv = 0)
    (hle : ∀ P : ℕ, 1 ≤ P → adv ≤
      (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack)) :
    adv ≤
      2 * Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)) +
        (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (-slack) := by
  by_cases hq : q = 0
  · rw [hq0 hq, hq]
    positivity
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hTexp_pos : (0 : ℝ) < ((q * (T + 1) + T : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_pos_left (Nat.mul_pos hq_pos (Nat.succ_pos T)) T
    have hN_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (2 : ℝ) ^ m := by
      have : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
      positivity
    set aC : ℝ := (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)
    set bC : ℝ := 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ)
    have haC_pos : 0 < aC := div_pos (by exact_mod_cast hq_pos) hN_pos
    have hbC_pos : 0 < bC := by positivity
    obtain ⟨hP, hbal⟩ := Cslib.ForMathlib.Real.balance_ceil_sqrt haC_pos hbC_pos
    have hbase := hle ⌈Real.sqrt (bC / aC)⌉₊ hP
    have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    have hterm1 : (q : ℝ) * (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) /
        ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) = aC * (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) := by
      dsimp only [aC]
      ring
    have hterm2 : 2 * Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) /
        (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) ≤ bC / (⌈Real.sqrt (bC / aC)⌉₊ : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [bC]
      nlinarith [show 0 ≤ ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) by positivity]
    have hprod : aC * bC =
        2 * (q : ℝ) * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) := by
      dsimp only [aC, bC]
      ring
    rw [hterm1] at hbase
    rw [← hprod]
    linarith

/-- **AI-ROM Salted Single-Key Even-Mansour PRF Bound (balanced square-root form).** Valid for all
`S, q, T, m : Nat` (including `q = 0` and `T = 0`) and every `slack > 0`. -/
theorem airom_saltedEM_sqrt_le {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {m S q T : ℕ}
    (A : AIROMAdversary (Salt × BitString m) (BitString m) S
      (Salt × Option (State × BitString m)) ((BitString m × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedEMRealGame q A) (saltedEMIdealGame q A) : ℝ) ≤
      2 * Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)) +
        (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedEM_sqrt_of_le hslack (fun hq => by
    subst hq
    have heq : saltedEMRealGame 0 A = saltedEMIdealGame 0 A := by
      simp only [saltedEMRealGame, saltedEMIdealGame, airomGame, saltedEMRealExp,
        saltedEMIdealExp, AdaptivePRF.saltedPrfRealExperiment, AdaptivePRF.saltedPrfRandExperiment,
        saltedPrfLoop_zero, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.bind_const]
    rw [heq, Game.advantage_self, NNReal.coe_zero])
    fun _ hP => airom_saltedEM_le A hA hP hslack

/-! ### Two-Key Salted Even-Mansour Reduction -/

/-- Output-masking adversary wrapper that XORs every previous encryption reply with `c`. -/
private def shiftAdv {Salt State : Type} {m : ℕ} (c : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool) :=
  fun p => B (p.1, p.2.map fun sy : State × BitString m => (sy.1, sy.2 + c))

/-- `shiftAdv` preserves per-round query bounds. -/
private theorem isQueryBounded_shiftAdv {Salt State : Type} {m T : ℕ} (c : BitString m)
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)}
    (hB : ∀ p, (B p).IsQueryBounded T) :
    ∀ p, (shiftAdv c B p).IsQueryBounded T :=
  fun p => hB (p.1, p.2.map fun sy : State × BitString m => (sy.1, sy.2 + c))

private theorem saltedPrfLoop_shiftAdv {Salt State : Type} {m : ℕ} (c : BitString m)
    (a : Salt)
    (reply : BitString m →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      AdaptivePRF.saltedPrfLoop a reply (shiftAdv c B) r st =
        AdaptivePRF.saltedPrfLoop a (fun x => (· + c) <$> reply x) B r
          (st.map fun sy => (sy.1, sy.2 + c))
  | r, st => by
    unfold AdaptivePRF.saltedPrfLoop shiftAdv
    congr 1
    funext resp
    cases resp with
    | inr b => rfl
    | inl xs =>
      cases r with
      | zero => rfl
      | succ r' =>
        simp only [bind_map_left]
        congr 1
        funext y
        exact saltedPrfLoop_shiftAdv c a reply B r' (some (xs.2, y))

private theorem bfrom_twoKey_eq_avg {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {m P q : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    bfromGame O (saltedTwoKeyEMRealExp q) B =
      (PMF.uniformOfFintype (BitString m)).bind fun c =>
        bfromGame O (saltedEMRealExp q) (shiftAdv c B) := by
  have hreply (a : Salt) (k₁ c x : BitString m) :
      ((· + c) <$> evalM a k₁ x) = evalTwoKeyM a k₁ (k₁ + c) x := by
    simp [evalM, evalTwoKeyM, add_assoc]
  simp only [bfromGame, evalAgainstOracle, saltedTwoKeyEMRealExp, saltedEMRealExp,
    AdaptivePRF.saltedPrfRealExperiment, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  have hcomm (f : BitString m → (Salt × BitString m → BitString m) →
      Salt → BitString m → PMF Bool) :
      (O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (BitString m)).bind fun k₁ =>
        (PMF.uniformOfFintype (BitString m)).bind fun c => f c H a k₁) =
      ((PMF.uniformOfFintype (BitString m)).bind fun c =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (BitString m)).bind fun k₁ => f c H a k₁) := by
    pmf_swap
  conv_lhs =>
    enter [2, H, 2, a, 2, k₁]
    rw [← Probability.PMF.uniformOfFintype_bind_add_left k₁]
  refine (congrArg _ (funext fun H => congrArg _ (funext fun a =>
    congrArg _ (funext fun k₁ => congrArg _ (funext fun c => ?_))))).trans (hcomm _)
  have h := saltedPrfLoop_shiftAdv c a (evalM a k₁) B q none
  simp only [Option.map_none, hreply] at h
  exact congrArg (fun p => ProbComp.eval (p.run fun x => pure (H x))) h.symm

private theorem bfrom_ideal_shiftAdv {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {m P q : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P) (c : BitString m)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    bfromGame O (saltedEMIdealExp q) (shiftAdv c B) = bfromGame O (saltedEMIdealExp q) B := by
  have hshift : (PMF.uniformOfFintype (BitString m → BitString m)).map (fun f x => f x + c) =
      PMF.uniformOfFintype (BitString m → BitString m) :=
    Probability.PMF.uniformOfFintype_map_add_right (fun _ => c)
  simp only [bfromGame, evalAgainstOracle, saltedEMIdealExp, AdaptivePRF.saltedPrfRandExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg _ (funext fun H => congrArg _ (funext fun a => ?_))
  have h := congrArg (·.bind fun f =>
    ProbComp.eval ((AdaptivePRF.saltedPrfLoop a (fun x => pure (f x)) B q none).run
      fun x => pure (H x))) hshift
  simp only [PMF.bind_map, Function.comp_def] at h
  refine (congrArg _ (funext fun f => ?_)).trans h
  have hl := saltedPrfLoop_shiftAdv c a (fun x => pure (f x)) B q none
  simp only [Option.map_none, map_pure] at hl
  exact congrArg (fun p => ProbComp.eval (p.run fun x => pure (H x))) hl

/-- **BF-ROM Salted Two-Key Even-Mansour PRF Bound.** Reducible to `bfrom_saltedEM_le` via the
reparameterization `k2 = k1 + c` and `shiftAdv c`. -/
theorem bfrom_saltedTwoKeyEM_le {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {m P q T : ℕ}
    (O : BitFixingOracle (Salt × BitString m) (BitString m) P)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedTwoKeyEMRealExp q) B)
        (bfromGame O (saltedEMIdealExp q) B) : ℝ) ≤
      (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  have hi : bfromGame O (saltedEMIdealExp q) B =
      (PMF.uniformOfFintype (BitString m)).bind fun c =>
        bfromGame O (saltedEMIdealExp q) (shiftAdv c B) := by
    simp_rw [bfrom_ideal_shiftAdv O _ B, PMF.bind_const]
  rw [bfrom_twoKey_eq_avg O B, hi]
  exact Game.advantage_bind_le _ _ _ fun c =>
    bfrom_saltedEM_le O (shiftAdv c B) (isQueryBounded_shiftAdv c hB)

/-- **AI-ROM Salted Two-Key Even-Mansour PRF Bound (general `P >= 1`).** -/
theorem airom_saltedTwoKeyEM_le {Salt State : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] {m S q T P : ℕ}
    (A : AIROMAdversary (Salt × BitString m) (BitString m) S
      (Salt × Option (State × BitString m)) ((BitString m × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedTwoKeyEMRealGame q A) (saltedEMIdealGame q A) : ℝ) ≤
      (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 1) + T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedTwoKeyEMRealExp q) (saltedEMIdealExp q)
    (fun _ hB => isQueryBounded_saltedTwoKeyEMRealExp hB)
    (fun _ hB => isQueryBounded_saltedEMIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedTwoKeyEM_le O (A.online σ) (hA.online_bounded σ)

/-! ### Asymptotic `Negligible` Corollaries -/

private theorem saltedEM_asymp_step {Salt : Type} [Fintype Salt] [Nonempty Salt]
    {m S q T n : ℕ} (hmn : n ≤ m) {adv : ℝ}
    (hb : adv ≤
      2 * Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((q * (T + 1) + T : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)) +
        (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    let tExp := q * (T + 1) + T
    let polyA := 2 * q * tExp
    let polyC := 2 * (n + 1) * q * tExp
    let polyB := q + q * ((q + 1) * T)
    adv ≤
      2 * Real.sqrt ((polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)) +
          (polyC : ℝ) / (2 : ℝ) ^ n) +
        (polyB : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
  intro tExp polyA polyC polyB
  have hSalt1 : (1 : ℝ) ≤ Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hm' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmn
  have hN' : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (2 : ℝ) ^ m :=
    hm'.trans (le_mul_of_one_le_left (by positivity) hSalt1)
  have hrad : 2 * (q : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) /
        ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) ≤
      (polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)) +
        (polyC : ℝ) / (2 : ℝ) ^ n := by
    calc _ = (polyA : ℝ) * ((S : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)) +
            (polyC : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) := by
          dsimp only [polyA, polyC]
          push_cast
          ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) hN')
  have hrem : (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
      (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ (polyB : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ (q : ℝ) / (2 : ℝ) ^ n + (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          gcongr
      _ = (polyB : ℝ) / (2 : ℝ) ^ n := by
          dsimp only [polyB]
          rw [← add_div]
          push_cast
          ring
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num : (0 : ℝ) ≤ 2)]

private theorem negligible_airom_em_of_bfrom {Salt : ℕ → Type} {m S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSm : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ (m n))))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (G G' : ℕ → Game)
    (hq0 : ∀ n, q n = 0 → (Game.advantage (G n) (G' n) : ℝ) = 0)
    (hbound : ∀ (n P : ℕ), 1 ≤ P →
      (Game.advantage (G n) (G' n) : ℝ) ≤
        (q n : ℝ) * (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ (m n)) +
          (q n : ℝ) * (((q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ (m n) +
          2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((q n * (T n + 1) + T n : ℕ) : ℝ) / (P : ℝ) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.advantage (G n) (G' n)) := by
  let tExp : ℕ → ℕ := fun n => q n * (T n + 1) + T n
  let polyA : ℕ → ℕ := fun n => 2 * q n * tExp n
  let polyC : ℕ → ℕ := fun n => 2 * (n + 1) * q n * tExp n
  let polyB : ℕ → ℕ := fun n => q n + q n * ((q n + 1) * T n)
  have htExp : PolynomiallyBounded tExp := (hq.mul (hT.add (.const 1))).add hT
  have hpolyA : PolynomiallyBounded polyA := ((PolynomiallyBounded.const 2).mul hq).mul htExp
  have hpolyC : PolynomiallyBounded polyC :=
    (((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 1))).mul hq).mul htExp
  have hpolyB : PolynomiallyBounded polyB := hq.add (hq.mul ((hq.add (.const 1)).mul hT))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (G n) (G' n) : ℝ) ≤
      2 * Real.sqrt ((polyA n : ℝ) *
            ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ (m n))) +
          (polyC n : ℝ) / (2 : ℝ) ^ n) +
        (polyB n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hm] with n hmn
    exact saltedEM_asymp_step hmn
      (airom_saltedEM_sqrt_of_le (by positivity) (hq0 n) (hbound n))
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted Single-Key Even-Mansour PRF Security.** For polynomially bounded
`(q, T)`, any advice schedule `S` with `Negligible (fun n => S n / (|Salt n| * 2 ^ (m n)))`, and
`n <= m n` eventually (covering zero-advice ROM, unsalted polynomial-advice `AI-ROM`, and
canonical `n`-bit salting with `Salt n = BitString n`, `m n = n`, `S n = 2 ^ n`), every
`(S n, T n)`-`AI-ROM` adversary family has negligible PRF distinguishing advantage. -/
theorem negligible_airom_saltedEM {Salt State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    {m S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSm : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ (m n))))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (Salt n × BitString (m n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n))) ((BitString (m n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_em_of_bfrom hq hT hSm hm _ _
    (fun n hq0 => by
      have heq : saltedEMRealGame (q n) (A n) = saltedEMIdealGame (q n) (A n) := by
        rw [hq0]
        simp only [saltedEMRealGame, saltedEMIdealGame, airomGame, saltedEMRealExp,
          saltedEMIdealExp, AdaptivePRF.saltedPrfRealExperiment,
          AdaptivePRF.saltedPrfRandExperiment, saltedPrfLoop_zero, run_bind, run_sample,
          ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
      rw [heq, Game.advantage_self, NNReal.coe_zero])
    fun n P hP => airom_saltedEM_le (A n) (hA n) hP (by positivity)

/-- **Asymptotic `AI-ROM` Salted Two-Key Even-Mansour PRF Security.** -/
theorem negligible_airom_saltedTwoKeyEM {Salt State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    {m S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSm : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ (m n))))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (Salt n × BitString (m n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n))) ((BitString (m n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedTwoKeyEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_em_of_bfrom hq hT hSm hm _ _
    (fun n hq0 => by
      have heq : saltedTwoKeyEMRealGame (q n) (A n) = saltedEMIdealGame (q n) (A n) := by
        rw [hq0]
        simp only [saltedTwoKeyEMRealGame, saltedEMIdealGame, airomGame, saltedTwoKeyEMRealExp,
          saltedEMIdealExp, AdaptivePRF.saltedPrfRandExperiment, saltedPrfLoop_zero, run_bind,
          run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
      rw [heq, Game.advantage_self, NNReal.coe_zero])
    fun n P hP => airom_saltedTwoKeyEM_le (A n) (hA n) hP (by positivity)

/-! ### Asymptotic Regime Witnesses -/

private example (q T : ℕ → ℕ) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (A : ∀ n, AIROMAdversary (Unit × BitString n) (BitString n) 0
      (Unit × Option (Unit × BitString n)) ((BitString n × Unit) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_saltedEM hq hT (by simp only [Nat.cast_zero, zero_div]; negligible)
    (.of_forall fun _ => le_rfl) A hA

private example (q T S : ℕ → ℕ) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hS : PolynomiallyBounded S)
    (A : ∀ n, AIROMAdversary (Unit × BitString n) (BitString n) (S n)
      (Unit × Option (Unit × BitString n)) ((BitString n × Unit) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_saltedEM hq hT (by
    simp only [Fintype.card_unit, Nat.cast_one, one_mul]
    exact hS.negligible_div_two_pow) (.of_forall fun _ => le_rfl) A hA

private example (q T : ℕ → ℕ) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (A : ∀ n, AIROMAdversary (BitString n × BitString n) (BitString n) (2 ^ n)
      (BitString n × Option (Unit × BitString n)) ((BitString n × Unit) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedTwoKeyEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_saltedTwoKeyEM hq hT (by
    have hle : ∀ n : ℕ,
        ((2 ^ n : ℕ) : ℝ≥0) /
          ((Fintype.card (BitString n) : ℝ≥0) * (2 : ℝ≥0) ^ n) ≤ (1 : ℝ≥0) / 2 ^ n := by
      intro n
      simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      rw [← div_div, div_self (by positivity)]
    negligible using hle) (.of_forall fun _ => le_rfl) A hA

end Cslib.Crypto.AIROM.SaltedEvenMansour
