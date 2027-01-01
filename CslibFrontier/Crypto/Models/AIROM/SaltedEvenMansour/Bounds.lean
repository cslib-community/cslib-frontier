/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEvenMansour.Engine
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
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
        (2 : ℝ) ^ (-slack) := by
  by_cases hq : q = 0
  · subst hq
    have heq : saltedEMRealGame 0 A = saltedEMIdealGame 0 A := by
      simp only [saltedEMRealGame, saltedEMIdealGame, airomGame, saltedEMRealExp, saltedEMIdealExp,
        emLoop, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
    rw [heq, Game.advantage_self, NNReal.coe_zero]
    positivity
  · have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    set Texp : ℝ := ((q * (T + 1) + T : ℕ) : ℝ)
    have hTexp_pos : 0 < Texp := by
      dsimp only [Texp]
      exact_mod_cast Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.succ_pos T)) T
    set N : ℝ := (Fintype.card Salt : ℝ) * (2 : ℝ) ^ m
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
      positivity
    set C : ℝ := 2 * ((S : ℝ) + slack) * Texp
    have hC_pos : 0 < C := by positivity
    set u : ℝ := Real.sqrt (C * N / (q : ℝ))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    let P : ℕ := Nat.ceil u
    have hP_ge : u ≤ (P : ℝ) := Nat.le_ceil u
    have hP_le : (P : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu_pos.le).le
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by
      have : (P : ℝ) = 0 := by simp [h0]
      linarith
    have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    have hterm1 : (q : ℝ) * (P : ℝ) / N ≤
        Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + slack) * Texp / N) + (q : ℝ) / N := by
      have hsq : (q : ℝ) * u / N = Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + slack) * Texp / N) := by
        rw [show (q : ℝ) * u / N = ((q : ℝ) / N) * u by ring,
          ← Real.sqrt_sq (by positivity : 0 ≤ (q : ℝ) / N), ← Real.sqrt_mul (by positivity)]
        congr 1
        dsimp only [C]
        field_simp [hN_pos.ne', hq_pos.ne']
      calc (q : ℝ) * (P : ℝ) / N
          ≤ (q : ℝ) * (u + 1) / N := by gcongr
        _ = (q : ℝ) * u / N + (q : ℝ) / N := by ring
        _ = _ := by rw [hsq]
    have hterm2 : 2 * Real.log 2 * ((S : ℝ) + slack) * Texp / (P : ℝ) ≤
        Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + slack) * Texp / N) := by
      have hsq : C / u = Real.sqrt (2 * (q : ℝ) * ((S : ℝ) + slack) * Texp / N) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ C), ← Real.sqrt_div (by positivity)]
        congr 1
        dsimp only [C]
        field_simp [hN_pos.ne', hq_pos.ne', hC_pos.ne']
      calc 2 * Real.log 2 * ((S : ℝ) + slack) * Texp / (P : ℝ)
          ≤ C / (P : ℝ) := div_le_div_of_nonneg_right (by
            dsimp only [C]
            nlinarith [show 0 ≤ ((S : ℝ) + slack) * Texp by positivity])
            (by positivity)
        _ ≤ C / u := div_le_div_of_nonneg_left hC_pos.le hu_pos hP_ge
        _ = _ := hsq
    have hbase := airom_saltedEM_le (q := q) A hA hP hslack
    dsimp only [N, Texp] at hterm1 hterm2
    linarith

/-! ### Two-Key Salted Even-Mansour Reduction -/

private theorem emLoop_shiftAdv {Salt State : Type} {m : ℕ} (c : BitString m)
    (a : Salt)
    (reply : BitString m →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) (BitString m))
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : Salt × BitString m => BitString m) ((BitString m × State) ⊕ Bool)) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      emLoop a reply (shiftAdv c B) r st =
        emLoop a (fun x => (· + c) <$> reply x) B r (st.map fun sy => (sy.1, sy.2 + c))
  | r, st => by
    unfold emLoop shiftAdv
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
        exact emLoop_shiftAdv c a reply B r' (some (xs.2, y))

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
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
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
  have h := emLoop_shiftAdv c a (evalM a k₁) B q none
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
  simp only [bfromGame, evalAgainstOracle, saltedEMIdealExp, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg _ (funext fun H => congrArg _ (funext fun a => ?_))
  have h := congrArg (·.bind fun f =>
    ProbComp.eval ((emLoop a (fun x => pure (f x)) B q none).run fun x => pure (H x))) hshift
  simp only [PMF.bind_map, Function.comp_def] at h
  refine (congrArg _ (funext fun f => ?_)).trans h
  have hl := emLoop_shiftAdv c a (fun x => pure (f x)) B q none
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

private theorem negligible_inv_two_pow_half :
    Negligible (fun n => ((2 : ℝ≥0) ^ (n / 2))⁻¹) := by
  have hsq : Negligible (fun n => (2 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    let poly : ℕ → ℕ := fun _ => 2
    have hpoly : PolynomiallyBounded poly := .const 2
    negligible
  rw [negligible_iff] at hsq ⊢
  intro k δ hδ
  obtain ⟨m, hm⟩ := hsq (2 * k) (δ ^ 2) (by positivity)
  refine ⟨m, fun n hn => ?_⟩
  have hpow : (2 : ℝ≥0) ^ n ≤ 2 * ((2 : ℝ≥0) ^ (n / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : ((n : ℝ≥0) ^ k * ((2 : ℝ≥0) ^ (n / 2))⁻¹) ^ 2 < δ ^ 2 := by
    calc ((n : ℝ≥0) ^ k * ((2 : ℝ≥0) ^ (n / 2))⁻¹) ^ 2
        = (n : ℝ≥0) ^ (2 * k) * (((2 : ℝ≥0) ^ (n / 2)) ^ 2)⁻¹ := by
          rw [mul_pow, ← pow_mul, inv_pow, mul_comm k 2]
      _ ≤ (n : ℝ≥0) ^ (2 * k) * (2 / (2 : ℝ≥0) ^ n) := by
          gcongr
          rw [div_eq_mul_inv, inv_le_iff_one_le_mul₀' (by positivity)]
          calc (1 : ℝ≥0) = (2 : ℝ≥0) ^ n * ((2 : ℝ≥0) ^ n)⁻¹ :=
                (mul_inv_cancel₀ (by positivity)).symm
            _ ≤ (2 * ((2 : ℝ≥0) ^ (n / 2)) ^ 2) * ((2 : ℝ≥0) ^ n)⁻¹ := by gcongr
            _ = ((2 : ℝ≥0) ^ (n / 2)) ^ 2 * (2 * ((2 : ℝ≥0) ^ n)⁻¹) := by ring
      _ < δ ^ 2 := hm n hn
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt

private theorem negligible_airom_em_step {Salt : Type} {m S q T n : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (hSmn : (S + n + 1) * 2 ^ n ≤ Fintype.card Salt * 2 ^ m) (hmn : n ≤ m) :
    let Texp : ℕ := q * (T + 1) + T
    let P : ℕ := (S + (n + 1)) * (Texp + 1) * 2 ^ (n / 2)
    (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤
      ((q * (Texp + 1) + q * ((q + 1) * T) + 3 : ℕ) : ℝ) * ((2 : ℝ) ^ (n / 2))⁻¹ := by
  intro Texp P
  have hSm' : ((S + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (2 : ℝ) ^ m := by
    rw [add_assoc] at hSmn
    exact_mod_cast hSmn
  have hm' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmn
  have hhalf : (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht1 : (q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) ≤
      ((q * (Texp + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (q : ℝ) * (P : ℝ) * (2 : ℝ) ^ (n / 2)
        = ((q * (Texp + 1) : ℕ) : ℝ) *
            (((S + (n + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2))) := by
          dsimp only [P]
          push_cast
          ring
      _ ≤ ((q * (Texp + 1) : ℕ) : ℝ) * (((S + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by gcongr
      _ ≤ _ := by gcongr
  have ht2 : (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
      ((q * ((q + 1) * T) : ℕ) : ℝ) / (2 : ℝ) ^ (n / 2) := by
    have h1 : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ m :=
      (pow_le_pow_right₀ (by norm_num) (by omega : n / 2 ≤ n)).trans hm'
    push_cast
    gcongr
  have ht3 : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / (P : ℝ) ≤
      2 / (2 : ℝ) ^ (n / 2) := by
    have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) * (2 : ℝ) ^ (n / 2)
        ≤ 2 * 1 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((Texp + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n / 2) := by
          have : (Texp : ℝ) ≤ ((Texp + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ Texp
          gcongr
      _ = 2 * (P : ℝ) := by
          dsimp only [P]
          push_cast
          ring
  have ht4 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ 1 / (2 : ℝ) ^ (n / 2) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  simp_rw [div_eq_mul_inv] at ht1 ht2 ht3 ht4
  rw [show ((q : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m) +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ m +
        2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) =
      (q : ℝ) * (P : ℝ) * ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ m)⁻¹ +
        (q : ℝ) * (((q + 1) * T : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ +
        2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp : ℝ) * (P : ℝ)⁻¹ +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) by simp_rw [div_eq_mul_inv]]
  cast_linarith

private theorem negligible_airom_em_of_bfrom {Salt : ℕ → Type} {m S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSm : ∀ᶠ n in Filter.atTop, (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * 2 ^ (m n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (G G' : ℕ → Game)
    (hbound : ∀ (n P : ℕ), 1 ≤ P →
      (Game.advantage (G n) (G' n) : ℝ) ≤
        (q n : ℝ) * (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ (m n)) +
          (q n : ℝ) * (((q n + 1) * T n : ℕ) : ℝ) / (2 : ℝ) ^ (m n) +
          2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            ((q n * (T n + 1) + T n : ℕ) : ℝ) / (P : ℝ) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.advantage (G n) (G' n)) := by
  let poly : ℕ → ℕ := fun n =>
    q n * (q n * (T n + 1) + T n + 1) + q n * ((q n + 1) * T n) + 3
  have hpoly : PolynomiallyBounded poly :=
    ((hq.mul (((hq.mul (hT.add (.const 1))).add hT).add (.const 1))).add
      (hq.mul ((hq.add (.const 1)).mul hT))).add (.const 3)
  have hnn : Negligible (fun n => (poly n : ℝ≥0) * ((2 : ℝ≥0) ^ (n / 2))⁻¹) :=
    negligible_inv_two_pow_half.polynomiallyBounded_mul hpoly
  rw [negligible_iff] at hnn ⊢
  intro k δ hδ
  obtain ⟨m₀, hm₀⟩ := hnn k δ hδ
  have hev : ∀ᶠ n in Filter.atTop, n ^ k * Game.advantage (G n) (G' n) < δ := by
    filter_upwards [hSm, hm, Filter.eventually_ge_atTop m₀] with n hSmn hmn hge
    let P : ℕ := (S n + (n + 1)) * (q n * (T n + 1) + T n + 1) * 2 ^ (n / 2)
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
    have hle : (Game.advantage (G n) (G' n) : ℝ) ≤ (poly n : ℝ) * ((2 : ℝ) ^ (n / 2))⁻¹ :=
      (hbound n P hP).trans (negligible_airom_em_step hSmn hmn)
    have hle' : Game.advantage (G n) (G' n) ≤ (poly n : ℝ≥0) * ((2 : ℝ≥0) ^ (n / 2))⁻¹ := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact hle
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle' (by positivity)) (hm₀ n hge)
  exact Filter.eventually_atTop.mp hev

/-- **Asymptotic `AI-ROM` Salted Single-Key Even-Mansour PRF Security.** For polynomially bounded
`(q, T)`, any advice schedule `S` eventually satisfying
`(S n + n + 1) * 2 ^ n <= |Salt n| * 2 ^ (m n)`, and `n <= m n` eventually, every
`(S n, T n)`-`AI-ROM` adversary family has negligible PRF distinguishing advantage. -/
theorem negligible_airom_saltedEM {Salt State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    {m S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSm : ∀ᶠ n in Filter.atTop, (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * 2 ^ (m n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (Salt n × BitString (m n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n))) ((BitString (m n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_em_of_bfrom hq hT hSm hm _ _
    fun n P hP => airom_saltedEM_le (A n) (hA n) hP (by positivity)

/-- **Asymptotic `AI-ROM` Salted Two-Key Even-Mansour PRF Security.** -/
theorem negligible_airom_saltedTwoKeyEM {Salt State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    {m S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSm : ∀ᶠ n in Filter.atTop, (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * 2 ^ (m n))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (Salt n × BitString (m n)) (BitString (m n)) (S n)
      (Salt n × Option (State n × BitString (m n))) ((BitString (m n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedTwoKeyEMRealGame (q n) (A n))
      (saltedEMIdealGame (q n) (A n))) :=
  negligible_airom_em_of_bfrom hq hT hSm hm _ _
    fun n P hP => airom_saltedTwoKeyEM_le (A n) (hA n) hP (by positivity)

end Cslib.Crypto.AIROM.SaltedEvenMansour
