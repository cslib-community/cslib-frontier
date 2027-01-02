/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Forge
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Malicious-Confirmer Unforgeability Bounds

Lifts the `(P, T)`-`BF-ROM` unforgeability bounds in
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.Forge` through the bit-fixing presampling
engine (`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete `(S, T)`-`AI-ROM` bounds,
a junk-free `S = 0` pure-ROM specialization, sharp `Filter.Eventually` asymptotic `Negligible`
lifts (without unnecessary `2^n <= |Salt n|` hypotheses), closed negative witnesses for both
`saltedConfirmerForgeGame` and `saltedConfirmerForgeCDHGame`, and a closed `T = 1` non-vacuity
witness.

Per `#25914`, the `T >= 1` theorems below are conditional reduction steps rather than standalone
computational co-CDH security theorems, because `hCdh` / `hCdhBound` bounds the proof-built
trapdoor-free target game `saltedConfirmerForgeCDHGame` without an adversary efficiency class or
reduction efficiency witness.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_zeroQuery_le`: unconditional
  `T = 0` `AI-ROM` unforgeability bound.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_le_two_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` conditional reduction steps.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.airom_saltedConfirmerForge_zero_le_of_cdh_le`: junk-free
  `S = 0` pure-ROM specialization `1 / |G0| + ((q + 1) * T) * eps_cdh`.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.negligible_airom_saltedConfirmerForge_of_cdh_le`: sharp
  asymptotic `Negligible` conditional reduction step.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal

/-! ### Concrete `AI-ROM` and Pure-ROM Unforgeability Bounds -/

section ConcreteAIROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private theorem cs_exp_log_two_le_two {S T_exp P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hT : 0 < T_exp) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (by positivity) hregime
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos,
    (Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))).trans_eq (Real.exp_log two_pos)⟩

/-- **Unconditional Zero-Query (`T = 0`) `AI-ROM` Unforgeability.** In the presampling regime
`(S + slack) * (q + 1) <= P`, any `(S, 0)`-`AI-ROM` adaptive `q`-signing-query malicious confirmer
forges with probability at most `2 * (P / |Salt| + 1 / |G0|) + 2 ^ (-slack)` (with no co-CDH term
and no generator-bijectivity hypothesis). -/
public theorem airom_saltedConfirmerForge_zeroQuery_le {S q P : ℕ} (g₀ : G₀)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : ConfirmerForgeAdversary F G₀ G₁ Gₜ Salt M State S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedConfirmerForgeGame g₀ pair g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := cs_exp_log_two_le_two hslack (Nat.succ_pos q) hregime
  have hmain := airom_to_bfrom_search_of_le (saltedConfirmerForgeExp g₀ pair g₁ q)
    (fun _ hB => by simpa using isQueryBounded_saltedConfirmerForgeExp g₀ pair g₁ hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedConfirmerForge_zero_le g₀ hpair O (A.online σ) (hA.online_bounded σ)
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Conditional `(S, T)`-`AI-ROM` Malicious-Confirmer Unforgeability Reduction Step.** Lifts
`bfrom_saltedConfirmerForge_le_of_cdh_le` through bit-fixing presampling assuming `hCdh` on
`saltedConfirmerForgeCDHGame`. Under `#25914`, this is a conditional reduction step rather than a
standalone computational co-CDH security theorem. -/
public theorem airom_saltedConfirmerForge_le_of_cdh_le {S q T P : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : ConfirmerForgeAdversary F G₀ G₁ Gₜ Salt M State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
      (σ : BitString S),
      (Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedConfirmerForgeGame g₀ pair g₁ q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedConfirmerForgeExp g₀ pair g₁ q)
    (fun _ hB => isQueryBounded_saltedConfirmerForgeExp g₀ pair g₁ hB) A hA hP hslack
    fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedConfirmerForge_le_of_cdh_le g₀ hg₀ hpair O (A.online σ)
        (hA.online_bounded σ) (hCdh O σ)

/-- **Conditional `(S, T)`-`AI-ROM` Malicious-Confirmer Unforgeability (Regime Specialization).**
Specializes `airom_saltedConfirmerForge_le_of_cdh_le` to `(S + slack) * (q + 1) * (T + 1) <= P`.
Under `#25914`, this is a conditional reduction step rather than a standalone computational co-CDH
security theorem. -/
public theorem airom_saltedConfirmerForge_le_two_of_cdh_le {S q T P : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : ConfirmerForgeAdversary F G₀ G₁ Gₜ Salt M State S) (hA : A.IsQueryBounded T)
    {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
      (σ : BitString S),
      (Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedConfirmerForgeGame g₀ pair g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := cs_exp_log_two_le_two hslack (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T))
    hregime
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => (0, 0)⟩ (fun _ => false))
  exact (airom_saltedConfirmerForge_le_of_cdh_le g₀ hg₀ hpair A hA hP hslack hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Junk-Free Pure-ROM (`S = 0`) Malicious-Confirmer Unforgeability.** With `0` bits of advice,
`saltedConfirmerForgeGame` equals the empty-oracle `BF-ROM` game, giving the exact bound
`1 / |G0| + ((q + 1) * T) * eps_cdh` with no presampling overhead and no `|Salt|` dependence.
Under `#25914`, this is a conditional reduction step. -/
public theorem airom_saltedConfirmerForge_zero_le_of_cdh_le {q T : ℕ} (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀)
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : ConfirmerForgeAdversary F G₀ G₁ Gₜ Salt M State 0) (hA : A.IsQueryBounded T)
    {eps_cdh : ℝ}
    (hCdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString 0),
      (Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedConfirmerForgeGame g₀ pair g₁ q A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (((q + 1) * T : ℕ) : ℝ) * eps_cdh := by
  rw [saltedConfirmerForgeGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedConfirmerForge_le_of_cdh_le (P := 0) g₀ hg₀ hpair ⟨∅, le_rfl, fun _ => (0, 0)⟩
      (A.online Fin.elim0) (hA.online_bounded Fin.elim0) (hCdh _ Fin.elim0)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Negligible` Unforgeability Lift -/

section Asymptotic

private theorem forge_eq_zero_advice {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁] [AddCommGroup Gₜ]
    [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] {q T s : ℕ} (hs : s = 0) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : ConfirmerForgeAdversary F G₀ G₁ Gₜ Salt M State s) (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : ∀ (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) 0)
      (σ : BitString s),
      (Game.succProbability (saltedConfirmerForgeCDHGame g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedConfirmerForgeGame g₀ pair g₁ q A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (((q + 1) * T : ℕ) : ℝ) * eps_cdh := by
  subst hs
  exact airom_saltedConfirmerForge_zero_le_of_cdh_le g₀ hg₀ hpair A hA hCdh

/-- **Sharp Asymptotic `AI-ROM` Malicious-Confirmer Unforgeability Reduction Step.** Splits on
`S n = 0` vs `1 <= S n`, requiring only `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)`, `Negligible (1 / |G0 n|)`, `Negligible eps_cdh`, and an eventual
bound `hCdhBound` on `saltedConfirmerForgeCDHGame` (no extraneous `2^n <= |Salt n|` lower bound).
Under `#25914`, this is a conditional reduction step rather than a standalone computational co-CDH
security theorem. -/
public theorem negligible_airom_saltedConfirmerForge_of_cdh_le
    {F G₀ G₁ Gₜ Salt M State : ℕ → Type} [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
    [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)] [∀ n, AddCommGroup (G₁ n)]
    [∀ n, Module (F n) (G₁ n)] [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, Fintype (Gₜ n)]
    [∀ n, DecidableEq (Gₜ n)] [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {S q T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0} (g₀ : ∀ n, G₀ n)
    (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, ConfirmerForgeAdversary (F n) (G₀ n) (G₁ n) (Gₜ n) (Salt n) (M n) (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hG₀ : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (G₀ n) : ℝ≥0))
    (hEps : Negligible eps_cdh)
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (ConfirmerRoDomain (Salt n) (G₀ n) (G₁ n) (Gₜ n) (M n))
          (ConfirmerRoOut (G₀ n) (F n))
          (if S n = 0 then 0 else (S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        (Game.succProbability (saltedConfirmerForgeCDHGame (g₀ n) (g₁ n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible fun n =>
      Game.succProbability (saltedConfirmerForgeGame (g₀ n) (pair n) (g₁ n) (q n) (A n)) := by
  let polyQT : ℕ → ℕ := fun n => (q n + 1) * (T n + 1)
  let polyS : ℕ → ℕ := fun n => (n + 2) * polyQT n
  have hpolyQT : PolynomiallyBounded polyQT := by fun_prop
  have hpolyS : PolynomiallyBounded polyS := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedConfirmerForgeGame (g₀ n) (pair n) (g₁ n) (q n) (A n)) : ℝ) ≤
        2 * ((polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (1 : ℝ) / (Fintype.card (G₀ n) : ℝ) + (polyQT n : ℝ) * (eps_cdh n : ℝ)) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hCdhBound] with n hCdh
    have hqle : (((q n + 1) * T n : ℕ) : ℝ) ≤ (polyQT n : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (q n + 1) (Nat.le_succ (T n))
    by_cases hS0 : S n = 0
    · rw [ite_eq_left hS0] at hCdh
      have h0 := forge_eq_zero_advice hS0 (g₀ n) (hg₀ n) (hpair n) (A n) (hA n) hCdh
      nlinarith [NNReal.coe_nonneg (eps_cdh n),
        show 0 ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) by positivity,
        show 0 ≤ (1 : ℝ) / (Fintype.card (G₀ n) : ℝ) by positivity,
        show 0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ by positivity]
    · rw [ite_eq_right hS0] at hCdh
      have hS1 : 1 ≤ S n := Nat.pos_of_ne_zero hS0
      have h2 := airom_saltedConfirmerForge_le_two_of_cdh_le (g₀ n) (hg₀ n) (hpair n) (A n) (hA n)
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
        (by exact_mod_cast (le_rfl : (S n + (n + 1)) * polyQT n ≤ _)) hCdh
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h2
      have hP_le : (((S n + (n + 1)) * polyQT n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
          (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        rw [mul_div_assoc']
        gcongr
        exact_mod_cast (Nat.mul_le_mul_right (polyQT n)
          (show S n + (n + 1) ≤ (n + 2) * S n by nlinarith)).trans_eq (by ring)
      nlinarith [NNReal.coe_nonneg (eps_cdh n)]
  negligible eventually hle

end Asymptotic

/-! ### Negative Witnesses and Closed `T = 1` Non-Vacuity Example -/

/-- Closed winning witness (`= 1`) for `saltedConfirmerForgeGame` on `ZMod 17` (`S = 0, q = 0,
T = 1`): recovers `skS` from `pkS = skS * 1` and forges directly on `H_msg((), ())`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : ConfirmerForgeAdversary (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) Unit Unit Unit 0 :=
      { preprocess := fun _ i => Fin.elim0 i
        online := fun _ c =>
          ProbOracleComp.query (c.salt, ConfirmerRoTag.msg ()) >>= fun hOut =>
            pure (.forge () ⟨c.salt, 0, c.pkS * hOut.1⟩) }
    (Game.succProbability (saltedConfirmerForgeGame (1 : ZMod 17)
      (LinearMap.mul (ZMod 17) (ZMod 17)) (1 : ZMod 17) 0 A) : ℝ) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro A
  have h1 : saltedConfirmerForgeGame (1 : ZMod 17) (LinearMap.mul (ZMod 17) (ZMod 17))
      (1 : ZMod 17) 0 A = PMF.pure true := by
    unfold saltedConfirmerForgeGame airomGame saltedConfirmerForgeExp saltedConfirmerForgeLoop
    simp only [A, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, smul_eq_mul, mul_one, mul_zero, sub_zero, List.not_mem_nil,
      not_false_eq_true, LinearMap.mul_apply', true_and, mul_comm _ (_ : ZMod 17), decide_true,
      PMF.bind_const]
  rw [h1]
  simp [Game.succProbability]

/-- Closed winning witness (`= 1`) for `saltedConfirmerForgeCDHGame` on `ZMod 17` (`P = 0, q = 0,
T = 1`): queries `((), .msg ())` to receive the planted target `y` and outputs `pkS * y`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let O₀ : BitFixingOracle (ConfirmerRoDomain Unit (ZMod 17) (ZMod 17) (ZMod 17) Unit)
        (ConfirmerRoOut (ZMod 17) (ZMod 17)) 0 := ⟨∅, le_rfl, fun _ => (0, 0)⟩
    let B : ConfirmerForgeOnline (ZMod 17) (ZMod 17) (ZMod 17) (ZMod 17) Unit Unit Unit :=
      fun c => ProbOracleComp.query (c.salt, ConfirmerRoTag.msg ()) >>= fun hOut =>
        pure (.forge () ⟨c.salt, 0, c.pkS * hOut.1⟩)
    (Game.succProbability (saltedConfirmerForgeCDHGame (1 : ZMod 17) (1 : ZMod 17) 0 1 O₀ B) : ℝ) =
      1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro O₀ B
  have h1 : saltedConfirmerForgeCDHGame (1 : ZMod 17) (1 : ZMod 17) 0 1 O₀ B = PMF.pure true := by
    unfold saltedConfirmerForgeCDHGame
    rw [dite_eq_left (by decide : 0 < (0 + 1) * 1)]
    have hloop (skS : (ZMod 17)ˣ) (y skC : ZMod 17) (a : Unit) H0 hAux r (idx : Fin 1) :
        ProbComp.eval (do
          let out ← saltedConfirmerForgeCDHLoop (1 : ZMod 17) ((skS : ZMod 17) • (1 : ZMod 17))
            ((skS : ZMod 17) • (1 : ZMod 17)) skC a H0 hAux r y idx.val B 0 none ⟨[], 0, none⟩
          return decide (out = some ((skS : ZMod 17) • y))) = PMF.pure true := by
      have hidx : idx.val = 0 := Fin.val_eq_zero idx
      rw [saltedConfirmerForgeCDHLoop, hidx]
      simp only [B, runState_bind, runState_query, runState_pure, StateT.run_bind, StateT.run_pure,
        smul_eq_mul, mul_one]
      unfold saltedConfirmerPlantOracle
      dsimp only [StateT.run]
      simp [pure_bind, ProbComp.eval_pure]
    simp_rw [hloop, PMF.bind_const]
  rw [h1]
  simp [Game.succProbability]

/-- Closed `T = 1` concrete `AI-ROM` unforgeability non-vacuity witness on `ZMod 257` (`S = 4`,
`q = 0`, `T = 1`, `P = 16`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : ConfirmerForgeAdversary (ZMod 257) (ZMod 257) (ZMod 257) (ZMod 257)
        (BitString 16) Unit Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () ⟨fun _ => false, 0, 0⟩) }
    (Game.succProbability (saltedConfirmerForgeGame (1 : ZMod 257)
      (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 0 A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have hg₀ : Function.Bijective fun k : ZMod 257 => k • (1 : ZMod 257) := by
    simp [smul_eq_mul]
  have hpair : Function.Injective fun σ : ZMod 257 =>
      (LinearMap.mul (ZMod 257) (ZMod 257)) σ 1 := by
    intro x y h
    simpa using h
  have h := airom_saltedConfirmerForge_le_two_of_cdh_le (S := 4) (q := 0) (T := 1) (P := 16)
    (slack := 4) (eps_cdh := 1 / (Fintype.card (ZMod 257) : ℝ)) (1 : ZMod 257) hg₀ hpair A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
    fun O _ => (succProbability_saltedConfirmerForgeCDHGame_const (by decide : 0 < 1)
      (1 : ZMod 257) (1 : ZMod 257) O () (fun _ => false) 0).le
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, ZMod.card 257, h2pow] at h
  linarith

end Cslib.Crypto.AIROM.SaltedConfirmerSig
