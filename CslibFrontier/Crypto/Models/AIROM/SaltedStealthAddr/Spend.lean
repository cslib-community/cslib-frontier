/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Unlink
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Spend-Key Unforgeability Against View-Key Holders

This module proves spend-key unforgeability of salted dual-key stealth addresses against a
malicious view-key holder receiving `(a, v, B, R)`:

* Exact lossless equivalence with the discrete-log experiment `saltedStealthDLogExp` /
  `saltedStealthDLogGame` (shifting the output by `H(a, v * R)` in one extra query).
* Unconditional `(P, 0)`-`BF-ROM` bound `P / (|Salt| * (|F| - 1)) + 1 / |F|` for `T = 0`
  adversaries (reusing `bfrom_avg_sample4_le` from `Unlink.lean`), lifted to `(S, 0)`-`AI-ROM`,
  junk-free `S = 0` pure-ROM (`<= 1 / |F|`), and sharp `Filter.Eventually` `Negligible` bounds
  (no `2 ^ n <= |Salt n|` assumption).

**Scope disclosure:** The general-`T` discrete-log reduction equates `saltedStealthSpendGame` with
`saltedStealthDLogGame` directly for an unbounded `AIROMAdversary` without an adversary efficiency
class or reduction efficiency certificate.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Exact Discrete-Log Equivalence -/

section DLogEquiv

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]

/-- Exact `(P, T)`-`BF-ROM` equality between spend-key unforgeability and discrete log. -/
public theorem bfrom_saltedStealthSpend_eq_dlog {P : ℕ} (g : G)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthSpendOnline Salt F G) :
    Game.succProbability (bfromGame O (saltedStealthSpendExp g) B) =
      Game.succProbability (bfromGame O (saltedStealthDLogExp g) B) := by
  rw [show saltedStealthSpendExp g = saltedStealthDLogExp g from
    funext (saltedStealthSpendExp_eq_dlogExp g)]

/-- Exact `(S, T)`-`AI-ROM` equality between spend-key unforgeability and discrete log. -/
public theorem airom_saltedStealthSpend_eq_dlog {S : ℕ} (g : G)
    (A : SaltedStealthSpendAdversary Salt F G S) :
    Game.succProbability (saltedStealthSpendGame g A) =
      Game.succProbability (saltedStealthDLogGame g A) := by
  rw [saltedStealthSpendGame, saltedStealthDLogGame,
    show saltedStealthSpendExp g = saltedStealthDLogExp g from
      funext (saltedStealthSpendExp_eq_dlogExp g)]

end DLogEquiv

/-! ### Unconditional Zero-Query (`T = 0`) Spend-Key Unforgeability -/

section ZeroQueries

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]

omit [Nonempty Salt] [DecidableEq F] in
private theorem prob_spend_unfixed_zero_eq (g : G)
    (hg : Function.Injective fun k : F => k • g) {P : ℕ}
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    {B : SaltedStealthSpendOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded 0)
    (a : Salt) (v r : Fˣ) (b : F) (hfix : (a, ((r : F) * (v : F)) • g) ∉ O.fixed) :
    (Game.succProbability
      (evalAgainstOracle O.toPMF (saltedStealthSpendLoop g a v r b B)) : ℝ) =
      1 / (Fintype.card F : ℝ) := by
  classical
  let qStar : SaltedStealthDomain Salt G := (a, ((v : F) * (r : F)) • g)
  have hfix' : qStar ∉ O.fixed := by
    simpa only [qStar, mul_comm (v : F) (r : F)] using hfix
  have heq : evalAgainstOracle O.toPMF (saltedStealthSpendLoop g a v r b B) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_update_uniform hfix']
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedStealthSpendLoop, qStar,
      run_bind, run_query, run_pure, Function.update_self, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure]
    have hstep (H : SaltedStealthDomain Salt G → F) :
        ((PMF.uniformOfFintype F).bind fun y =>
          (ProbComp.eval ((B ⟨a, (v : F), b • g, (r : F) • g⟩).run
            fun d => pure (Function.update H (a, ((v : F) * (r : F)) • g) y d))).bind fun skP =>
              PMF.pure (decide (skP • g = b • g + y • g))) true =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
      have hconst (y : F) :=
        ProbOracleComp.eval_run_eq_of_isQueryBounded_zero (hB ⟨a, (v : F), b • g, (r : F) • g⟩)
          (Function.update H (a, ((v : F) * (r : F)) • g) y) H
      simp_rw [hconst]
      rw [PMF.bind_comm, PMF.bind_apply]
      have hinner (skP : F) :
          ((PMF.uniformOfFintype F).bind fun y =>
            PMF.pure (decide (skP • g = b • g + y • g))) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
        have hiff (y : F) : (skP • g = b • g + y • g) ↔ (skP - b = y) := by
          rw [← add_smul, hg.eq_iff, add_comm, ← sub_eq_iff_eq_add]
        rw [show (fun y : F => PMF.pure (decide (skP • g = b • g + y • g))) =
            fun y : F => PMF.pure (decide (skP - b = y)) from
          funext fun y => congrArg PMF.pure (decide_eq_decide.mpr (hiff y))]
        exact Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (skP - b)
      simp_rw [hinner]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [PMF.bind_apply]
    simp_rw [hstep]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- **Unconditional Zero-Query (`T = 0`) BF-ROM Spend-Key Unforgeability Bound.** -/
public theorem bfrom_saltedStealthSpend_zero_le {P : ℕ} (g : G)
    (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    {B : SaltedStealthSpendOnline Salt F G} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (saltedStealthSpendExp g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) +
        1 / (Fintype.card F : ℝ) := by
  have h := bfrom_avg_sample4_le g hg O B (fun a v b r B' => saltedStealthSpendLoop g a v r b B')
    (1 / (Fintype.card F : ℝ)) (by positivity)
    fun a v b r hfix => by
      rw [bfromGame_eq]
      exact (prob_spend_unfixed_zero_eq g hg O hB a v r b hfix).le
  exact h

private theorem advantage_pure_false_eq_succProbability (game : Game) :
    (Game.advantage game (PMF.pure false) : ℝ) = (Game.succProbability game : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability]
  simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero, NNReal.coe_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]

/-- **Unconditional Zero-Query (`T = 0`) AI-ROM Spend-Key Unforgeability Bound.** -/
public theorem airom_saltedStealthSpend_zero_queries_le {S P : ℕ} (g : G)
    (hg : Function.Injective fun k : F => k • g)
    (A : SaltedStealthSpendAdversary Salt F G S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedStealthSpendGame g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) +
        1 / (Fintype.card F : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (1 : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_to_bfrom_distinguish_of_le (T := 0) (T_exp := 1) (saltedStealthSpendExp g)
    (fun _ => pure false) (fun _ hB => isQueryBounded_saltedStealthSpendExp g hB)
    (fun _ _ => .pure false 1) A hA hP hslack
    (ε := (P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) +
      1 / (Fintype.card F : ℝ))
    fun O σ => by
      rw [show bfromGame O (fun _ => pure false) (A.online σ) = PMF.pure false by
        simp [bfromGame, evalAgainstOracle_pure], advantage_pure_false_eq_succProbability]
      exact bfrom_saltedStealthSpend_zero_le g hg O (hA.online_bounded σ)
  rw [show airomGame (fun _ => pure false) A = PMF.pure false by
    simp [airomGame, run_pure, ProbComp.eval_pure, PMF.bind_const],
    advantage_pure_false_eq_succProbability] at h
  simpa only [saltedStealthSpendGame, Nat.cast_one] using h

/-- Junk-free pure-ROM (`S = 0, T = 0`) unconditional spend-key unforgeability bound `<= 1 / |F|`.
-/
public theorem airom_saltedStealthSpend_zero_advice_zero_queries_le (g : G)
    (hg : Function.Injective fun k : F => k • g)
    (A : SaltedStealthSpendAdversary Salt F G 0) (hA : A.IsQueryBounded 0) :
    (Game.succProbability (saltedStealthSpendGame g A) : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by
  rw [saltedStealthSpendGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedStealthSpend_zero_le (P := 0) g hg ⟨∅, le_rfl, fun _ => 0⟩
      (hA.online_bounded Fin.elim0)

/-- Junk-free pure-ROM (`S = 0`) general-`T` spend-key unforgeability corollary from `dlog`. -/
public theorem airom_saltedStealthSpend_zero_advice_of_dlog_le (g : G)
    (A : SaltedStealthSpendAdversary Salt F G 0) {ε : ℝ}
    (hdlog : (Game.succProbability (saltedStealthDLogGame g A) : ℝ) ≤ ε) :
    (Game.succProbability (saltedStealthSpendGame g A) : ℝ) ≤ ε := by
  rw [airom_saltedStealthSpend_eq_dlog]
  exact hdlog

end ZeroQueries

/-! ### Sharp `Filter.Eventually` `Negligible` Spend-Key Lifts -/

section Asymptotic

variable {Salt F G : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Module (F n) (G n)]

/-- Sharp asymptotic `Negligible` unconditional `T = 0` spend-key unforgeability lift via
`PolyLift.negligible_of_airom_poly` (no `2 ^ n <= |Salt n|` assumption). -/
public theorem negligible_airom_saltedStealthSpend_zero_queries {S : ℕ → ℕ}
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0)))
    (hF : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective fun k : F n => k • g n)
    (A : ∀ n, SaltedStealthSpendAdversary (Salt n) (F n) (G n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible fun n => Game.succProbability (saltedStealthSpendGame (g n) (A n)) := by
  refine negligible_of_airom_poly (S := S) (T_exp := fun _ => 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0))
    (ε := fun _ n => (1 : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) (c := 1)
    ⟨0, Filter.Eventually.of_forall fun _ => by simp⟩ (fun _ => Nat.one_pos) hSD (fun _ => hF) ?_ ?_
  · intro _
    refine Filter.Eventually.of_forall fun n hS0 => ?_
    have : Subsingleton (BitString (S n)) := by
      rw [hS0]
      infer_instance
    let σ₀ : BitString (S n) := fun _ => false
    have hbf := bfrom_saltedStealthSpend_zero_le (P := 0) (g n) (hg n)
      ⟨∅, le_rfl, fun _ => 0⟩ ((hA n).online_bounded σ₀)
    have hgame : saltedStealthSpendGame (g n) (A n) =
        bfromGame (P := 0) ⟨∅, le_rfl, fun _ => 0⟩ (saltedStealthSpendExp (g n))
          ((A n).online σ₀) := by
      rw [saltedStealthSpendGame, airomGame, bfromGame,
        BitFixingOracle.toPMF_empty_eq_uniformOracle]
      refine congrArg (PMF.bind (uniformOracle _ _)) (funext fun H => ?_)
      exact congrArg (fun σ => ProbComp.eval
        ((saltedStealthSpendExp (g n) ((A n).online σ)).run fun d => pure (H d)))
        (Subsingleton.elim ((A n).preprocess H) σ₀)
    rw [hgame]
    simpa only [Nat.cast_zero, zero_div, zero_add, NNReal.coe_one, one_mul,
      NNReal.coe_div, NNReal.coe_natCast] using hbf
  · intro d
    refine Filter.Eventually.of_forall fun n _ => ?_
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * 1
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (by omega))
      Nat.one_pos
    have h := airom_saltedStealthSpend_zero_queries_le (g n) (hg n) (A n) (hA n) hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one, one_mul,
      Nat.cast_add, Nat.cast_one] using h

/-- Sharp asymptotic `Negligible` spend-key unforgeability lift from `saltedStealthDLogGame`
(exact equality, no extra hypotheses on `Salt` or `T`). -/
public theorem negligible_airom_saltedStealthSpend_of_dlog_le {S : ℕ → ℕ}
    (g : ∀ n, G n) (A : ∀ n, SaltedStealthSpendAdversary (Salt n) (F n) (G n) (S n))
    (hdlog : Negligible fun n => Game.succProbability (saltedStealthDLogGame (g n) (A n))) :
    Negligible fun n => Game.succProbability (saltedStealthSpendGame (g n) (A n)) := by
  have heq : (fun n => Game.succProbability (saltedStealthSpendGame (g n) (A n))) =
      (fun n => Game.succProbability (saltedStealthDLogGame (g n) (A n))) :=
    funext fun n => airom_saltedStealthSpend_eq_dlog (g n) (A n)
  rw [heq]
  exact hdlog

end Asymptotic

/-! ### Closed Winning Witnesses for Spend-Key Unforgeability and Discrete-Log Games -/

section Witnesses

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    @Function.Bijective (ZMod p) (ZMod p) fun k =>
      @HSMul.hSMul (ZMod p) (ZMod p) (ZMod p)
        (@instHSMul (ZMod p) (ZMod p) DistribMulAction.toDistribSMul.toSMul) k (1 : ZMod p) := by
  have h : (fun k : ZMod p =>
      @HSMul.hSMul (ZMod p) (ZMod p) (ZMod p)
        (@instHSMul (ZMod p) (ZMod p) DistribMulAction.toDistribSMul.toSMul) k (1 : ZMod p)) =
      id := funext fun k => mul_one k
  rw [h]
  exact Function.bijective_id

private theorem prob_dlog_zero_adv_eq {Salt F G : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]
    {P : ℕ} (g : G) (hg : Function.Injective fun k : F => k • g)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) :
    let B : SaltedStealthSpendOnline Salt F G :=
      fun c => ProbOracleComp.query (c.salt, 0) >>= fun _ => pure 0
    (Game.succProbability (bfromGame O (saltedStealthDLogExp g) B) : ℝ) =
      1 / (Fintype.card F : ℝ) := by
  intro B
  have hinner (H : SaltedStealthDomain Salt G → F) (a : Salt) (v r : Fˣ) :
      ((PMF.uniformOfFintype F).bind fun b =>
        ProbComp.eval ((saltedStealthDLogLoop g a v r b B).run fun d => pure (H d))) true =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
    have hiff (b : F) :
        ((0 - H (a, ((v : F) * (r : F)) • g)) • g = b • g) ↔
        (-H (a, ((v : F) * (r : F)) • g) = b) := by
      rw [zero_sub, hg.eq_iff]
    simp only [saltedStealthDLogLoop, B, run_bind, run_query, run_pure, pure_bind,
      ProbComp.eval_pure]
    simp_rw [decide_eq_decide.mpr (hiff _)]
    exact Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true _
  have heq : bfromGame O (saltedStealthDLogExp g) B true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [bfromGame_eq, evalAgainstOracle, saltedStealthDLogExp]
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_apply]
    have hH (H : SaltedStealthDomain Salt G → F) :
        ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun v =>
          (PMF.uniformOfFintype F).bind fun b => (PMF.uniformOfFintype Fˣ).bind fun r =>
            ProbComp.eval ((saltedStealthDLogLoop g a v r b B).run fun d => pure (H d))) true =
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
      have hswap (a : Salt) (v : Fˣ) :
          ((PMF.uniformOfFintype F).bind fun b => (PMF.uniformOfFintype Fˣ).bind fun r =>
            ProbComp.eval ((saltedStealthDLogLoop g a v r b B).run fun d => pure (H d))) true =
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [PMF.bind_comm, PMF.bind_apply]
        simp_rw [hinner H a v, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hv (a : Salt) :
          ((PMF.uniformOfFintype Fˣ).bind fun v =>
            (PMF.uniformOfFintype F).bind fun b => (PMF.uniformOfFintype Fˣ).bind fun r =>
              ProbComp.eval ((saltedStealthDLogLoop g a v r b B).run fun d => pure (H d))) true =
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [PMF.bind_apply]
        simp_rw [hswap a, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [PMF.bind_apply]
      simp_rw [hv, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp_rw [hH, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BS : SaltedStealthSpendOnline (BitString 4) (ZMod 17) (ZMod 17) :=
      fun c => ProbOracleComp.query (c.salt, 0) >>= fun _ => pure 0
    (Game.succProbability (bfromGame O (saltedStealthSpendExp (1 : ZMod 17)) BS) : ℝ) = 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O BS
  rw [bfrom_saltedStealthSpend_eq_dlog]
  have h := prob_dlog_zero_adv_eq (1 : ZMod 17) (bijective_smul_one_zmod 17).injective O
  simpa only [ZMod.card, Nat.cast_ofNat, ← bind_pure_comp] using h

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BS : SaltedStealthSpendOnline (BitString 4) (ZMod 17) (ZMod 17) :=
      fun c => ProbOracleComp.query (c.salt, 0) >>= fun _ => pure 0
    (Game.succProbability (bfromGame O (saltedStealthDLogExp (1 : ZMod 17)) BS) : ℝ) = 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := prob_dlog_zero_adv_eq (1 : ZMod 17) (bijective_smul_one_zmod 17).injective
    ({ fixed := ∅, card_le := le_rfl, vals := fun _ => 0 } :
      BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0)
  simpa only [ZMod.card, Nat.cast_ofNat, ← bind_pure_comp] using h

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let BS : SaltedStealthSpendAdversary (BitString 4) (ZMod 17) (ZMod 17) 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => ProbOracleComp.query (c.salt, 0) >>= fun _ => pure 0 }
    (Game.succProbability (saltedStealthDLogGame (1 : ZMod 17) BS) : ℝ) = 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro BS
  rw [saltedStealthDLogGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ BS (fun _ => 0) Fin.elim0]
  have h := prob_dlog_zero_adv_eq (1 : ZMod 17) (bijective_smul_one_zmod 17).injective
    ({ fixed := ∅, card_le := le_rfl, vals := fun _ => 0 } :
      BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0)
  simpa only [ZMod.card, Nat.cast_ofNat, ← bind_pure_comp] using h

end Witnesses

end Cslib.Crypto.AIROM.SaltedStealthAddr
