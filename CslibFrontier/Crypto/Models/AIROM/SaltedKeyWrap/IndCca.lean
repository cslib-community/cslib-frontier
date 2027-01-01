/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCpa
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IntCtxt
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `IND-CCA` Security of Salted Random-Oracle Deterministic Key Wrapping

Concrete `BF-ROM` and `AI-ROM` `IND-CCA` bounds and asymptotic `Negligible` corollary bridging
blind `IND-CCA` (`SaltedKeyWrap.IndCpa`) to blind `IND$-CPA` via
`Cslib.Crypto.AIROM.saltedKeyWrap_blindIntCtxt_avg_le` (`SaltedKeyWrap.IntCtxt`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindBridge

variable {Salt K State : Type} {kLen : ℕ}

private theorem eval_true_eq_one_of_prob_eq_one {p : ProbComp Bool} (h : Pr[p] = 1) :
    ProbComp.eval p true = 1 :=
  (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (by rw [h, ENNReal.ofReal_one])

private theorem blindIntCtxtRawLoop_true
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B r log st true] = 1
  | 0, _, _ => by simp [saltedKeyWrapBlindIntCtxtRawLoop]
  | r' + 1, log, st => by
    rw [saltedKeyWrapBlindIntCtxtRawLoop, ProbComp.eval_bind,
      Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
    · simp
    · intro resp
      cases resp with
      | inr _ => simp [ProbComp.eval_pure]
      | inl qry => cases qry with
        | wrap _ _ =>
          dsimp only
          split_ifs <;>
            exact eval_true_eq_one_of_prob_eq_one (blindIntCtxtRawLoop_true H f a B r' _ _)
        | unwrap _ _ =>
          simpa [Bool.true_or] using
            eval_true_eq_one_of_prob_eq_one (blindIntCtxtRawLoop_true H f a B r' log _)

private theorem abs_blindCcaReal_sub_nullUnwrap_le
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen)
    (f : SaltedKeyWrapInput kLen → BitString kLen)
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ∀ (r : ℕ) (log : List (BitString kLen × WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      |Pr[blindCcaRealLoop H f a B r log st] -
        Pr[(blindCcaNullUnwrapLoop H a B r (log.map Prod.fst) st).run fun x => pure (f x)]| ≤
        Pr[saltedKeyWrapBlindIntCtxtRawLoop H f a B r log st false]
  | 0, log, st => by
    have heq : Pr[blindCcaRealLoop H f a B 0 log st] =
        Pr[(blindCcaNullUnwrapLoop H a B 0 (log.map Prod.fst) st).run fun x => pure (f x)] := by
      rw [blindCcaRealLoop, blindCcaNullUnwrapLoop, run_bind, run_sample]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
    rw [heq, sub_self, abs_zero]
    positivity
  | r' + 1, log, st => by
    rw [blindCcaRealLoop, blindCcaNullUnwrapLoop, saltedKeyWrapBlindIntCtxtRawLoop, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_bind,
      ← Game.coe_succProbability ((ProbComp.eval _).bind _),
      ← Game.coe_succProbability ((ProbComp.eval _).bind _), ← Game.coe_advantage,
      ← Game.coe_succProbability ((ProbComp.eval _).bind _)]
    refine NNReal.coe_le_coe.mpr
      (Game.advantage_bind_le_succProbability_bind _ _ _ _ fun resp => ?_)
    have of_abs {p1 p2 p3 : ProbComp Bool} (h : |Pr[p1] - Pr[p2]| ≤ Pr[p3]) :
        ProbComp.eval p1 true ≤ ProbComp.eval p2 true + ProbComp.eval p3 true ∧
          ProbComp.eval p2 true ≤ ProbComp.eval p1 true + ProbComp.eval p3 true := by
      have h12 := abs_sub_le_iff.mp h
      constructor
      · ennreal_to_real
        linarith [h12.1]
      · ennreal_to_real
        linarith [h12.2]
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | wrap sk st' =>
        dsimp only [kwBlindStep]
        split_ifs
        · exact of_abs (abs_blindCcaReal_sub_nullUnwrap_le H f a B r' log _)
        · let ct : WrappedKey kLen := ⟨f (.inl sk), sk + f (.inr (f (.inl sk)))⟩
          have h := abs_blindCcaReal_sub_nullUnwrap_le H f a B r' ((sk, ct) :: log)
            (some (st', .inl (some ct)))
          rw [List.map_cons] at h
          simpa only [run_bind, run_query, pure_bind] using of_abs h
      | unwrap ct st' =>
        dsimp only [kwBlindStep]
        by_cases hmem : ct ∈ log.map Prod.snd
        · simpa [hmem] using of_abs (abs_blindCcaReal_sub_nullUnwrap_le H f a B r' log _)
        · by_cases htag : f (.inl (ct.body + f (.inr ct.siv))) = ct.siv
          · simp only [hmem, htag, ↓reduceIte, not_false_eq_true, and_self, decide_true,
              Bool.false_or,
              eval_true_eq_one_of_prob_eq_one (blindIntCtxtRawLoop_true H f a B r' log _)]
            exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
          · simpa [hmem, htag] using of_abs (abs_blindCcaReal_sub_nullUnwrap_le H f a B r' log _)

end BlindBridge

/-! ### Main `IND-CCA` Security Theorems -/

/-- **BF-ROM Salted Key-Wrap `IND-CCA` Bound.** Bridges blind `IND-CCA` to blind `IND$-CPA` via
`saltedKeyWrap_blindIntCtxt_avg_le`. Valid for all `P, q, T : Nat`. -/
public theorem bfrom_saltedKeyWrap_indCca_le {Salt K State : Type} {kLen P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) P)
    (B : SaltedKeyWrapOnline Salt K State kLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp q) B)
      (bfromGame O (saltedKeyWrapCcaIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ kLen : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ) := by
  let : Fintype (SaltedKeyWrapDomain Salt K kLen → BitString kLen) := Pi.instFintype
  rw [bfromGame, bfromGame, saltedKeyWrapCcaRealExp, saltedKeyWrapCcaIdealExp,
    bfrom_saltedKeyWrap_adv_eq_avg O]
  refine (bfrom_slice_avg_le O
    (fun a wk H => Pr[(saltedKeyWrapCcaRealLoop a wk B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[blindCcaRealLoop H f a B q [] none])
    (fun a wk H f => Pr[hitKWCcaLoop H f a wk B q [] none])
    (fun a H => Pr[(saltedKeyWrapCcaIdealLoop a B q [] none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a wk H f => abs_saltedKeyWrapCcaRealLoop_plant_sub_blind_le H f a wk B q [] none)
    (fun a H f => sum_hitKWCcaLoop_le H f a hB q [] none)
    (fun a H => (abs_sub_le _ (∑ f, (uniformOracle _ _ f).toReal *
      Pr[(blindCcaNullUnwrapLoop H a B q [] none).run fun x => pure (f x)]) _).trans <|
      add_le_add (by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun f _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (abs_blindCcaReal_sub_nullUnwrap_le H f a B q [] none) ENNReal.toReal_nonneg).trans
          (saltedKeyWrap_blindIntCtxt_avg_le H a B q))
        (saltedKeyWrap_blindIndCpa_avg_le H a B q))).trans_eq
    (by ring)

/-- **AI-ROM Salted Key-Wrap `IND-CCA` Bound.** Valid for `1 <= P` and `0 < slack`. -/
public theorem airom_saltedKeyWrap_indCca_le {Salt K State : Type} {kLen S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (A : SaltedKeyWrapAdversary Salt K State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKeyWrapCcaRealGame q A) (saltedKeyWrapCcaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) / (2 ^ kLen : ℝ) + ((q.choose 2 : ℕ) : ℝ) / (2 ^ kLen : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_of_le (saltedKeyWrapCcaRealExp q)
    (saltedKeyWrapCcaIdealExp q)
    (fun _ hB => isQueryBounded_saltedKeyWrapCcaRealExp hB)
    (fun _ hB => isQueryBounded_saltedKeyWrapCcaIdealExp hB)
    A hA hP hslack (fun O σ => bfrom_saltedKeyWrap_indCca_le O (A.online σ) (hA.online_bounded σ))
  exact (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
    (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans h

/-- **Asymptotic `AI-ROM` Salted Key-Wrap `IND-CCA` Security.** -/
public theorem negligible_airom_saltedKeyWrap_indCca
    {Salt K State : ℕ → Type} {kLen S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (K lam))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ kLen lam)
    (A : ∀ lam, SaltedKeyWrapAdversary (Salt lam) (K lam) (State lam) (kLen lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (saltedKeyWrapCcaRealGame (q lam) (A lam))
        (saltedKeyWrapCcaIdealGame (q lam) (A lam))) := by
  let poly : ℕ → ℕ := fun lam =>
    (lam + 2) * ((q lam + 1) * (T lam + 2)) + (q lam + 1) * T lam + q lam + q lam * q lam + 2
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.advantage (saltedKeyWrapCcaRealGame (q lam) (A lam))
        (saltedKeyWrapCcaIdealGame (q lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ (lam / 2) + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hSK, hK, hLen, hA] with lam hSKn hKn hLenn hAn
    set P : ℕ := (S lam + (lam + 1)) * ((q lam + 1) * (T lam + 2)) * 2 ^ (lam / 2)
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.add_pos_right _ (Nat.succ_pos _))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) (Nat.pow_pos two_pos)
    exact (airom_saltedKeyWrap_indCca_le (q := q lam) (P := P)
      (slack := ((lam + 1 : ℕ) : ℝ)) (A lam) hAn hP (by positivity)).trans
      (saltedKeyWrap_cca_step_le hSKn hKn hLenn)
  negligible eventually hle

end Cslib.Crypto.AIROM
