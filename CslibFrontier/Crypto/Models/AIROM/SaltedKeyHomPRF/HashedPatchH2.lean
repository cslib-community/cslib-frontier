/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZero
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZeroAux
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.PowerExpect
import Mathlib.Tactic.Positivity

/-!
# Internal Unconditional `patchH2` Distinguishing Bound

Internal theorem used by `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound` to
combine `avg_hitZeroProb_le` and `avg_hitAlpha_le` from
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZero` into the unconditional
`patchH2` distinguishing bound `(m + 1) * T / |G| + (m + 1) * T / q`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

open Cslib.Probability Cslib.ProbOracleComp

/-- Unconditional `patchH2` distinguishing bound averaged over uniform `α : ZMod q` and
`h₁ : X → G`: bounded by `(m + 1) * T / |G| + (m + 1) * T / q`. -/
public theorem hashed_patchH2_adv_le {q : ℕ} {Salt X G State : Type} [Fact q.Prime]
    [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod q) G]
    {m T : ℕ} (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G)
    (h₂ : X × G → G) (f : X → G)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    haveI : Nonempty G := ⟨0⟩
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (uniformOracle X G).bind fun h₁ =>
          ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
            fun p => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) p)))
      ((uniformOracle X G).bind fun h₁ =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
          fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) : ℝ) ≤
    (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) +
      (((m + 1) * T : ℕ) : ℝ) / (q : ℝ) := by
  have : Nonempty G := ⟨0⟩
  let p := saltedKhPrfHashedTableLoop a f B m none
  have hp : p.IsQueryBounded ((m + 1) * T) := isQueryBounded_hashedTableLoop a f hB m none
  by_cases hG : 1 < Fintype.card G
  · have htri := coe_advantage_bind_le_sum (PMF.uniformOfFintype (ZMod q))
      (fun α => (uniformOracle X G).bind fun h₁ =>
        ProbComp.eval (p.run fun d => pure (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f) d)))
      (fun _ => (uniformOracle X G).bind fun h₁ =>
        ProbComp.eval (p.run fun d => pure (mkHashedOracle a H0 h₁ h₂ d)))
      (fun α => ∑ h₁ : X → G, (uniformOracle X G h₁).toReal *
        predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaPred a h₁ α) p)
      (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      fun α => coe_advantage_bind_le_sum (uniformOracle X G) _ _ _
        (fun _ => ENNReal.toReal_nonneg) fun h₁ => by
          rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
          refine abs_run_agree_sub_le _ _ _ (fun ⟨a', x, opt⟩ hd => ?_) _
          cases opt <;> by_cases h : a' = a <;> simp_all [hitAlphaPred, mkHashedOracle, patchH2]
    rw [PMF.bind_const] at htri
    refine htri.trans ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt (h₁ : X → G) :
        ∑ α : ZMod q, (PMF.uniformOfFintype (ZMod q) α).toReal * ((uniformOracle X G h₁).toReal *
          predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaPred a h₁ α) p) ≤
        (uniformOracle X G h₁).toReal *
          (predHitProb (mkHashedOracle a H0 h₁ h₂) (hitZeroPred a h₁) p +
            ∑ α : ZMod q, (PMF.uniformOfFintype (ZMod q) α).toReal *
              predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaNZPred a h₁ α) p) := by
      simp_rw [mul_left_comm ((PMF.uniformOfFintype (ZMod q) _).toReal), ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun α _ =>
        mul_le_mul_of_nonneg_left (predHitProb_le_add_of_imp (mkHashedOracle a H0 h₁ h₂)
          (hitAlphaPred a h₁ α) (hitZeroPred a h₁) (hitAlphaNZPred a h₁ α)
          (fun ⟨_, x, _⟩ hd => by
            obtain ⟨rfl, hopt⟩ := decide_eq_true_eq.mp hd
            by_cases hx : h₁ x = 0 <;> simp [hitZeroPred, hitAlphaNZPred, hx, hopt]) p)
          ENNReal.toReal_nonneg).trans_eq ?_) ENNReal.toReal_nonneg
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        Probability.PMF.sum_toReal, one_mul]
    refine (Finset.sum_le_sum fun h₁ _ => hpt h₁).trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact add_le_add (avg_hitZeroProb_le hG a H0 h₂ hp)
      ((Finset.sum_le_sum fun h₁ _ => mul_le_mul_of_nonneg_left
        (avg_hitAlpha_le a H0 h₂ h₁ hp) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]))
  · have hcard1 : Fintype.card G = 1 := by
      have := Fintype.card_pos (α := G)
      omega
    by_cases hT0 : (m + 1) * T = 0
    · have heq (α : ZMod q) (h₁ : X → G) := eval_run_eq_of_isQueryBounded_zero (hT0 ▸ hp)
        (mkHashedOracle a H0 h₁ (patchH2 α h₁ h₂ f)) (mkHashedOracle a H0 h₁ h₂)
      simp_rw [p] at heq
      simp_rw [heq, PMF.bind_const, Game.advantage_self, NNReal.coe_zero]
      positivity
    · have hge1 : (1 : ℝ) ≤ (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) := by
        rw [hcard1, Nat.cast_one, div_one]
        exact_mod_cast Nat.pos_of_ne_zero hT0
      exact (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans
        (le_add_of_le_of_nonneg hge1 (by positivity))

end Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
