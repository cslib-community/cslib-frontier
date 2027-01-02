/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.UnlinkAIROM
import CslibFrontier.Probability.PMF.BalancedPred
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Break and Salted Separation for Stealth Addresses

This module proves a zero-RO-query preprocessing break `unsaltedStealthUnlinkAdversary` against
unsalted (`Salt = Unit`) recipient unlinkability using `S >= |G|` advice bits, storing one bit
`halfPred F (H ((), w))` (reused from `CslibFrontier.Probability.PMF.BalancedPred`) per group
element `w : G`. It achieves exact advantage `2 * (|F| / 2) * (|F| - |F| / 2) / |F| ^ 2`
(`4 / 9` at `F = G = ZMod 3`), yielding `salted_vs_unsalted_stealth_unlink_separation` (`4 / 9`
unsalted vs. `< 1 / 4` for `Salt = BitString 16` at `S = 3, T = 0`).

Note: under the faithful spend-key unforgeability model (where the full announcement `(R, P)` is
published to the view-key holder), salting does not yield a `T = 0` separation against
computationally unbounded `AI-ROM` adversaries; see
`succProbability_unboundedStealthSpendAdversary_eq_one` in `Spend.lean`.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Unsalted Zero-RO-Query Unlinkability Preprocessing Break -/

private noncomputable def recoverDlog {F G : Type} [Zero F] [SMul F G] (g pk : G) : F :=
  @Function.invFun F G ⟨0⟩ (fun k : F => k • g) pk

private theorem recoverDlog_smul_eq {F G : Type} [Zero F] [SMul F G] (g : G)
    (hg : Function.Injective fun k : F => k • g) (x : F) :
    recoverDlog g (x • g) = x :=
  @Function.leftInverse_invFun F G ⟨0⟩ (fun k : F => k • g) hg x

private noncomputable def recoverCDH {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g V R : G) : G :=
  open scoped Classical in
  if h : ∃ v r : F, v • g = V ∧ r • g = R then
    (h.choose_spec.choose * h.choose) • g
  else 0

private theorem recoverCDH_smul {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (g : G) (v r : F) :
    recoverCDH (F := F) g (v • g) (r • g) = (r * v) • g := by
  have hex : ∃ v' r' : F, v' • g = v • g ∧ r' • g = r • g := ⟨v, r, rfl, rfl⟩
  simp only [recoverCDH, dite_eq_left hex]
  obtain ⟨hv', hr'⟩ := hex.choose_spec.choose_spec
  have hdh (a b : F) (ha : a • g = v • g) (hb : b • g = r • g) : (b * a) • g = (r * v) • g := by
    rw [mul_smul, ha, ← mul_smul, mul_comm, mul_smul, hb, ← mul_smul, mul_comm]
  exact hdh _ _ hv' hr'

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) recipient
unlinkability using `S >= |G|` advice bits to store `halfPred F (H ((), w))` for each `w : G`. -/
public noncomputable def unsaltedStealthUnlinkAdversary {F G : Type} {S : ℕ}
    [Field F] [Fintype F] [AddCommGroup G] [Fintype G] [Module F G]
    (g : G) (hS : Fintype.card G ≤ S) :
    SaltedStealthUnlinkAdversary Unit F G S where
  preprocess H i :=
    if h : i.val < Fintype.card G then
      Probability.PMF.halfPred F (H ((), (Fintype.equivFin G).symm ⟨i.val, h⟩))
    else false
  online σ c :=
    let w := recoverCDH (F := F) g c.viewPK c.ephemPK
    let idx := Fintype.equivFin G w
    let h' : F := recoverDlog g (c.stealthAddr - c.spendPK)
    pure (Probability.PMF.halfPred F h' == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩)

/-- `unsaltedStealthUnlinkAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedStealthUnlinkAdversary {F G : Type} {S : ℕ}
    [Field F] [Fintype F] [AddCommGroup G] [Fintype G] [Module F G]
    (g : G) (hS : Fintype.card G ≤ S) :
    (unsaltedStealthUnlinkAdversary (F := F) g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Unlinkability Break.** With `Salt = Unit` and `S >= |G|` advice bits,
`unsaltedStealthUnlinkAdversary` distinguishes real stealth addresses from uniform group elements
with zero RO queries and exact advantage `2 * (|F| / 2) * (|F| - |F| / 2) / |F| ^ 2`. -/
public theorem advantage_unsaltedStealthUnlinkAdversary_eq {F G : Type} {S : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]
    (g : G) (hg : Function.Bijective fun k : F => k • g) (hS : Fintype.card G ≤ S) :
    (Game.advantage (saltedStealthRealGame (Salt := Unit) (F := F) g
        (unsaltedStealthUnlinkAdversary g hS))
      (saltedStealthRandGame (Salt := Unit) (F := F) g
        (unsaltedStealthUnlinkAdversary g hS)) : ℝ) =
      2 * ((Fintype.card F / 2 : ℕ) : ℝ) * ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ 2 := by
  let A := unsaltedStealthUnlinkAdversary (F := F) g hS
  let target := (PMF.uniformOfFintype F).bind fun x =>
    (PMF.uniformOfFintype F).bind fun y =>
      PMF.pure (Probability.PMF.halfPred F y == Probability.PMF.halfPred F x)
  have hreal : (Game.succProbability (saltedStealthRealGame (Salt := Unit) g A) : ℝ) = 1 := by
    have hpt (H : SaltedStealthDomain Unit G → F) (u : Unit) (v : Fˣ) (b : F) (r : Fˣ) :
        Pr[(saltedStealthRealLoop g u v r b (A.online (A.preprocess H))).run
          fun d => pure (H d)] = 1 := by
      cases u
      simp [saltedStealthRealLoop, A, unsaltedStealthUnlinkAdversary, run_query,
        recoverCDH_smul, recoverDlog_smul_eq g hg.injective]
    simp only [Game.coe_succProbability, saltedStealthRealGame, airomGame, saltedStealthRealExp,
      run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.bind_apply_toReal, hpt, mul_one, Probability.PMF.sum_toReal]
  have hrand : (Game.succProbability (saltedStealthRandGame (Salt := Unit) g A) : ℝ) =
      (((Fintype.card F / 2 : ℕ) : ℝ) ^ 2 +
        ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) ^ 2) / (Fintype.card F : ℝ) ^ 2 := by
    have hinner (u : Unit) (v r : Fˣ) (b : F) :
        ((PMF.uniformOfFintype (SaltedStealthDomain Unit G → F)).bind fun H =>
          (PMF.uniformOfFintype G).bind fun p =>
            PMF.pure (Probability.PMF.halfPred F (recoverDlog g (p - b • g)) ==
              if h : (Fintype.equivFin G (((r : F) * (v : F)) • g)).val < Fintype.card G
              then Probability.PMF.halfPred F (H ((), (Fintype.equivFin G).symm ⟨_, h⟩))
              else false)) = target := by
      cases u
      let e : F ≃ G := (Equiv.ofBijective (fun k : F => k • g) hg).trans (Equiv.addLeft (b • g))
      simp only [(Fintype.equivFin G (((r : F) * (v : F)) • g)).isLt, ↓reduceDIte,
        (Fintype.equivFin G).symm_apply_apply]
      refine (Probability.PMF.bind_uniformOfFintype_pi_eval (α := F)
        ((), ((r : F) * (v : F)) • g)
        (fun x => (PMF.uniformOfFintype G).bind fun p =>
          PMF.pure (Probability.PMF.halfPred F (recoverDlog g (p - b • g)) ==
            Probability.PMF.halfPred F x))).trans (congrArg _ (funext fun x => ?_))
      rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
      exact congrArg _ (funext fun y => by
        simp [e, add_sub_cancel_left, recoverDlog_smul_eq g hg.injective])
    have hswap {α β : Type} [Fintype α] [Nonempty α] (p : PMF α) (q : PMF β)
        (f : α → β → PMF Bool) (h : ∀ a, q.bind (f a) = target) :
        q.bind (fun b => p.bind fun a => f a b) = target := by
      rw [PMF.bind_comm]
      simp_rw [h, PMF.bind_const]
    have hgame : saltedStealthRandGame (Salt := Unit) g A = target := by
      rw [saltedStealthRandGame, airomGame, uniformOracle]
      simp only [saltedStealthRandExp, saltedStealthRandLoop, A, unsaltedStealthUnlinkAdversary,
        run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, recoverCDH_smul]
      exact hswap _ _ _ fun u => hswap _ _ _ fun v => hswap _ _ _ fun b =>
        hswap _ _ _ fun r => hinner u v r b
    rw [Game.coe_succProbability, hgame, Probability.PMF.uniformOfFintype_halfPred_beq_toReal]
  rw [Game.coe_advantage, hreal, hrand]
  have hcard : (Fintype.card F : ℝ) =
      ((Fintype.card F / 2 : ℕ) : ℝ) + ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_cancel' (Nat.div_le_self (Fintype.card F) 2)).symm
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [show (1 : ℝ) - (((Fintype.card F / 2 : ℕ) : ℝ) ^ 2 +
      ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) ^ 2) / (Fintype.card F : ℝ) ^ 2 =
      2 * ((Fintype.card F / 2 : ℕ) : ℝ) * ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ 2 by
      field_simp [hFne]
      nlinarith [hcard], abs_of_nonneg (by positivity)]

/-! ### Concrete Salted-vs-Unsalted Unlinkability Separation Witness -/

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

/-- **Salted vs. Unsalted Unlinkability Separation.** At `F = G = ZMod 3`, `g = 1`, `S = 3`,
`T = 0`: unsalted achieves exact advantage `4 / 9`, while every `(3, 0)`-`AI-ROM` adversary against
`Salt = BitString 16` achieves advantage `< 1 / 4`. -/
public theorem salted_vs_unsalted_stealth_unlink_separation :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    (∃ (hS : Fintype.card (ZMod 3) ≤ 3),
      (unsaltedStealthUnlinkAdversary (F := ZMod 3) (1 : ZMod 3) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedStealthRealGame (Salt := Unit) (1 : ZMod 3)
          (unsaltedStealthUnlinkAdversary (F := ZMod 3) (1 : ZMod 3) hS))
        (saltedStealthRandGame (Salt := Unit) (1 : ZMod 3)
          (unsaltedStealthUnlinkAdversary (F := ZMod 3) (1 : ZMod 3) hS)) : ℝ) = 4 / 9) ∧
    (∀ (A : SaltedStealthUnlinkAdversary (BitString 16) (ZMod 3) (ZMod 3) 3),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedStealthRealGame (1 : ZMod 3) A)
        (saltedStealthRandGame (1 : ZMod 3) A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · have hS : Fintype.card (ZMod 3) ≤ 3 := by simp [ZMod.card]
    refine ⟨hS, isQueryBounded_unsaltedStealthUnlinkAdversary _ hS, ?_⟩
    rw [advantage_unsaltedStealthUnlinkAdversary_eq _ (bijective_smul_one_zmod 3) hS, ZMod.card]
    norm_num
  · intro A hA
    have h := airom_saltedStealthUnlink_lin_of_cdh_le (1 : ZMod 3) (bijective_smul_one_zmod 3)
      A hA (P := 2048) (by norm_num) (slack := 4) (by norm_num) (ε := 0) fun _ _ => by
        simp [saltedStealthCDHGame, Game.succProbability]
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, ZMod.card, h2pow] at h
    norm_num at h ⊢
    linarith

end Cslib.Crypto.AIROM.SaltedStealthAddr
