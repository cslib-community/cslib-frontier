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
import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Spend
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Breaks and Salted Separation for Stealth Addresses

This module proves:

1. Zero-RO-query preprocessing break `unsaltedStealthUnlinkAdversary` against unsalted
   (`Salt = Unit`) recipient unlinkability using `S >= |G|` advice bits, storing one bit
   `halfPred F (H ((), w))` per group element `w : G`, achieving exact advantage
   `2 * (|F| / 2) * (|F| - |F| / 2) / |F| ^ 2` (`4 / 9` at `F = G = ZMod 3`), yielding
   `salted_vs_unsalted_stealth_unlink_separation` (`4 / 9` unsalted vs. `< 1 / 4` for
   `Salt = BitString 16` at `S = 3, T = 0`).
2. Zero-RO-query preprocessing break `unsaltedStealthSpendAdversary` against unsalted
   (`Salt = Unit`) spend-key unforgeability using `|G -> F| <= 2 ^ S` advice bits, achieving exact
   success probability `1`, yielding `salted_vs_unsalted_stealth_spend_separation` (`1` unsalted vs.
   `< 1 / 2` for `Salt = BitString 16` at `F = G = ZMod 3, S = 5, T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Breaks -/

private noncomputable def halfPred (F : Type) [Fintype F] (x : F) : Bool :=
  decide ((Fintype.equivFin F x).val < Fintype.card F / 2)

private noncomputable def recoverDlog {F G : Type} [Zero F] [SMul F G] (g pk : G) : F :=
  @Function.invFun F G ⟨0⟩ (fun k : F => k • g) pk

private theorem recoverDlog_smul_eq {F G : Type} [Zero F] [SMul F G] (g : G)
    (hg : Function.Injective fun k : F => k • g) (x : F) :
    recoverDlog g (x • g) = x :=
  @Function.leftInverse_invFun F G ⟨0⟩ (fun k : F => k • g) hg x

private theorem recoverDlog_smul_apply {F G : Type} [Zero F] [SMul F G] (g : G) (x : F) :
    recoverDlog (F := F) g (x • g) • g = x • g :=
  @Function.invFun_eq F G ⟨0⟩ (fun k : F => k • g) (x • g) ⟨x, rfl⟩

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
  calc (hex.choose_spec.choose * hex.choose) • g
      = hex.choose_spec.choose • (hex.choose • g) := mul_smul _ _ _
    _ = hex.choose_spec.choose • (v • g) := congrArg (hex.choose_spec.choose • ·) hv'
    _ = (hex.choose_spec.choose * v) • g := (mul_smul _ _ _).symm
    _ = (v * hex.choose_spec.choose) • g := by rw [mul_comm]
    _ = v • (hex.choose_spec.choose • g) := mul_smul _ _ _
    _ = v • (r • g) := congrArg (v • ·) hr'
    _ = (r * v) • g := by rw [← mul_smul, mul_comm]

/-- Zero-RO-query preprocessing distinguisher against unsalted (`Salt = Unit`) recipient
unlinkability using `S >= |G|` advice bits to store `halfPred F (H ((), w))` for each `w : G`. -/
public noncomputable def unsaltedStealthUnlinkAdversary {F G : Type} {S : ℕ}
    [Field F] [Fintype F] [AddCommGroup G] [Fintype G] [Module F G]
    (g : G) (hS : Fintype.card G ≤ S) :
    SaltedStealthUnlinkAdversary Unit F G S where
  preprocess H i :=
    if h : i.val < Fintype.card G then
      halfPred F (H ((), (Fintype.equivFin G).symm ⟨i.val, h⟩))
    else false
  online σ c :=
    let w := recoverCDH (F := F) g c.viewPK c.ephemPK
    let idx := Fintype.equivFin G w
    let h' : F := recoverDlog g (c.stealthAddr - c.spendPK)
    pure (halfPred F h' == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩)

/-- `unsaltedStealthUnlinkAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedStealthUnlinkAdversary {F G : Type} {S : ℕ}
    [Field F] [Fintype F] [AddCommGroup G] [Fintype G] [Module F G]
    (g : G) (hS : Fintype.card G ≤ S) :
    (unsaltedStealthUnlinkAdversary (F := F) g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem card_halfPred_true {F : Type} [Fintype F] :
    (Finset.univ.filter fun x : F => halfPred F x = true).card = Fintype.card F / 2 := by
  have heq : (Finset.univ.filter fun x : F => halfPred F x = true).card =
      (Finset.univ.filter fun i : Fin (Fintype.card F) => i.val < Fintype.card F / 2).card :=
    Finset.card_bij (fun x _ => Fintype.equivFin F x)
      (fun x hx => by simpa [halfPred] using hx)
      (fun _ _ _ _ h => (Fintype.equivFin F).injective h)
      fun i hi => ⟨(Fintype.equivFin F).symm i, by simpa [halfPred] using hi,
        (Fintype.equivFin F).apply_symm_apply i⟩
  rw [heq]
  have hle : Fintype.card F / 2 ≤ Fintype.card F := Nat.div_le_self _ _
  have hrange : (Finset.univ.filter fun i : Fin (Fintype.card F) =>
      i.val < Fintype.card F / 2).card = (Finset.range (Fintype.card F / 2)).card :=
    Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rw [hrange, Finset.card_range]

private theorem prob_halfPred_eq_uniform {F : Type} [Fintype F] (b : Bool) :
    (∑ x : F, if halfPred F x = b then (1 : ℝ) else 0) / (Fintype.card F : ℝ) =
      if b then ((Fintype.card F / 2 : ℕ) : ℝ) / (Fintype.card F : ℝ)
      else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  cases b
  · rw [ite_eq_right (by decide), Finset.sum_boole]
    have hcomp : (Finset.univ.filter fun x : F => halfPred F x = false).card =
        Fintype.card F - (Finset.univ.filter fun x : F => halfPred F x = true).card := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun x : F => halfPred F x = true)
      have heq : Finset.univ.filter (fun x : F => ¬halfPred F x = true) =
          Finset.univ.filter (fun x : F => halfPred F x = false) := by
        ext x
        cases halfPred F x <;> simp
      rw [heq, Finset.card_univ] at htot
      omega
    rw [hcomp, card_halfPred_true]
  · rw [ite_eq_left rfl, Finset.sum_boole, card_halfPred_true]

private theorem prob_halfPred_pair_eq {F : Type} [Fintype F] [Nonempty F] :
    ((PMF.uniformOfFintype F).bind fun x =>
      (PMF.uniformOfFintype F).bind fun y =>
        PMF.pure (halfPred F y == halfPred F x) : Game) true =
    (((Fintype.card F / 2 : ℕ) : ℝ≥0∞) ^ 2 +
      ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) ^ 2) /
      (Fintype.card F : ℝ≥0∞) ^ 2 := by
  have hrow (x : F) :
      ((PMF.uniformOfFintype F).bind fun y => PMF.pure (halfPred F y == halfPred F x)) true =
      if halfPred F x then ((Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    have hto : (((PMF.uniformOfFintype F).bind fun y =>
        PMF.pure (halfPred F y == halfPred F x)) true).toReal =
      if halfPred F x then ((Fintype.card F / 2 : ℕ) : ℝ) / (Fintype.card F : ℝ)
      else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      rw [Probability.PMF.bind_apply_toReal]
      have hterm (y : F) : (PMF.uniformOfFintype F y).toReal *
          (PMF.pure (halfPred F y == halfPred F x) true).toReal =
          (Fintype.card F : ℝ)⁻¹ * (if halfPred F y = halfPred F x then 1 else 0) := by
        simp only [Probability.PMF.uniformOfFintype_apply_toReal, PMF.pure_apply]
        cases halfPred F y <;> cases halfPred F x <;> simp
      simp_rw [hterm, ← Finset.mul_sum, inv_mul_eq_div]
      exact prob_halfPred_eq_uniform (halfPred F x)
    have hfin : (if halfPred F x
        then ((Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
        else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ≠ ⊤ := by
      split_ifs <;> exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) hfin).mp (by
      split_ifs at hto ⊢
      · simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using hto
      · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        exact hto)
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hrow, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  have hcomp : (Finset.univ.filter fun x : F => ¬halfPred F x = true).card =
      Fintype.card F - Fintype.card F / 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun x : F => halfPred F x = true)
    rw [card_halfPred_true, Finset.card_univ] at htot
    omega
  have hsplit : ∑ x : F, (if halfPred F x = true
      then ((Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) =
      (((Fintype.card F / 2 : ℕ) : ℝ≥0∞) ^ 2 +
        ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) ^ 2) / (Fintype.card F : ℝ≥0∞) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_halfPred_true, hcomp, ← mul_div_assoc, ← mul_div_assoc, ← ENNReal.add_div, ← sq, ← sq]
  rw [show (∑ x : F, if halfPred F x
      then ((Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) =
      ∑ x : F, if halfPred F x = true
      then ((Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      else ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)
      from rfl, hsplit]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (Fintype.card F : ℝ≥0∞)⁻¹, mul_assoc,
    ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), ← sq]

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
  have hreal : (Game.succProbability (saltedStealthRealGame (Salt := Unit) g A) : ℝ) = 1 := by
    have hpt (H : SaltedStealthDomain Unit G → F) (u : Unit) (v : Fˣ) (b : F) (r : Fˣ) :
        Pr[(saltedStealthRealLoop g u v r b (A.online (A.preprocess H))).run
          fun d => pure (H d)] = 1 := by
      cases u
      simp only [saltedStealthRealLoop, A, unsaltedStealthUnlinkAdversary, run_bind, run_query,
        run_pure, pure_bind, recoverCDH_smul, add_sub_cancel_left,
        recoverDlog_smul_eq g hg.injective]
      have hidx := (Fintype.equivFin G).symm_apply_apply (((r : F) * (v : F)) • g)
      simp [(Fintype.equivFin G (((r : F) * (v : F)) • g)).isLt, hidx]
    have hH (H : SaltedStealthDomain Unit G → F) :
        Pr[(saltedStealthRealExp g (A.online (A.preprocess H))).run fun d => pure (H d)] = 1 := by
      simp only [saltedStealthRealExp, run_bind, run_sample, ProbComp.probability_bind,
        ProbComp.eval_uniform, hpt H, mul_one, Probability.PMF.sum_toReal]
    rw [Game.coe_succProbability, saltedStealthRealGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    simp_rw [hH, mul_one, Probability.PMF.sum_toReal]
  have hrand : (Game.succProbability (saltedStealthRandGame (Salt := Unit) g A) : ℝ) =
      (((Fintype.card F / 2 : ℕ) : ℝ) ^ 2 +
        ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) ^ 2) / (Fintype.card F : ℝ) ^ 2 := by
    have hgame : saltedStealthRandGame (Salt := Unit) g A =
        (PMF.uniformOfFintype F).bind fun x =>
          (PMF.uniformOfFintype F).bind fun y => PMF.pure (halfPred F y == halfPred F x) := by
      rw [saltedStealthRandGame, airomGame, uniformOracle]
      simp only [saltedStealthRandExp, saltedStealthRandLoop, A, unsaltedStealthUnlinkAdversary,
        run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, recoverCDH_smul]
      rw [PMF.bind_comm]
      have hinner (u : Unit) (v r : Fˣ) (b : F) :
          ((PMF.uniformOfFintype (SaltedStealthDomain Unit G → F)).bind fun H =>
            (PMF.uniformOfFintype G).bind fun p =>
              PMF.pure (halfPred F (recoverDlog g (p - b • g)) ==
                if h : (Fintype.equivFin G (((r : F) * (v : F)) • g)).val < Fintype.card G
                then halfPred F (H ((), (Fintype.equivFin G).symm ⟨_, h⟩)) else false)) =
          (PMF.uniformOfFintype F).bind fun x =>
            (PMF.uniformOfFintype F).bind fun y => PMF.pure (halfPred F y == halfPred F x) := by
        cases u
        let e : F ≃ G := (Equiv.ofBijective (fun k : F => k • g) hg).trans (Equiv.addLeft (b • g))
        have hidx := (Fintype.equivFin G).symm_apply_apply (((r : F) * (v : F)) • g)
        simp only [(Fintype.equivFin G (((r : F) * (v : F)) • g)).isLt, ↓reduceDIte, hidx]
        have hpi := Probability.PMF.bind_uniformOfFintype_pi_eval (α := F)
          ((), ((r : F) * (v : F)) • g)
          (fun x => (PMF.uniformOfFintype G).bind fun p =>
            PMF.pure (halfPred F (recoverDlog g (p - b • g)) == halfPred F x))
        refine hpi.trans (congrArg _ (funext fun x => ?_))
        rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
        exact congrArg _ (funext fun y => by
          change PMF.pure (halfPred F (recoverDlog g (b • g + y • g - b • g)) == halfPred F x) = _
          rw [add_sub_cancel_left, recoverDlog_smul_eq g hg.injective])
      refine (congrArg (PMF.bind _) (funext fun u => ?_)).trans (PMF.bind_const _ _)
      rw [PMF.bind_comm]
      refine (congrArg (PMF.bind _) (funext fun v => ?_)).trans (PMF.bind_const _ _)
      rw [PMF.bind_comm]
      refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_const _ _)
      rw [PMF.bind_comm]
      exact (congrArg (PMF.bind _) (funext fun r => hinner u v r b)).trans (PMF.bind_const _ _)
    rw [Game.coe_succProbability, hgame, prob_halfPred_pair_eq]
    rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)), ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [Game.coe_advantage, hreal, hrand]
  have hcard : (Fintype.card F : ℝ) =
      ((Fintype.card F / 2 : ℕ) : ℝ) + ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_cancel' (Nat.div_le_self (Fintype.card F) 2)).symm
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  have hnn : 0 ≤ 2 * ((Fintype.card F / 2 : ℕ) : ℝ) *
      ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 := by positivity
  rw [show (1 : ℝ) - (((Fintype.card F / 2 : ℕ) : ℝ) ^ 2 +
      ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) ^ 2) / (Fintype.card F : ℝ) ^ 2 =
      2 * ((Fintype.card F / 2 : ℕ) : ℝ) * ((Fintype.card F - Fintype.card F / 2 : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ 2 by
      field_simp [hFne]
      nlinarith [hcard], abs_of_nonneg hnn]

/-- Zero-RO-query preprocessing forger against unsalted (`Salt = Unit`) spend-key unforgeability
using `|G -> F| <= 2 ^ S` advice bits to store the entire hash table `w |-> H ((), w)`. -/
public noncomputable def unsaltedStealthSpendAdversary {F G : Type} {S : ℕ}
    [Field F] [Fintype F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]
    (g : G) (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    SaltedStealthSpendAdversary Unit F G S where
  preprocess H := BitString.fintypeEncodingOfCardLe (G → F) hS (fun w => H ((), w))
  online σ c :=
    open scoped Classical in
    let tbl : G → F := Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS) σ
    pure (recoverDlog g c.spendPK + tbl (c.viewSK • c.ephemPK))

/-- `unsaltedStealthSpendAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedStealthSpendAdversary {F G : Type} {S : ℕ}
    [Field F] [Fintype F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]
    (g : G) (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    (unsaltedStealthSpendAdversary g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted Spend-Key Forgery Break.** With `Salt = Unit` and `|G -> F| <= 2 ^ S` advice bits,
`unsaltedStealthSpendAdversary` forges with exact probability `1` and zero RO queries. -/
public theorem succProbability_unsaltedStealthSpendAdversary_eq_one {F G : Type} {S : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]
    (g : G) (hS : Fintype.card (G → F) ≤ 2 ^ S) :
    Game.succProbability (saltedStealthSpendGame (Salt := Unit) g
      (unsaltedStealthSpendAdversary g hS)) = 1 := by
  have hgame : saltedStealthSpendGame (Salt := Unit) g (unsaltedStealthSpendAdversary g hS) =
      PMF.pure true := by
    unfold saltedStealthSpendGame airomGame saltedStealthSpendExp unsaltedStealthSpendAdversary
    refine (congrArg (PMF.bind _) (funext fun H => ?_)).trans (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (congrArg (PMF.bind _) (funext fun () => ?_)).trans (PMF.bind_const _ _)
    refine (congrArg (PMF.bind _) (funext fun v => ?_)).trans (PMF.bind_const _ _)
    refine (congrArg (PMF.bind _) (funext fun b => ?_)).trans (PMF.bind_const _ _)
    refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_const _ _)
    have hinv : Function.invFun (BitString.fintypeEncodingOfCardLe (G → F) hS)
        (BitString.fintypeEncodingOfCardLe (G → F) hS (fun w => H ((), w))) =
        fun w => H ((), w) :=
      Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G → F) hS).injective _
    have hsmul : (v : F) • ((r : F) • g) = ((v : F) * (r : F)) • g := (mul_smul _ _ _).symm
    simp only [saltedStealthSpendLoop, run_bind, run_pure, run_query, pure_bind,
      ProbComp.eval_pure, hinv, hsmul, add_smul, recoverDlog_smul_apply]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-! ### Concrete Salted-vs-Unsalted Separation Witnesses -/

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

private theorem salt16_facts :
    Fintype.card (BitString 16) = 2 ^ 16 ∧ Real.log 2 ≤ 1 ∧ (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
  refine ⟨by simp [BitString], ?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [Real.rpow_neg zero_le_two]
    norm_num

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
    obtain ⟨hSalt, hlog, h2pow⟩ := salt16_facts
    rw [hSalt, ZMod.card, h2pow] at h
    norm_num at h ⊢
    linarith

/-- **Salted vs. Unsalted Spend-Key Separation.** At `F = G = ZMod 3`, `g = 1`, `S = 5`, `T = 0`:
unsalted is forged with exact probability `1`, while every `(5, 0)`-`AI-ROM` adversary against
`Salt = BitString 16` forges with probability `< 1 / 2`. -/
public theorem salted_vs_unsalted_stealth_spend_separation :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    (∃ (hS : Fintype.card (ZMod 3 → ZMod 3) ≤ 2 ^ 5),
      (unsaltedStealthSpendAdversary (F := ZMod 3) (G := ZMod 3) (1 : ZMod 3) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedStealthSpendGame (Salt := Unit) (1 : ZMod 3)
        (unsaltedStealthSpendAdversary (F := ZMod 3) (G := ZMod 3) (1 : ZMod 3) hS)) = 1) ∧
    (∀ (A : SaltedStealthSpendAdversary (BitString 16) (ZMod 3) (ZMod 3) 5),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedStealthSpendGame (1 : ZMod 3) A) : ℝ) < 1 / 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · have hS : Fintype.card (ZMod 3 → ZMod 3) ≤ 2 ^ 5 := by
      simp [ZMod.card]
    exact ⟨hS, isQueryBounded_unsaltedStealthSpendAdversary _ hS,
      succProbability_unsaltedStealthSpendAdversary_eq_one _ hS⟩
  · intro A hA
    have h := airom_saltedStealthSpend_zero_queries_le (1 : ZMod 3)
      (bijective_smul_one_zmod 3).injective A hA (P := 2048) (by norm_num)
      (slack := 4) (by norm_num)
    obtain ⟨hSalt, hlog, h2pow⟩ := salt16_facts
    rw [hSalt, ZMod.card, h2pow] at h
    norm_num at h ⊢
    linarith

end Cslib.Crypto.AIROM.SaltedStealthAddr
