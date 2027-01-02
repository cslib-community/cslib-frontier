/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Binding
import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.HidingAIROM
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Salted Timed Commitments: Unsalted Preprocessing Attack and Separation

Without a salt (`Salt = Unit`), an `AI-ROM` adversary can precompute the whole mask table
`x |-> H ((), mask, x, eval x t)` offline, including the `t` sequential squarings, and then open
every commitment instantly with zero online queries. This module formalizes that attack
(`unsaltedTcHideTableAdversary`, exact advantage `1 - 1 / |R|`) and a concrete unconditional
salted-vs-unsalted separation witness, together with closed `T = 1` non-vacuity witnesses for the
conditional binding and hiding steps.

## Main definitions

* `Cslib.Crypto.AIROM.unsaltedTcHideTableAdversary`: zero-query preprocessing attack on the
  unsalted scheme.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedTcHideTableAdversary`: the attack makes no queries.
* `Cslib.Crypto.AIROM.advantage_unsaltedTcHideTableAdversary_eq`: exact advantage
  `1 - 1 / |R|` whenever `|G -> R| <= 2 ^ S`.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_tc_separation`: on `G = Multiplicative (ZMod 2)`,
  `R = ZMod 2`, `S = 2`, the unsalted attack achieves advantage `1 / 2`, while with
  `Salt = BitString 20` every zero-query adversary has advantage `< 1 / 8` unconditionally and
  every one-query adversary with `P = 256` mask-point hitting probability `<= 1 / 16` has advantage
  `< 1 / 4`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.PietrzakVDF (eval)
open scoped Probability

/-! ### Unsalted Preprocessing Attack -/

section Unsalted

variable {G R : Type} [CommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup R] [Fintype R]
  [DecidableEq R]

/-- Zero-query preprocessing attack on the unsalted (`Salt = Unit`) timed commitment: offline it
stores the mask table `x |-> H ((), mask, x, eval x t)` (possible when `|G -> R| <= 2 ^ S`);
online it unmasks the commitment with the stored entry and compares with `m`. -/
public noncomputable def unsaltedTcHideTableAdversary {S : ℕ}
    (hS : Fintype.card (G → R) ≤ 2 ^ S) (t : ℕ) (m : R) : SaltedTCHideAdversary Unit G R S where
  preprocess H :=
    BitString.fintypeEncodingOfCardLe (G → R) hS fun x => H ((), .mask, x, eval x t)
  online σ inp :=
    let (_, com) := inp
    pure (decide (com.masked -
      Function.invFun (BitString.fintypeEncodingOfCardLe (G → R) hS) σ com.point = m))

/-- `unsaltedTcHideTableAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedTcHideTableAdversary {S : ℕ}
    (hS : Fintype.card (G → R) ≤ 2 ^ S) (t : ℕ) (m : R) :
    (unsaltedTcHideTableAdversary hS t m).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    rcases inp with ⟨_, _⟩
    exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedTc_real_eq_one {S : ℕ} (hS : Fintype.card (G → R) ≤ 2 ^ S) (t : ℕ)
    (m : R) :
    (Game.succProbability (saltedTcHideRealGame t m (unsaltedTcHideTableAdversary hS t m)) : ℝ) =
      1 := by
  have hinv (H : SaltedTCDomain Unit G → R) (x : G) :
      Function.invFun (BitString.fintypeEncodingOfCardLe (G → R) hS)
        (BitString.fintypeEncodingOfCardLe (G → R) hS fun x => H ((), .mask, x, eval x t)) x =
        H ((), .mask, x, eval x t) := by
    rw [Function.leftInverse_invFun (BitString.fintypeEncodingOfCardLe (G → R) hS).injective]
  have hrun (H : SaltedTCDomain Unit G → R) :
      Pr[(saltedTcHideRealExperiment t m ((unsaltedTcHideTableAdversary hS t m).online
        ((unsaltedTcHideTableAdversary hS t m).preprocess H))).run fun q => pure (H q)] = 1 := by
    simp [saltedTcHideRealExperiment, unsaltedTcHideTableAdversary, hinv, ProbComp.eval_uniform]
  rw [Game.coe_succProbability, saltedTcHideRealGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun, mul_one]
  exact Probability.PMF.sum_toReal _

private theorem unsaltedTc_ideal_eq_inv {S : ℕ} (hS : Fintype.card (G → R) ≤ 2 ^ S) (t : ℕ)
    (m : R) :
    (Game.succProbability (saltedTcHideIdealGame (unsaltedTcHideTableAdversary hS t m)) : ℝ) =
      (Fintype.card R : ℝ)⁻¹ := by
  have hcount (k : R) : ∑ c : R, (if c - k = m then (1 : ℝ) else 0) = 1 := by
    simp [sub_eq_iff_eq_add]
  have hrun (H : SaltedTCDomain Unit G → R) :
      Pr[(saltedTcHideIdealExperiment ((unsaltedTcHideTableAdversary hS t m).online
        ((unsaltedTcHideTableAdversary hS t m).preprocess H))).run fun q => pure (H q)] =
        (Fintype.card R : ℝ)⁻¹ := by
    have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [saltedTcHideIdealExperiment, unsaltedTcHideTableAdversary, run_bind, run_sample,
      run_pure, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, ProbComp.probability_pure,
      decide_eq_true_eq]
    simp_rw [hcount]
    simp [hG]
  rw [Game.coe_succProbability, saltedTcHideIdealGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  simp_rw [hrun]
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- **Unsalted preprocessing break.** Whenever `|G -> R| <= 2 ^ S`, the zero-query
`unsaltedTcHideTableAdversary` distinguishes the unsalted real commitment to `m` from a uniformly
masked one with exact advantage `1 - 1 / |R|`, for every delay `t`. -/
public theorem advantage_unsaltedTcHideTableAdversary_eq {S : ℕ}
    (hS : Fintype.card (G → R) ≤ 2 ^ S) (t : ℕ) (m : R) :
    (Game.advantage (saltedTcHideRealGame t m (unsaltedTcHideTableAdversary hS t m))
      (saltedTcHideIdealGame (unsaltedTcHideTableAdversary hS t m)) : ℝ) =
      1 - (Fintype.card R : ℝ)⁻¹ := by
  rw [Game.coe_advantage, unsaltedTc_real_eq_one, unsaltedTc_ideal_eq_inv]
  have hle : (Fintype.card R : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := R))
  exact abs_of_nonneg (by linarith)

end Unsalted

/-! ### Concrete Separation Witness -/

private theorem tc_sep_arith {T : ℕ} {ε adv bound : ℝ} (hT : T ≤ 1) (hε : ε ≤ 1 / 16)
    (hbound : bound = 1 / 8 + (T : ℝ) / 8)
    (h : adv ≤ (256 : ℝ) /
        ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (Multiplicative (ZMod 2)) : ℝ)) +
      ε + 2 * Real.log 2 * ((2 : ℝ) + 4) * ((T + 1 : ℕ) : ℝ) / (256 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) (hε0 : T = 0 → ε = 0) : adv < bound := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hG : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hG, h2pow] at h
  rw [hbound]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with hT0 | hT1
  · subst hT0
    rw [hε0 rfl] at h
    norm_num at h ⊢
    linarith
  · subst hT1
    norm_num at h ⊢
    linarith

/-- **Salted vs. unsalted `AI-ROM` separation witness.** On `G = Multiplicative (ZMod 2)`,
`R = ZMod 2`, and `S = 2`, for every delay `t` and message `m`:
1. On `Salt = Unit`, `unsaltedTcHideTableAdversary` makes no queries and achieves advantage
   exactly `1 / 2`.
2. On `Salt = BitString 20`, every `(2, 0)`-`AI-ROM` adversary has advantage `< 1 / 8`,
   unconditionally.
3. On `Salt = BitString 20`, every `(2, 1)`-`AI-ROM` adversary whose `P = 256` `BF-ROM`
   mask-point hitting probability is at most `1 / 16` has advantage `< 1 / 4`. -/
public theorem salted_vs_unsalted_tc_separation (t : ℕ) (m : ZMod 2) :
    (∃ hS : Fintype.card (Multiplicative (ZMod 2) → ZMod 2) ≤ 2 ^ 2,
      (unsaltedTcHideTableAdversary hS t m).IsQueryBounded 0 ∧
      (Game.advantage (saltedTcHideRealGame t m (unsaltedTcHideTableAdversary hS t m))
        (saltedTcHideIdealGame (unsaltedTcHideTableAdversary hS t m)) : ℝ) = 1 / 2) ∧
    (∀ A : SaltedTCHideAdversary (BitString 20) (Multiplicative (ZMod 2)) (ZMod 2) 2,
      A.IsQueryBounded 0 →
      (Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) : ℝ) < 1 / 8) ∧
    (∀ A : SaltedTCHideAdversary (BitString 20) (Multiplicative (ZMod 2)) (ZMod 2) 2,
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedTCDomain (BitString 20) (Multiplicative (ZMod 2)))
          (ZMod 2) 256) (σ : BitString 2),
        (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) (A.online σ)) : ℝ) ≤
          1 / 16) →
      (Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (Multiplicative (ZMod 2) → ZMod 2) ≤ 2 ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_multiplicative, ZMod.card]
  refine ⟨⟨hS, isQueryBounded_unsaltedTcHideTableAdversary hS t m, ?_⟩, fun A hA => ?_,
    fun A hA hHit => ?_⟩
  · rw [advantage_unsaltedTcHideTableAdversary_eq hS t m, ZMod.card]
    norm_num
  · refine tc_sep_arith (T := 0) (ε := 0) (by omega) (by norm_num) (by norm_num) ?_ fun _ => rfl
    simpa only [Nat.cast_ofNat, zero_add, Nat.cast_one, mul_one, add_zero] using
      airom_saltedTcHide_zero_le (P := 256) t m A hA (by norm_num) (slack := 4) (by norm_num)
  · exact tc_sep_arith (T := 1) (ε := 1 / 16) le_rfl le_rfl (by norm_num) (by
      simpa only [Nat.cast_ofNat] using airom_saltedTcHide_le_of_hit_le (P := 256) t m A hA
        (by norm_num) (slack := 4) (by norm_num) hHit) fun h => absurd h one_ne_zero

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

/-- One-query probe adversary: it queries the challenge-tag point `(a, chal, x, x)`, which is never
the mask point, and guesses `false`. -/
private noncomputable def tcProbeOnline {Salt G R : Type} : SaltedTCHideOnline Salt G R :=
  fun inp =>
    let (a, com) := inp
    ProbOracleComp.query (a, SaltedTCTag.chal, com.point, com.point) >>= fun _ => pure false

private theorem bfrom_saltedTcHideHit_tcProbeOnline_eq_zero {Salt G R : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype R] [Nonempty R] {P : ℕ} (t : ℕ)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) :
    Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) tcProbeOnline) = 0 := by
  have hrun (H : SaltedTCDomain Salt G → R) :
      Pr[(saltedTcHideHitExperiment t tcProbeOnline).run fun q => pure (H q)] = 0 := by
    have hlog (a : Salt) (x : G) :
        ((logHandler (a, SaltedTCTag.chal, x, x)).run []).run (fun q => pure (H q)) =
          pure (H (a, SaltedTCTag.chal, x, x),
            [((a, SaltedTCTag.chal, x, x), H (a, SaltedTCTag.chal, x, x))]) := by
      change (ProbOracleComp.query (a, SaltedTCTag.chal, x, x) >>= fun r =>
          pure (r, [((a, SaltedTCTag.chal, x, x), r)])).run (fun q => pure (H q)) = _
      simp [run_query]
    simp [saltedTcHideHitExperiment, tcProbeOnline, hlog, ProbComp.eval_uniform]
  have h : (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) tcProbeOnline) : ℝ) =
      0 := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp [hrun]
  exact_mod_cast h

/-- Non-vacuity witness (hiding, `T = 1`): for a one-query adversary the mask-point hitting
premise of `airom_saltedTcHide_le_of_hit_le` holds with `eps = 0` against every bit-fixing oracle,
and the resulting `(2, 1)`-`AI-ROM` hiding bound is `< 1 / 4`. -/
private example (t : ℕ) (m : ZMod 2) :
    let A : SaltedTCHideAdversary (BitString 20) (Multiplicative (ZMod 2)) (ZMod 2) 2 :=
      { preprocess := fun _ _ => false, online := fun _ => tcProbeOnline }
    (Game.advantage (saltedTcHideRealGame t m A) (saltedTcHideIdealGame A) : ℝ) < 1 / 4 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    rcases inp with ⟨a, com⟩
    exact (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0
  refine tc_sep_arith (T := 1) (ε := 0) le_rfl (by norm_num) (by norm_num) ?_
    fun h => absurd h one_ne_zero
  simpa only [Nat.cast_ofNat] using airom_saltedTcHide_le_of_hit_le (P := 256) (ε := 0) t m A hA
    (by norm_num) (slack := 4) (by norm_num) fun O _ => by
      change (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) tcProbeOnline) : ℝ)
        ≤ 0
      rw [bfrom_saltedTcHideHit_tcProbeOnline_eq_zero t O]
      simp

/-- Non-vacuity witness (cheating binding and root adversary, `S = 0`, `t = 1`): on
`G = Multiplicative (ZMod 2)`, `R = ZMod 2`, and `Salt = Unit` with odd challenge `chal := 1`,
forging the order-2 discrepancy `ofAdd 1` succeeds with strictly positive probability in both
`saltedTcBindGame` and `saltedTcRootGame`. -/
private example :
    let B : SaltedTCBindOnline Unit (Multiplicative (ZMod 2)) (ZMod 2) :=
      fun _ => pure (⟨1, 0⟩, ⟨0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩)
    let A : SaltedTCBindAdversary Unit (Multiplicative (ZMod 2)) (ZMod 2) 0 :=
      { preprocess := fun _ _ => false, online := fun _ => B }
    0 < Game.succProbability (saltedTcBindGame (fun _ => 1) 1 A) ∧
      0 < Game.succProbability (saltedTcRootGame (fun _ => 1) 1 A) := by
  intro B A
  let H₀ : SaltedTCDomain Unit (Multiplicative (ZMod 2)) → ZMod 2 :=
    fun q => if q.2.2.2 = 1 then 1 else 0
  have hrun : Pr[(saltedTcBindExperiment (fun _ => 1) 1 B).run fun q => pure (H₀ q)] = 1 := by
    simp [saltedTcBindExperiment, saltedTcBindCheck, B, H₀,
      Cslib.Crypto.Protocols.WesolowskiVDF.verify, eval, ProbComp.eval_uniform]
  have hpos : (0 : ℝ) < Game.succProbability (saltedTcBindGame (fun _ => 1) 1 A) := by
    rw [Game.coe_succProbability, saltedTcBindGame, airomGame, Probability.PMF.bind_apply_toReal]
    have hterm : (0 : ℝ) < (uniformOracle (SaltedTCDomain Unit (Multiplicative (ZMod 2)))
        (ZMod 2) H₀).toReal *
        Pr[(saltedTcBindExperiment (fun _ => 1) 1 B).run fun q => pure (H₀ q)] := by
      rw [hrun, mul_one, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal]
      positivity
    exact hterm.trans_le (Finset.single_le_sum
      (f := fun H => (uniformOracle (SaltedTCDomain Unit (Multiplicative (ZMod 2)))
        (ZMod 2) H).toReal *
        Pr[(saltedTcBindExperiment (fun _ => 1) 1 B).run fun q => pure (H q)])
      (fun H _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ H₀))
  have hbind : 0 < Game.succProbability (saltedTcBindGame (fun _ => 1) 1 A) := by
    exact_mod_cast hpos
  have hroot : 0 < Game.succProbability (saltedTcRootGame (fun _ => 1) 1 A) := by
    have hpos_root : (0 : ℝ) < Game.succProbability (saltedTcRootGame (fun _ => 1) 1 A) :=
      hpos.trans_le (airom_saltedTcBind_le_root (fun _ : ZMod 2 => 1) 1 A)
    exact_mod_cast hpos_root
  exact ⟨hbind, hroot⟩

/-- One-query mask-point adversary: it queries the true mask point `(a, mask, x, eval x t)` and
guesses `false`. -/
private noncomputable def tcMaskOnline {Salt G R : Type} [CommGroup G] (t : ℕ) :
    SaltedTCHideOnline Salt G R :=
  fun inp =>
    let (a, com) := inp
    ProbOracleComp.query (a, SaltedTCTag.mask, com.point, eval com.point t) >>= fun _ => pure false

/-- Non-vacuity witness (mask-point hit, `T = 1`, `t = 1`): the one-query adversary
`tcMaskOnline 1` hits the mask point with probability `1` in
`bfromGame O (saltedTcHideHitExperiment 1)`. -/
private example :
    let O : BitFixingOracle (SaltedTCDomain (BitString 20) (Multiplicative (ZMod 2))) (ZMod 2) 0 :=
      ⟨∅, Nat.zero_le 0, fun _ => 0⟩
    (∀ inp, (tcMaskOnline (Salt := BitString 20) (G := Multiplicative (ZMod 2))
        (R := ZMod 2) 1 inp).IsQueryBounded 1) ∧
      Game.succProbability (bfromGame O (saltedTcHideHitExperiment 1) (tcMaskOnline 1)) = 1 := by
  intro O
  refine ⟨fun ⟨_, _⟩ => (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0, ?_⟩
  have hrun (H : SaltedTCDomain (BitString 20) (Multiplicative (ZMod 2)) → ZMod 2) :
      Pr[(saltedTcHideHitExperiment 1 (tcMaskOnline 1)).run fun q => pure (H q)] = 1 := by
    have hlog (a : BitString 20) (x : Multiplicative (ZMod 2)) :
        ((logHandler (a, SaltedTCTag.mask, x, eval x 1)).run []).run (fun q => pure (H q)) =
          pure (H (a, SaltedTCTag.mask, x, eval x 1),
            [((a, SaltedTCTag.mask, x, eval x 1), H (a, SaltedTCTag.mask, x, eval x 1))]) := by
      change (ProbOracleComp.query (a, SaltedTCTag.mask, x, eval x 1) >>= fun r =>
          pure (r, [((a, SaltedTCTag.mask, x, eval x 1), r)])).run (fun q => pure (H q)) = _
      simp [run_query]
    simp [saltedTcHideHitExperiment, tcMaskOnline, hlog, ProbComp.eval_uniform]
  have h : (Game.succProbability
      (bfromGame O (saltedTcHideHitExperiment 1) (tcMaskOnline 1)) : ℝ) = 1 := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [hrun, mul_one]
    exact Probability.PMF.sum_toReal _
  exact_mod_cast h

/-- Non-vacuity witness (divisor-hit binding, `T = 1`, `t = 1`): with challenges that are multiples
of `|G| = |Multiplicative (ZMod 2)| = 2`, the Fiat-Shamir soundness premise of
`airom_saltedTcBind_le_two_of_root_le` holds with `eps = 0` for a concrete one-query adversary,
giving binding-break probability at most `2 ^ (-4)`. -/
private example :
    let A : SaltedTCBindAdversary (BitString 4) (Multiplicative (ZMod 2)) (ZMod 2) 2 :=
      { preprocess := fun _ _ => false
        online := fun _ a =>
          ProbOracleComp.query (a, SaltedTCTag.chal, (1 : Multiplicative (ZMod 2)), 1) >>=
            fun _ => pure (⟨1, 0⟩, ⟨0, 1, 1⟩) }
    A.IsQueryBounded 1 ∧
      (Game.succProbability (saltedTcBindGame (fun _ => 2) 1 A) : ℝ) ≤ 1 / 16 := by
  intro A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0
  have hdvd : ∀ r : ZMod 2, Fintype.card (Multiplicative (ZMod 2)) ∣ (fun _ => 2) r :=
    fun _ => by rw [Fintype.card_multiplicative, ZMod.card]
  have h := airom_saltedTcBind_le_two_of_root_le (P := 12) (fun _ : ZMod 2 => 2) 1 A hA
    (slack := 4) (ε := 0) (by norm_num) (by norm_num) fun O σ => by
      rw [bfrom_saltedTcRoot_eq_zero_of_card_dvd hdvd 1 O (A.online σ)]
      simp
  rw [show (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 by norm_num [Real.rpow_neg zero_le_two]] at h
  exact ⟨hA, by linarith⟩

/-- Non-vacuity witness (correctness, `t = 1`): in `Multiplicative (ZMod 7)` with challenge
`3`, the honest Wesolowski proof for `eval x 1` verifies while a wrong output is rejected. -/
private example :
    let x : Multiplicative (ZMod 7) := Multiplicative.ofAdd 1
    Cslib.Crypto.Protocols.WesolowskiVDF.verify x (eval x 1)
        (Cslib.Crypto.Protocols.WesolowskiVDF.prove x 1 3) 1 3 ∧
      ¬ Cslib.Crypto.Protocols.WesolowskiVDF.verify x (Multiplicative.ofAdd 3)
        (Cslib.Crypto.Protocols.WesolowskiVDF.prove x 1 3) 1 3 := by
  decide

end Cslib.Crypto.AIROM
