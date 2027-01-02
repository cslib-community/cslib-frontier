/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorExtractDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Helpers
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorCoupling
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.SimulatorExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-vs-Simulator Sender Security for Salted Chou-Orlandi OT in `BF-ROM` and Pure ROM

Combines the bit-fixing real-vs-simulator coupling (`abs_realLoop_sub_simLoop_le_badSim`) with the
5-mode black-box Square-DH extractor (`badSim_le_five_sq_sqDH`) to prove concrete `(P, T)`-`BF-ROM`
and junk-free `S = 0` pure-ROM sender-security reductions against corrupt receivers for salted
Chou-Orlandi 1-out-of-2 OT.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtSimSqDHGame`: exposed `BF-ROM` Square-DH
  target game for `coOtSimToSqDH`.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bfrom_saltedCoOtRealSim_le`: `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * q) + sqZeroCount q g / q + 5 * T ^ 2 * Pr[saltedCoOtSimSqDHGame]`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bfrom_saltedCoOtRealSim_le_of_prime`: `[Fact q.Prime]`
  specialization replacing `sqZeroCount q g / q` with `1 / q`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.rom_saltedCoOtRealSim_le`: junk-free `S = 0` pure-ROM
  bound without `hg`, `P`, or `slack`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.rom_saltedCoOtRealSim_le_of_prime`: prime-order pure-ROM
  specialization replacing `sqZeroCount q g / q` with `1 / q`.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section SimulatorBounds

variable {Salt G State : Type} {q mLen P T : ℕ}

/-- Exposed `BF-ROM` Square-DH target game for `coOtSimToSqDH`. -/
@[expose] public noncomputable def saltedCoOtSimSqDHGame (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Zero G] [Sub G] [SMul (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (T : ℕ) (m0 m1 : BitString mLen)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtOnline Salt G State mLen) : Game :=
  bfromGame O (saltedCoOtSqDHExperiment q g) (coOtSimToSqDH T m0 m1 B)

private theorem realSim_good_slice_le [Fintype Salt] [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded T)
    (s : Salt) (a : ZMod q)
    (hgood : ¬ ∃ t : SaltedCoOtTag G, (s, t) ∈ O.fixed ∧ t.senderMsg = a • g)
    (hsq : (a * a) • g ≠ 0) :
    |Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 s a B)] -
      Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 s a B)]| ≤
      5 * (T : ℝ) ^ 2 * Pr[evalAgainstOracle O.toPMF
        (coOtSimToSqDH T m0 m1 B (s, a • g) >>= fun out =>
          pure (decide (out = (a * a) • g)))] := by
  refine (abs_realLoop_sub_simLoop_le_badSim O g m0 m1 s a hgood hsq B).trans ?_
  simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  have hH := badSim_le_five_sq_sqDH g m0 m1 s a hsq H hB
  nlinarith [ENNReal.toReal_nonneg (a := O.toPMF H)]

private theorem realSim_pointwise_slice_le [Fintype Salt] [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded T)
    (p : Salt × ZMod q) :
    open scoped Classical in
    |Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 p.1 p.2 B)] -
      Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 p.1 p.2 B)]| ≤
      (if ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g then (1 : ℝ) else 0) +
        (if (p.2 * p.2) • g = 0 then (1 : ℝ) else 0) +
        5 * (T : ℝ) ^ 2 * Pr[evalAgainstOracle O.toPMF
          (coOtSimToSqDH T m0 m1 B (p.1, p.2 • g) >>= fun out =>
            pure (decide (out = (p.2 * p.2) • g)))] := by
  classical
  have hdiff1 : |Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 p.1 p.2 B)] -
      Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 p.1 p.2 B)]| ≤ 1 := by
    have hr0 : 0 ≤ Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 p.1 p.2 B)] :=
      ENNReal.toReal_nonneg
    have hr1 : Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 p.1 p.2 B)] ≤ 1 :=
      Probability.PMF.toReal_apply_le_one _ _
    have hs0 : 0 ≤ Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 p.1 p.2 B)] :=
      ENNReal.toReal_nonneg
    have hs1 : Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 p.1 p.2 B)] ≤ 1 :=
      Probability.PMF.toReal_apply_le_one _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnn3 : 0 ≤ 5 * (T : ℝ) ^ 2 * Pr[evalAgainstOracle O.toPMF
      (coOtSimToSqDH T m0 m1 B (p.1, p.2 • g) >>= fun out =>
        pure (decide (out = (p.2 * p.2) • g)))] := by positivity
  by_cases hp : ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g
  · rw [ite_eq_left hp]
    have hnn2 : 0 ≤ if (p.2 * p.2) • g = 0 then (1 : ℝ) else 0 := by
      by_cases hz : (p.2 * p.2) • g = 0
      · rw [ite_eq_left hz]
        norm_num
      · rw [ite_eq_right hz]
    linarith
  · by_cases hz : (p.2 * p.2) • g = 0
    · rw [ite_eq_right hp, ite_eq_left hz]
      linarith
    · rw [ite_eq_right hp, ite_eq_right hz, zero_add, zero_add]
      exact realSim_good_slice_le g m0 m1 O B hB p.1 p.2 hp hz

private theorem bfrom_saltedCoOtRealSim_core [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded T)
    {badCard : ℕ}
    (hbad : open scoped Classical in
      (Finset.univ.filter fun p : Salt × ZMod q =>
        ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g).card ≤ badCard) :
    (Game.advantage (bfromGame O (saltedCoOtRealExp q g m0 m1) B)
        (bfromGame O (saltedCoOtSimExp q g m0 m1) B) : ℝ) ≤
      (badCard : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        (sqZeroCount q g : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 *
          (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O B) : ℝ) := by
  have hS_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hden_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (q : ℝ) := mul_pos hS_pos hq_pos
  have hR : Pr[bfromGame O (saltedCoOtRealExp q g m0 m1) B] =
      ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ *
        ∑ p : Salt × ZMod q,
          Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 p.1 p.2 B)] := by
    rw [bfromGame, saltedCoOtRealExp, evalAgainstOracle_sample_salt_scalar, Fintype.sum_prod_type]
  have hS : Pr[bfromGame O (saltedCoOtSimExp q g m0 m1) B] =
      ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ *
        ∑ p : Salt × ZMod q,
          Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 p.1 p.2 B)] := by
    rw [bfromGame, saltedCoOtSimExp, evalAgainstOracle_sample_salt_scalar, Fintype.sum_prod_type]
  have hD : (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O B) : ℝ) =
      ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ *
        ∑ p : Salt × ZMod q, Pr[evalAgainstOracle O.toPMF
          (coOtSimToSqDH T m0 m1 B (p.1, p.2 • g) >>= fun out =>
            pure (decide (out = (p.2 * p.2) • g)))] := by
    rw [Game.coe_succProbability, saltedCoOtSimSqDHGame, bfromGame, saltedCoOtSqDHExperiment,
      evalAgainstOracle_sample_salt_scalar, Fintype.sum_prod_type]
  classical
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hR, hS, hD,
    ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hden_pos.le), ← Finset.sum_sub_distrib]
  have hsum : |∑ p : Salt × ZMod q,
        (Pr[evalAgainstOracle O.toPMF (saltedCoOtRealLoop g m0 m1 p.1 p.2 B)] -
          Pr[evalAgainstOracle O.toPMF (saltedCoOtSimLoop g m0 m1 p.1 p.2 B)])| ≤
      (badCard : ℝ) + (Fintype.card Salt : ℝ) * (sqZeroCount q g : ℝ) +
        5 * (T : ℝ) ^ 2 * ∑ p : Salt × ZMod q, Pr[evalAgainstOracle O.toPMF
          (coOtSimToSqDH T m0 m1 B (p.1, p.2 • g) >>= fun out =>
            pure (decide (out = (p.2 * p.2) • g)))] := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun p _ => realSim_pointwise_slice_le g m0 m1 O B hB p).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hbadSum : ∑ p : Salt × ZMod q,
        (if ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g then (1 : ℝ) else 0) ≤
        (badCard : ℝ) := by
      rw [Finset.sum_boole]
      exact_mod_cast hbad
    have hzeroSum : ∑ p : Salt × ZMod q, (if (p.2 * p.2) • g = 0 then (1 : ℝ) else 0) =
        (Fintype.card Salt : ℝ) * (sqZeroCount q g : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole, sqZeroCount]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden_pos.le)
  rw [mul_add, mul_add] at hmul
  have ht1 : ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ * (badCard : ℝ) =
      (badCard : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) := by rw [div_eq_inv_mul]
  have ht2 : ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ *
      ((Fintype.card Salt : ℝ) * (sqZeroCount q g : ℝ)) =
      (sqZeroCount q g : ℝ) / (q : ℝ) := by
    rw [mul_inv, mul_comm (Fintype.card Salt : ℝ)⁻¹, mul_assoc,
      ← mul_assoc (Fintype.card Salt : ℝ)⁻¹, inv_mul_cancel₀ hS_pos.ne', one_mul, div_eq_inv_mul]
  linarith [ht1, ht2, hmul]

/-- **Concrete `(P, T)`-`BF-ROM` Real-vs-Simulator Reduction.** Under injective `k |-> k smul g`,
every `T`-query corrupt receiver against any `P`-bit-fixing oracle distinguishes the real
Chou-Orlandi OT execution from the single-query Ideal-OT simulator with advantage at most
`P / (|Salt| * q) + sqZeroCount q g / q + 5 * T ^ 2 * Pr[saltedCoOtSimSqDHGame]`. -/
public theorem bfrom_saltedCoOtRealSim_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString mLen)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCoOtRealExp q g m0 m1) B)
        (bfromGame O (saltedCoOtSimExp q g m0 m1) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        (sqZeroCount q g : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 *
          (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O B) : ℝ) :=
  bfrom_saltedCoOtRealSim_core g m0 m1 O B hB (by convert card_saltedCoOt_fixed_le g hg O)

/-- **Prime-Order `(P, T)`-`BF-ROM` Real-vs-Simulator Reduction.** For prime `q` and nonzero `g`
with injective `k |-> k smul g`, `sqZeroCount q g = 1`, yielding
`P / (|Salt| * q) + 1 / q + 5 * T ^ 2 * Pr[saltedCoOtSimSqDHGame]`. -/
public theorem bfrom_saltedCoOtRealSim_le_of_prime [Fact q.Prime] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString mLen)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtOnline Salt G State mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedCoOtRealExp q g m0 m1) B)
        (bfromGame O (saltedCoOtSimExp q g m0 m1) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) + (1 : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 *
          (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O B) : ℝ) := by
  have hsq1 : sqZeroCount q g = 1 := sqZeroCount_eq_one_of_prime g hg
  simpa only [hsq1, Nat.cast_one] using bfrom_saltedCoOtRealSim_le g hg m0 m1 O B hB

/-- **Junk-Free `S = 0` Pure-ROM Real-vs-Simulator Reduction.** With zero offline advice (`S = 0`),
no presampling budget `P`, failure slack `slack`, or injectivity assumption on `k |-> k smul g` is
needed. -/
public theorem rom_saltedCoOtRealSim_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen) (A : SaltedCoOtAdversary Salt G State mLen 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedCoOtRealGame q g m0 m1 A)
        (saltedCoOtSimGame q g m0 m1 A) : ℝ) ≤
      (sqZeroCount q g : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 * (Game.succProbability
          (saltedCoOtSimSqDHGame q g T m0 m1
            (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
              BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) 0)
            (A.online fun _ => false)) : ℝ) := by
  let O0 : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) 0 :=
    ⟨∅, Nat.zero_le 0, fun _ => 0⟩
  have hbad0 : open scoped Classical in
      (Finset.univ.filter fun p : Salt × ZMod q =>
        ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O0.fixed ∧ t.senderMsg = p.2 • g).card ≤ 0 := by
    simp only [O0, Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
      Finset.card_empty, le_rfl]
  have hcore := bfrom_saltedCoOtRealSim_core g m0 m1 O0 (A.online fun _ => false)
    (hA.online_bounded fun _ => false) hbad0
  rw [saltedCoOtRealGame, saltedCoOtSimGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedCoOtRealExp q g m0 m1) A (fun _ => 0)
      (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedCoOtSimExp q g m0 m1) A (fun _ => 0)
      (fun _ => false)]
  simpa only [Nat.cast_zero, zero_div, zero_add] using hcore

/-- **Prime-Order `S = 0` Pure-ROM Real-vs-Simulator Reduction.** Specializes
`rom_saltedCoOtRealSim_le` for prime `q` and injective `k |-> k smul g`. -/
public theorem rom_saltedCoOtRealSim_le_of_prime [Fact q.Prime] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString mLen)
    (A : SaltedCoOtAdversary Salt G State mLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedCoOtRealGame q g m0 m1 A)
        (saltedCoOtSimGame q g m0 m1 A) : ℝ) ≤
      (1 : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 * (Game.succProbability
          (saltedCoOtSimSqDHGame q g T m0 m1
            (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
              BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) 0)
            (A.online fun _ => false)) : ℝ) := by
  have hsq1 : sqZeroCount q g = 1 := sqZeroCount_eq_one_of_prime g hg
  simpa only [hsq1, Nat.cast_one] using rom_saltedCoOtRealSim_le (q := q) g m0 m1 A hA

end SimulatorBounds

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
