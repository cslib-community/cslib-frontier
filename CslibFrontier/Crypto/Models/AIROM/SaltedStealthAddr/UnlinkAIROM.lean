/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Unlink
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# AI-ROM, Pure-ROM, and Negligible Recipient Unlinkability Bounds

Lifts the `(P, T)`-`BF-ROM` recipient unlinkability bounds from `Unlink.lean` to:

* Concrete `(S, T)`-`AI-ROM` reduction steps (`airom_saltedStealthUnlink_of_cdh_le`,
  `airom_saltedStealthUnlink_lin_of_cdh_le`, `airom_saltedStealthDDHRand_rand_le`,
  `airom_saltedStealthUnlink_of_ddh_le`).
* Junk-free `S = 0` pure-ROM corollaries (`airom_saltedStealthUnlink_zero_of_cdh_le`,
  `airom_saltedStealthUnlink_zero_of_ddh_le`).
* Sharp `Filter.Eventually` `Negligible` lifts via `PolyLift.negligible_of_airom_poly`
  (`negligible_airom_saltedStealthUnlink_of_cdh_le`,
  `negligible_airom_saltedStealthUnlink_of_ddh_le`), with no `2 ^ n <= |Salt n|` assumption.

**Scope disclosure (#25914):** The `CDH` and `DDH` theorems are intermediate reduction steps whose
hypotheses bound the proof-built target games (`saltedStealthCDHGame`, `saltedStealthDDHRandGame`)
directly for a computationally unbounded `AIROMAdversary` without an adversary efficiency class or
reduction efficiency certificate. For `T >= 2`, `hcdh` requires `P < |G|` (when `P >= |G|`, an
oracle fixing `H(a₀, v * g) = v` on a fixed salt `a₀` lets a 2-query unbounded adversary recover
`v` and query `(a, v * R) = (a, (r * v) * g)`). Standalone computational `CDH`/`DDH` unlinkability
in `AI-ROM` remains open.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Unlinkability Bounds -/

section AIROMBounds

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]

/-- **AI-ROM Recipient Unlinkability (`CDH` Reduction Step, exponential form).**
Intermediate reduction step (#25914): `hcdh` bounds the proof-built `saltedStealthCDHGame` directly
for a computationally unbounded `AIROMAdversary`; for `T >= 2`, `hcdh` requires `P < |G|`. -/
public theorem airom_saltedStealthUnlink_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedStealthUnlinkAdversary Salt F G S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) (σ : BitString S),
      (Game.succProbability (saltedStealthCDHGame g T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) + (T : ℝ) * ε) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedStealthRealExp g) (saltedStealthRandExp g)
    (fun _ hB => isQueryBounded_saltedStealthRealExp g hB)
    (fun _ hB => (isQueryBounded_saltedStealthRandExp g hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedStealthUnlink_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ (T : ℝ))
      linarith

/-- Linearized `AI-ROM` recipient unlinkability `CDH` reduction step (#25914); for `T >= 2`, `hcdh`
requires `P < |G|`. -/
public theorem airom_saltedStealthUnlink_lin_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedStealthUnlinkAdversary Salt F G S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedStealthDomain Salt G) F P) (σ : BitString S),
      (Game.succProbability (saltedStealthCDHGame g T O (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * ((Fintype.card F - 1 : ℕ) : ℝ)) + (T : ℝ) * ε) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedStealthRealExp g) (saltedStealthRandExp g)
    (fun _ hB => isQueryBounded_saltedStealthRealExp g hB)
    (fun _ hB => (isQueryBounded_saltedStealthRandExp g hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedStealthUnlink_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ) (by positivity : (0 : ℝ) ≤ (T : ℝ))
      linarith

/-- Junk-free pure-ROM (`S = 0`) recipient unlinkability `CDH` corollary (no `P` or `slack`;
intermediate reduction step, #25914). -/
public theorem airom_saltedStealthUnlink_zero_of_cdh_le {T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedStealthUnlinkAdversary Salt F G 0) (hA : A.IsQueryBounded T) {ε : ℝ}
    (hcdh : (Game.succProbability (saltedStealthCDHGame g T
      ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ ε) :
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
      (T : ℝ) * ε := by
  rw [saltedStealthRealGame, saltedStealthRandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedStealthUnlink_le (P := 0) g hg ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hcdh (by positivity))

/-- Unconditional `AI-ROM` bound between `saltedStealthDDHRandGame` and `saltedStealthRandGame`. -/
public theorem airom_saltedStealthDDHRand_rand_le {S T P : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedStealthUnlinkAdversary Salt F G S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedStealthDDHRandGame g A) (saltedStealthRandGame g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        (T : ℝ) / (Fintype.card G : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedStealthDDHRandExp g) (saltedStealthRandExp g)
    (fun _ hB => isQueryBounded_saltedStealthDDHRandExp g hB)
    (fun _ hB => (isQueryBounded_saltedStealthRandExp g hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ => bfrom_saltedStealthDDHRand_rand_le g hg O (A.online σ)
      (hA.online_bounded σ)

/-- **AI-ROM Recipient Unlinkability Conditional on `DDH`.**
Intermediate reduction step (#25914): `hddh` bounds the distinguishing advantage against the
proof-built `saltedStealthDDHRandGame` directly for a computationally unbounded `AIROMAdversary`. -/
public theorem airom_saltedStealthUnlink_of_ddh_le {S T P : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedStealthUnlinkAdversary Salt F G S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hddh : (Game.advantage (saltedStealthRealGame g A) (saltedStealthDDHRandGame g A) : ℝ) ≤ ε) :
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
      ε + (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        (T : ℝ) / (Fintype.card G : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have htri : (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthDDHRandGame g A) : ℝ) +
    (Game.advantage (saltedStealthDDHRandGame g A) (saltedStealthRandGame g A) : ℝ) := by
    exact_mod_cast Game.advantage_triangle _ (saltedStealthDDHRandGame g A) _
  linarith [airom_saltedStealthDDHRand_rand_le g hg A hA hP hslack]

/-- Junk-free pure-ROM (`S = 0`) recipient unlinkability `DDH` corollary (no `P` or `slack`;
intermediate reduction step, #25914). -/
public theorem airom_saltedStealthUnlink_zero_of_ddh_le {T : ℕ} (g : G)
    (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedStealthUnlinkAdversary Salt F G 0) (hA : A.IsQueryBounded T) {ε : ℝ}
    (hddh : (Game.advantage (saltedStealthRealGame g A) (saltedStealthDDHRandGame g A) : ℝ) ≤ ε) :
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
      ε + (T : ℝ) / (Fintype.card G : ℝ) := by
  have htri : (Game.advantage (saltedStealthRealGame g A) (saltedStealthRandGame g A) : ℝ) ≤
    (Game.advantage (saltedStealthRealGame g A) (saltedStealthDDHRandGame g A) : ℝ) +
    (Game.advantage (saltedStealthDDHRandGame g A) (saltedStealthRandGame g A) : ℝ) := by
    exact_mod_cast Game.advantage_triangle _ (saltedStealthDDHRandGame g A) _
  have hbf := bfrom_saltedStealthDDHRand_rand_le (P := 0) g hg ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) (saltedStealthDDHRandExp g) A (fun _ => 0)
        Fin.elim0,
      ← airomGame_zero_advice_eq_bfromGame (P := 0) (saltedStealthRandExp g) A (fun _ => 0)
        Fin.elim0] at hbf
  simp only [Nat.cast_zero, zero_div, zero_add] at hbf
  rw [saltedStealthDDHRandGame] at htri hddh
  rw [saltedStealthRandGame] at htri ⊢
  linarith

end AIROMBounds

/-! ### Sharp `Filter.Eventually` `Negligible` Unlinkability Lifts -/

section Asymptotic

variable {Salt F G : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Module (F n) (G n)]

/-- Sharp asymptotic `Negligible` recipient unlinkability lift from `saltedStealthCDHGame` via
`PolyLift.negligible_of_airom_poly` (no `2 ^ n <= |Salt n|` assumption). Intermediate reduction step
(#25914): `hcdh` bounds the proof-built target game directly without an adversary efficiency class
or reduction efficiency certificate; for `T n >= 2`, `hcdh` requires `P < |G n|`. -/
public theorem negligible_airom_saltedStealthUnlink_of_cdh_le
    {S T : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} (hT : PolynomiallyBounded T)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0)))
    (hε : ∀ d, Negligible (ε d))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : F n => k • g n)
    (A : ∀ n, SaltedStealthUnlinkAdversary (Salt n) (F n) (G n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hcdh : ∀ d, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedStealthDomain (Salt n) (G n)) (F n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1))) (σ : BitString (S n)),
        (Game.succProbability (saltedStealthCDHGame (g n) (T n) O ((A n).online σ)) : ℝ) ≤
          (ε d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedStealthRealGame (g n) (A n)) (saltedStealthRandGame (g n) (A n)) := by
  refine negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0))
    (ε := fun d n => (T n : ℝ≥0) * ε d n) (c := 1)
    (hT.add (.const 1)) (fun n => Nat.succ_pos (T n)) hSD
    (fun d => (hε d).polynomiallyBounded_mul hT) ?_ ?_
  · intro d
    filter_upwards [hcdh d] with n hcdhn hS0
    have hzero_aux : ∀ (s : ℕ) (An : SaltedStealthUnlinkAdversary (Salt n) (F n) (G n) s),
        An.IsQueryBounded (T n) → s = 0 →
        (∀ (O : BitFixingOracle (SaltedStealthDomain (Salt n) (G n)) (F n)
            ((n + 1) ^ (d + 1) * (s + n + 1) * (T n + 1))) (σ : BitString s),
          (Game.succProbability (saltedStealthCDHGame (g n) (T n) O (An.online σ)) : ℝ) ≤
            (ε d n : ℝ)) →
        (Game.advantage (saltedStealthRealGame (g n) An) (saltedStealthRandGame (g n) An) : ℝ) ≤
          (1 : ℝ) * ((T n : ℝ) * (ε d n : ℝ)) := by
      rintro _ An hAn rfl hcdh0
      have hσ := hcdh0 ⟨∅, Nat.zero_le _, fun _ => 0⟩ Fin.elim0
      have heq : saltedStealthCDHGame (g n) (T n)
          (⟨∅, Nat.zero_le ((n + 1) ^ (d + 1) * (0 + n + 1) * (T n + 1)), fun _ => 0⟩)
          (An.online Fin.elim0) =
          saltedStealthCDHGame (P := 0) (g n) (T n) ⟨∅, le_rfl, fun _ => 0⟩
          (An.online Fin.elim0) := by
        simp only [saltedStealthCDHGame, BitFixingOracle.toPMF_empty_eq_uniformOracle]
      rw [heq] at hσ
      simpa only [one_mul] using airom_saltedStealthUnlink_zero_of_cdh_le (g n) (hg n) An hAn hσ
    simpa only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast] using
      hzero_aux (S n) (A n) (hA n) hS0 hcdhn
  · intro d
    filter_upwards [hcdh d] with n hcdhn _
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (by omega))
      (Nat.succ_pos _)
    have h := airom_saltedStealthUnlink_lin_of_cdh_le (g n) (hg n) (A n) (hA n) hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hcdhn
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, one_mul, Nat.cast_add,
      Nat.cast_one] using h

/-- Sharp asymptotic `Negligible` recipient unlinkability lift from `DDH` via
`PolyLift.negligible_of_airom_poly` (no `2 ^ n <= |Salt n|` assumption). Intermediate reduction step
(#25914): `hddh` bounds the proof-built target game directly without an adversary efficiency class
or reduction efficiency certificate. -/
public theorem negligible_airom_saltedStealthUnlink_of_ddh_le
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (G n) : ℝ≥0)))
    (hG : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (G n) : ℝ≥0))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : F n => k • g n)
    (A : ∀ n, SaltedStealthUnlinkAdversary (Salt n) (F n) (G n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hddh : Negligible fun n =>
      Game.advantage (saltedStealthRealGame (g n) (A n)) (saltedStealthDDHRandGame (g n) (A n))) :
    Negligible fun n =>
      Game.advantage (saltedStealthRealGame (g n) (A n)) (saltedStealthRandGame (g n) (A n)) := by
  have hTG : Negligible fun n => (T n : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) := by
    simpa only [mul_one_div] using hG.polynomiallyBounded_mul hT
  have hrem : Negligible fun n => Game.advantage
      (saltedStealthDDHRandGame (g n) (A n)) (saltedStealthRandGame (g n) (A n)) := by
    refine negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 1)
      (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (G n) : ℝ≥0))
      (ε := fun _ n => (T n : ℝ≥0) / (Fintype.card (G n) : ℝ≥0)) (c := 1)
      (hT.add (.const 1)) (fun n => Nat.succ_pos (T n)) hSD (fun _ => hTG) ?_ ?_
    · intro _
      refine Filter.Eventually.of_forall fun n hS0 => ?_
      have hzero_aux : ∀ (s : ℕ) (An : SaltedStealthUnlinkAdversary (Salt n) (F n) (G n) s),
          An.IsQueryBounded (T n) → s = 0 →
          (Game.advantage (saltedStealthDDHRandGame (g n) An)
            (saltedStealthRandGame (g n) An) : ℝ) ≤
            (1 : ℝ) * ((T n : ℝ) / (Fintype.card (G n) : ℝ)) := by
        rintro _ An hAn rfl
        have hbf := bfrom_saltedStealthDDHRand_rand_le (P := 0) (g n) (hg n)
          ⟨∅, le_rfl, fun _ => 0⟩ (An.online Fin.elim0) (hAn.online_bounded Fin.elim0)
        rw [← airomGame_zero_advice_eq_bfromGame (P := 0) (saltedStealthDDHRandExp (g n)) An
              (fun _ => 0) Fin.elim0,
            ← airomGame_zero_advice_eq_bfromGame (P := 0) (saltedStealthRandExp (g n)) An
              (fun _ => 0) Fin.elim0] at hbf
        simpa only [saltedStealthDDHRandGame, saltedStealthRandGame, Nat.cast_zero, zero_div,
          zero_add, one_mul] using hbf
      simpa only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast] using
        hzero_aux (S n) (A n) (hA n) hS0
    · intro d
      refine Filter.Eventually.of_forall fun n _ => ?_
      set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
      have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (by omega))
        (Nat.succ_pos _)
      have h := airom_saltedStealthDDHRand_rand_le (g n) (hg n) (A n) (hA n) hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
      simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_one, one_mul,
        Nat.cast_add, Nat.cast_one] using h
  have htri : ∀ n,
      Game.advantage (saltedStealthRealGame (g n) (A n)) (saltedStealthRandGame (g n) (A n)) ≤
      Game.advantage (saltedStealthRealGame (g n) (A n)) (saltedStealthDDHRandGame (g n) (A n)) +
      Game.advantage (saltedStealthDDHRandGame (g n) (A n)) (saltedStealthRandGame (g n) (A n)) :=
    fun n => Game.advantage_triangle _ (saltedStealthDDHRandGame (g n) (A n)) _
  negligible using htri

end Asymptotic

/-! ### Winning Witnesses and Closed `T = 1` Non-Vacuity Witnesses -/

section Witnesses

open scoped ENNReal

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private theorem cdh_one_query_inner {Salt : Type}
    (a : Salt) (v r : (ZMod 17)ˣ)
    (H : SaltedStealthDomain Salt (ZMod 17) → ZMod 17) :
    ((ProbComp.eval (((ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedStealthDomain Salt (ZMod 17) => ZMod 17))
        (fun d _ => [d]))
      ((ProbOracleComp.query (spec := fun _ : SaltedStealthDomain Salt (ZMod 17) => ZMod 17)
        (a, 1)) >>= fun _ => pure false)).run []).run
        fun d => pure (H d))).bind fun x =>
      (PMF.uniformOfFintype (Fin 1)).bind fun idx =>
        PMF.pure (decide ((x.2.map Prod.snd).getD idx.val 0 =
          ((r : ZMod 17) * (v : ZMod 17)) • 1))) =
    PMF.pure (decide (v⁻¹ = r)) := by
  have hrun : (ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedStealthDomain Salt (ZMod 17) => ZMod 17))
        (fun d _ => [d]))
      ((ProbOracleComp.query (spec := fun _ : SaltedStealthDomain Salt (ZMod 17) => ZMod 17)
        (a, 1)) >>= fun _ => pure false)).run [] =
      ProbOracleComp.query (a, 1) >>= fun _ => pure (false, [(a, 1)]) := by
    rw [simulateState_bind, simulateState_query, StateT.run_bind]
    simp only [StateT.run, OracleComp.traceHandler_apply, simulateState_pure,
      List.singleton_append, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  have hiff : ((1 : ZMod 17) = (r : ZMod 17) * (v : ZMod 17)) ↔ v⁻¹ = r := by
    constructor
    · intro h
      exact Units.ext (by
        have h' : ((v⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (v : ZMod 17) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc ((v⁻¹ : (ZMod 17)ˣ) : ZMod 17)
            = ((v⁻¹ : (ZMod 17)ˣ) : ZMod 17) * 1 := (mul_one _).symm
          _ = ((v⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((r : ZMod 17) * (v : ZMod 17)) := by rw [h]
          _ = (r : ZMod 17) * (((v⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (v : ZMod 17)) := by ring
          _ = (r : ZMod 17) * 1 := by rw [h']
          _ = (r : ZMod 17) := mul_one _)
    · intro h
      rw [← h, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hrun]
  simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure, PMF.pure_bind,
    List.map_cons, List.map_nil, Fin.val_eq_zero, List.getD_cons_zero, smul_eq_mul, mul_one,
    PMF.bind_const, hiff]

private theorem prob_cdh_one_query_one {Salt : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {P : ℕ}
    (O : BitFixingOracle (SaltedStealthDomain Salt (ZMod 17)) (ZMod 17) P) :
    let B : SaltedStealthUnlinkOnline Salt (ZMod 17) (ZMod 17) :=
      fun c => ProbOracleComp.query (c.salt, 1) >>= fun _ => pure false
    (Game.succProbability (saltedStealthCDHGame (1 : ZMod 17) 1 O B) : ℝ) = 1 / 16 := by
  intro B
  have hinner (v : (ZMod 17)ˣ) :
      ((PMF.uniformOfFintype (ZMod 17)ˣ).bind fun r => PMF.pure (decide (v⁻¹ = r))) true =
      (16 : ℝ≥0∞)⁻¹ := by
    simpa only [Fintype.card_units, ZMod.card, show (17 - 1 : ℕ) = 16 by norm_num,
      Nat.cast_ofNat] using
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true v⁻¹
  have heq : saltedStealthCDHGame (1 : ZMod 17) 1 O B true = (16 : ℝ≥0∞)⁻¹ := by
    rw [saltedStealthCDHGame, dite_eq_left Nat.one_pos, evalAgainstOracle, PMF.bind_apply]
    have hH (H : SaltedStealthDomain Salt (ZMod 17) → ZMod 17) :
        ProbComp.eval ((do
          let a ← ProbOracleComp.sample ($ᵗ Salt)
          let v ← ProbOracleComp.sample ($ᵗ (ZMod 17)ˣ)
          let b ← ProbOracleComp.sample ($ᵗ ZMod 17)
          let r ← ProbOracleComp.sample ($ᵗ (ZMod 17)ˣ)
          let p ← ProbOracleComp.sample ($ᵗ ZMod 17)
          let (_, log) ← (ProbOracleComp.simulateState
            (OracleComp.traceHandler
              (ProbOracleComp.query
                (spec := fun _ : SaltedStealthDomain Salt (ZMod 17) => ZMod 17))
              (fun d _ => [d]))
            (B ⟨a, (v : ZMod 17) • (1 : ZMod 17), b • 1, (r : ZMod 17) • 1, p⟩)).run []
          let idx ← ProbOracleComp.sample ($ᵗ Fin 1)
          pure (decide ((log.map Prod.snd).getD idx.val 0 =
            ((r : ZMod 17) * (v : ZMod 17)) • 1))).run fun d => pure (H d)) true =
        (16 : ℝ≥0∞)⁻¹ := by
      dsimp only [B]
      simp_rw [run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, cdh_one_query_inner _ _ _, PMF.bind_const]
      have ha :
          ((PMF.uniformOfFintype (ZMod 17)ˣ).bind fun v =>
            (PMF.uniformOfFintype (ZMod 17)ˣ).bind fun r =>
              PMF.pure (decide (v⁻¹ = r))) true = (16 : ℝ≥0∞)⁻¹ := by
        rw [PMF.bind_apply]
        simp_rw [hinner]
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      exact ha
    simp_rw [hH]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, heq, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 3)) (ZMod 3) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    Game.succProbability (bfromGame O (saltedStealthRealExp (1 : ZMod 3))
      fun _ => pure true) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Game.succProbability_eq_one_iff.mpr (by
    simp only [bfromGame, evalAgainstOracle, saltedStealthRealExp, saltedStealthRealLoop,
      run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const])

private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 3)) (ZMod 3) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    Game.succProbability (bfromGame O (saltedStealthRandExp (1 : ZMod 3))
      fun _ => pure true) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Game.succProbability_eq_one_iff.mpr (by
    simp only [bfromGame, evalAgainstOracle, saltedStealthRandExp, saltedStealthRandLoop,
      run_bind, run_sample, run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const])

private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 3)) (ZMod 3) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    Game.succProbability (bfromGame O (saltedStealthDDHRandExp (1 : ZMod 3))
      fun _ => pure true) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Game.succProbability_eq_one_iff.mpr (by
    simp only [bfromGame, evalAgainstOracle, saltedStealthDDHRandExp, saltedStealthDDHRandLoop,
      run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const])

private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let A : SaltedStealthUnlinkAdversary (BitString 4) (ZMod 3) (ZMod 3) 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure true }
    Game.succProbability (saltedStealthRealGame (1 : ZMod 3) A) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Game.succProbability_eq_one_iff.mpr (by
    simp only [saltedStealthRealGame, saltedStealthRealExp, saltedStealthRealLoop, airomGame,
      run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const])

private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let A : SaltedStealthUnlinkAdversary (BitString 4) (ZMod 3) (ZMod 3) 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure true }
    Game.succProbability (saltedStealthRandGame (1 : ZMod 3) A) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Game.succProbability_eq_one_iff.mpr (by
    simp only [saltedStealthRandGame, saltedStealthRandExp, saltedStealthRandLoop, airomGame,
      run_bind, run_sample, run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const])

private example :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let A : SaltedStealthUnlinkAdversary (BitString 4) (ZMod 3) (ZMod 3) 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure true }
    Game.succProbability (saltedStealthDDHRandGame (1 : ZMod 3) A) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact Game.succProbability_eq_one_iff.mpr (by
    simp only [saltedStealthDDHRandGame, saltedStealthDDHRandExp, saltedStealthDDHRandLoop,
      airomGame, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const])

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BU : SaltedStealthUnlinkOnline (BitString 4) (ZMod 17) (ZMod 17) :=
      fun c => ProbOracleComp.query (c.salt, 1) >>= fun _ => pure false
    (Game.succProbability (saltedStealthCDHGame (1 : ZMod 17) 1 O BU) : ℝ) = 1 / 16 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact prob_cdh_one_query_one _

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 8) (ZMod 17)) (ZMod 17) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BU : SaltedStealthUnlinkOnline (BitString 8) (ZMod 17) (ZMod 17) :=
      fun c => ProbOracleComp.query (c.salt, 1) >>= fun _ => pure false
    (Game.advantage (bfromGame O (saltedStealthRealExp (1 : ZMod 17)) BU)
      (bfromGame O (saltedStealthRandExp (1 : ZMod 17)) BU) : ℝ) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O BU
  have hq : ∀ c, (BU c).IsQueryBounded 1 := fun _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := bfrom_saltedStealthUnlink_le (1 : ZMod 17) (by simp [smul_eq_mul]) O BU hq
  rw [prob_cdh_one_query_one O] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  simp only [hSalt, ZMod.card] at h
  norm_num at h ⊢
  linarith

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 8) (ZMod 17)) (ZMod 17) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BU : SaltedStealthUnlinkOnline (BitString 8) (ZMod 17) (ZMod 17) :=
      fun c => ProbOracleComp.query (c.salt, 1) >>= fun _ => pure false
    (Game.advantage (bfromGame O (saltedStealthDDHRandExp (1 : ZMod 17)) BU)
      (bfromGame O (saltedStealthRandExp (1 : ZMod 17)) BU) : ℝ) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O BU
  have hq : ∀ c, (BU c).IsQueryBounded 1 := fun _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := bfrom_saltedStealthDDHRand_rand_le (1 : ZMod 17) (by simp [smul_eq_mul]) O BU hq
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  simp only [hSalt, ZMod.card] at h
  norm_num at h ⊢
  linarith

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let AU : SaltedStealthUnlinkAdversary (BitString 12) (ZMod 17) (ZMod 17) 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => ProbOracleComp.query (c.salt, 1) >>= fun _ => pure false }
    (Game.advantage (saltedStealthRealGame (1 : ZMod 17) AU)
      (saltedStealthRandGame (1 : ZMod 17) AU) : ℝ) < 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro AU
  have hA : AU.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := airom_saltedStealthUnlink_lin_of_cdh_le (1 : ZMod 17) (by simp [smul_eq_mul])
    AU hA (P := 512) (by norm_num) (slack := 4) (by norm_num) (ε := 1 / 16)
    fun O' _ => (prob_cdh_one_query_one O').le
  have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [hSalt, ZMod.card, h2pow] at h
  norm_num at h ⊢
  linarith

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let A0 : SaltedStealthUnlinkAdversary (BitString 8) (ZMod 17) (ZMod 17) 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => ProbOracleComp.query (c.salt, 1) >>= fun _ => pure false }
    (Game.advantage (saltedStealthRealGame (1 : ZMod 17) A0)
      (saltedStealthRandGame (1 : ZMod 17) A0) : ℝ) ≤ 1 / 16 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro A0
  have hA0 : A0.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := airom_saltedStealthUnlink_zero_of_cdh_le (1 : ZMod 17) (by simp [smul_eq_mul])
    A0 hA0 (ε := 1 / 16) (prob_cdh_one_query_one _).le
  norm_num at h ⊢
  linarith

end Witnesses

end Cslib.Crypto.AIROM.SaltedStealthAddr
