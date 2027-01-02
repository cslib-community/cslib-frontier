/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.BothKeys
public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Simulator
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Presampling Reduction Steps for Salted Chou-Orlandi OT

Lifts the concrete `(P, T)`-`BF-ROM` and pure-ROM Square-DH reductions in `BothKeys.lean` and
`Simulator.lean` through the bit-fixing presampling engine (`airom_to_bfrom_search_of_le`,
`airom_to_bfrom_distinguish_exp_of_le`, `airom_to_bfrom_distinguish_of_le`, and
`AIROM.PolyLift.negligible_of_airom_poly`) to:

* concrete `(S, T)`-`AI-ROM` reduction steps (`1 <= P`, `0 < slack`, factor-2 multiplicative
  regime, and balanced square-root regimes);
* sharp `Filter.Eventually` `Negligible` lifts in `(S, T)`-`AI-ROM` and `S = 0` pure ROM.

**Scope disclosure (intermediate reduction steps):** Every `_of_cdh_le` theorem below is an
intermediate reduction step, NOT a standalone computational CDH/Square-DH security theorem. Each
assumes a bound (`hCdh` / `hCdhBound`) directly on the proof-built Square-DH target game
(`saltedCoOtBothKeysSqDHGame` or `saltedCoOtSimSqDHGame`) applied to an unbounded `AIROMAdversary`,
without an adversary efficiency class or reduction efficiency certificate; standalone computational
CDH/Square-DH security of salted Chou-Orlandi OT remains open. Moreover, for `T >= 1`, `hCdh` /
`hCdhBound` requires `P < q` (at `P >= q`, a bit-fixing oracle can embed precomputed Square-DH
answers on an auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtBothKeys_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtBothKeys_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtBothKeys_le_sqrt_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` both-key recovery reduction steps.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtRealSim_le_exp_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtRealSim_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.airom_saltedCoOtRealSim_le_sqrt_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` real-vs-simulator distinguishing reduction steps.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_airom_saltedCoOtBothKeys_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_rom_saltedCoOtBothKeys_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_airom_saltedCoOtRealSim_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.negligible_rom_saltedCoOtRealSim_of_cdh_le`: sharp
  asymptotic `Filter.Eventually` `Negligible` reduction steps.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal

/-! ### Concrete `AI-ROM` Presampling Reduction Steps -/

section ConcreteAIROM

variable {Salt G State : Type} {q mLen S T P : ℕ}

private theorem exp_log_two_le_two {S T_exp P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hT : 0 < T_exp) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
  have hT_pos : (0 : ℝ) < (T_exp : ℝ) := by exact_mod_cast hT
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, ?_⟩
  calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_saltedCoOtBothKeys_le`, lifts the `(P, T)`-`BF-ROM` both-key recovery reduction through
bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hCdh` directly on
`saltedCoOtBothKeysSqDHGame` (no adversary efficiency class or reduction efficiency certificate;
standalone computational Square-DH security remains open; for `T >= 1`, `hCdh` requires `P < q`).
-/
public theorem airom_saltedCoOtBothKeys_le_of_cdh_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (A : SaltedCoOtBothKeysAdversary Salt G mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P) (σ : BitString S),
      (Game.succProbability (saltedCoOtBothKeysSqDHGame q g T O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedCoOtBothKeysGame q g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
            (1 : ℝ) / (2 : ℝ) ^ mLen + (T : ℝ) ^ 2 * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedCoOtBothKeysExp q g)
    (fun _ hB => isQueryBounded_saltedCoOtBothKeysExp g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedCoOtBothKeys_le g hg O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem): specializes
`airom_saltedCoOtBothKeys_le_of_cdh_le` to the factor-2 regime `(S + slack) * (T + 2) <= P`,
assuming `hCdh` directly on `saltedCoOtBothKeysSqDHGame`. Standalone computational Square-DH
security remains open; for `T >= 1`, `hCdh` requires `P < q`. -/
public theorem airom_saltedCoOtBothKeys_le_two_of_cdh_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (A : SaltedCoOtBothKeysAdversary Salt G mLen S) (hA : A.IsQueryBounded T)
    {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P) (σ : BitString S),
      (Game.succProbability (saltedCoOtBothKeysSqDHGame q g T O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedCoOtBothKeysGame q g A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
            (1 : ℝ) / (2 : ℝ) ^ mLen + (T : ℝ) ^ 2 * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (by omega : 0 < T + 2) hregime
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedCoOtBothKeys_le_of_cdh_le g hg A hA hP hslack hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

private theorem balanced_presample_bounds {SK num : ℝ} (hSK : 0 < SK) (hnum : 0 ≤ num) :
    let P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
    1 ≤ P ∧ Real.sqrt (num * SK) ≤ (P : ℝ) ∧ (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
  intro P
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hterm : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum, Real.sqrt_mul hnum]
    field_simp [(Real.sqrt_pos.mpr hSK).ne', hSK.ne']
    rw [mul_add, mul_left_comm, Real.mul_self_sqrt hSK.le, mul_one]
  exact ⟨le_max_left _ _, hP_ge, hterm⟩

/-- Intermediate reduction step (not a standalone computational security theorem): balanced
square-root `AI-ROM` both-key recovery bound optimizing the presampling budget at
`P_bal = max 1 (ceil (sqrt ((S + slack) * (T + 2) * |Salt| * q)))`, assuming `hCdh` only at
`P_bal`. Standalone computational Square-DH security remains open. -/
public theorem airom_saltedCoOtBothKeys_le_sqrt_of_cdh_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (A : SaltedCoOtBothKeysAdversary Salt G mLen S) (hA : A.IsQueryBounded T)
    {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : let Pbal : ℕ := max 1 (Nat.ceil (Real.sqrt
        (((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) * ((Fintype.card Salt : ℝ) * (q : ℝ)))))
      ∀ (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) Pbal) (σ : BitString S),
        (Game.succProbability (saltedCoOtBothKeysSqDHGame q g T O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedCoOtBothKeysGame q g A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) /
              ((Fintype.card Salt : ℝ) * (q : ℝ))) +
            1 / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
            (1 : ℝ) / (2 : ℝ) ^ mLen + (T : ℝ) ^ 2 * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  set SK : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ)
  set num : ℝ := ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ)
  set Pbal : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK : 0 < SK := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos q))
  have hnum : 0 ≤ num := by positivity
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le Pbal, fun _ => 0⟩ (fun _ => false))
  by_cases hbig : SK ≤ num
  · have h1 : (1 : ℝ) ≤ Real.sqrt (num / SK) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
      exact (one_le_div hSK).mpr hbig
    have hadv : (Game.succProbability (saltedCoOtBothKeysGame q g A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have hnn : 0 ≤ 1 / SK + (1 : ℝ) / (2 : ℝ) ^ mLen + (T : ℝ) ^ 2 * eps_cdh := by positivity
    linarith [Real.rpow_nonneg zero_le_two (-slack)]
  · push Not at hbig
    obtain ⟨_, hP_ge, hterm⟩ := balanced_presample_bounds hSK hnum
    have hreg : num ≤ (Pbal : ℝ) :=
      (by
        rw [Real.le_sqrt hnum (by positivity)]
        nlinarith : num ≤ Real.sqrt (num * SK)).trans hP_ge
    have hbd := airom_saltedCoOtBothKeys_le_two_of_cdh_le (P := Pbal) g hg A hA hslack hreg hCdh
    linarith

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_saltedCoOtRealSim_le`, lifts the `(P, T)`-`BF-ROM` real-vs-simulator reduction through
exponential bit-fixing presampling (`airom_to_bfrom_distinguish_exp_of_le`, `T_exp = 2 * T + 2`)
for any `1 <= P` and `0 < slack`, assuming `hCdh` directly on `saltedCoOtSimSqDHGame` (no adversary
efficiency class or reduction efficiency certificate; standalone computational Square-DH security
remains open; for `T >= 1`, `hCdh` requires `P < q`). -/
public theorem airom_saltedCoOtRealSim_le_exp_of_cdh_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString mLen)
    (A : SaltedCoOtAdversary Salt G State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P) (σ : BitString S),
      (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.advantage (saltedCoOtRealGame q g m0 m1 A) (saltedCoOtSimGame q g m0 m1 A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) + (sqZeroCount q g : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 * eps_cdh +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedCoOtRealExp q g m0 m1) (saltedCoOtSimExp q g m0 m1)
    (fun _ hB => isQueryBounded_saltedCoOtRealExp g m0 m1 hB)
    (fun _ hB => (isQueryBounded_saltedCoOtSimExp g m0 m1 hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedCoOtRealSim_le g hg m0 m1 O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem): linearized
`(S, T)`-`AI-ROM` real-vs-simulator distinguishing reduction step with presampling loss
`2 * log 2 * (S + slack) * (2 * T + 2) / P + 2 ^ (-slack)`, assuming `hCdh` directly on
`saltedCoOtSimSqDHGame`. Standalone computational Square-DH security remains open. -/
public theorem airom_saltedCoOtRealSim_le_of_cdh_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString mLen)
    (A : SaltedCoOtAdversary Salt G State mLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P) (σ : BitString S),
      (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.advantage (saltedCoOtRealGame q g m0 m1 A) (saltedCoOtSimGame q g m0 m1 A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) + (sqZeroCount q g : ℝ) / (q : ℝ) +
        5 * (T : ℝ) ^ 2 * eps_cdh +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedCoOtRealExp q g m0 m1) (saltedCoOtSimExp q g m0 m1)
    (fun _ hB => isQueryBounded_saltedCoOtRealExp g m0 m1 hB)
    (fun _ hB => (isQueryBounded_saltedCoOtSimExp g m0 m1 hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedCoOtRealSim_le g hg m0 m1 O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem): balanced
square-root `(S, T)`-`AI-ROM` real-vs-simulator distinguishing bound optimizing the presampling
budget at `P_bal = max 1 (ceil (sqrt ((S + slack) * (2 * T + 2) * |Salt| * q)))`, assuming `hCdh`
only at `P_bal`. Standalone computational Square-DH security remains open. -/
public theorem airom_saltedCoOtRealSim_le_sqrt_of_cdh_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (m0 m1 : BitString mLen)
    (A : SaltedCoOtAdversary Salt G State mLen S) (hA : A.IsQueryBounded T)
    {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : let Pbal : ℕ := max 1 (Nat.ceil (Real.sqrt
        (((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) * ((Fintype.card Salt : ℝ) * (q : ℝ)))))
      ∀ (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) Pbal) (σ : BitString S),
        (Game.succProbability (saltedCoOtSimSqDHGame q g T m0 m1 O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.advantage (saltedCoOtRealGame q g m0 m1 A) (saltedCoOtSimGame q g m0 m1 A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (q : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        (sqZeroCount q g : ℝ) / (q : ℝ) + 5 * (T : ℝ) ^ 2 * eps_cdh +
        (2 : ℝ) ^ (-slack) := by
  set SK : ℝ := (Fintype.card Salt : ℝ) * (q : ℝ)
  set num : ℝ := ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ)
  set Pbal : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK : 0 < SK := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos q))
  have hnum_pos : 0 < num := mul_pos (by positivity) (by positivity)
  obtain ⟨hP1, hP_ge, hterm1⟩ := balanced_presample_bounds hSK hnum_pos.le
  have hbd := airom_saltedCoOtRealSim_le_exp_of_cdh_le (P := Pbal) g hg m0 m1 A hA hP1 hslack hCdh
  have harg : Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (Pbal : ℝ) =
      Real.log 2 * (num / (Pbal : ℝ)) := by
    dsimp only [num]
    ring
  have hlin : 1 - Real.exp (-(Real.log 2 * (num / (Pbal : ℝ)))) ≤
      Real.log 2 * (num / (Pbal : ℝ)) := by
    linarith [Real.add_one_le_exp (-(Real.log 2 * (num / (Pbal : ℝ))))]
  have hdiv : num / (Pbal : ℝ) ≤ Real.sqrt (num / SK) :=
    (div_le_div_of_nonneg_left hnum_pos.le (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK))
      hP_ge).trans_eq <| by
      rw [Real.sqrt_mul hnum_pos.le, Real.sqrt_div hnum_pos.le]
      field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hSK).ne']
      rw [Real.sq_sqrt hnum_pos.le]
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm2 : 2 * (Real.log 2 * (num / (Pbal : ℝ))) ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by
    nlinarith
  rw [harg] at hbd
  linarith

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {Salt G State : ℕ → Type} {q mLen S T : ℕ → ℕ}

/-- Intermediate reduction step (not a standalone computational security theorem): sharp
`Filter.Eventually` `Negligible` lift for `(S, T)`-`AI-ROM` both-key recovery along
`P n = (S n + n + 1) * (T n + 2)`, assuming `hCdhBound` directly on `saltedCoOtBothKeysSqDHGame`.
Standalone computational Square-DH security remains open; for `T n >= 1`, `hCdhBound` requires
`P n < q n`. -/
public theorem negligible_airom_saltedCoOtBothKeys_of_cdh_le
    [∀ n, NeZero (q n)] [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    {eps_cdh : ℕ → ℝ≥0} (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0)))
    (hSaltQ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n) * q n)
    (hM : ∀ᶠ n in Filter.atTop, n ≤ mLen n)
    (hCdh : Negligible eps_cdh)
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective fun k : ZMod (q n) => k • g n)
    (A : ∀ n, SaltedCoOtBothKeysAdversary (Salt n) (G n) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedCoOtDomain (Salt n) (G n)) (BitString (mLen n))
          ((S n + (n + 1)) * (T n + 2)))
        (σ : BitString (S n)),
        (Game.succProbability
          (saltedCoOtBothKeysSqDHGame (q n) (g n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_cdh n : ℝ)) :
    Negligible fun n => Game.succProbability (saltedCoOtBothKeysGame (q n) (g n) (A n)) := by
  have h1 : Negligible fun n =>
      2 * ((T n + 2 : ℕ) : ℝ≥0) *
        ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))) := by
    have hpoly : PolynomiallyBounded fun n => 2 * (T n + 2) :=
      (PolynomiallyBounded.const 2).mul (hT.add (.const 2))
    simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using hSaltS.polynomiallyBounded_mul hpoly
  have h2 : Negligible fun n =>
      ((2 * ((n + 1) * (T n + 2)) + 3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hpoly : PolynomiallyBounded fun n => 2 * ((n + 1) * (T n + 2)) + 3 :=
      ((PolynomiallyBounded.const 2).mul ((PolynomiallyBounded.id.add (.const 1)).mul
        (hT.add (.const 2)))).add (.const 3)
    have hle : ∀ n, ((2 * ((n + 1) * (T n + 2)) + 3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤
        ((2 * ((n + 1) * (T n + 2)) + 3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  have h4 : Negligible fun n => 2 * ((T n : ℝ≥0) ^ 2) * eps_cdh n := by
    have hpoly : PolynomiallyBounded fun n => 2 * (T n * T n) :=
      (PolynomiallyBounded.const 2).mul (hT.mul hT)
    simpa [sq, Nat.cast_mul, mul_assoc] using hCdh.polynomiallyBounded_mul hpoly
  refine negligible_of_eventually_le ((h1.add h2).add h4) ?_
  filter_upwards [hSaltQ, hM, hCdhBound] with n hSQn hMn hCdhn
  have hb := airom_saltedCoOtBothKeys_le_two_of_cdh_le (g n) (hg n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 2 : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * (T n + 2) : ℕ) : ℝ)) hCdhn
  have hSK_ge : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (q n : ℝ) := by exact_mod_cast hSQn
  have ht1 : (((S n + (n + 1)) * (T n + 2) : ℕ) : ℝ) /
      ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) ≤
      ((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))) +
        (((n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [show (((S n + (n + 1)) * (T n + 2) : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) =
        ((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))) +
          (((n + 1) * (T n + 2) : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) by
        push_cast
        ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) hSK_ge)
  have htM : (1 : ℝ) / (2 : ℝ) ^ (mLen n) ≤ (1 : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) hMn)
  have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  refine NNReal.coe_le_coe.mp (hb.trans ?_)
  dsimp only [Pi.add_apply]
  push_cast at ht1 hpow ⊢
  have hring : 2 * (((n : ℝ) + 1) * (↑(T n) + 2) / (2 : ℝ) ^ n) + 2 * (1 / (2 : ℝ) ^ n) +
      1 / (2 : ℝ) ^ n = (2 * (((n : ℝ) + 1) * (↑(T n) + 2)) + 3) / (2 : ℝ) ^ n := by
    ring
  linarith

/-- Intermediate reduction step (not a standalone computational security theorem): junk-free
`S = 0` pure-ROM asymptotic `Negligible` lift for both-key recovery (no `hg`, no `Salt`/`q` size
assumptions, conditioned directly on `saltedCoOtBothKeysSqDHGame` at `P = 0`). -/
public theorem negligible_rom_saltedCoOtBothKeys_of_cdh_le
    [∀ n, NeZero (q n)] [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    {eps_cdh : ℕ → ℝ≥0} (hT : PolynomiallyBounded T)
    (hM : ∀ᶠ n in Filter.atTop, n ≤ mLen n) (hCdh : Negligible eps_cdh)
    (g : ∀ n, G n) (A : ∀ n, SaltedCoOtBothKeysAdversary (Salt n) (G n) (mLen n) 0)
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedCoOtBothKeysSqDHGame (q n) (g n) (T n)
        (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
          BitFixingOracle (SaltedCoOtDomain (Salt n) (G n)) (BitString (mLen n)) 0)
        ((A n).online fun _ => false)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible fun n => Game.succProbability (saltedCoOtBothKeysGame (q n) (g n) (A n)) := by
  have h1 : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hle : ∀ n, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  have h2 : Negligible fun n => ((T n : ℝ≥0) ^ 2) * eps_cdh n := by
    simpa [sq, Nat.cast_mul] using hCdh.polynomiallyBounded_mul (hT.mul hT)
  refine negligible_of_eventually_le (h1.add h2) ?_
  filter_upwards [hM, hCdhBound] with n hMn hCdhn
  have hb := rom_saltedCoOtBothKeys_le (q := q n) (g n) (A n) (hA n)
  have htM : (1 : ℝ) / (2 : ℝ) ^ (mLen n) ≤ (1 : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) hMn)
  have htC : (T n : ℝ) ^ 2 * (Game.succProbability (saltedCoOtBothKeysSqDHGame (q n) (g n) (T n)
      (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
        BitFixingOracle (SaltedCoOtDomain (Salt n) (G n)) (BitString (mLen n)) 0)
      ((A n).online fun _ => false)) : ℝ) ≤ (T n : ℝ) ^ 2 * (eps_cdh n : ℝ) :=
    mul_le_mul_of_nonneg_left hCdhn (by positivity)
  refine NNReal.coe_le_coe.mp (hb.trans ((add_le_add htM htC).trans ?_))
  dsimp only [Pi.add_apply]
  push_cast
  exact le_rfl

private theorem advantage_realSim_cast_zero {Salt G State : Type} {q mLen s : ℕ}
    [NeZero q] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (m0 m1 : BitString mLen)
    (A : SaltedCoOtAdversary Salt G State mLen s) (hs : s = 0) :
    Game.advantage (saltedCoOtRealGame q g m0 m1 A) (saltedCoOtSimGame q g m0 m1 A) =
      Game.advantage
        (saltedCoOtRealGame q g m0 m1
          { preprocess := fun H => hs ▸ A.preprocess H
            online := fun σ => A.online (hs.symm ▸ σ) })
        (saltedCoOtSimGame q g m0 m1
          { preprocess := fun H => hs ▸ A.preprocess H
            online := fun σ => A.online (hs.symm ▸ σ) }) := by
  subst hs
  rfl

/-- Intermediate reduction step (not a standalone computational security theorem): sharp
`Filter.Eventually` `Negligible` lift for prime-order `(S, T)`-`AI-ROM` real-vs-simulator sender
security via `AIROM.PolyLift.negligible_of_airom_poly`, assuming `hCdhBound` directly on
`saltedCoOtSimSqDHGame` along `P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)` (and
`P = 0` when `S n = 0`). Standalone computational Square-DH security remains open. -/
public theorem negligible_airom_saltedCoOtRealSim_of_cdh_le
    [∀ n, Fact (q n).Prime] [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    {eps_cdh : ℕ → ℕ → ℝ≥0} (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0)))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hCdh : ∀ d, Negligible (eps_cdh d))
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective fun k : ZMod (q n) => k • g n)
    (m0 m1 : ∀ n, BitString (mLen n))
    (A : ∀ n, SaltedCoOtAdversary (Salt n) (G n) (State n) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
      ∀ (O : BitFixingOracle (SaltedCoOtDomain (Salt n) (G n)) (BitString (mLen n)) P)
        (σ : BitString (S n)),
        (Game.succProbability
          (saltedCoOtSimSqDHGame (q n) (g n) (T n) (m0 n) (m1 n) O ((A n).online σ)) : ℝ) ≤
          (eps_cdh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedCoOtRealGame (q n) (g n) (m0 n) (m1 n) (A n))
        (saltedCoOtSimGame (q n) (g n) (m0 n) (m1 n) (A n)) := by
  have hTexp : PolynomiallyBounded fun n => 2 * T n + 2 :=
    ((PolynomiallyBounded.const 2).mul hT).add (.const 2)
  have hinvq : Negligible fun n => (1 : ℝ≥0) / (q n : ℝ≥0) := by
    have h1 : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      have hle : ∀ n, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
      negligible using hle
    refine negligible_of_eventually_le h1 ?_
    filter_upwards [hq] with n hqn
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hqn)
  have hε (d : ℕ) : Negligible fun n =>
      (1 : ℝ≥0) / (q n : ℝ≥0) + 5 * ((T n : ℝ≥0) ^ 2) * eps_cdh d n := by
    have h2 : Negligible fun n => 5 * ((T n : ℝ≥0) ^ 2) * eps_cdh d n := by
      have hpoly : PolynomiallyBounded fun n => 5 * (T n * T n) :=
        (PolynomiallyBounded.const 5).mul (hT.mul hT)
      simpa [sq, Nat.cast_mul, mul_assoc] using (hCdh d).polynomiallyBounded_mul hpoly
    exact hinvq.add h2
  refine negligible_of_airom_poly (S := S) (T_exp := fun n => 2 * T n + 2)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))
    (ε := fun d n => (1 : ℝ≥0) / (q n : ℝ≥0) + 5 * ((T n : ℝ≥0) ^ 2) * eps_cdh d n)
    (c := 1) hTexp (fun n => by omega) hSaltS hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hCdhBound d] with n hCdhn hS0
    have hPeq : (if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)) = 0 := by
      simp [hS0]
    dsimp only at hCdhn
    rw [hPeq] at hCdhn
    let A0 : SaltedCoOtAdversary (Salt n) (G n) (State n) (mLen n) 0 :=
      { preprocess := fun H => hS0 ▸ (A n).preprocess H
        online := fun σ => (A n).online (hS0.symm ▸ σ) }
    have hA0 : A0.IsQueryBounded (T n) :=
      AIROMAdversary.isQueryBounded_of_forall fun σ c => (hA n).online_bounded (hS0.symm ▸ σ) c
    have hgameEq := advantage_realSim_cast_zero (q := q n) (g n) (m0 n) (m1 n) (A n) hS0
    have hrom := rom_saltedCoOtRealSim_le_of_prime (q := q n) (g n) (hg n) (m0 n) (m1 n) A0 hA0
    have hcdh0 := hCdhn ⟨∅, Nat.zero_le 0, fun _ => 0⟩ (hS0.symm ▸ fun _ => false)
    rw [hgameEq]
    refine hrom.trans ?_
    push_cast
    rw [one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcdh0 (by positivity))
  · filter_upwards [hCdhBound d] with n hCdhn hSpos
    have hSne : S n ≠ 0 := by omega
    have hPeq : (if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)) =
        (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) := by simp [hSne]
    dsimp only at hCdhn ⊢
    rw [hPeq] at hCdhn
    have hP1 : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) (by omega)
    have hbd := airom_saltedCoOtRealSim_le_of_cdh_le (g n) (hg n) (m0 n) (m1 n) (A n) (hA n) hP1
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hCdhn
    have hsq1 : sqZeroCount (q n) (g n) = 1 := sqZeroCount_eq_one_of_prime (g n) (hg n)
    rw [hsq1, Nat.cast_one] at hbd
    refine hbd.trans ?_
    push_cast
    rw [one_mul]
    linarith

/-- Intermediate reduction step (not a standalone computational security theorem): junk-free
`S = 0` pure-ROM asymptotic `Negligible` lift for prime-order real-vs-simulator sender security
(no `Salt` size bound, conditioned directly on `saltedCoOtSimSqDHGame` at `P = 0`). -/
public theorem negligible_rom_saltedCoOtRealSim_of_cdh_le
    [∀ n, Fact (q n).Prime] [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    {eps_cdh : ℕ → ℝ≥0} (hT : PolynomiallyBounded T)
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n) (hCdh : Negligible eps_cdh)
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective fun k : ZMod (q n) => k • g n)
    (m0 m1 : ∀ n, BitString (mLen n))
    (A : ∀ n, SaltedCoOtAdversary (Salt n) (G n) (State n) (mLen n) 0)
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedCoOtSimSqDHGame (q n) (g n) (T n) (m0 n) (m1 n)
        (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
          BitFixingOracle (SaltedCoOtDomain (Salt n) (G n)) (BitString (mLen n)) 0)
        ((A n).online fun _ => false)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedCoOtRealGame (q n) (g n) (m0 n) (m1 n) (A n))
        (saltedCoOtSimGame (q n) (g n) (m0 n) (m1 n) (A n)) := by
  have h1 : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    have hle : ∀ n, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  have h2 : Negligible fun n => 5 * ((T n : ℝ≥0) ^ 2) * eps_cdh n := by
    have hpoly : PolynomiallyBounded fun n => 5 * (T n * T n) :=
      (PolynomiallyBounded.const 5).mul (hT.mul hT)
    simpa [sq, Nat.cast_mul, mul_assoc] using hCdh.polynomiallyBounded_mul hpoly
  refine negligible_of_eventually_le (h1.add h2) ?_
  filter_upwards [hq, hCdhBound] with n hqn hCdhn
  have hb := rom_saltedCoOtRealSim_le_of_prime (g n) (hg n) (m0 n) (m1 n) (A n) (hA n)
  have htq : (1 : ℝ) / (q n : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast hqn)
  have htC : 5 * (T n : ℝ) ^ 2 * (Game.succProbability (saltedCoOtSimSqDHGame (q n) (g n) (T n)
      (m0 n) (m1 n) (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
        BitFixingOracle (SaltedCoOtDomain (Salt n) (G n)) (BitString (mLen n)) 0)
      ((A n).online fun _ => false)) : ℝ) ≤ 5 * (T n : ℝ) ^ 2 * (eps_cdh n : ℝ) :=
    mul_le_mul_of_nonneg_left hCdhn (by positivity)
  refine NNReal.coe_le_coe.mp (hb.trans ((add_le_add htq htC).trans ?_))
  dsimp only [Pi.add_apply]
  push_cast
  exact le_rfl

end Asymptotic

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
