/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IndCpa
public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxt
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pure-`ROM`, `AI-ROM`, and Asymptotic Security Bounds for `SaltedPolyAEAD`

This module lifts the unconditional `(P, T)`-`BF-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IndCpa` and
`CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxt` to:

* junk-free `S = 0` pure-`ROM` bounds (no `P` or `slack` parameters),
* `(S, T)`-`AI-ROM` bounds (`1 <= P`, `0 < slack`) in exponential, linear, factor-2 (`INT-CTXT`),
  and balanced square-root regimes, and
* sharp `Filter.Eventually` asymptotic `Negligible` security via
  `Cslib.Crypto.AIROM.negligible_of_airom_poly`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.rom_saltedPolyAEAD_indCpa_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_indCpa_exp_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_indCpa_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_indCpa_sqrt_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.negligible_airom_saltedPolyAEAD_indCpa`:
  `IND$-CPA` bounds.
* `Cslib.Crypto.AIROM.SaltedPolyAEAD.rom_saltedPolyAEAD_intCtxt_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_exp_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_two_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.airom_saltedPolyAEAD_intCtxt_sqrt_le`,
  `Cslib.Crypto.AIROM.SaltedPolyAEAD.negligible_airom_saltedPolyAEAD_intCtxt`:
  `INT-CTXT` bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### `IND$-CPA` Bounds -/

/-- **Junk-Free Pure-`ROM` (`S = 0`) `IND$-CPA` Bound for `SaltedPolyAEAD`.** -/
public theorem rom_saltedPolyAEAD_indCpa_le
    {Salt K N AD Msg HK Tag State : Type} {q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag)
    (A : PolyAEADCpaAdversary Salt K N AD Msg HK Tag State 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (polyAEADCpaRealGame hash q A) (polyAEADCpaIdealGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let O0 : BitFixingOracle (PolyAEADDomain Salt K N) (PolyAEADOut Msg HK Tag) 0 :=
    { fixed := ∅, card_le := le_rfl, vals := fun _ => Classical.arbitrary _ }
  have hconst : ∀ H, A.preprocess H = fun _ => false := fun _ => funext fun i => i.elim0
  have hr : polyAEADCpaRealGame hash q A =
      bfromGame O0 (polyAEADCpaRealExp hash q) (A.online fun _ => false) := by
    unfold polyAEADCpaRealGame airomGame bfromGame
    simp_rw [hconst]
    exact congrArg (evalAgainstOracle · _) (O0.toPMF_of_fixed_eq_empty rfl).symm
  have hi : polyAEADCpaIdealGame q A =
      bfromGame O0 (polyAEADCpaIdealExp q) (A.online fun _ => false) := by
    unfold polyAEADCpaIdealGame airomGame bfromGame
    simp_rw [hconst]
    exact congrArg (evalAgainstOracle · _) (O0.toPMF_of_fixed_eq_empty rfl).symm
  rw [hr, hi]
  simpa using bfrom_saltedPolyAEAD_indCpa_le (q := q) hash O0 (A.online fun _ => false)
    (hA.online_bounded fun _ => false)

/-- **Exponential `(S, T)`-`AI-ROM` `IND$-CPA` Bound for `SaltedPolyAEAD`.** Valid for `1 <= P`
and `0 < slack`. -/
public theorem airom_saltedPolyAEAD_indCpa_exp_le
    {Salt K N AD Msg HK Tag State : Type} {S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag)
    (A : PolyAEADCpaAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (polyAEADCpaRealGame hash q A) (polyAEADCpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_distinguish_exp_of_le (polyAEADCpaRealExp hash q) (polyAEADCpaIdealExp q)
    (fun _ hB => isQueryBounded_polyAEADCpaRealExp hash hB)
    (fun _ hB => isQueryBounded_polyAEADCpaIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedPolyAEAD_indCpa_le hash O (A.online σ)
      (hA.online_bounded σ)

/-- **Linear `(S, T)`-`AI-ROM` `IND$-CPA` Bound for `SaltedPolyAEAD`.** Valid for `1 <= P` and
`0 < slack`. -/
public theorem airom_saltedPolyAEAD_indCpa_le
    {Salt K N AD Msg HK Tag State : Type} {S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag)
    (A : PolyAEADCpaAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (polyAEADCpaRealGame hash q A) (polyAEADCpaIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_distinguish_of_le (polyAEADCpaRealExp hash q) (polyAEADCpaIdealExp q)
    (fun _ hB => isQueryBounded_polyAEADCpaRealExp hash hB)
    (fun _ hB => isQueryBounded_polyAEADCpaIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedPolyAEAD_indCpa_le hash O (A.online σ)
      (hA.online_bounded σ)

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` `IND$-CPA` Bound for `SaltedPolyAEAD`.** Optimizes
`P` automatically via `SaltedSlice.airom_sqrt_of_exp_le`; valid for all `0 < slack`. -/
public theorem airom_saltedPolyAEAD_indCpa_sqrt_le
    {Salt K N AD Msg HK Tag State : Type} {S q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    (hash : HK → AD × Msg → Tag)
    (A : PolyAEADCpaAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    let num : ℝ := ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ)
    (Game.advantage (polyAEADCpaRealGame hash q A) (polyAEADCpaIdealGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (num / SK) + 1 / SK +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro SK num
  refine airom_sqrt_of_exp_le (by positivity) (by positivity) fun P hP => ?_
  have hb := airom_saltedPolyAEAD_indCpa_exp_le (q := q) hash A hA hP hslack
  have harg : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) =
      Real.log 2 * num / (P : ℝ) := by
    dsimp only [num]
    ring
  rw [harg] at hb
  exact hb

/-- **Sharp Asymptotic `AI-ROM` `IND$-CPA` Security.** Uses `PolyLift.negligible_of_airom_poly`
with `Filter.Eventually` hypotheses and minimal assumptions (`hSK`, `hK`, `hq`, `hT`, `hA`). -/
public theorem negligible_airom_saltedPolyAEAD_indCpa
    {Salt K N AD Msg HK Tag State : ℕ → Type} {S q T : ℕ → ℕ}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)]
    [∀ lam, Fintype (Msg lam)] [∀ lam, Nonempty (Msg lam)] [∀ lam, AddCommGroup (Msg lam)]
    [∀ lam, Fintype (HK lam)] [∀ lam, Nonempty (HK lam)]
    [∀ lam, Fintype (Tag lam)] [∀ lam, Nonempty (Tag lam)] [∀ lam, AddCommGroup (Tag lam)]
    (hash : ∀ lam, HK lam → AD lam × Msg lam → Tag lam)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (hK : Negligible fun lam => (1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0))
    (A : ∀ lam, PolyAEADCpaAdversary (Salt lam) (K lam) (N lam) (AD lam)
      (Msg lam) (HK lam) (Tag lam) (State lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (polyAEADCpaRealGame (hash lam) (q lam) (A lam))
        (polyAEADCpaIdealGame (q lam) (A lam))) := by
  let polyKT : ℕ → ℕ := fun lam => (q lam + 1) * T lam
  have hpolyKT : PolynomiallyBounded polyKT := by fun_prop
  refine negligible_of_airom_poly
    (S := S)
    (T_exp := fun lam => (q lam + 1) * (T lam + 3))
    (denom := fun lam => (Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0))
    (ε := fun _ lam => (polyKT lam : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0)))
    (c := 1)
    (by fun_prop)
    (fun lam => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    hSK
    (fun _ => hK.polynomiallyBounded_mul hpolyKT)
    (fun _ => Filter.Eventually.mono hA fun lam hAn hS0 => ?_)
    (fun d => Filter.Eventually.mono hA fun lam hAn _ => ?_)
  · have hzero : ∀ (s : ℕ)
        (a : PolyAEADCpaAdversary (Salt lam) (K lam) (N lam) (AD lam) (Msg lam)
          (HK lam) (Tag lam) (State lam) s),
        AIROMAdversary.IsQueryBounded a (T lam) → s = 0 →
        ((polyAEADCpaRealGame (hash lam) (q lam) a).advantage
          (polyAEADCpaIdealGame (q lam) a) : ℝ) ≤
          (1 : ℝ) *
            (((polyKT lam : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0)) : ℝ≥0) : ℝ) := by
      rintro _ a ha rfl
      have hr := rom_saltedPolyAEAD_indCpa_le (q := q lam) (hash lam) a ha
      simpa only [polyKT, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_inv,
        one_mul, div_eq_mul_inv] using hr.trans_eq (by ring)
    exact hzero (S lam) (A lam) hAn hS0
  · dsimp only
    set P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * ((q lam + 1) * (T lam + 3))
    have hP : 1 ≤ P :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos lam)) (Nat.succ_pos _))
        (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have hb := airom_saltedPolyAEAD_indCpa_le (q := q lam) (P := P)
      (slack := ((lam + 1 : ℕ) : ℝ)) (hash lam) (A lam) hAn hP (by positivity)
    simpa only [polyKT, NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_inv, div_eq_mul_inv, add_assoc] using hb

/-! ### `INT-CTXT` Bounds -/

/-- **Junk-Free Pure-`ROM` (`S = 0`) `INT-CTXT` Bound for `SaltedPolyAEAD`.** -/
public theorem rom_saltedPolyAEAD_intCtxt_le
    {Salt K N AD Msg HK Tag State : Type} {q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    {hash : HK → AD × Msg → Tag} {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (A : PolyAEADAdversary Salt K N AD Msg HK Tag State 0)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (polyAEADIntCtxtGame hash q A) : ℝ) ≤
      ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  classical
  let O0 : BitFixingOracle (PolyAEADDomain Salt K N) (PolyAEADOut Msg HK Tag) 0 :=
    { fixed := ∅, card_le := le_rfl, vals := fun _ => Classical.arbitrary _ }
  have hgame : polyAEADIntCtxtGame hash q A =
      bfromGame O0 (polyAEADIntCtxtExp hash q) (A.online fun _ => false) := by
    unfold polyAEADIntCtxtGame airomGame bfromGame
    simp_rw [show ∀ H, A.preprocess H = fun _ => false from fun _ => funext fun i => i.elim0]
    exact congrArg (evalAgainstOracle · _) (O0.toPMF_of_fixed_eq_empty rfl).symm
  rw [hgame]
  simpa using bfrom_saltedPolyAEAD_intCtxt_le (q := q) hDU O0 (A.online fun _ => false)
    (hA.online_bounded fun _ => false)

/-- **Exponential `(S, T)`-`AI-ROM` `INT-CTXT` Bound for `SaltedPolyAEAD`.** Valid for `1 <= P`
and `0 < slack`. -/
public theorem airom_saltedPolyAEAD_intCtxt_exp_le
    {Salt K N AD Msg HK Tag State : Type} {S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    {hash : HK → AD × Msg → Tag} {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (A : PolyAEADAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (polyAEADIntCtxtGame hash q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_search_of_le (polyAEADIntCtxtExp hash q)
    (fun _ hB => isQueryBounded_polyAEADIntCtxtExp hash hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedPolyAEAD_intCtxt_le hDU O (A.online σ) (hA.online_bounded σ)

/-- **Linear `(S, T)`-`AI-ROM` `INT-CTXT` Bound for `SaltedPolyAEAD`.** Valid for `1 <= P` and
`0 < slack`. Uses `exp(-x) * adv <= base + exp(-x) * 2^(-slack)` and `adv <= 1` to obtain a sharp
additive overhead `log 2 * (S + slack) * Q / P`. -/
public theorem airom_saltedPolyAEAD_intCtxt_le
    {Salt K N AD Msg HK Tag State : Type} {S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    {hash : HK → AD × Msg → Tag} {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (A : PolyAEADAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (polyAEADIntCtxtGame hash q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) +
        Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  set x : ℝ := Real.log 2 * ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ) / (P : ℝ)
  set adv : ℝ := (Game.succProbability (polyAEADIntCtxtGame hash q A) : ℝ)
  set base : ℝ := (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
    ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
    (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))
  have hx_nn : 0 ≤ x :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hexp := airom_saltedPolyAEAD_intCtxt_exp_le (q := q) hDU A hA hP hslack
  have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-x)).le
  rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have hadv1 : adv ≤ 1 := NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nn)
  have hlin : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h1 : (1 - Real.exp (-x)) * adv ≤ 1 - Real.exp (-x) :=
    mul_le_of_le_one_right (by linarith) hadv1
  have h2 : Real.exp (-x) * (2 : ℝ) ^ (-slack) ≤ (2 : ℝ) ^ (-slack) :=
    mul_le_of_le_one_left (Real.rpow_nonneg zero_le_two _) hexp_le1
  linarith

/-- **Factor-2 `(S, T)`-`AI-ROM` `INT-CTXT` Bound for `SaltedPolyAEAD`.** Holds under
`(S + slack) * (q * (T + 3)) <= P` for all `q, T, P : Nat` and all real `slack`. -/
public theorem airom_saltedPolyAEAD_intCtxt_two_le
    {Salt K N AD Msg HK Tag State : Type} {S q T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    {hash : HK → AD × Msg → Tag} {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (A : PolyAEADAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) {slack : ℝ}
    (hregime : ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (polyAEADIntCtxtGame hash q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  have hmax_nn : 0 ≤ max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) :=
    le_trans (by positivity) (le_max_right _ _)
  have hbase_nn : 0 ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) :=
    add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (Nat.cast_nonneg _) hmax_nn)
  by_cases hq0 : q = 0
  · subst hq0
    have hz : Game.succProbability (polyAEADIntCtxtGame hash 0 A) = 0 := by
      simp [polyAEADIntCtxtGame, airomGame, polyAEADIntCtxtExp, polyAEADIntCtxtLoop,
        Game.succProbability]
    rw [hz, NNReal.coe_zero]
    linarith [Real.rpow_nonneg zero_le_two (-slack)]
  · exact AdaptivePRF.airom_search_le_two_of_le
      (NNReal.coe_le_one.mpr (Game.succProbability_le_one _))
      hbase_nn (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.succ_pos _)) hregime
      fun hP hslack => airom_saltedPolyAEAD_intCtxt_exp_le hDU A hA hP hslack

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` `INT-CTXT` Bound for `SaltedPolyAEAD`.** Optimizes
`P` automatically via `SaltedSlice.airom_sqrt_of_two_mul_le`; valid for all `0 < slack`. -/
public theorem airom_saltedPolyAEAD_intCtxt_sqrt_le
    {Salt K N AD Msg HK Tag State : Type} {S q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    {hash : HK → AD × Msg → Tag} {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (A : PolyAEADAdversary Salt K N AD Msg HK Tag State S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    let num : ℝ := ((S : ℝ) + slack) * ((q * (T + 3) : ℕ) : ℝ)
    (Game.succProbability (polyAEADIntCtxtGame hash q A) : ℝ) ≤
      2 * (Real.sqrt (num / SK) + 1 / SK +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) +
      (2 : ℝ) ^ (-slack) := by
  intro SK num
  have hmax_nn : 0 ≤ max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) :=
    le_trans (by positivity) (le_max_right _ _)
  have hrest_nn : 0 ≤ ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hmax_nn)
  have h := airom_sqrt_of_two_mul_le (SK := SK) (num := num) (slack := slack)
    (rest := ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)))
    (by positivity) (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) hrest_nn
    fun P _ hnum => by
      simpa only [add_assoc] using airom_saltedPolyAEAD_intCtxt_two_le hDU A hA hnum
  linarith

/-- **Sharp Asymptotic `AI-ROM` `INT-CTXT` Security.** Uses `PolyLift.negligible_of_airom_poly`
with `Filter.Eventually` hypotheses and minimal assumptions (`hSK`, `hK`, `hTag`, `hDU`, `eps`,
`hq`, `hT`, `hA`). -/
public theorem negligible_airom_saltedPolyAEAD_intCtxt
    {Salt K N AD Msg HK Tag State : ℕ → Type} {S q T : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
    [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
    [∀ lam, Fintype (N lam)]
    [∀ lam, Fintype (Msg lam)] [∀ lam, Nonempty (Msg lam)] [∀ lam, AddCommGroup (Msg lam)]
    [∀ lam, Fintype (HK lam)] [∀ lam, Nonempty (HK lam)]
    [∀ lam, Fintype (Tag lam)] [∀ lam, Nonempty (Tag lam)] [∀ lam, AddCommGroup (Tag lam)]
    {hash : ∀ lam, HK lam → AD lam × Msg lam → Tag lam}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (hK : Negligible fun lam => (1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0))
    (hTag : Negligible fun lam => (1 : ℝ≥0) / (Fintype.card (Tag lam) : ℝ≥0))
    (hε : Negligible ε)
    (hDU : ∀ᶠ lam in Filter.atTop,
      IsDeltaUniversalHash (PMF.uniformOfFintype (HK lam)) (hash lam) (ε lam))
    (A : ∀ lam, PolyAEADAdversary (Salt lam) (K lam) (N lam) (AD lam)
      (Msg lam) (HK lam) (Tag lam) (State lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (polyAEADIntCtxtGame (hash lam) (q lam) (A lam))) := by
  let polyQT : ℕ → ℕ := fun lam => q lam * T lam
  have hpolyQT : PolynomiallyBounded polyQT := by fun_prop
  have hε_all : Negligible fun lam =>
      (polyQT lam : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0)) +
        (q lam : ℝ≥0) * (ε lam + (1 : ℝ≥0) / (Fintype.card (Tag lam) : ℝ≥0)) :=
    (hK.polynomiallyBounded_mul hpolyQT).add ((hε.add hTag).polynomiallyBounded_mul hq)
  have hmax_le (lam : ℕ) : max (ε lam : ℝ) (1 / (Fintype.card (Tag lam) : ℝ)) ≤
      (ε lam : ℝ) + 1 / (Fintype.card (Tag lam) : ℝ) :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (NNReal.coe_nonneg _))
  have hTe_pb : PolynomiallyBounded (fun lam => max 1 (q lam * (T lam + 3))) :=
    ((PolynomiallyBounded.const 1).add (show PolynomiallyBounded (fun lam => q lam * (T lam + 3))
      by fun_prop)).mono (Filter.Eventually.of_forall fun lam =>
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  refine negligible_of_airom_poly
    (S := S)
    (T_exp := fun lam => max 1 (q lam * (T lam + 3)))
    (denom := fun lam => (Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0))
    (ε := fun _ lam =>
      (polyQT lam : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0)) +
        (q lam : ℝ≥0) * (ε lam + (1 : ℝ≥0) / (Fintype.card (Tag lam) : ℝ≥0)))
    (c := 1)
    hTe_pb
    (fun lam => Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    hSK
    (fun _ => hε_all)
    (fun _ => by
      filter_upwards [hDU, hA] with lam hDUn hAn hS0
      have hzero : ∀ (s : ℕ)
          (a : PolyAEADAdversary (Salt lam) (K lam) (N lam) (AD lam) (Msg lam)
            (HK lam) (Tag lam) (State lam) s),
          AIROMAdversary.IsQueryBounded a (T lam) → s = 0 →
          ((polyAEADIntCtxtGame (hash lam) (q lam) a).succProbability : ℝ) ≤
            (1 : ℝ) * (((polyQT lam : ℝ≥0) * ((1 : ℝ≥0) / (Fintype.card (K lam) : ℝ≥0)) +
              (q lam : ℝ≥0) * (ε lam + (1 : ℝ≥0) / (Fintype.card (Tag lam) : ℝ≥0)) : ℝ≥0) : ℝ) := by
        rintro _ a ha rfl
        have hr := rom_saltedPolyAEAD_intCtxt_le (q := q lam) hDUn a ha
        have hqmax := mul_le_mul_of_nonneg_left (hmax_le lam) (Nat.cast_nonneg (q lam))
        simp only [one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
          NNReal.coe_inv, polyQT, div_eq_mul_inv] at hqmax hr ⊢
        linarith
      exact hzero (S lam) (A lam) hAn hS0)
    (fun d => by
      filter_upwards [hDU, hA] with lam hDUn hAn _
      dsimp only
      set Te : ℕ := max 1 (q lam * (T lam + 3))
      set P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * Te
      have hP : 1 ≤ P :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos lam)) (Nat.succ_pos _))
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      have hb := airom_saltedPolyAEAD_intCtxt_le (q := q lam) (P := P)
        (slack := ((lam + 1 : ℕ) : ℝ)) hDUn (A lam) hAn hP (by positivity)
      have hqmax := mul_le_mul_of_nonneg_left (hmax_le lam) (Nat.cast_nonneg (q lam))
      have hlog : Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) *
          ((q lam * (T lam + 3) : ℕ) : ℝ) / (P : ℝ) ≤
          2 * Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (Te : ℝ) / (P : ℝ) := by
        have hQle : ((q lam * (T lam + 3) : ℕ) : ℝ) ≤ (Te : ℝ) := by
          exact_mod_cast le_max_right 1 (q lam * (T lam + 3))
        have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg P)
        nlinarith [show (0 : ℝ) ≤ Real.log 2 * ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) by positivity]
      simp only [NNReal.coe_one, one_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_inv, polyQT, div_eq_mul_inv] at hqmax hb hlog ⊢
      linarith)

end Cslib.Crypto.AIROM.SaltedPolyAEAD
