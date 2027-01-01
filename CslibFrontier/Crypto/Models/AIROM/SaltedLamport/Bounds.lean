/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `AI-ROM` Security Bounds for Salted Lamport One-Time Signatures

Lifts `bfrom_saltedLamport_le` through the Coretti-Dodis-Guo-Steinberger bit-fixing presampling
engine (`airom_to_bfrom_search_of_le` / `airom_to_bfrom_search_two`) and `airom_sqrt_of_two_mul_le`
to concrete `(S, T)`-`AI-ROM` bounds, a junk-free pure-ROM `S = 0` corollary without `P` or
`slack`, and an asymptotic `Negligible` `EUF-1-CMA` theorem using `Filter.Eventually` hypotheses
without a redundant `|Salt|` lower bound.

## Main results

* `Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le`: concrete `(S, T)`-`AI-ROM` bound
  requiring `hP : 1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le_two`: factor-2 specialization in the
  regime `(S + slack) * (2 * T + 3 * L) <= P`.
* `Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le_sqrt`: balanced square-root `(S, T)`-
  `AI-ROM` bound obtained via `airom_sqrt_of_two_mul_le`.
* `Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le_of_advice_zero`: junk-free pure-ROM
  `S = 0` corollary without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedLamport.negligible_airom_saltedLamport`: asymptotic `Negligible`
  `EUF-1-CMA` security under `Filter.Eventually` hypotheses without a redundant `|Salt|` lower
  bound.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section ConcreteAIROM

variable {Salt K R State : Type} {L : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype R] [Nonempty R] [DecidableEq R]

/-- **Concrete `(S, T)`-`AI-ROM` Salted Lamport `EUF-1-CMA` Bound.** Requires `hP : 1 <= P` so
that `/ P` is never degenerate, and handles `L = 0`, `S = 0`, and `T = 0` cleanly. -/
public theorem airom_saltedLamport_le {S T P : ℕ}
    (A : AIROMAdversary (LamportOracleDom Salt L K) R S
      (SaltedLamportChallenge Salt L K R State) (SaltedLamportQuery L K State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      if L = 0 then 1
      else
        Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 3 * L : ℕ) : ℝ) / (P : ℝ)) *
            ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
              (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
              ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
              ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
          (2 : ℝ) ^ (-slack) := by
  by_cases hL : L = 0
  · subst hL
    simpa using NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  · rw [ite_eq_right hL]
    unfold saltedLamportGame
    exact airom_to_bfrom_search_of_le saltedLamportExp
      (fun _ hB => isQueryBounded_saltedLamportExp hB) A hA hP hslack fun O σ => by
        rw [← Game.coe_succProbability]
        simpa [hL] using bfrom_saltedLamport_le O (A.online σ) (hA.online_bounded σ)

/-- **Concrete `(S, T)`-`AI-ROM` Salted Lamport Bound in the Regime
`(S + slack) * (2 * T + 3 * L) <= P`.** Valid for all `L, S, T, P : Nat`. -/
public theorem airom_saltedLamport_le_two {S T P : ℕ}
    (A : AIROMAdversary (LamportOracleDom Salt L K) R S
      (SaltedLamportChallenge Salt L K R State) (SaltedLamportQuery L K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T + 3 * L : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      if L = 0 then 1
      else
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
              (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
              ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
              ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
          (2 : ℝ) ^ (-slack) := by
  by_cases hL : L = 0
  · subst hL
    simpa using NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  · rw [ite_eq_right hL]
    have hTexp_pos : (0 : ℝ) < ((2 * T + 3 * L : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * T + 3 * L)
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hTexp_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp : Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 3 * L : ℕ) : ℝ) / (P : ℝ)) ≤
        2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 3 * L : ℕ) : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    have h := airom_saltedLamport_le A hA hP hslack
    rw [ite_eq_right hL] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Balanced Square-Root `(S, T)`-`AI-ROM` Salted Lamport `EUF-1-CMA` Bound.** Optimizes the
presampling budget `P` via `SaltedSlice.airom_sqrt_of_two_mul_le` using the exact harmonic
denominator `eff = |Salt| * |K| * |R| / (|K| + |R|)` (so `1 / eff = 1 / (|Salt| * |K|) +
1 / (|Salt| * |R|)`). -/
public theorem airom_saltedLamport_le_sqrt {S T : ℕ}
    (A : AIROMAdversary (LamportOracleDom Salt L K) R S
      (SaltedLamportChallenge Salt L K R State) (SaltedLamportQuery L K State))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let eff : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) * (Fintype.card R : ℝ) /
      ((Fintype.card K : ℝ) + (Fintype.card R : ℝ))
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      if L = 0 then 1
      else
        2 * (Real.sqrt (((S : ℝ) + slack) * ((2 * T + 3 * L : ℕ) : ℝ) / eff) +
              1 / eff +
              ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
              ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
          (2 : ℝ) ^ (-slack) := by
  intro eff
  by_cases hL : L = 0
  · subst hL
    simpa using NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  · rw [ite_eq_right hL]
    have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
    have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    have heff_pos : 0 < eff := by
      dsimp only [eff]
      positivity
    have h := airom_sqrt_of_two_mul_le
      (adv := (Game.succProbability (saltedLamportGame A) : ℝ))
      (SK := eff)
      (num := ((S : ℝ) + slack) * ((2 * T + 3 * L : ℕ) : ℝ))
      (rest := ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ))
      (slack := slack) heff_pos (by positivity)
      (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) (by positivity)
      fun P _ hreg => by
        have h2 := airom_saltedLamport_le_two (P := P) A hA hslack hreg
        rw [ite_eq_right hL] at h2
        have hharm : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) = (P : ℝ) / eff := by
          dsimp only [eff]
          field_simp [hSalt_pos.ne', hK_pos.ne', hR_pos.ne', (add_pos hK_pos hR_pos).ne']
          ring
        linarith
    linarith

/-- **Junk-Free Pure-ROM (`S = 0`) Salted Lamport `EUF-1-CMA` Bound.** Without preprocessing
advice, the bound holds with no presampling parameter `P` and no `slack` term. -/
public theorem airom_saltedLamport_le_of_advice_zero {S T : ℕ} (hS : S = 0)
    (A : AIROMAdversary (LamportOracleDom Salt L K) R S
      (SaltedLamportChallenge Salt L K R State) (SaltedLamportQuery L K State))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedLamportGame A) : ℝ) ≤
      if L = 0 then 1
      else
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  subst hS
  let σ₀ : BitString 0 := fun i => Fin.elim0 i
  let O₀ : BitFixingOracle (LamportOracleDom Salt L K) R 0 :=
    { fixed := ∅, card_le := by simp, vals := fun _ => Classical.arbitrary R }
  have hO₀ : O₀.toPMF = uniformOracle (LamportOracleDom Salt L K) R := by
    ext H
    have hcyl := O₀.toPMF_cylinder_toReal (Finset.disjoint_empty_right Finset.univ) H
    have hset : {f : LamportOracleDom Salt L K → R |
        ∀ x ∈ (Finset.univ : Finset (LamportOracleDom Salt L K)), f x = H x} = {H} :=
      Set.ext fun f => by simp [funext_iff]
    rw [hset, PMF.toOuterMeasure_apply_singleton] at hcyl
    have hto : (O₀.toPMF H).toReal = (uniformOracle (LamportOracleDom Salt L K) R H).toReal := by
      rw [hcyl]
      simp [uniformOracle]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hto
  have hgame : saltedLamportGame A = bfromGame O₀ saltedLamportExp (A.online σ₀) := by
    unfold saltedLamportGame airomGame bfromGame evalAgainstOracle
    rw [hO₀]
    refine congrArg ((uniformOracle (LamportOracleDom Salt L K) R).bind ·) (funext fun H => ?_)
    have hσ : A.preprocess H = σ₀ := funext fun i => Fin.elim0 i
    rw [hσ]
  rw [hgame]
  simpa using bfrom_saltedLamport_le O₀ (A.online σ₀) (hA.online_bounded σ₀)

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Security -/

/-- **Asymptotic `AI-ROM` Salted Lamport `EUF-1-CMA` Security.** For polynomially bounded message
length `L` (eventually `>= 1`) and per-stage query budget `T`, eventually `2 ^ n <= |K n|` and
`2 ^ n <= |R n|`, and any advice schedule `S` satisfying
`Negligible (S n / (|Salt n| * |K n|))` and `Negligible (S n / (|Salt n| * |R n|))`, every
`(S n, T n)`-`AI-ROM` adversary family has negligible forgery probability. No separate `|Salt n|`
lower bound is required (handling `S n = 0` via `airom_saltedLamport_le_of_advice_zero`). -/
public theorem negligible_airom_saltedLamport
    {Salt K R State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S L T : ℕ → ℕ}
    (hLpos : ∀ᶠ n in Filter.atTop, 1 ≤ L n)
    (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T)
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    (hSK : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hSR : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0))))
    (A : ∀ n, AIROMAdversary (LamportOracleDom (Salt n) (L n) (K n)) (R n) (S n)
      (SaltedLamportChallenge (Salt n) (L n) (K n) (R n) (State n))
      (SaltedLamportQuery (L n) (K n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedLamportGame (A n))) := by
  let polyQ : ℕ → ℕ := fun n => 2 * (n + 2) * (2 * T n + 3 * L n)
  let polyT : ℕ → ℕ := fun n => 4 * (2 * T n + 1)
  have hpolyQ : PolynomiallyBounded polyQ :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul
      (((PolynomiallyBounded.const 2).mul hT).add ((PolynomiallyBounded.const 3).mul hL))
  have hpolyT : PolynomiallyBounded polyT :=
    (PolynomiallyBounded.const 4).mul (((PolynomiallyBounded.const 2).mul hT).add (.const 1))
  refine negligible_of_eventually_le
    ((((hSK.polynomiallyBounded_mul hpolyQ).add (hSR.polynomiallyBounded_mul hpolyQ)).add
      (by negligible : Negligible fun n => (polyT n : ℝ≥0) / (2 : ℝ≥0) ^ n)).add
      (by negligible : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹)) ?_
  filter_upwards [hLpos, hK, hR] with n hLn hKn hRn
  have hLne : L n ≠ 0 := by omega
  have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
  have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hRn
  have htT : 2 * (((2 * T n + 1 : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) +
      ((2 * T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ)) ≤ (polyT n : ℝ) / (2 : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hK')
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hR'))
      zero_le_two).trans_eq (by dsimp only [polyT]; push_cast; ring)
  rw [← NNReal.coe_le_coe]
  simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat]
  by_cases hS0 : S n = 0
  · have hb := airom_saltedLamport_le_of_advice_zero hS0 (A n) (hA n)
    rw [ite_eq_right hLne] at hb
    have hnn : 0 ≤ (polyQ n : ℝ) *
        ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
      (polyQ n : ℝ) *
        ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (R n) : ℝ))) +
      ((2 : ℝ) ^ (n + 1))⁻¹ +
      (((2 * T n + 1 : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) +
        ((2 * T n + 1 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ)) := by positivity
    linarith
  · have hS1 : 1 ≤ S n := Nat.pos_of_ne_zero hS0
    set P : ℕ := (S n + (n + 1)) * (2 * T n + 3 * L n)
    have hb := airom_saltedLamport_le_two (P := P) (A n) (hA n)
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (by dsimp only [P]; push_cast; exact le_rfl)
    rw [ite_eq_right hLne, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hPle : 2 * (P : ℝ) ≤ (polyQ n : ℝ) * (S n : ℝ) := by
      have hSn : S n + (n + 1) ≤ (n + 2) * S n := by nlinarith
      exact_mod_cast (calc 2 * P
          ≤ 2 * (((n + 2) * S n) * (2 * T n + 3 * L n)) := by dsimp only [P]; gcongr
        _ = polyQ n * S n := by dsimp only [polyQ]; ring)
    have htM (m : ℝ) (hm : 0 ≤ m) :
        2 * ((P : ℝ) / ((Fintype.card (Salt n) : ℝ) * m)) ≤
          (polyQ n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * m)) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hPle (by positivity)
    linarith [htM (Fintype.card (K n) : ℝ) (by positivity),
      htM (Fintype.card (R n) : ℝ) (by positivity)]

end Cslib.Crypto.AIROM.SaltedLamport
