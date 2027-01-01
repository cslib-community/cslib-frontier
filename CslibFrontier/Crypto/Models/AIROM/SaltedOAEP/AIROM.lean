/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Reduction Steps for Salted Two-Round OAEP

This module lifts the `(P, T)`-`BF-ROM` IND$-CPA and left-vs-right IND-CPA reductions of
`CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM` to `(S, T)`-`AI-ROM` adversaries via
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`.

**Scope and honesty note (rule-2 reduction steps, not standalone computational security):**
`AIROMAdversary` is computationally unbounded (query-bounded only). Every concrete `(S, T)`-`AI-ROM`
and asymptotic `Negligible` theorem below (`..._of_owf_le`) is an intermediate reduction step
conditioned directly on the success probability of the proof-built inverter
`saltedOAEPInverter (fun pk => f pk) (A.online σ)` inside `saltedOAEPOwfInvertExperiment`, without
a polynomial-time efficiency certificate (`IsPPT` / `IsOraclePPT`). Computational OWF IND-CPA and
IND$-CPA security of salted two-round OAEP remain open.

This module also provides junk-free pure-ROM (`S = 0`) corollaries with no `P` or `slack`
parameters, and asymptotic `Negligible` reduction steps over the polynomial-factor bit-fixing
budget family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)` via
`Cslib.Crypto.negligible_iff_eventually_le_inv_pow`.

## Main results

* `Cslib.Crypto.AIROM.airom_saltedOAEPRealUniform_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedOAEPLR_zero_advice_le`: junk-free pure-ROM (`S = 0`) corollaries.
* `Cslib.Crypto.AIROM.airom_saltedOAEPRealUniform_le_of_owf_le`,
  `Cslib.Crypto.AIROM.airom_saltedOAEPLR_le_of_owf_le`: concrete `(S, T)`-`AI-ROM` reduction steps
  requiring `hP : 1 <= P` and `hslack : 0 < slack`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedOAEPRealUniform_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedOAEPLR_of_owf_le`: asymptotic `Negligible` reduction
  steps over `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Junk-Free Pure-ROM (`S = 0`) Corollaries and Concrete `AI-ROM` Reduction Steps -/

section ConcreteAIROM

variable {Salt PK State : Type} {k0 mLen k1 : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]

private theorem airomGame_zero_advice_eq_eval {D M γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M]
    (exp : (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool)
    (A : AIROMAdversary D M 0 γ α) :
    airomGame exp A = evalAgainstOracle (uniformOracle D M) (exp (A.online fun _ => false)) := by
  simp only [airomGame, evalAgainstOracle]
  refine congrArg (PMF.bind _) (funext fun Φ => ?_)
  rw [Subsingleton.elim (A.preprocess Φ) (fun _ => false)]

/-- **Pure-ROM (`S = 0`) Salted OAEP IND$-CPA Corollary** (junk-free, no `P`/`slack`). -/
public theorem airom_saltedOAEPRealUniform_zero_advice_le {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (A : SaltedOAEPAdversary Salt PK State (BitString mLen) k0 mLen k1 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedOAEPRealGame pkGen f A) (saltedOAEPUniformGame pkGen A) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (evalAgainstOracle (uniformOracle _ _)
          (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk)
            (saltedOAEPInverter (fun pk => f pk) (A.online fun _ => false)))) : ℝ) := by
  rw [saltedOAEPRealGame, saltedOAEPUniformGame, airomGame_zero_advice_eq_eval,
    airomGame_zero_advice_eq_eval]
  exact rom_saltedOAEPRealUniform_le pkGen f (hA.online_bounded fun _ => false)

/-- **Pure-ROM (`S = 0`) Salted OAEP Left-vs-Right IND-CPA Corollary** (junk-free, no `P`/`slack`).
-/
public theorem airom_saltedOAEPLR_zero_advice_le {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (A : SaltedOAEPAdversary Salt PK State (BitString mLen × BitString mLen) k0 mLen k1 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedOAEPLRGame pkGen f false A) (saltedOAEPLRGame pkGen f true A) : ℝ) ≤
      2 * (((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (evalAgainstOracle (uniformOracle _ _)
          (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk)
            (saltedOAEPInverter (fun pk => f pk) (A.online fun _ => false)))) : ℝ)) := by
  rw [saltedOAEPLRGame, saltedOAEPLRGame, airomGame_zero_advice_eq_eval,
    airomGame_zero_advice_eq_eval]
  exact rom_saltedOAEPLR_le pkGen f (hA.online_bounded fun _ => false)

/-- **Concrete `AI-ROM` IND$-CPA Reduction Step** (not a standalone computational security theorem):
lifts `bfrom_saltedOAEPRealUniform_le` through `airom_to_bfrom_distinguish_of_le` for any `1 <= P`
and `0 < slack`, assuming `hOWF` directly on the proof-built inverter `saltedOAEPInverter` without
an efficiency certificate (`AIROMAdversary` is computationally unbounded; computational OWF
IND$-CPA security remains open). -/
public theorem airom_saltedOAEPRealUniform_le_of_owf_le {S T P : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (A : SaltedOAEPAdversary Salt PK State (BitString mLen) k0 mLen k1 S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOWF : ∀ (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1)
        (SaltedOAEPOut k0 mLen k1) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
        (saltedOAEPInverter (fun pk => f pk) (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedOAEPRealGame pkGen f A) (saltedOAEPUniformGame pkGen A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOAEPRealExperiment pkGen f)
    (saltedOAEPUniformExperiment pkGen)
    (fun _ hB => isQueryBounded_saltedOAEPRealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedOAEPUniformExperiment pkGen hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedOAEPRealUniform_le O pkGen f (hA.online_bounded σ)).trans
        (add_le_add le_rfl (hOWF O σ))

/-- **Concrete `AI-ROM` Left-vs-Right IND-CPA Reduction Step** (not a standalone computational
security theorem): lifts `bfrom_saltedOAEPLR_le` through `airom_to_bfrom_distinguish_of_le` for any
`1 <= P` and `0 < slack`, assuming `hOWF` directly on the proof-built inverter `saltedOAEPInverter`
without an efficiency certificate (`AIROMAdversary` is computationally unbounded; computational OWF
IND-CPA security remains open). -/
public theorem airom_saltedOAEPLR_le_of_owf_le {S T P : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (A : SaltedOAEPAdversary Salt PK State (BitString mLen × BitString mLen) k0 mLen k1 S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOWF : ∀ (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1)
        (SaltedOAEPOut k0 mLen k1) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedOAEPOwfInvertExperiment pkGen (fun pk => f pk))
        (saltedOAEPInverter (fun pk => f pk) (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedOAEPLRGame pkGen f false A) (saltedOAEPLRGame pkGen f true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
          ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) + ε) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOAEPLRExperiment pkGen f false)
    (saltedOAEPLRExperiment pkGen f true)
    (fun _ hB => isQueryBounded_saltedOAEPLRExperiment pkGen f false hB)
    (fun _ hB => isQueryBounded_saltedOAEPLRExperiment pkGen f true hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedOAEPLR_le O pkGen f (hA.online_bounded σ)).trans <|
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hOWF O σ)) zero_le_two)

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Reduction Steps -/

private theorem bfromGame_cast_budget {D Out In Resp : Type}
    [Fintype D] [DecidableEq D] [Fintype Out] [Nonempty Out] {P₁ P₂ : ℕ} (hP : P₁ = P₂)
    (Exp : (In → ProbOracleComp (fun _ : D => Out) Resp) → ProbOracleComp (fun _ : D => Out) Bool)
    (B : In → ProbOracleComp (fun _ : D => Out) Resp)
    (O : BitFixingOracle D Out P₁) :
    bfromGame (hP ▸ O : BitFixingOracle D Out P₂) Exp B = bfromGame O Exp B := by
  subst hP
  rfl

private theorem airom_oaep_pos_step_le {S T saltCard k0 mLen k1 c k n : ℕ} {ε rem : ℝ}
    (hn3 : 3 ≤ n) (hS : 1 ≤ S)
    (hrem : 2 * rem ≤ 1 / (n : ℝ) ^ k)
    (hrem_eq : rem = (((n + 1) ^ (k + 1) * (n + 2) * (2 * T + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ k0)) +
      (c : ℝ) * ((((n + 1) ^ (k + 1) * (n + 2) * (2 * T + 2) : ℕ) : ℝ) *
          ((S : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ (mLen + k1))) +
        ((2 * T : ℕ) : ℝ) * ((2 : ℝ) ^ k0)⁻¹ + ε) + ((2 : ℝ) ^ (n + 1))⁻¹) :
    let P : ℕ := (n + 1) ^ (k + 1) * (S + n + 1) * (2 * T + 2)
    (P : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ k0) +
      (c : ℝ) * ((P : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) + ε) +
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ 1 / (n : ℝ) ^ k := by
  intro P
  set poly : ℕ := (n + 1) ^ (k + 1) * (n + 2) * (2 * T + 2)
  have hP_le : (P : ℝ) ≤ (poly : ℝ) * (S : ℝ) := by
    dsimp only [P, poly]
    push_cast
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have h1 : (S : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S : ℝ) := by nlinarith
    nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * (2 * (T : ℝ) + 2) by positivity]
  have htG : (P : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ k0) ≤
      (poly : ℝ) * ((S : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ k0)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hP_le (by positivity)
  have htH : (P : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ (mLen + k1)) ≤
      (poly : ℝ) * ((S : ℝ) / ((saltCard : ℝ) * (2 : ℝ) ^ (mLen + k1))) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hP_le (by positivity)
  have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
  have hcancel : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) /
      (P : ℝ) = 2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
    dsimp only [P]
    push_cast
    field_simp [show ((S : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity,
      show (2 * (T : ℝ) + 2) ≠ 0 by positivity]
    ring
  have ht3 : 2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) ≤
      (1 / 2) * (1 / (n : ℝ) ^ k) :=
    hcancel.le.trans <| (div_le_div_of_nonneg_right
      (show 2 * Real.log 2 ≤ 2 by linarith [Real.log_le_sub_one_of_pos two_pos])
      (by positivity)).trans <|
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, div_eq_mul_inv ((2 * T : ℕ) : ℝ)]
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

private theorem negligible_of_airom_oaep_poly
    {S T saltCard k0 mLen k1 : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} {c : ℕ}
    (hT : PolynomiallyBounded T)
    (hSG : Negligible fun n => (S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (2 : ℝ≥0) ^ k0 n))
    (hSH : Negligible fun n => (S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (2 : ℝ≥0) ^ (mLen n + k1 n)))
    (hK0 : Negligible fun n => ((2 : ℝ≥0) ^ k0 n)⁻¹)
    (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 →
      (adv n : ℝ) ≤ (c : ℝ) * (((2 * T n : ℕ) : ℝ) / ((2 : ℝ) ^ k0 n) + (ε d n : ℝ)))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
      (adv n : ℝ) ≤ (P : ℝ) / ((saltCard n : ℝ) * (2 : ℝ) ^ k0 n) +
        (c : ℝ) * ((P : ℝ) / ((saltCard n : ℝ) * (2 : ℝ) ^ (mLen n + k1 n)) +
          ((2 * T n : ℕ) : ℝ) / ((2 : ℝ) ^ k0 n) + (ε d n : ℝ)) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * (2 * T n + 2)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have h2T : PolynomiallyBounded fun n => 2 * T n := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (2 : ℝ≥0) ^ k0 n)) +
      (c : ℝ≥0) * ((poly n : ℝ≥0) *
          ((S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (2 : ℝ≥0) ^ (mLen n + k1 n))) +
        ((2 * T n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ k0 n)⁻¹ + ε k n) + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    have h2pow : Negligible fun n => ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by negligible
    have hrem : Negligible rem :=
      ((hSG.polynomiallyBounded_mul hpoly).add
        ((((hSH.polynomiallyBounded_mul hpoly).add (hK0.polynomiallyBounded_mul h2T)).add (hε k))
          |>.polynomiallyBounded_mul (PolynomiallyBounded.const c))).add h2pow
    simpa only [Nat.cast_ofNat] using hrem.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  apply NNReal.coe_le_coe.mp
  push_cast
  by_cases hS : S n = 0
  · have hsub : (c : ℝ) * (((2 * T n : ℕ) : ℝ) / ((2 : ℝ) ^ k0 n) + (ε k n : ℝ)) ≤
        (rem n : ℝ) := by
      simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, div_eq_mul_inv]
      have h1 : 0 ≤ (poly n : ℝ) * ((S n : ℝ) * ((saltCard n : ℝ) * (2 : ℝ) ^ k0 n)⁻¹) := by
        positivity
      have h2 : 0 ≤ (poly n : ℝ) *
          ((S n : ℝ) * ((saltCard n : ℝ) * (2 : ℝ) ^ (mLen n + k1 n))⁻¹) := by positivity
      have h3 : 0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    linarith [hz hS, show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity]
  · refine (hp (Nat.one_le_iff_ne_zero.mpr hS)).trans
      (airom_oaep_pos_step_le hn3 (Nat.one_le_iff_ne_zero.mpr hS) hrem_r ?_)
    simp only [rem, poly, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]

section Asymptotic

variable {Salt PK State : ℕ → Type} {k0 mLen k1 S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]

/-- **Asymptotic `AI-ROM` IND$-CPA Reduction Step** (not a standalone computational security
theorem): lifts `airom_saltedOAEPRealUniform_le_of_owf_le` over the polynomial-factor bit-fixing
budget family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)` assuming `hOWF`
directly on the proof-built inverter `saltedOAEPInverter` without an efficiency certificate
(`AIROMAdversary` is computationally unbounded; computational OWF IND$-CPA security remains open).
-/
public theorem negligible_airom_saltedOAEPRealUniform_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n))
    (f : ∀ n, PK n → (BitString (k0 n) × BitString (mLen n + k1 n)) ≃
      (BitString (k0 n) × BitString (mLen n + k1 n)))
    (hT : PolynomiallyBounded T)
    (hSG : Negligible fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ k0 n))
    (hSH : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ (mLen n + k1 n)))
    (hK0 : Negligible fun n => ((2 : ℝ≥0) ^ k0 n)⁻¹)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedOAEPAdversary (Salt n) (PK n) (State n) (BitString (mLen n))
      (k0 n) (mLen n) (k1 n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOWF : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedOAEPDomain (Salt n) (PK n) (k0 n) (mLen n) (k1 n))
          (SaltedOAEPOut (k0 n) (mLen n) (k1 n))
          (if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedOAEPOwfInvertExperiment (pkGen n) (fun pk => f n pk))
          (saltedOAEPInverter (fun pk => f n pk) ((A n).online σ))) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedOAEPRealGame (pkGen n) (f n) (A n))
        (saltedOAEPUniformGame (pkGen n) (A n)) := by
  refine negligible_of_airom_oaep_poly (c := 1) hT hSG hSH hK0 hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hOWF d] with n hAn hOWFn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedOAEPAdversary (Salt n) (PK n) (State n) (BitString (mLen n))
          (k0 n) (mLen n) (k1 n) s)
        (hAn' : An.IsQueryBounded (T n))
        (hO : ∀ (O : BitFixingOracle (SaltedOAEPDomain (Salt n) (PK n) (k0 n) (mLen n) (k1 n))
            (SaltedOAEPOut (k0 n) (mLen n) (k1 n))
            (if s = 0 then 0 else (n + 1) ^ (d + 1) * (s + n + 1) * (2 * T n + 2)))
          (σ : BitString s),
          Game.succProbability (bfromGame O
            (saltedOAEPOwfInvertExperiment (pkGen n) (fun pk => f n pk))
            (saltedOAEPInverter (fun pk => f n pk) (An.online σ))) ≤ ε d n) :
        (Game.advantage (saltedOAEPRealGame (pkGen n) (f n) An)
          (saltedOAEPUniformGame (pkGen n) An) : ℝ) ≤
          ((1 : ℕ) : ℝ) * (((2 * T n : ℕ) : ℝ) / ((2 : ℝ) ^ k0 n) + (ε d n : ℝ)) := by
      subst hs
      let d₀ : SaltedOAEPOut (k0 n) (mLen n) (k1 n) := ⟨fun _ => false, fun _ => false⟩
      let O₀ : BitFixingOracle (SaltedOAEPDomain (Salt n) (PK n) (k0 n) (mLen n) (k1 n))
          (SaltedOAEPOut (k0 n) (mLen n) (k1 n)) 0 := ⟨∅, le_rfl, fun _ => d₀⟩
      have hb := airom_saltedOAEPRealUniform_zero_advice_le (pkGen n) (f n) An hAn'
      have hh : (Game.succProbability (evalAgainstOracle (uniformOracle _ _)
          (saltedOAEPOwfInvertExperiment (pkGen n) (fun pk => f n pk)
            (saltedOAEPInverter (fun pk => f n pk) (An.online fun _ => false)))) : ℝ) ≤ ε d n := by
        simpa only [O₀, bfromGame, SaltedSIV.toPMF_emptyOracle d₀] using
          NNReal.coe_le_coe.mpr (hO O₀ fun _ => false)
      simpa only [Nat.cast_one, one_mul] using hb.trans (add_le_add le_rfl hh)
    exact hstep hS0 (A n) hAn hOWFn
  · filter_upwards [hA, hOWF d] with n hAn hOWFn hSpos
    have hPeq : (if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)) =
        (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) := by
      simp [Nat.pos_iff_ne_zero.mp hSpos]
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) :=
      Nat.succ_le_of_lt (by positivity)
    have hb := airom_saltedOAEPRealUniform_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => by
        rw [← bfromGame_cast_budget hPeq.symm]
        exact NNReal.coe_le_coe.mpr (hOWFn (hPeq.symm ▸ O) σ)
    simpa only [Nat.cast_one, one_mul, add_assoc] using hb

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Reduction Step** (not a standalone computational
security theorem): lifts `airom_saltedOAEPLR_le_of_owf_le` over the polynomial-factor bit-fixing
budget family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)` assuming `hOWF`
directly on the proof-built inverter `saltedOAEPInverter` without an efficiency certificate
(`AIROMAdversary` is computationally unbounded; computational OWF IND-CPA security remains open).
-/
public theorem negligible_airom_saltedOAEPLR_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n))
    (f : ∀ n, PK n → (BitString (k0 n) × BitString (mLen n + k1 n)) ≃
      (BitString (k0 n) × BitString (mLen n + k1 n)))
    (hT : PolynomiallyBounded T)
    (hSG : Negligible fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ k0 n))
    (hSH : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (2 : ℝ≥0) ^ (mLen n + k1 n)))
    (hK0 : Negligible fun n => ((2 : ℝ≥0) ^ k0 n)⁻¹)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedOAEPAdversary (Salt n) (PK n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (k0 n) (mLen n) (k1 n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOWF : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedOAEPDomain (Salt n) (PK n) (k0 n) (mLen n) (k1 n))
          (SaltedOAEPOut (k0 n) (mLen n) (k1 n))
          (if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedOAEPOwfInvertExperiment (pkGen n) (fun pk => f n pk))
          (saltedOAEPInverter (fun pk => f n pk) ((A n).online σ))) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedOAEPLRGame (pkGen n) (f n) false (A n))
        (saltedOAEPLRGame (pkGen n) (f n) true (A n)) := by
  refine negligible_of_airom_oaep_poly (c := 2) hT hSG hSH hK0 hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hOWF d] with n hAn hOWFn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedOAEPAdversary (Salt n) (PK n) (State n)
          (BitString (mLen n) × BitString (mLen n)) (k0 n) (mLen n) (k1 n) s)
        (hAn' : An.IsQueryBounded (T n))
        (hO : ∀ (O : BitFixingOracle (SaltedOAEPDomain (Salt n) (PK n) (k0 n) (mLen n) (k1 n))
            (SaltedOAEPOut (k0 n) (mLen n) (k1 n))
            (if s = 0 then 0 else (n + 1) ^ (d + 1) * (s + n + 1) * (2 * T n + 2)))
          (σ : BitString s),
          Game.succProbability (bfromGame O
            (saltedOAEPOwfInvertExperiment (pkGen n) (fun pk => f n pk))
            (saltedOAEPInverter (fun pk => f n pk) (An.online σ))) ≤ ε d n) :
        (Game.advantage (saltedOAEPLRGame (pkGen n) (f n) false An)
          (saltedOAEPLRGame (pkGen n) (f n) true An) : ℝ) ≤
          ((2 : ℕ) : ℝ) * (((2 * T n : ℕ) : ℝ) / ((2 : ℝ) ^ k0 n) + (ε d n : ℝ)) := by
      subst hs
      let d₀ : SaltedOAEPOut (k0 n) (mLen n) (k1 n) := ⟨fun _ => false, fun _ => false⟩
      let O₀ : BitFixingOracle (SaltedOAEPDomain (Salt n) (PK n) (k0 n) (mLen n) (k1 n))
          (SaltedOAEPOut (k0 n) (mLen n) (k1 n)) 0 := ⟨∅, le_rfl, fun _ => d₀⟩
      have hb := airom_saltedOAEPLR_zero_advice_le (pkGen n) (f n) An hAn'
      have hh : (Game.succProbability (evalAgainstOracle (uniformOracle _ _)
          (saltedOAEPOwfInvertExperiment (pkGen n) (fun pk => f n pk)
            (saltedOAEPInverter (fun pk => f n pk) (An.online fun _ => false)))) : ℝ) ≤ ε d n := by
        simpa only [O₀, bfromGame, SaltedSIV.toPMF_emptyOracle d₀] using
          NNReal.coe_le_coe.mpr (hO O₀ fun _ => false)
      simpa only [Nat.cast_ofNat] using
        hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) zero_le_two)
    exact hstep hS0 (A n) hAn hOWFn
  · filter_upwards [hA, hOWF d] with n hAn hOWFn hSpos
    have hPeq : (if S n = 0 then 0 else (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)) =
        (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) := by
      simp [Nat.pos_iff_ne_zero.mp hSpos]
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.cast_ofNat] using
      airom_saltedOAEPLR_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => by
          rw [← bfromGame_cast_budget hPeq.symm]
          exact NNReal.coe_le_coe.mpr (hOWFn (hPeq.symm ▸ O) σ)

end Asymptotic

end Cslib.Crypto.AIROM
