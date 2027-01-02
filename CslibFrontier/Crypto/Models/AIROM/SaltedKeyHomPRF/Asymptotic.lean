/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.RelatedKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Bounds
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` `Negligible` Lifts for Salted Key-Homomorphic PRFs

Lifts the concrete `(S, T)`-`AI-ROM` and pure-ROM (`S = 0`) bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Bounds` through
`Cslib.Crypto.AIROM.negligible_of_airom_poly` at the single balanced budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n`, and gives closed `T = 1` concrete and
asymptotic non-vacuity witnesses.

**Scope disclosure (intermediate reduction steps, issue `#25914`):** Each asymptotic theorem
assumes bounds directly on the proof-built DDH/CDH target games for a computationally unbounded
`AIROMAdversary`, without an adversary efficiency class or reduction efficiency certificate.
Standalone computational DDH/CDH security remains open and is tracked in `#25914`. For `T n >= 1`,
the target-game hypotheses require `P_d n < |G n|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrf_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfRk_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfMk_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.negligible_airom_saltedKhPrfHashed_of_cdh_le`: sharp
  `Filter.Eventually` `Negligible` lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Crypto Cslib.ProbOracleComp
open scoped NNReal

private theorem div_pred_le_two {q : ℕ} [Fact q.Prime] :
    (q : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 2 := by
  have h2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  exact (div_le_iff₀ hq1).mpr (by exact_mod_cast (by omega : q ≤ 2 * (q - 1)))

private theorem negligible_div_card_div_poly {S polyK : ℕ → ℕ} {Salt : ℕ → Type}
    [∀ n, Fintype (Salt n)] (hK : PolynomiallyBounded polyK)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) :
    Negligible fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) / (polyK n : ℝ≥0)) := by
  have hle : ∀ n, (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) / (polyK n : ℝ≥0)) ≤
      (polyK n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) := fun n => by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  negligible using hle

private theorem airom_slack_term_le (s sl a b d : ℕ) (hab : a ≤ b) :
    2 * Real.log 2 * ((s : ℝ) + (sl : ℝ)) * (a : ℝ) / (d : ℝ) ≤
      2 * Real.log 2 * ((s : ℝ) + (sl : ℝ)) * (b : ℝ) / (d : ℝ) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  gcongr

private theorem balanced_ddh_step_le {q saltCard S n m T P : ℕ} [Fact q.Prime]
    (hSaltPos : 0 < saltCard) (hP : 1 ≤ P) {k : ℕ} {adv eps : ℝ} (heps : 0 ≤ eps)
    (hbd : adv ≤ (k : ℝ) * (2 * ((P : ℝ) / (saltCard : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps) +
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((m + 1) * T + m : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ (P : ℝ) / ((saltCard : ℝ) / ((2 * (k + 1) : ℕ) : ℝ)) + 2 * ((k : ℝ) * eps) +
      2 * Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((m + 1) * T + m + 1 : ℕ) : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) := by
  have hSaltPos' : (0 : ℝ) < (saltCard : ℝ) := by exact_mod_cast hSaltPos
  have hleK : (k : ℝ) * 2 ≤ ((2 * (k + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  have h1 : (k : ℝ) * (2 * ((P : ℝ) / (saltCard : ℝ))) ≤
      (P : ℝ) / ((saltCard : ℝ) / ((2 * (k + 1) : ℕ) : ℝ)) := by
    rw [div_div_eq_mul_div, mul_comm _ ((2 * (k + 1) : ℕ) : ℝ)]
    calc _ = (k : ℝ) * 2 * (P : ℝ) / (saltCard : ℝ) := by ring
      _ ≤ _ := by gcongr
  have h2 : (k : ℝ) * (((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps) ≤ 2 * ((k : ℝ) * eps) := by
    have := mul_le_mul_of_nonneg_right (div_pred_le_two (q := q)) heps
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
  have h4 := airom_slack_term_le S (n + 1) ((m + 1) * T + m) ((m + 1) * T + m + 1) P (Nat.le_succ _)
  rw [mul_add] at hbd
  linarith

private theorem negligible_airom_balanced_ddh {q : ℕ → ℕ} {Salt : ℕ → Type}
    {k S m T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0}
    [∀ n, Fact (q n).Prime] [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    (hk : PolynomiallyBounded k) (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hDDH_negl : ∀ d, Negligible (eps_ddh d)) (adv : ℕ → ℝ≥0)
    (hzero : ∀ d : ℕ, ∀ᶠ n in Filter.atTop, S n = 0 →
      (adv n : ℝ) ≤ (k n : ℝ) * (((q n : ℝ) / ((q n - 1 : ℕ) : ℝ)) * (eps_ddh d n : ℝ)))
    (hpos : ∀ d : ℕ, ∀ᶠ n in Filter.atTop, S n ≠ 0 →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1)
      (adv n : ℝ) ≤ (k n : ℝ) * (2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          ((q n : ℝ) / ((q n - 1 : ℕ) : ℝ)) * (eps_ddh d n : ℝ)) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          (((m n + 1) * T n + m n : ℕ) : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  let polyK : ℕ → ℕ := fun n => 2 * (k n + 1)
  have hSD := negligible_div_card_div_poly (by fun_prop : PolynomiallyBounded polyK) hSaltS
  have hε : ∀ d, Negligible fun n => (k n : ℝ≥0) * eps_ddh d n := fun d =>
    (hDDH_negl d).polynomiallyBounded_mul hk
  refine negligible_of_airom_poly
    (T_exp := fun n => (m n + 1) * T n + m n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / (polyK n : ℝ≥0)) (c := 2)
    (by fun_prop) (fun _ => by positivity) hSD hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hzero d] with n hzn hS0
    refine (hzn hS0).trans ?_
    have := mul_le_mul_of_nonneg_right (div_pred_le_two (q := q n))
      (NNReal.coe_nonneg (eps_ddh d n))
    push_cast
    nlinarith [(Nat.cast_nonneg (k n) : (0 : ℝ) ≤ (k n : ℝ))]
  · filter_upwards [hpos d] with n hpn hSpos
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [polyK, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_ofNat]
      using balanced_ddh_step_le (k := k n) (Fintype.card_pos (α := Salt n)) hP
        (NNReal.coe_nonneg (eps_ddh d n)) (hpn (by omega))

section Asymptotic

variable {q nKeys : ℕ → ℕ} {Salt X G State : ℕ → Type}
  [∀ n, Fact (q n).Prime]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
  [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- Intermediate reduction step (`#25914`): sharp asymptotic `Negligible` lift for single-key
`saltedKhPrf` along `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1)`.
For `T n >= 1`, `hDDH` requires `P_d n < |G n|`. -/
public theorem negligible_airom_saltedKhPrf_of_ddh_le {S m T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0}
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hDDH_negl : ∀ d, Negligible (eps_ddh d))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : ZMod (q n) => k • g n)
    (A : ∀ n, SaltedKhPrfAdversary (Salt n) (X n) (G n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hDDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := if S n = 0 then 0 else
        (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1)
      ∀ (O : BitFixingOracle (Salt n × X n) (G n) P) (σ : BitString (S n)),
        (Game.advantage (saltedKhPrfDDHRealGame (q := q n) (g n) (m n) O ((A n).online σ))
          (saltedKhPrfDDHRandGame (q := q n) (g n) (m n) O ((A n).online σ)) : ℝ) ≤
          (eps_ddh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedKhPrfRealGame (q := q n) (m n) (A n))
        (saltedKhPrfIdealGame (m n) (A n)) := by
  refine negligible_airom_balanced_ddh (q := q) (Salt := Salt) (PolynomiallyBounded.const 1) hm hT
    hSaltS hDDH_negl _ (fun d => ?_) (fun d => ?_)
  · filter_upwards [hDDH d] with n hDDHn hS0
    dsimp only at hDDHn
    rw [ite_eq_left hS0] at hDDHn
    have hz : ∀ (S' : ℕ) (_ : S' = 0)
        (B : SaltedKhPrfAdversary (Salt n) (X n) (G n) (State n) S')
        (_ : ∀ (O : BitFixingOracle (Salt n × X n) (G n) 0) (σ : BitString S'),
          (Game.advantage (saltedKhPrfDDHRealGame (q := q n) (g n) (m n) O (B.online σ))
            (saltedKhPrfDDHRandGame (q := q n) (g n) (m n) O (B.online σ)) : ℝ) ≤
            (eps_ddh d n : ℝ)),
        (Game.advantage (saltedKhPrfRealGame (q := q n) (m n) B)
          (saltedKhPrfIdealGame (m n) B) : ℝ) ≤
          (1 : ℝ) * (((q n : ℝ) / ((q n - 1 : ℕ) : ℝ)) * (eps_ddh d n : ℝ)) := by
      rintro _ rfl B hB
      simpa only [one_mul] using
        airom_saltedKhPrf_zero_le_of_ddh_le (hg n) B (hB ⟨∅, le_rfl, fun _ => 0⟩ Fin.elim0)
    simpa only [Nat.cast_one] using hz (S n) hS0 (A n) hDDHn
  · filter_upwards [hA, hDDH d] with n hAn hDDHn hSn
    dsimp only at hDDHn
    rw [ite_eq_right hSn] at hDDHn
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.cast_one, one_mul] using airom_saltedKhPrf_le_of_ddh_le (hg n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hDDHn

/-- Intermediate reduction step (`#25914`): sharp asymptotic `Negligible` lift for related-key
`saltedKhPrfRk`. -/
public theorem negligible_airom_saltedKhPrfRk_of_ddh_le {S m T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0}
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hDDH_negl : ∀ d, Negligible (eps_ddh d))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : ZMod (q n) => k • g n)
    (A : ∀ n, SaltedKhPrfRkAdversary (q n) (Salt n) (X n) (G n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hDDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := if S n = 0 then 0 else
        (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1)
      ∀ (O : BitFixingOracle (Salt n × X n) (G n) P) (σ : BitString (S n)),
        (Game.advantage (saltedKhPrfDDHRealGame (q := q n) (g n) (m n) O
          (rkToSingle ((A n).online σ)))
          (saltedKhPrfDDHRandGame (q := q n) (g n) (m n) O
          (rkToSingle ((A n).online σ))) : ℝ) ≤ (eps_ddh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedKhPrfRkRealGame (m n) (A n)) (saltedKhPrfRkIdealGame (m n) (A n)) := by
  refine negligible_airom_balanced_ddh (q := q) (Salt := Salt) (PolynomiallyBounded.const 1) hm hT
    hSaltS hDDH_negl _ (fun d => ?_) (fun d => ?_)
  · filter_upwards [hDDH d] with n hDDHn hS0
    dsimp only at hDDHn
    rw [ite_eq_left hS0] at hDDHn
    have hz : ∀ (S' : ℕ) (_ : S' = 0)
        (B : SaltedKhPrfRkAdversary (q n) (Salt n) (X n) (G n) (State n) S')
        (_ : ∀ (O : BitFixingOracle (Salt n × X n) (G n) 0) (σ : BitString S'),
          (Game.advantage (saltedKhPrfDDHRealGame (q := q n) (g n) (m n) O
            (rkToSingle (B.online σ)))
            (saltedKhPrfDDHRandGame (q := q n) (g n) (m n) O
            (rkToSingle (B.online σ))) : ℝ) ≤ (eps_ddh d n : ℝ)),
        (Game.advantage (saltedKhPrfRkRealGame (m n) B)
          (saltedKhPrfRkIdealGame (m n) B) : ℝ) ≤
          (1 : ℝ) * (((q n : ℝ) / ((q n - 1 : ℕ) : ℝ)) * (eps_ddh d n : ℝ)) := by
      rintro _ rfl B hB
      simpa only [one_mul] using
        airom_saltedKhPrfRk_zero_le_of_ddh_le (hg n) B (hB ⟨∅, le_rfl, fun _ => 0⟩ Fin.elim0)
    simpa only [Nat.cast_one] using hz (S n) hS0 (A n) hDDHn
  · filter_upwards [hA, hDDH d] with n hAn hDDHn hSn
    dsimp only at hDDHn
    rw [ite_eq_right hSn] at hDDHn
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.cast_one, one_mul] using airom_saltedKhPrfRk_le_of_ddh_le (hg n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hDDHn

/-- Intermediate reduction step (`#25914`): sharp asymptotic `Negligible` lift for shared-salt
`nKeys`-key `saltedKhPrfMk`. -/
public theorem negligible_airom_saltedKhPrfMk_of_ddh_le {S m T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0}
    (hK : PolynomiallyBounded nKeys) (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hDDH_negl : ∀ d, Negligible (eps_ddh d))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : ZMod (q n) => k • g n)
    (A : ∀ n, SaltedKhPrfMkAdversary (nKeys n) (Salt n) (X n) (G n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hDDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := if S n = 0 then 0 else
        (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1)
      ∀ (O : BitFixingOracle (Salt n × X n) (G n) P) (σ : BitString (S n))
        (j : Fin (nKeys n)) (k : Fin (nKeys n) → ZMod (q n)) (f : Fin (nKeys n) → X n → G n),
        (Game.advantage
          (saltedKhPrfDDHRealGame (q := q n) (g n) (m n) O
            (mkToSingle (m n) j.val k f ((A n).online σ)))
          (saltedKhPrfDDHRandGame (q := q n) (g n) (m n) O
            (mkToSingle (m n) j.val k f ((A n).online σ))) : ℝ) ≤ (eps_ddh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedKhPrfMkRealGame (q := q n) (m n) (A n))
        (saltedKhPrfMkIdealGame (q := q n) (m n) (A n)) := by
  refine negligible_airom_balanced_ddh (q := q) (Salt := Salt) hK hm hT hSaltS hDDH_negl _
    (fun d => ?_) (fun d => ?_)
  · filter_upwards [hDDH d] with n hDDHn hS0
    dsimp only at hDDHn
    rw [ite_eq_left hS0] at hDDHn
    have hz : ∀ (S' : ℕ) (_ : S' = 0)
        (B : SaltedKhPrfMkAdversary (nKeys n) (Salt n) (X n) (G n) (State n) S')
        (_ : ∀ (O : BitFixingOracle (Salt n × X n) (G n) 0) (σ : BitString S')
          (j : Fin (nKeys n)) (k : Fin (nKeys n) → ZMod (q n)) (f : Fin (nKeys n) → X n → G n),
          (Game.advantage (saltedKhPrfDDHRealGame (q := q n) (g n) (m n) O
            (mkToSingle (m n) j.val k f (B.online σ)))
            (saltedKhPrfDDHRandGame (q := q n) (g n) (m n) O
            (mkToSingle (m n) j.val k f (B.online σ))) : ℝ) ≤ (eps_ddh d n : ℝ)),
        (Game.advantage (saltedKhPrfMkRealGame (q := q n) (m n) B)
          (saltedKhPrfMkIdealGame (q := q n) (m n) B) : ℝ) ≤
          (nKeys n : ℝ) * (((q n : ℝ) / ((q n - 1 : ℕ) : ℝ)) * (eps_ddh d n : ℝ)) := by
      rintro _ rfl B hB
      exact airom_saltedKhPrfMk_zero_le_of_ddh_le (hg n) B (hB ⟨∅, le_rfl, fun _ => 0⟩ Fin.elim0)
    simpa only [Nat.cast_one] using hz (S n) hS0 (A n) hDDHn
  · filter_upwards [hA, hDDH d] with n hAn hDDHn hSn
    dsimp only at hDDHn
    rw [ite_eq_right hSn] at hDDHn
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + m n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    exact airom_saltedKhPrfMk_le_of_ddh_le (hg n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hDDHn

/-- Intermediate reduction step (`#25914`): sharp asymptotic `Negligible` lift for hashed-output
`saltedKhPrfHashed` conditioned on `saltedKhPrfCDHGame`. -/
public theorem negligible_airom_saltedKhPrfHashed_of_cdh_le [∀ n, DecidableEq (G n)]
    {S m T : ℕ → ℕ} {eps_cdh : ℕ → ℕ → ℝ≥0}
    (hm : PolynomiallyBounded m) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G n))
    (hCDH_negl : ∀ d, Negligible (eps_cdh d))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : ZMod (q n) => k • g n)
    (A : ∀ n, SaltedKhPrfHashedAdversary (Salt n) (X n) (G n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P : ℕ := if S n = 0 then 0 else
        (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + 2 * m n + 1)
      ∀ (O : BitFixingOracle (SaltedKhPrfHashedDomain (Salt n) (X n) (G n)) (G n) P)
        (σ : BitString (S n)),
        (Game.succProbability (saltedKhPrfCDHGame (q := q n) (g n) (m n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_cdh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedKhPrfHashedRealGame (q := q n) (m n) (A n))
        (saltedKhPrfHashedIdealGame (m n) (A n)) := by
  let polyR : ℕ → ℕ := fun n => (m n + 1) * T n
  have hpolyR : PolynomiallyBounded polyR := by fun_prop
  let ε : ℕ → ℕ → ℝ≥0 := fun d n =>
    ((polyR n + 1 : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) + (polyR n : ℝ≥0) * eps_cdh d n
  have hε : ∀ d, Negligible (ε d) := fun d => by
    have hinv : Negligible fun n => ((polyR n + 1 : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) := by
      have hle : ∀ᶠ n in Filter.atTop,
          ((polyR n + 1 : ℕ) : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) ≤
          ((polyR n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        filter_upwards [hG] with n hGn
        exact div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hGn)
      negligible eventually hle
    exact hinv.add ((hCDH_negl d).polynomiallyBounded_mul hpolyR)
  refine negligible_of_airom_poly
    (T_exp := fun n => (m n + 1) * T n + 2 * m n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := ε) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSaltS hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCDH d] with n hAn hCDHn hS0
    dsimp only at hCDHn
    rw [ite_eq_left hS0] at hCDHn
    have hz : ∀ (S' : ℕ) (_ : S' = 0)
        (B : SaltedKhPrfHashedAdversary (Salt n) (X n) (G n) (State n) S')
        (_ : B.IsQueryBounded (T n))
        (_ : ∀ (O : BitFixingOracle (SaltedKhPrfHashedDomain (Salt n) (X n) (G n)) (G n) 0)
          (σ : BitString S'),
          (Game.succProbability (saltedKhPrfCDHGame (q := q n) (g n) (m n) (T n) O
            (B.online σ)) : ℝ) ≤ (eps_cdh d n : ℝ)),
        (Game.advantage (saltedKhPrfHashedRealGame (q := q n) (m n) B)
          (saltedKhPrfHashedIdealGame (m n) B) : ℝ) ≤ (ε d n : ℝ) := by
      rintro _ rfl B hBq hB
      simpa only [ε, polyR, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
        using airom_saltedKhPrfHashed_zero_le_of_cdh_le (hg n) B hBq
          (hB ⟨∅, le_rfl, fun _ => 0⟩ Fin.elim0)
    simpa only [NNReal.coe_one, one_mul] using hz (S n) hS0 (A n) hAn hCDHn
  · filter_upwards [hA, hCDH d] with n hAn hCDHn hSpos
    have hSn : S n ≠ 0 := by omega
    dsimp only at hCDHn
    rw [ite_eq_right hSn] at hCDHn
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + 2 * m n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    have hbd := airom_saltedKhPrfHashed_le_of_cdh_le (hg n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hCDHn
    have h4 := airom_slack_term_le (S n) (n + 1) ((m n + 1) * T n + 2 * m n)
      ((m n + 1) * T n + 2 * m n + 1)
      ((n + 1) ^ (d + 1) * (S n + n + 1) * ((m n + 1) * T n + 2 * m n + 1)) (Nat.le_succ _)
    simp only [NNReal.coe_one, one_mul, ε, polyR] at hbd ⊢
    push_cast at hbd h4 ⊢
    linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  simp [smul_eq_mul]

private theorem ddh_adv_const_true {q m P : ℕ} {Salt X G : Type}
    [Fact q.Prime] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (x0 : X) (O : BitFixingOracle (Salt × X) G P) :
    let B : SaltedKhPrfOnline Salt X G Unit :=
      fun (a, _) => ProbOracleComp.query (a, x0) >>= fun _ => pure (.guess true)
    (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O B)
      (saltedKhPrfDDHRandGame (q := q) g m O B) : ℝ) = 0 := by
  intro B
  have hloop (a : Salt) (f : X → G) (H : Salt × X → G) :
      ProbComp.eval ((saltedKhPrfTableLoop a f B m none).run fun p => pure (H p)) =
        PMF.pure true := by
    cases m <;> simp [saltedKhPrfTableLoop, B, run_query, ProbComp.eval_pure]
  have hre (α β γ : ZMod q) :
      saltedKhPrfDDHEval (q := q) g (α • g) (β • g) (γ • g) m O B = PMF.pure true := by
    simp only [saltedKhPrfDDHEval, hloop, PMF.bind_const]
  simp only [saltedKhPrfDDHRealGame, saltedKhPrfDDHRandGame, hre, PMF.bind_const,
    Game.advantage_self, NNReal.coe_zero]

/-- Closed `T = 1` concrete `AI-ROM` witness for single-key `saltedKhPrf` over `ZMod 17`. -/
private example :
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let A : SaltedKhPrfAdversary (BitString 16) Bool (ZMod 17) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ (a, _) => ProbOracleComp.query (a, false) >>= fun _ => pure (.guess true) }
    (Game.advantage (saltedKhPrfRealGame (q := 17) 1 A) (saltedKhPrfIdealGame 1 A) : ℝ) <
      1 / 4 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro A
  have h := airom_saltedKhPrf_le_of_ddh_le (q := 17) (S := 4) (m := 1) (T := 1) (P := 512)
    (slack := 5) (eps_ddh := 0) (bijective_smul_one_zmod 17) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ (a, _) =>
      ((IsQueryBounded.query (a, false)).bind fun _ => .pure _ 0).mono (by omega))
    (by norm_num) (by norm_num) fun O _ => (ddh_adv_const_true (1 : ZMod 17) false O).le
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  rw [hSalt, h2pow] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness on prime-order `ZMod (p n)`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 3 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 3 (2 ^ n)))).2⟩
    let A (n : ℕ) : SaltedKhPrfAdversary (BitString n) Bool (ZMod (p n)) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ (a, _) => ProbOracleComp.query (a, false) >>= fun _ => pure (.guess true) }
    Negligible fun n =>
      Game.advantage (saltedKhPrfRealGame (q := p n) n (A n)) (saltedKhPrfIdealGame n (A n)) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 3 (2 ^ n)))).2⟩
  have hSaltS : Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  refine negligible_airom_saltedKhPrf_of_ddh_le (q := p) (eps_ddh := fun _ _ => 0)
    PolynomiallyBounded.id (PolynomiallyBounded.const 1) hSaltS (fun _ => by simp)
    (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n)) A
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ (a, _) =>
      ((IsQueryBounded.query (a, false)).bind fun _ => .pure _ 0).mono (by omega))
    fun _ => .of_forall fun n O _ => (ddh_adv_const_true (1 : ZMod (p n)) false O).le

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
