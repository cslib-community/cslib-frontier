/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Security
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Security Lifts for Salted Tag-Puncturable PKE

Lifts the concrete `(S, T)`-`AI-ROM` reduction steps of
`CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Security` to sharp `Filter.Eventually`
`Negligible` bounds at the single balanced bit-fixing budget
`punPKEBudget S T q n = ((S n + (n + 1)) * (2 * T n + 1)) * Nat.sqrt (q n)`.

**Scope disclosure (intermediate reduction steps, cf. #25914):** Both theorems below are
intermediate reduction steps, not standalone computational security theorems. Their `hCdhBound`
hypothesis directly bounds the proof-built query-extraction game `saltedPunPKEExtractCDHExp` for a
computationally unbounded `AIROMAdversary` without an adversary efficiency class or reduction
efficiency certificate. For `T n >= 1`, `hCdhBound` requires `punPKEBudget S T q n < q n`
(which holds eventually whenever `S` and `T` are polynomially bounded and `2 ^ n <= q n`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.punPKEBudget`: single balanced bit-fixing budget
  `((S n + (n + 1)) * (2 * T n + 1)) * Nat.sqrt (q n)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.negligible_airom_saltedPunPKERealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.negligible_airom_saltedPunPKELR_of_cdh_le`: sharp
  `Filter.Eventually` `Negligible` lifts at `punPKEBudget`.
-/

namespace Cslib.Crypto.AIROM.SaltedPuncturablePKE

open Cslib.Probability
open scoped NNReal

/-- Single balanced bit-fixing budget `P* n = ((S n + (n + 1)) * (2 * T n + 1)) * Nat.sqrt (q n)`
used by the asymptotic `AI-ROM` `Negligible` lifts. When `S` and `T` are polynomially bounded and
`2 ^ n <= q n`, `punPKEBudget S T q n < q n` eventually. -/
@[expose] public def punPKEBudget (S T q : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((S n + (n + 1)) * (2 * T n + 1)) * Nat.sqrt (q n)

private theorem negligible_inv_sqrt_two_pow :
    Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ (n / 2)) := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  have hpow : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by negligible
  have hev := negligible_iff_eventually_le_inv_pow.mp hpow (2 * k + 1)
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hn2
  have h2le : (2 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn2
  have h2n : (2 : ℝ≥0) ^ n ≤ (2 : ℝ≥0) * ((2 : ℝ≥0) ^ (n / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hnk : (n : ℝ≥0) ^ (2 * k) * 2 ≤ (n : ℝ≥0) ^ (2 * k + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left h2le zero_le
  have hmul : (n : ℝ≥0) ^ (2 * k + 1) ≤ (2 : ℝ≥0) ^ n := by
    have hp1 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    have hp2 : (0 : ℝ≥0) < (n : ℝ≥0) ^ (2 * k + 1) := by positivity
    rwa [div_le_div_iff₀ hp1 hp2, one_mul, one_mul] at hn
  have hsq : ((n : ℝ≥0) ^ k) ^ 2 ≤ ((2 : ℝ≥0) ^ (n / 2)) ^ 2 := by
    rw [← pow_mul, mul_comm k 2]
    have h1 : (n : ℝ≥0) ^ (2 * k) * 2 ≤ (2 : ℝ≥0) * ((2 : ℝ≥0) ^ (n / 2)) ^ 2 :=
      hnk.trans (hmul.trans h2n)
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using h1) (by norm_num : (0 : ℝ≥0) < 2)
  have hle : (n : ℝ≥0) ^ k ≤ (2 : ℝ≥0) ^ (n / 2) := by
    by_contra hlt; push Not at hlt
    exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : 2 ≠ 0)).not_ge hsq
  exact div_le_div_of_nonneg_left zero_le (by positivity) hle

private theorem punPKEBudget_term1_le {Salt : ℕ → Type} {S T q : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, NeZero (q n)]
    {n : ℕ} (hqn : 2 ^ n ≤ q n) :
    (punPKEBudget S T q n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) ≤
      ((2 * T n + 1 : ℕ) : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))) +
      (((2 * T n + 1) * (n + 1) : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) := by
  have hsq_le : (Nat.sqrt (q n) : ℝ) ≤ (q n : ℝ) := by exact_mod_cast Nat.sqrt_le_self (q n)
  have hSalt_ge : (1 : ℝ) ≤ (Fintype.card (Salt n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt n)
  have hq_pos : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (q n))
  have hs1 : (punPKEBudget S T q n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) ≤
      (((S n + (n + 1)) * (2 * T n + 1) : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) := by
    dsimp only [punPKEBudget]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (Nat.sqrt (q n) : ℝ) * ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) ≤
        (Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2 := by
      calc (Nat.sqrt (q n) : ℝ) * ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))
          ≤ (q n : ℝ) * ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq_le (by positivity)
        _ = (Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2 := by ring
    have hfac : (0 : ℝ) ≤ ((S n : ℝ) + ((n : ℝ) + 1)) * (2 * (T n : ℝ) + 1) := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hfac
  have hs2 : (((S n + (n + 1)) * (2 * T n + 1) : ℕ) : ℝ) /
      ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) =
      ((2 * T n + 1 : ℕ) : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ))) +
      (((2 * T n + 1) * (n + 1) : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) := by
    push_cast; ring
  have hs3 : (((2 * T n + 1) * (n + 1) : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ)) ≤
      (((2 * T n + 1) * (n + 1) : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [show (2 : ℝ) ^ n ≤ (q n : ℝ) by exact_mod_cast hqn])
  linarith

private theorem negligible_of_punPKE_bound {Salt Tag : ℕ → Type} {S T q : ℕ → ℕ}
    {eps_cdh adv : ℕ → ℝ≥0} {c : ℝ≥0}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (Tag n)] [∀ n, NeZero (q n)]
    (hT : PolynomiallyBounded T)
    (hTag : PolynomiallyBounded (fun n => Fintype.card (Tag n)))
    (hS : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hCdh : Negligible eps_cdh)
    (hb : ∀ᶠ n in Filter.atTop,
      let P : ℕ := punPKEBudget S T q n
      (adv n : ℝ) ≤
        ((P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (q n : ℝ) ^ 2) +
          (c : ℝ) * (Fintype.card (Tag n) : ℝ) * (T n : ℝ) * (eps_cdh n : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
          ((2 * T n + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  let polyT : ℕ → ℕ := fun n => 2 * T n + 1
  have hpolyT : PolynomiallyBounded polyT := ((PolynomiallyBounded.const 2).mul hT).add (.const 1)
  let polyTagT : ℕ → ℕ := fun n => Fintype.card (Tag n) * T n
  have hpolyTagT : PolynomiallyBounded polyTagT := hTag.mul hT
  have ht1 := hS.polynomiallyBounded_mul hpolyT
  have ht1b : Negligible (fun n => ((polyT n * (n + 1) : ℕ) : ℝ≥0) *
      ((1 : ℝ≥0) / (2 : ℝ≥0) ^ n)) :=
    (by negligible : Negligible fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n).polynomiallyBounded_mul
      (hpolyT.mul (PolynomiallyBounded.id.add (.const 1)))
  have ht2 : Negligible (fun n => c * ((polyTagT n : ℝ≥0) * eps_cdh n)) :=
    negligible_of_le
      ((hCdh.polynomiallyBounded_mul hpolyTagT).polynomiallyBounded_mul
        (PolynomiallyBounded.const ⌈(c : ℝ)⌉₊))
      fun n => by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_ceil (c : ℝ)) zero_le
  have ht3 := negligible_inv_sqrt_two_pow.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  have ht4 : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1) ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n =>
      div_le_div_of_nonneg_left zero_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    negligible using hle
  refine negligible_of_eventually_le ((((ht1.add ht1b).add ht2).add ht3).add ht4) ?_
  filter_upwards [hq, hb] with n hqn hbn
  dsimp only [Pi.add_apply] at hbn ⊢
  apply NNReal.coe_le_coe.mp
  push_cast
  have h1 := punPKEBudget_term1_le (Salt := Salt) (S := S) (T := T) hqn
  have hsq_ge : 2 ^ (n / 2) ≤ Nat.sqrt (q n) := Nat.le_sqrt.mpr (by
    calc 2 ^ (n / 2) * 2 ^ (n / 2) = 2 ^ (n / 2 + n / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ q n := hqn)
  have hsq_pos : (0 : ℝ) < (Nat.sqrt (q n) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hsq_ge)
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : 2 * (1 - Real.exp (-(Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((2 * T n + 1 : ℕ) : ℝ) / (punPKEBudget S T q n : ℝ)))) ≤
      2 * (1 / (2 : ℝ) ^ (n / 2)) := by
    have hlin := Real.add_one_le_exp (-(Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((2 * T n + 1 : ℕ) : ℝ) / (punPKEBudget S T q n : ℝ)))
    have hcancel : Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((2 * T n + 1 : ℕ) : ℝ) / (punPKEBudget S T q n : ℝ) =
        Real.log 2 / (Nat.sqrt (q n) : ℝ) := by
      dsimp only [punPKEBudget]; push_cast
      have hne : ((S n : ℝ) + ((n : ℝ) + 1)) * (2 * (T n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne, hsq_pos.ne']
    have hdiv := (div_le_div_of_nonneg_right hlog hsq_pos.le).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by exact_mod_cast hsq_ge : (2 : ℝ) ^ (n / 2) ≤ (Nat.sqrt (q n) : ℝ)))
    linarith
  have h4 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = 1 / (2 : ℝ) ^ (n + 1) := by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_cast
  have h2eq : (c : ℝ) * (Fintype.card (Tag n) : ℝ) * (T n : ℝ) * (eps_cdh n : ℝ) =
      (c : ℝ) * ((polyTagT n : ℝ) * (eps_cdh n : ℝ)) := by
    dsimp only [polyTagT]; push_cast; ring
  dsimp only [polyT] at h1 ⊢
  push_cast at h1 ⊢
  linarith

section Asymptotic

variable {Salt Tag G State : ℕ → Type} {q mLen S T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)] [∀ n, DecidableEq (Tag n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- Sharp asymptotic `AI-ROM` `PUN-IND$-CPA` reduction step at the single balanced budget
`punPKEBudget S T q n`. Intermediate reduction step (not a standalone computational security
theorem): `hCdhBound` directly bounds `saltedPunPKEExtractCDHExp` without an adversary efficiency
class or reduction efficiency certificate; for `T n >= 1`, `hCdhBound` requires
`punPKEBudget S T q n < q n`. -/
public theorem negligible_airom_saltedPunPKERealRand_of_cdh_le
    (hT : PolynomiallyBounded T)
    (hTag : PolynomiallyBounded (fun n => Fintype.card (Tag n)))
    (hS : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hCdh : Negligible eps_cdh)
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (A : ∀ n, SaltedPunPKEAdversary (Salt n) (Tag n) (G n) (State n) (BitString (mLen n))
      (q n) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPunPKEDomain (Salt n) (Tag n) (G n)) (BitString (mLen n))
          (punPKEBudget S T q n)) (σ : BitString (S n)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedPunPKEExtractCDHExp (q n) (g n) (T n) ((A n).online σ))) : ℝ) ≤
            (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedPunPKERealGame (q n) (g n) (A n)) (saltedPunPKERandGame (q n) (g n) (A n))) := by
  refine negligible_of_punPKE_bound (Salt := Salt) (Tag := Tag) (S := S) (T := T) (q := q)
    (c := 2) hT hTag hS hq hCdh ?_
  filter_upwards [hCdhBound] with n hcn
  have hP : 1 ≤ punPKEBudget S T q n :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.sqrt_pos.mpr (NeZero.pos (q n)))
  simpa only [NNReal.coe_ofNat] using airom_saltedPunPKERealRand_of_cdh_le (g n) (hg n) (A n)
    (hA n) hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hcn

/-- Sharp asymptotic `AI-ROM` left-vs-right `PUN-IND-CPA` reduction step at the single balanced
budget `punPKEBudget S T q n`. Intermediate reduction step (not a standalone computational security
theorem): `hCdhBound` directly bounds `saltedPunPKEExtractCDHExp` without an adversary efficiency
class or reduction efficiency certificate; for `T n >= 1`, `hCdhBound` requires
`punPKEBudget S T q n < q n`. -/
public theorem negligible_airom_saltedPunPKELR_of_cdh_le
    (hT : PolynomiallyBounded T)
    (hTag : PolynomiallyBounded (fun n => Fintype.card (Tag n)))
    (hS : Negligible (fun n => (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0))))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hCdh : Negligible eps_cdh)
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (A : ∀ n, SaltedPunPKEAdversary (Salt n) (Tag n) (G n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (q n) (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPunPKEDomain (Salt n) (Tag n) (G n)) (BitString (mLen n))
          (punPKEBudget S T q n)) (σ : BitString (S n)),
        (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedPunPKEExtractCDHExp (q n) (g n) (T n) ((A n).online σ))) : ℝ) ≤
            (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedPunPKELRGame (q n) (g n) false (A n))
      (saltedPunPKELRGame (q n) (g n) true (A n))) := by
  refine negligible_of_punPKE_bound (Salt := Salt) (Tag := Tag) (S := S) (T := T) (q := q)
    (c := 4) hT hTag hS hq hCdh ?_
  filter_upwards [hCdhBound] with n hcn
  have hP : 1 ≤ punPKEBudget S T q n :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.sqrt_pos.mpr (NeZero.pos (q n)))
  simpa only [NNReal.coe_ofNat] using airom_saltedPunPKELR_of_cdh_le (g n) (hg n) (A n)
    (hA n) hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) hcn

end Asymptotic

end Cslib.Crypto.AIROM.SaltedPuncturablePKE
