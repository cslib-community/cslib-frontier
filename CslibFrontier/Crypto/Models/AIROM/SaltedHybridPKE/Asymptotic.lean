/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Security of Salted Hybrid KEM-DEM PKE

This module lifts the concrete `(S, T)`-`AI-ROM` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security` to asymptotic `Negligible` security
theorems for `IND$-CPA` and left-vs-right `IND-CPA`.

For each target inverse-polynomial exponent `d : Nat` in `negligible_iff_eventually_le_inv_pow`, the
presampling budget family is `P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`, which
stays polynomially bounded whenever `S` and `T` are polynomially bounded. No exponential bit-fixing
budget is ever demanded of the one-wayness assumption.

## Main results

* `Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKERealRand`: asymptotic `IND$-CPA` security.
* `Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKELR`: asymptotic left-vs-right `IND-CPA`
  security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

private theorem exists_max_bfrom_advice {D R : Type} [Finite D] [Finite R] [Nonempty R]
    {S P : ℕ} (score : BitFixingOracle D R P → BitString S → ℝ≥0) :
    ∃ (O : BitFixingOracle D R P) (σ : BitString S),
      ∀ (O' : BitFixingOracle D R P) (σ' : BitString S), score O' σ' ≤ score O σ := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Finite (BitFixingOracle D R P) :=
    Finite.of_injective
      (fun O : BitFixingOracle D R P =>
        (⟨(O.fixed, O.vals), O.card_le⟩ : {p : Finset D × (D → R) // p.1.card ≤ P}))
      fun O₁ O₂ h => by
        cases O₁
        cases O₂
        have hv := congrArg Subtype.val h
        simp only [Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        rfl
  let _ : Fintype (BitFixingOracle D R P) := Fintype.ofFinite _
  let _ : Nonempty (BitFixingOracle D R P) :=
    ⟨⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩⟩
  let _ : Nonempty (BitString S) := ⟨fun _ => false⟩
  obtain ⟨⟨O, σ⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ :
    Finset (BitFixingOracle D R P × BitString S)) (fun p => score p.1 p.2) Finset.univ_nonempty
  exact ⟨O, σ, fun O' σ' => hmax (O', σ') (Finset.mem_univ _)⟩

private theorem eventually_poly_budget_salt_le {Salt : ℕ → Type}
    [∀ n, Fintype (Salt n)] {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (d : ℕ) :
    let P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
    ∀ᶠ n in Filter.atTop,
      (P_d n : ℝ) / (Fintype.card (Salt n) : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  intro P_d
  let mult : ℕ → ℕ := fun n => 4 * (n + 1) ^ (d + 2) * (2 * T n + 2)
  have hmult : PolynomiallyBounded mult := by fun_prop
  have hneg : Negligible (fun n =>
      (mult n : ℝ≥0) * (((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))) :=
    hSalt.polynomiallyBounded_mul hmult
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg d] with n hn
  have hnat : 4 * P_d n ≤ mult n * (S n + 1) := by
    have h1 : S n + n + 1 ≤ (n + 1) * (S n + 1) := by nlinarith
    calc 4 * P_d n
        = 4 * (n + 1) ^ (d + 1) * (2 * T n + 2) * (S n + n + 1) := by
            dsimp only [P_d]
            ring
      _ ≤ 4 * (n + 1) ^ (d + 1) * (2 * T n + 2) * ((n + 1) * (S n + 1)) :=
            Nat.mul_le_mul_left _ h1
      _ = mult n * (S n + 1) := by
            dsimp only [mult]
            ring
  have h1 : (4 : ℝ) * ((P_d n : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
      (mult n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
    rw [show (4 : ℝ) * ((P_d n : ℝ) / (Fintype.card (Salt n) : ℝ)) =
        ((4 * P_d n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) by
      push_cast
      ring,
      mul_div_assoc']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
  have h2 : (mult n : ℝ) * (((S n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
      1 / (n : ℝ) ^ d := by exact_mod_cast hn
  have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 := by ring
  linarith

private theorem eventually_presample_term_le {S T : ℕ → ℕ} (d : ℕ) :
    let P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
    ∀ᶠ n in Filter.atTop,
      2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 : ℕ) : ℝ) /
        (P_d n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  intro P_d
  filter_upwards [Filter.eventually_ge_atTop 7] with n hn
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hSpos : (0 : ℝ) < (S n : ℝ) + ((n + 1 : ℕ) : ℝ) := by positivity
  have hTpos : (0 : ℝ) < ((2 * T n + 2 : ℕ) : ℝ) := by positivity
  have hPeq : (P_d n : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (d + 1) *
      ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 : ℕ) : ℝ) := by
    dsimp only [P_d]
    push_cast
    ring
  rw [hPeq, show 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((2 * T n + 2 : ℕ) : ℝ) /
      (((n + 1 : ℕ) : ℝ) ^ (d + 1) * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((2 * T n + 2 : ℕ) : ℝ)) =
      2 * Real.log 2 / ((n + 1 : ℕ) : ℝ) ^ (d + 1) by
    field_simp [hSpos.ne', hTpos.ne', (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)).ne']]
  refine ((div_le_div_of_nonneg_right (by linarith) (by positivity)) : _ ≤
      2 / ((n + 1 : ℕ) : ℝ) ^ (d + 1)).trans ?_
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn_le : (n : ℝ) ^ d ≤ ((n + 1 : ℕ) : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by
      push_cast
      linarith) d
  have h8 : (8 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ n + 1)
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d]

private theorem eventually_slack_term_le (d : ℕ) :
    ∀ᶠ n in Filter.atTop, (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  have hneg : Negligible (fun n => (4 : ℝ≥0) * ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    (negligible_of_le negligible_inv_two_pow fun n => by
      rw [pow_succ]
      exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)
        (le_mul_of_one_le_right zero_le (by norm_num))
    ).polynomiallyBounded_mul (PolynomiallyBounded.const 4)
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg d] with n hn
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have h2 : (4 : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / (n : ℝ) ^ d := by exact_mod_cast hn
  have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 := by ring
  linarith

private theorem eventually_mul_owf_le {T : ℕ → ℕ} {c : ℕ} {ε : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T) (hε : Negligible ε) (d : ℕ) :
    ∀ᶠ n in Filter.atTop, (c * T n : ℝ) * (ε n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  have hneg : Negligible (fun n => ((4 * c * T n : ℕ) : ℝ≥0) * ε n) :=
    hε.polynomiallyBounded_mul (by fun_prop)
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg d] with n hn
  have h2 : (((4 * c * T n : ℕ) : ℝ≥0) * ε n : ℝ) ≤ 1 / (n : ℝ) ^ d := by exact_mod_cast hn
  push_cast at h2
  have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 := by ring
  linarith

private theorem negligible_max_of_owf_hyp {Salt PK X : ℕ → Type} {mLen S P : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    (pkGen : ∀ n, ProbComp (PK n)) (fwd : ∀ n, PK n → X n → X n)
    (inv : ∀ n, BitString (S n) → Salt n × PK n × X n →
      ProbOracleComp (fun _ : SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n) =>
        BitString (mLen n)) (X n))
    (hOWF : ∀ (Q : ℕ → ℕ), PolynomiallyBounded Q →
      ∀ (O : ∀ n, BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
          (BitString (mLen n)) (Q n)) (σ : ∀ n, BitString (S n)),
        Negligible (fun n => Game.succProbability
          (bfromGame (O n) (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n (σ n)))))
    (hP : PolynomiallyBounded P) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ n (O : BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
          (BitString (mLen n)) (P n)) (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n σ)) ≤ ε n := by
  have hmax n := exists_max_bfrom_advice
    (D := SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n)) (R := BitString (mLen n))
    (fun (O : BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
        (BitString (mLen n)) (P n)) (σ : BitString (S n)) =>
      Game.succProbability (bfromGame O (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n σ)))
  let O_star n := (hmax n).choose
  let σ_star n := (hmax n).choose_spec.choose
  exact ⟨fun n => Game.succProbability
      (bfromGame (O_star n) (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n (σ_star n))),
    hOWF P hP O_star σ_star,
    fun n O σ => (hmax n).choose_spec.choose_spec O σ⟩

private theorem negligible_of_four_terms {adv : ℕ → ℝ≥0}
    (h : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      (adv n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d +
        (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d) :
    Negligible adv :=
  negligible_iff_eventually_le_inv_pow.mpr fun d => (h d).mono fun n hn => by
    apply NNReal.coe_le_coe.mp
    push_cast
    have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d +
        (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d = 1 / (n : ℝ) ^ d := by ring
    linarith

end Helpers

section Asymptotic

variable {Salt PK X State : ℕ → Type} {mLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]

/-- **Asymptotic `AI-ROM` `IND$-CPA` Security.** Uses polynomial-factor presampling budgets
`P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)` via
`negligible_iff_eventually_le_inv_pow`. -/
public theorem negligible_airom_saltedHybridPKERealRand
    (pkGen : ∀ n, ProbComp (PK n)) (fwd : ∀ n, PK n → X n → X n)
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (A : ∀ n, SaltedHybridAdversary (Salt n) (PK n) (X n) (State n)
      (BitString (mLen n)) Bool (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    ∃ inv : ∀ n, BitString (S n) → Salt n × PK n × X n →
        ProbOracleComp (fun _ : SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n) =>
          BitString (mLen n)) (X n),
      (∀ n σ c, (inv n σ c).IsQueryBounded (2 * T n)) ∧
      ((∀ (Q : ℕ → ℕ), PolynomiallyBounded Q →
          ∀ (O : ∀ n, BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
              (BitString (mLen n)) (Q n)) (σ : ∀ n, BitString (S n)),
            Negligible (fun n => Game.succProbability
              (bfromGame (O n) (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n (σ n))))) →
        Negligible (fun n =>
          Game.advantage (saltedHybridPKERealGame (pkGen n) (fwd n) (A n))
            (saltedHybridPKERandGame (pkGen n) (fwd n) (A n)))) := by
  have hconc n := airom_saltedHybridPKERealRand_le (pkGen n) (fwd n) (A n) (hA n)
  refine ⟨fun n => (hconc n).choose, fun n => (hconc n).choose_spec.1, fun hOWF => ?_⟩
  refine negligible_of_four_terms fun d => ?_
  let P_d : ℕ → ℕ := fun n => (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
  have hPd : PolynomiallyBounded P_d := by fun_prop
  obtain ⟨ε, hε_neg, hε_le⟩ := negligible_max_of_owf_hyp pkGen fwd
    (fun n => (hconc n).choose) hOWF hPd
  filter_upwards [eventually_poly_budget_salt_le hT hSalt d,
    eventually_mul_owf_le (c := 2) hT hε_neg d,
    eventually_presample_term_le (S := S) (T := T) d,
    eventually_slack_term_le d] with n h1 h2 h3 h4
  have hP_pos : 1 ≤ P_d n := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
    (by omega)) (by omega)
  have hb := (hconc n).choose_spec.2 (P_d n) hP_pos ((n + 1 : ℕ) : ℝ) (by positivity) (ε n : ℝ)
    fun O σ => by exact_mod_cast hε_le n O σ
  linarith

/-- **Asymptotic `AI-ROM` Left-vs-Right `IND-CPA` Security.** Uses polynomial-factor presampling
budgets `P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`. -/
public theorem negligible_airom_saltedHybridPKELR
    (pkGen : ∀ n, ProbComp (PK n)) (fwd : ∀ n, PK n → X n → X n)
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => ((S n + 1 : ℕ) : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (A : ∀ n, SaltedHybridAdversary (Salt n) (PK n) (X n) (State n)
      (BitString (mLen n) × BitString (mLen n)) Bool (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    ∃ inv : ∀ n, BitString (S n) → Salt n × PK n × X n →
        ProbOracleComp (fun _ : SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n) =>
          BitString (mLen n)) (X n),
      (∀ n σ c, (inv n σ c).IsQueryBounded (2 * T n)) ∧
      ((∀ (Q : ℕ → ℕ), PolynomiallyBounded Q →
          ∀ (O : ∀ n, BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
              (BitString (mLen n)) (Q n)) (σ : ∀ n, BitString (S n)),
            Negligible (fun n => Game.succProbability
              (bfromGame (O n) (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n (σ n))))) →
        Negligible (fun n =>
          Game.advantage (saltedHybridPKELRGame (pkGen n) (fwd n) false (A n))
            (saltedHybridPKELRGame (pkGen n) (fwd n) true (A n)))) := by
  have hconc n := airom_saltedHybridPKELR_le (pkGen n) (fwd n) (A n) (hA n)
  refine ⟨fun n => (hconc n).choose, fun n => (hconc n).choose_spec.1, fun hOWF => ?_⟩
  refine negligible_of_four_terms fun d => ?_
  let P_d : ℕ → ℕ := fun n => (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
  have hPd : PolynomiallyBounded P_d := by fun_prop
  obtain ⟨ε, hε_neg, hε_le⟩ := negligible_max_of_owf_hyp pkGen fwd
    (fun n => (hconc n).choose) hOWF hPd
  filter_upwards [eventually_poly_budget_salt_le hT hSalt d,
    eventually_mul_owf_le (c := 4) hT hε_neg d,
    eventually_presample_term_le (S := S) (T := T) d,
    eventually_slack_term_le d] with n h1 h2 h3 h4
  have hP_pos : 1 ≤ P_d n := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
    (by omega)) (by omega)
  have hb := (hconc n).choose_spec.2 (P_d n) hP_pos ((n + 1 : ℕ) : ℝ) (by positivity) (ε n : ℝ)
    fun O σ => by exact_mod_cast hε_le n O σ
  linarith

end Asymptotic

end Cslib.Crypto.AIROM
