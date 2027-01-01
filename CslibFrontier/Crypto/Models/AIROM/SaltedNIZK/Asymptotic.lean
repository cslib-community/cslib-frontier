/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Fiat-Shamir NIZK: Asymptotic `AI-ROM` Soundness

Instantiating `airom_nizkSound_le` with presampling budget `P = (S + (n + 1)) * (T + 1)` and
`slack = n + 1` yields negligible adaptive soundness error under the exact sufficient hypotheses:
`T` polynomially bounded, `Negligible (S n / |Salt n|)`, and eventually `2 ^ n <= |Salt n|` and
`2 ^ n <= |Chal n|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkSound`: asymptotic `AI-ROM` soundness.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- **Asymptotic `AI-ROM` Adaptive Soundness of Salted Fiat-Shamir.** Assume unique bad
challenges at every security parameter, `T` polynomially bounded, `Negligible (S n / |Salt n|)`,
and eventually `2 ^ n <= |Salt n|` and `2 ^ n <= |Chal n|`. Then every `(S n, T n)`-`AI-ROM`
adaptive prover family has negligible soundness error. -/
public theorem negligible_airom_nizkSound {Salt Stmt Wit Com Chal Resp Rnd : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Stmt n)] [∀ n, DecidableEq (Stmt n)] [∀ n, Fintype (Com n)]
    [∀ n, DecidableEq (Com n)] [∀ n, Fintype (Chal n)] [∀ n, Nonempty (Chal n)]
    (sp : ∀ n, SigmaProtocol (Stmt n) (Wit n) (Com n) (Chal n) (Resp n) (Rnd n))
    (L : ∀ n, Set (Stmt n)) [∀ n, DecidablePred (· ∈ L n)] (bad : ∀ n, Stmt n → Com n → Chal n)
    (hbad : ∀ n, (sp n).UniqueBadChallenge (L n) (bad n)) {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hChal : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Chal n))
    (A : ∀ n, AIROMAdversary (Salt n × (Stmt n × Com n)) (Chal n) (S n) (Salt n)
      (Stmt n × Com n × Resp n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (nizkSoundGame (sp n) (L n) (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (T n + 1)
  let polyX : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 1)
  have hT1 : PolynomiallyBounded (fun n => T n + 1) := hT.add (.const 1)
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.const 2).mul hT1
  have hpolyX : PolynomiallyBounded polyX :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul hT1
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
        (polyX n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hS.polynomiallyBounded_mul hpolyS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hSalt, hChal] with n hSn hCn
  let P : ℕ := (S n + (n + 1)) * (T n + 1)
  have hP : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hb := airom_nizkSound_le (hbad n) (A n) (hA n) hP (slack := ((n + 1 : ℕ) : ℝ))
    (by positivity)
  have hratio : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) / (P : ℝ) = 1 := by
    rw [div_eq_one_iff_eq hPpos.ne']
    simp only [P]
    push_cast
    ring
  rw [mul_assoc, mul_div_assoc, hratio, mul_one, Real.exp_log two_pos, Real.rpow_neg zero_le_two,
    Real.rpow_natCast] at hb
  have hSn' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSn
  have hCn' : (2 : ℝ) ^ n ≤ (Fintype.card (Chal n) : ℝ) := by exact_mod_cast hCn
  have hPsplit : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) =
      (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
        2 * ((n + 1 : ℕ) : ℝ) * ((T n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
    simp only [P, polyS]
    push_cast
    ring
  have hrest : 2 * ((n + 1 : ℕ) : ℝ) * ((T n + 1 : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
      2 * (((T n + 1 : ℕ) : ℝ) / (Fintype.card (Chal n) : ℝ)) ≤
      (polyX n : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n +
              2 * (((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by gcongr
      _ = (polyX n : ℝ) / (2 : ℝ) ^ n := by
            dsimp only [polyX]
            push_cast
            ring
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  linarith

end Cslib.Crypto.AIROM.SaltedNIZK
