/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Arithmetic of the quasi-polynomial easy-witness argument

The numerical facts used to choose the lengths in the derandomization of
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1: the exponents of the polynomial bounds
can be fixed in advance, and the budgets of the test size and of the seed length are
polylogarithmic and computable.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.logBudget`: the logarithm of the test size.
* `Cslib.Complexity.EasyWitness.QuasiPoly.seedBudget`: the number of seed bits.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_F_exponent`: the hardness that the generator
  needs is polynomial in `log₂ |x|`, with an exponent that depends only on the protocol.
* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_seed_exponent`: the seed length is
  polylogarithmic.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- A polynomially bounded function is at most a power of its argument at every `τ ≥ 2`. -/
private theorem exists_le_pow_of_polynomiallyBounded {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ τ : ℕ, 2 ≤ τ → f τ ≤ τ ^ e := by
  obtain ⟨C, d, h⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨C + 2 * d + 1, by omega, fun τ hτ => ?_⟩
  calc f τ ≤ C * (τ + 1) ^ d := h τ
    _ ≤ τ ^ C * (τ ^ 2) ^ d :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hτ C))
          (Nat.pow_le_pow_left (by nlinarith) d)
    _ = τ ^ (C + 2 * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ τ ^ (C + 2 * d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)

/-- **The hardness bound is polynomial in the root.** For `W = (τ + 1) ^ k + 1`, the bound
`cG + cG (τ + K₁ W ^ K₂ + W ^ kM + 2) + 4` is at most `τ ^ e` for a fixed exponent `e ≥ 1`
and all `τ ≥ 2`. -/
theorem exists_F_exponent (cG K₁ K₂ kM k : ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ τ : ℕ, 2 ≤ τ →
      cG + cG * (τ + K₁ * ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ kM + 2) + 4 ≤ τ ^ e :=
  exists_le_pow_of_polynomiallyBounded (f := fun τ =>
    cG + cG * (τ + K₁ * ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ kM + 2) + 4) (by fun_prop)

/-- **The seed length is polynomial in `u`.** If the tables have inputs of at most `u ^ B` bits,
the test has at most `2 ^ (K₁ u ^ K₂)` gates and there are at most `2 ^ u ^ kM` coins, then the
seed length of the generator is at most `u ^ e` for a fixed exponent `e` and all `u ≥ 2`. -/
theorem exists_seed_exponent (c₀ B K₁ K₂ kM : ℕ)
    (hsl : ∀ n S m : ℕ, tableSeedLength n S m ≤ c₀ * (n + Nat.log 2 (n + S + m + 1) + 1) ^ 2) :
    ∃ e : ℕ, ∀ u : ℕ, 2 ≤ u → ∀ b ℓ' m : ℕ, b ≤ u ^ B → ℓ' ≤ K₁ * u ^ K₂ →
      m ≤ 2 ^ u ^ kM → tableSeedLength b (2 ^ ℓ') m ≤ u ^ e := by
  obtain ⟨E, -, hE⟩ := exists_le_pow_of_polynomiallyBounded
    (f := fun u => c₀ * (u ^ B + (u ^ B + K₁ * u ^ K₂ + u ^ kM + 2) + 1) ^ 2) (by fun_prop)
  refine ⟨E, fun u hu b ℓ' m hb hl hm => ?_⟩
  have hbT : b < 2 ^ (b + ℓ' + u ^ kM) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlT : 2 ^ ℓ' ≤ 2 ^ (b + ℓ' + u ^ kM) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmT : m ≤ 2 ^ (b + ℓ' + u ^ kM) :=
    hm.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1T : 1 ≤ 2 ^ (b + ℓ' + u ^ kM) := Nat.one_le_two_pow
  have hsum : b + 2 ^ ℓ' + m + 1 ≤ 2 ^ (b + ℓ' + u ^ kM + 2) := by
    have h4 : 2 ^ (b + ℓ' + u ^ kM + 2) = 4 * 2 ^ (b + ℓ' + u ^ kM) := by
      rw [pow_add]
      ring
    omega
  have hlog : Nat.log 2 (b + 2 ^ ℓ' + m + 1) ≤ b + ℓ' + u ^ kM + 2 :=
    (Nat.log_mono_right hsum).trans (Nat.log_pow (by norm_num) _).le
  have h2 : tableSeedLength b (2 ^ ℓ') m ≤ c₀ * (b + (b + ℓ' + u ^ kM + 2) + 1) ^ 2 :=
    (hsl b (2 ^ ℓ') m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  refine h2.trans (le_trans ?_ (hE u hu))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- The logarithm `K₁ (log₂ n + 1) ^ K₂` of the size of the tests that the generator fools. -/
def logBudget (K₁ K₂ n : ℕ) : ℕ := K₁ * (Nat.log 2 n + 1) ^ K₂

/-- The number of seed bits that are enumerated, `K₁ + 1 + (log₂ n + 1) ^ e`. -/
def seedBudget (K₁ e n : ℕ) : ℕ := K₁ + 1 + (Nat.log 2 n + 1) ^ e

/-- The test budget is computable in unary in polynomial time. -/
theorem computableInPolyTime_logBudget (K₁ K₂ : ℕ) :
    ComputableInPolyTime (logBudget K₁ K₂) encUnary encUnary := by
  have hlog := ComputableInPolyTime.unary_log_two
  unfold logBudget
  fun_prop

/-- The seed budget is computable in unary in polynomial time. -/
theorem computableInPolyTime_seedBudget (K₁ e : ℕ) :
    ComputableInPolyTime (seedBudget K₁ e) encUnary encUnary := by
  have hlog := ComputableInPolyTime.unary_log_two
  unfold seedBudget
  fun_prop

/-- The seed budget dominates the test budget. -/
theorem logBudget_le_seedBudget {K₁ K₂ e : ℕ} (he : K₂ + K₁ ≤ e) (n : ℕ) :
    logBudget K₁ K₂ n ≤ seedBudget K₁ e n := by
  unfold logBudget seedBudget
  rcases Nat.lt_or_ge (Nat.log 2 n + 1) 2 with hu | hu
  · have h0 : Nat.log 2 n = 0 := by omega
    rw [h0]
    simp
    omega
  · have h1 : K₁ * (Nat.log 2 n + 1) ^ K₂ ≤ (Nat.log 2 n + 1) ^ (K₂ + K₁) :=
      Nat.mul_pow_le_pow_of_add_le hu (by omega)
    have h2 : (Nat.log 2 n + 1) ^ (K₂ + K₁) ≤ (Nat.log 2 n + 1) ^ e :=
      Nat.pow_le_pow_right (by omega) he
    omega

/-- A power of `log₂ n + 1` of exponent at most `e` is below the seed budget. -/
theorem pow_le_seedBudget (K₁ n : ℕ) {e' e : ℕ} (h : e' ≤ e) :
    (Nat.log 2 n + 1) ^ e' ≤ seedBudget K₁ e n := by
  have := Nat.pow_le_pow_right (by omega : 0 < Nat.log 2 n + 1) h
  unfold seedBudget
  omega

/-- The seed budget is polylogarithmic. -/
theorem seedBudget_le (K₁ e n : ℕ) : seedBudget K₁ e n ≤ (K₁ + 2) * (Nat.log 2 n + 1) ^ e := by
  unfold seedBudget
  have h1 : 1 ≤ (Nat.log 2 n + 1) ^ e := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left K₁ h1]

/-- The number of coins is below `2 ^` the seed budget. -/
theorem coinLen_le_two_pow_seedBudget (M : QPMA) {K₁ e : ℕ} (he : M.k ≤ e) (n : ℕ) :
    M.coinLen n ≤ 2 ^ seedBudget K₁ e n :=
  ((Nat.le_add_left _ _).trans (M.len_le n)).trans
    (Nat.pow_le_pow_right (by norm_num) (pow_le_seedBudget K₁ n he))

/-- **The hardness threshold is below `2 ^ E`.** If a table has at most `2 ^ a₁` bits, the test
size is at most `2 ^ a₂`, there are at most `2 ^ a₃` coins, and `a₁ + a₂ + a₃ + 2 ≤ Ex`,
`cG + cG Ex + 4 ≤ E`, then `cG (b + 2 ^ ℓ' + m + 1) ^ cG + 2 ≤ 2 ^ E`. -/
theorem hardness_le_two_pow {cG b ℓ' m a₁ a₂ a₃ Ex E : ℕ} (hb : b ≤ 2 ^ a₁) (hl : ℓ' ≤ a₂)
    (hm : m ≤ 2 ^ a₃) (hEx : a₁ + a₂ + a₃ + 2 ≤ Ex) (hE : cG + cG * Ex + 4 ≤ E) :
    cG * (b + 2 ^ ℓ' + m + 1) ^ cG + 2 ≤ 2 ^ E := by
  have h1 : b ≤ 2 ^ (a₁ + a₂ + a₃) := hb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ ℓ' ≤ 2 ^ (a₁ + a₂ + a₃) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : m ≤ 2 ^ (a₁ + a₂ + a₃) := hm.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 1 ≤ 2 ^ (a₁ + a₂ + a₃) := Nat.one_le_two_pow
  have h5 : b + 2 ^ ℓ' + m + 1 ≤ 2 ^ Ex := by
    calc b + 2 ^ ℓ' + m + 1 ≤ 2 ^ (a₁ + a₂ + a₃ + 2) := by
          rw [pow_add]
          norm_num
          omega
      _ ≤ 2 ^ Ex := Nat.pow_le_pow_right (by norm_num) hEx
  have h6 : (b + 2 ^ ℓ' + m + 1) ^ cG ≤ 2 ^ (Ex * cG) := by
    calc (b + 2 ^ ℓ' + m + 1) ^ cG ≤ (2 ^ Ex) ^ cG := Nat.pow_le_pow_left h5 cG
      _ = 2 ^ (Ex * cG) := by rw [← pow_mul]
  have h7 : cG * (b + 2 ^ ℓ' + m + 1) ^ cG ≤ 2 ^ (cG + Ex * cG) := by
    calc cG * (b + 2 ^ ℓ' + m + 1) ^ cG ≤ 2 ^ cG * 2 ^ (Ex * cG) :=
          Nat.mul_le_mul (Nat.lt_two_pow_self).le h6
      _ = 2 ^ (cG + Ex * cG) := (pow_add _ _ _).symm
  have h8 : 1 ≤ 2 ^ (cG + Ex * cG) := Nat.one_le_two_pow
  have h9 : 2 ^ (cG + Ex * cG + 2) = 4 * 2 ^ (cG + Ex * cG) := by rw [pow_add]; ring
  calc cG * (b + 2 ^ ℓ' + m + 1) ^ cG + 2 ≤ 2 ^ (cG + Ex * cG + 2) := by omega
    _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end Cslib.Complexity.EasyWitness.QuasiPoly
