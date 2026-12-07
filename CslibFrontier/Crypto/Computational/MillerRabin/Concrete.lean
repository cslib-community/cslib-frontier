/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MillerRabin
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Nat.Size

/-!
# Concrete soundness, completeness, and liar tightness for Miller–Rabin

Concrete `Game.SuccWithin` soundness bounds, prime completeness, and strong-liar tightness lower
bounds for `millerRabinTest` (`CslibFrontier/Crypto/Computational/MillerRabin.lean`):

## Scope

* Statistical `Game.SuccWithin` soundness (`4⁻ᵗ`) over arbitrary adversary predicates `Within`,
  zero false-negative probability on primes, and matching strong-liar lower bounds via
  `constCandidate`.
* Contains no machine-size- or runtime-bounded concrete `Within` class and relies directly on
  `eval_millerRabinTest_le_quarter_pow_of_not_prime`.

## Main definitions

* `Cslib.Crypto.millerRabinFoolGame`: concrete soundness game where an adversary `A` outputs
  `x ← A n` and wins iff `!x.Prime` yet `millerRabinTest x (rounds n)` accepts.
* `Cslib.Crypto.millerRabinFalseNegativeGame`: false-negative game where `x.Prime` yet
  `millerRabinTest x (rounds n)` rejects.
* `Cslib.Crypto.constCandidate`: uniform strict-PPT deterministic selector returning a fixed `m`.

## Main results

* `Cslib.Crypto.eval_millerRabinRound_ge_two_div`,
  `Cslib.Crypto.eval_millerRabinTest_ge_two_div_pow`: for every odd `n ≥ 3`, strong liars `1` and
  `n - 1` give acceptance probability at least `(2 / n) ^ t`.
* `Cslib.Crypto.eval_millerRabinTest_nine`: exact acceptance probability `(4 ^ t)⁻¹` at the
  Rabin–Monier exception `n = 9`.
* `Cslib.Crypto.succProbability_millerRabinFalseNegativeGame_eq_zero`: `millerRabinTest` incurs `0`
  false-negative error on primes.
* `Cslib.Crypto.millerRabinFool_succWithin_quarter_pow`: `Game.SuccWithin` soundness bound
  `(4 ^ rounds n)⁻¹` for `millerRabinFoolGame rounds` over every adversary class `Within`.
* `Cslib.Crypto.isPPTOn_constCandidate`: uniform strict-PPT certificate for `constCandidate m`.
* `Cslib.Crypto.succProbability_millerRabinFoolGame_constCandidate_nine`: exact attack probability
  `(4 ^ rounds n)⁻¹` achieved by `constCandidate 9`.
* `Cslib.Crypto.le_succProbability_millerRabinFoolGame_constCandidate`: lower bound
  `((2 : ℝ≥0) / m) ^ rounds n ≤ Game.succProbability (millerRabinFoolGame rounds (constCandidate m)
  n)` for any odd composite `m ≥ 3`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.
* [M. O. Rabin, *Probabilistic algorithm for testing primality*][Rabin1980].
* [L. Monier, *Evaluation and comparison of two efficient probabilistic primality testing
  algorithms*][Monier1980].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Strong-liar lower bound for odd `n ≥ 3` and exact `n = 9` tightness -/

private theorem card_millerRabin_verifier_ge {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    2 * (2 ^ (2 * n.size) / (n - 1)) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card := by
  have hN : 0 < n - 1 := by omega
  have h2lt : n - 2 < n - 1 := by omega
  have h0ne : (0 : ℕ) ≠ n - 2 := by omega
  let S0 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = 0
  let S2 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = n - 2
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro r hr0 hr2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr0 hr2
    exact h0ne (hr0.symm.trans hr2)
  have hsub : S0 ∪ S2 ⊆ Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      Complexity.MillerRabin.verifier (n, List.ofFn r) = false := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Complexity.MillerRabin.verifier, ite_eq_right (by omega),
      ite_eq_right (Nat.odd_iff.1 hodd ▸ by decide)]
    simp only [Bool.not_eq_false']
    rw [Complexity.MillerRabin.passes_eq_true_iff hN, Nat.sub_add_cancel (by omega)]
    rcases Finset.mem_union.1 hr with hr0 | hr2
    · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr0
      rw [hr0, add_zero, Nat.cast_one]
      exact ZMod.one_isStrongLiar
    · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      rw [hr2, show 1 + (n - 2) = n - 1 by omega]
      have hneg1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg1]
      exact ZMod.neg_one_isStrongLiar hodd h3
  have hc : S0.card + S2.card ≤ (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [two_mul]
  exact (Nat.add_le_add
    (Complexity.MillerRabin.card_filter_ofBits_mod_eq_ge (k := 2 * n.size) hN hN)
    (Complexity.MillerRabin.card_filter_ofBits_mod_eq_ge (k := 2 * n.size) hN h2lt)).trans hc

/-- For every odd `n ≥ 3`, `1` and `n - 1` pass one Miller–Rabin round, so `millerRabinRound n`
passes with probability at least `2 / n`. -/
theorem eval_millerRabinRound_ge_two_div {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    (2 : ℝ≥0∞) / n ≤ ProbComp.eval (millerRabinRound n) true := by
  have hN : 0 < n - 1 := by omega
  have hcard := card_millerRabin_verifier_ge hodd h3
  have hsq : n * (n - 1) < 2 ^ (2 * n.size) := by
    have hlt : n < 2 ^ n.size := Nat.lt_size_self n
    have hle : n * n ≤ 2 ^ (2 * n.size) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul hlt.le hlt.le
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) hle
  have hq : n ≤ 2 ^ (2 * n.size) / (n - 1) := (Nat.le_div_iff_mul_le hN).mpr hsq.le
  have hmul : 2 ^ (2 * n.size) ≤ (2 ^ (2 * n.size) / (n - 1)) * n := by
    have hdiv := Nat.div_add_mod (2 ^ (2 * n.size)) (n - 1)
    have hmod := Nat.mod_lt (2 ^ (2 * n.size)) hN
    rw [mul_comm (n - 1)] at hdiv
    have hmul_n : (2 ^ (2 * n.size) / (n - 1)) * n =
        (2 ^ (2 * n.size) / (n - 1)) * (n - 1) + 2 ^ (2 * n.size) / (n - 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  rw [eval_millerRabinRound_apply, Bool.not_true,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
    mul_comm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  have hnat : 2 * 2 ^ (2 * n.size) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        Complexity.MillerRabin.verifier (n, List.ofFn r) = false).card * n :=
    calc 2 * 2 ^ (2 * n.size) ≤ 2 * ((2 ^ (2 * n.size) / (n - 1)) * n) :=
          Nat.mul_le_mul_left 2 hmul
      _ = 2 * (2 ^ (2 * n.size) / (n - 1)) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n hcard
  rw [mul_comm _ n] at hnat
  exact_mod_cast hnat

/-- For every odd `n ≥ 3` and every `t`, `millerRabinTest n t` passes with probability at least
`(2 / n) ^ t`. -/
theorem eval_millerRabinTest_ge_two_div_pow {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) (t : ℕ) :
    ((2 : ℝ≥0) / n) ^ t ≤ (ProbComp.eval (millerRabinTest n t) true).toNNReal := by
  have h1 : ((((2 : ℝ≥0) / n) ^ t : ℝ≥0) : ℝ≥0∞) ≤ ProbComp.eval (millerRabinTest n t) true := by
    rw [eval_millerRabinTest_true, ENNReal.coe_pow]
    exact pow_le_pow_left' (by
      simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        ENNReal.coe_natCast, ENNReal.coe_ofNat] using
        eval_millerRabinRound_ge_two_div hodd h3) t
  exact ENNReal.coe_le_coe.mp (h1.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm.le)

/-- Exact `n = 9` Miller–Rabin acceptance probability: `ProbComp.eval (millerRabinTest 9 t) true =
(4 ^ t)⁻¹`. -/
theorem eval_millerRabinTest_nine (t : ℕ) :
    ProbComp.eval (millerRabinTest 9 t) true = (4 ^ t)⁻¹ := by
  have hr : ProbComp.eval (millerRabinRound 9) true = 4⁻¹ := by
    rw [eval_millerRabinRound_apply, Bool.not_true]
    have hcard : (Finset.univ.filter fun r : Fin (2 * (9 : ℕ).size) → Bool =>
        Complexity.MillerRabin.verifier (9, List.ofFn r) = false).card = 64 := by
      decide
    have hsz : (9 : ℕ).size = 4 := by decide
    rw [hcard, hsz]
    calc ((64 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (2 * 4)
        = (1 * 64 : ℝ≥0∞) / (4 * 64) := by norm_num
      _ = 1 / 4 := ENNReal.mul_div_mul_right 1 4 (by norm_num) (by norm_num)
      _ = 4⁻¹ := one_div 4
  rw [eval_millerRabinTest_true, hr, ENNReal.inv_pow]

/-! ### Concrete `Game.SuccWithin` soundness, completeness, and liar attack bounds -/

/-- Miller–Rabin soundness adversary game: an adversary `A` outputs a candidate integer `x ← A n`
and wins when `!x.Prime` yet `millerRabinTest x (rounds n)` accepts `x` as prime. -/
noncomputable def millerRabinFoolGame (rounds : ℕ → ℕ) (A : ℕ → ProbComp ℕ) (n : ℕ) : Game := do
  let x ← ProbComp.eval (A n)
  let b ← ProbComp.eval (millerRabinTest x (rounds n))
  return (!x.Prime && b)

/-- Miller–Rabin false-negative error game: returns `true` when `millerRabinTest x (rounds n)`
rejects a prime `x`. -/
noncomputable def millerRabinFalseNegativeGame (rounds : ℕ → ℕ) (A : ℕ → ProbComp ℕ)
    (n : ℕ) : Game := do
  let x ← ProbComp.eval (A n)
  let b ← ProbComp.eval (millerRabinTest x (rounds n))
  return (x.Prime && !b)

/-- Primes incur zero false-negative error under `millerRabinTest`. -/
theorem succProbability_millerRabinFalseNegativeGame_eq_zero (rounds : ℕ → ℕ)
    (A : ℕ → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (millerRabinFalseNegativeGame rounds A n) = 0 := by
  have hzero : millerRabinFalseNegativeGame rounds A n = PMF.pure false := by
    rw [millerRabinFalseNegativeGame, ← PMF.bind_const (ProbComp.eval (A n)) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    by_cases hx : x.Prime
    · have h1 := eval_millerRabinTest_of_prime hx (rounds n)
      have hpure : ProbComp.eval (millerRabinTest x (rounds n)) = PMF.pure true := by
        have hsupp : (ProbComp.eval (millerRabinTest x (rounds n))).support = {true} :=
          (PMF.apply_eq_one_iff _ true).1 h1
        ext b
        cases b
        · have h0 : ProbComp.eval (millerRabinTest x (rounds n)) false = 0 :=
            (PMF.apply_eq_zero_iff _ _).2 fun hm => by
              rw [hsupp] at hm
              simp at hm
          simp [h0]
        · simp [h1]
      simp [hpure, hx]
    · simp [hx]
  rw [hzero]
  simp [Game.succProbability]

/-- **Concrete Rabin–Monier `Game.SuccWithin` soundness:** for every adversary predicate `Within`,
`millerRabinFoolGame rounds` succeeds with probability at most `(4 ^ rounds n)⁻¹`. -/
theorem millerRabinFool_succWithin_quarter_pow {Resource : Type*}
    (rounds : ℕ → ℕ) (Within : ℕ → Resource → (ℕ → ProbComp ℕ) → Prop) :
    Game.SuccWithin (millerRabinFoolGame rounds) Within (fun n _ => (4 ^ rounds n)⁻¹) := by
  intro n _ A _
  have hbound : (millerRabinFoolGame rounds A n) true ≤ ((4 ^ rounds n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [millerRabinFoolGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply]
    calc _ ≤ ∑' x : ℕ, ProbComp.eval (A n) x * ((4 ^ rounds n : ℕ) : ℝ≥0∞)⁻¹ := by
          refine tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases hx : x.Prime
          · simp [hx]
          · have heval := eval_millerRabinTest_le_quarter_pow_of_not_prime hx (rounds n)
            have hle : (∑' b : Bool, ProbComp.eval (millerRabinTest x (rounds n)) b *
                (PMF.pure ((!decide x.Prime && b))) true) ≤
                ProbComp.eval (millerRabinTest x (rounds n)) true := by
              rw [tsum_bool]
              simp [hx]
            exact hle.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using heval)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact ENNReal.coe_le_coe.mp (by
    calc (Game.succProbability (millerRabinFoolGame rounds A n) : ℝ≥0∞)
        = (millerRabinFoolGame rounds A n) true := ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)
      _ ≤ ((4 ^ rounds n : ℕ) : ℝ≥0∞)⁻¹ := hbound
      _ = (((4 ^ rounds n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_inv (by positivity)]
          simp)

/-- Deterministic constant candidate selector returning `m`. -/
def constCandidate (m : ℕ) : ℕ → ProbComp ℕ := fun _ => pure m

/-- `constCandidate m` is uniform strict PPT. -/
theorem isPPTOn_constCandidate (m : ℕ) :
    IsPPTOn encUnary encNat (constCandidate m) :=
  (ComputableInPolyTime.const m).isPPTOn.congr fun _ => by simp [constCandidate]

private theorem millerRabinFoolGame_constCandidate {rounds : ℕ → ℕ} {m : ℕ}
    (hm : ¬ m.Prime) (n : ℕ) :
    millerRabinFoolGame rounds (constCandidate m) n =
      ProbComp.eval (millerRabinTest m (rounds n)) := by
  ext b
  cases b <;> simp [millerRabinFoolGame, constCandidate, hm]

/-- **Exact `4⁻ᵗ` sharpness at `n = 9`:** `constCandidate 9` fools `millerRabinFoolGame rounds`
with probability exactly `(4 ^ rounds n)⁻¹`. -/
theorem succProbability_millerRabinFoolGame_constCandidate_nine (rounds : ℕ → ℕ) (n : ℕ) :
    Game.succProbability (millerRabinFoolGame rounds (constCandidate 9) n) = (4 ^ rounds n)⁻¹ := by
  rw [millerRabinFoolGame_constCandidate (by decide), Game.succProbability,
    eval_millerRabinTest_nine]
  apply NNReal.eq
  simp [ENNReal.toNNReal_inv, show ((4 : ℝ≥0∞).toNNReal) = 4 from rfl]

/-- **General odd-composite lower bound:** for every odd composite `m ≥ 3`, `constCandidate m`
fools `millerRabinFoolGame rounds` with probability at least `((2 : ℝ≥0) / m) ^ rounds n`. -/
theorem le_succProbability_millerRabinFoolGame_constCandidate {rounds : ℕ → ℕ} {m : ℕ}
    (hodd : Odd m) (h3 : 3 ≤ m) (hnot : ¬ m.Prime) (n : ℕ) :
    ((2 : ℝ≥0) / m) ^ rounds n ≤
      Game.succProbability (millerRabinFoolGame rounds (constCandidate m) n) := by
  rw [millerRabinFoolGame_constCandidate hnot]
  exact eval_millerRabinTest_ge_two_div_pow hodd h3 (rounds n)

end Cslib.Crypto
