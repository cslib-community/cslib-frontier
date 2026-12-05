/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Instantiations
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Nonce
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.RandomNonce
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Choose
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Concrete `(t, q, ε)` Security for Carter–Wegman Message Authentication Codes

This module lifts the information-theoretic and computational Carter–Wegman MAC theorems of
[WegmanCarter1981] and [BonehShoup2023] (Sections 7.4–7.5, Theorems 7.9 and 7.10) into
resource-indexed `Game.SuccWithin` and `Game.IndistinguishableWithin` bounds, non-vacuity
refutations, and asymptotic recoveries:

1. **Concrete error surfaces and negligibility**:
   * `randomNonceSharpBound` (`Q.choose 2 / |N| + max ε (1 / |Y|)`),
     `randomNonceBound` (`Q ^ 2 / (2 * |N|) + 1 / |Y| + ε`),
     `carterWegmanRandomBound` (`Q ^ 2 / (2 * 2 ^ n) + 1 / 2 ^ n + εDuf + εPrf`),
     `carterWegmanNonceBound` (`εDuf + 1 / 2 ^ n + εPrf`), their monotonicity lemmas, and
     negligibility along polynomially bounded query schedules.
2. **Information-theoretic `Game.SuccWithin` bounds and non-vacuity refutations** (for growing
   `n`-indexed families):
   * Zero-query exact `1 / |Y n|` bound (`succWithin_zeroQueryGame`) and tightness refutation
     (`not_succWithin_zeroQueryGame_of_lt`).
   * One-time (`succWithin_oneTimeGame`, `succWithin_oneTimeStrongGame`), issued-counter
     (`succWithin_counterGame`, `succWithin_counterStrongGame`), nonce-based
     (`succWithin_nonceStrongGame`, `succWithin_nonceGame`), and randomized-nonce
     (`succWithin_randomNonceStrongGame_sharp`, `succWithin_randomNonceStrongGame`,
     `succWithin_randomNonceGame`) `Game.SuccWithin` bounds and growing-family asymptotic recovery.
   * Concrete non-vacuity refutations:
     * `not_succWithin_oneTimeGame_of_constDiff` and
       `not_succWithin_oneTimeStrongGame_of_constDiff`: whenever two distinct messages `m₀ ≠ m₁`
       have key-independent left difference `hash n k m₁ - hash n k m₀ = d`, `oneTimeDiffForger`
       wins with probability `1`, refuting any bound `< 1`.
     * `not_succWithin_nonceFn_of_constDiff`: the 1-query `oneQueryNonceForger` wins against
       `nonceFnHandler` and `checkNonceSUF` under every pad function `rf : N n → Y n` with
       probability `1`, refuting any bound `< 1`.
     * `not_succWithin_nonceCollision_singleton`: on a singleton (zero-entropy) nonce space
       `N = Unit`, two signing draws collide with probability `1`, witnessing tightness of the
       `Q.choose 2 / |N|` birthday term at `Q = 2`.
3. **Concrete `(t, q, ε)` conditional word-level reduction step helpers for
   `carterWegmanRandomMAC`, `carterWegmanNonceMAC`, `linearHashRandomMAC`, and
   `linearHashNonceMAC`**:
   * Concrete computational-DUF halting-time predicate `WithinDUFTime` and certified schedule
     extraction (`exists_withinDUFTime_of_isPPTOn`,
     `exists_withinTimeAndQueries_prfRandomNonceToPrfDistinguisher`,
     `exists_withinDUFTime_randomNonceToDUF`,
     `exists_withinTimeAndQueries_prfNonceToPrfDistinguisher`, `exists_withinDUFTime_nonceToDUF`).
   * Named reduction-budget records (`RandomNonceMACBudget`, `RandomNonceMACCompBudget`,
     `NonceMACBudget`, `NonceMACCompBudget`), reduction-side predicates
     (`WithinRandomNonceMACReduction`, `WithinRandomNonceMACCompReduction`,
     `WithinNonceMACReduction`, `WithinNonceMACCompReduction`), and conditional reduction step
     helpers (`succWithin_carterWegmanRandomMAC_sufCma_statDUF_of_reduction_le`,
     `succWithin_carterWegmanRandomMAC_eufCma_statDUF_of_reduction_le`,
     `succWithin_carterWegmanRandomMAC_sufCma_compDUF_of_reduction_le`,
     `succWithin_carterWegmanRandomMAC_eufCma_compDUF_of_reduction_le`,
     `succWithin_carterWegmanNonceMAC_sufCma_statDUF_of_reduction_le`,
     `succWithin_carterWegmanNonceMAC_eufCma_statDUF_of_reduction_le`,
     `succWithin_carterWegmanNonceMAC_sufCma_compDUF_of_reduction_le`,
     `succWithin_linearHashRandomMAC_sufCma_of_reduction_le`,
     `succWithin_linearHashNonceMAC_sufCma_of_reduction_le`). These take budgets directly on the
     constructed reductions rather than deriving them from the outer adversary's halting time; the
     uniform strict-PPT headlines remain `PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_*`
     and `PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_*` in
     `CslibFrontier.Crypto.Protocols.MAC.CarterWegman.RandomNonce` and `.Nonce`.

## References

* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 7.4–7.5, Theorems 7.9 and 7.10.
-/

public section

namespace Cslib.Crypto.Protocols.CarterWegman

open Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Concrete Error Surfaces and Negligibility -/

/-- Sharp ideal randomized-nonce Carter–Wegman bound:
`Q.choose 2 / |N| + max εDuf (1 / |Y|)` (where `Q.choose 2 = Q * (Q - 1) / 2`). -/
@[expose] noncomputable def randomNonceSharpBound (cardN cardY : ℕ) (εDuf : ℝ≥0) (Q : ℕ) : ℝ≥0 :=
  ((Q.choose 2 : ℕ) : ℝ≥0) / (cardN : ℝ≥0) + max εDuf (cardY : ℝ≥0)⁻¹

/-- Standard ideal randomized-nonce Carter–Wegman bound:
`Q ^ 2 / (2 * |N|) + 1 / |Y| + εDuf`. -/
@[expose] noncomputable def randomNonceBound (cardN cardY : ℕ) (εDuf : ℝ≥0) (Q : ℕ) : ℝ≥0 :=
  (Q : ℝ≥0) ^ 2 / (2 * (cardN : ℝ≥0)) + (cardY : ℝ≥0)⁻¹ + εDuf

/-- Concrete computational randomized-nonce Carter–Wegman SUF-CMA bound (Theorem 7.9):
`Q ^ 2 / (2 * 2 ^ n) + 1 / 2 ^ n + εDuf + εPrf`. -/
@[expose] noncomputable def carterWegmanRandomBound (n Q : ℕ) (εDuf εPrf : ℝ≥0) : ℝ≥0 :=
  (Q : ℝ≥0) ^ 2 / (2 * (2 : ℝ≥0) ^ n) + ((2 : ℝ≥0) ^ n)⁻¹ + εDuf + εPrf

/-- Concrete computational nonce-based Carter–Wegman SUF-CMA bound (Theorem 7.10):
`εDuf + 1 / 2 ^ n + εPrf`. -/
@[expose] noncomputable def carterWegmanNonceBound (n : ℕ) (εDuf εPrf : ℝ≥0) : ℝ≥0 :=
  εDuf + ((2 : ℝ≥0) ^ n)⁻¹ + εPrf

/-- Monotonicity of `randomNonceSharpBound` in `εDuf` and query count `Q`. -/
theorem randomNonceSharpBound_mono {cardN cardY : ℕ} {ε₁ ε₂ : ℝ≥0} {Q₁ Q₂ : ℕ}
    (hε : ε₁ ≤ ε₂) (hQ : Q₁ ≤ Q₂) :
    randomNonceSharpBound cardN cardY ε₁ Q₁ ≤ randomNonceSharpBound cardN cardY ε₂ Q₂ := by
  unfold randomNonceSharpBound
  gcongr

/-- Monotonicity of `carterWegmanRandomBound` in `Q`, `εDuf`, and `εPrf`. -/
theorem carterWegmanRandomBound_mono {n Q₁ Q₂ : ℕ} {εD₁ εD₂ εP₁ εP₂ : ℝ≥0}
    (hQ : Q₁ ≤ Q₂) (hD : εD₁ ≤ εD₂) (hP : εP₁ ≤ εP₂) :
    carterWegmanRandomBound n Q₁ εD₁ εP₁ ≤ carterWegmanRandomBound n Q₂ εD₂ εP₂ := by
  unfold carterWegmanRandomBound
  gcongr

/-- Monotonicity of `carterWegmanNonceBound` in `εDuf` and `εPrf`. -/
theorem carterWegmanNonceBound_mono {n : ℕ} {εD₁ εD₂ εP₁ εP₂ : ℝ≥0}
    (hD : εD₁ ≤ εD₂) (hP : εP₁ ≤ εP₂) :
    carterWegmanNonceBound n εD₁ εP₁ ≤ carterWegmanNonceBound n εD₂ εP₂ := by
  unfold carterWegmanNonceBound
  gcongr

/-- Negligibility of `randomNonceSharpBound` along any polynomially bounded query schedule `Q`
for a growing family with negligible `1 / |N n|`, `1 / |Y n|`, and `εDuf n`. -/
theorem negligible_randomNonceSharpBound {cardN cardY Q : ℕ → ℕ} {εDuf : ℕ → ℝ≥0}
    (hQ : PolynomiallyBounded Q)
    (hN : Negligible fun n => (cardN n : ℝ≥0)⁻¹)
    (hY : Negligible fun n => (cardY n : ℝ≥0)⁻¹)
    (hε : Negligible εDuf) :
    Negligible fun n => randomNonceSharpBound (cardN n) (cardY n) (εDuf n) (Q n) := by
  have h1 : Negligible fun n => (((Q n).choose 2 : ℕ) : ℝ≥0) / (cardN n : ℝ≥0) := by
    simpa [div_eq_mul_inv] using hN.polynomiallyBounded_mul hQ.choose_two
  have h2 : Negligible fun n => max (εDuf n) (cardY n : ℝ≥0)⁻¹ :=
    negligible_of_le (hε.add hY) fun n => max_le le_self_add le_add_self
  exact h1.add h2

/-- Negligibility of `carterWegmanRandomBound` along any polynomially bounded query schedule `Q`
when `εDuf` and `εPrf` are negligible. -/
theorem negligible_carterWegmanRandomBound {Q : ℕ → ℕ} {εDuf εPrf : ℕ → ℝ≥0}
    (hQ : PolynomiallyBounded Q) (hD : Negligible εDuf) (hP : Negligible εPrf) :
    Negligible fun n => carterWegmanRandomBound n (Q n) (εDuf n) (εPrf n) := by
  have hcol : Negligible fun n => (Q n : ℝ≥0) ^ 2 / (2 * (2 : ℝ≥0) ^ n) := by
    refine negligible_of_le (negligible_inv_two_pow.polynomiallyBounded_mul (hQ.pow 2)) fun n => ?_
    calc (Q n : ℝ≥0) ^ 2 / (2 * (2 : ℝ≥0) ^ n)
        = (Q n : ℝ≥0) ^ 2 * ((2 : ℝ≥0)⁻¹ * ((2 : ℝ≥0) ^ n)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
      _ ≤ (Q n : ℝ≥0) ^ 2 * (1 * ((2 : ℝ≥0) ^ n)⁻¹) := by
          gcongr
          norm_num
      _ = ((Q n ^ 2 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := by simp
  exact ((hcol.add negligible_inv_two_pow).add hD).add hP

/-- Negligibility of `carterWegmanNonceBound` when `εDuf` and `εPrf` are negligible. -/
theorem negligible_carterWegmanNonceBound {εDuf εPrf : ℕ → ℝ≥0}
    (hD : Negligible εDuf) (hP : Negligible εPrf) :
    Negligible fun n => carterWegmanNonceBound n (εDuf n) (εPrf n) :=
  (hD.add negligible_inv_two_pow).add hP

/-! ### Section 2: Information-Theoretic `Game.SuccWithin` Bounds and Refutations -/

section InfoTheoretic

/-- Bound `Game.succProbability g` from an upper bound on `g true` in `ℝ≥0∞`. -/
theorem succProbability_le_of_apply_true_le {g : Game} {ε : ℝ≥0}
    (h : g true ≤ (ε : ℝ≥0∞)) : Game.succProbability g ≤ ε := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  exact ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg ε) (by simpa using h)

/-- Query-budget predicate at security parameter `n` for growing families of `RandomNonceForger`s:
every private coin value makes at most `Q` signing queries. -/
@[expose] def WithinRandomNonceQueries {M N Y : ℕ → Type} (n Q : ℕ)
    (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) : Prop :=
  ∀ s, ((F n).forge s).IsQueryBounded Q

/-- **Concrete zero-query Carter–Wegman bound (`Game.SuccWithin`)**: without signing queries,
every forgery distribution succeeds with probability at most (and in fact equal to) `1 / |Y n|`. -/
theorem succWithin_zeroQueryGame {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) :
    Game.SuccWithin
      (fun (F : ∀ k, PMF (M k × Y k)) n => zeroQueryGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (Fintype.card (Y n) : ℝ≥0)⁻¹) := by
  intro n _ F _
  refine succProbability_le_of_apply_true_le ?_
  rw [zeroQueryGame_apply_true]
  simp [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Tightness of the zero-query `1 / |Y n|` term (`¬ Game.SuccWithin`)**: any concrete bound
strictly below `1 / |Y n|` at some `n` is refuted by a constant zero-query guess. -/
theorem not_succWithin_zeroQueryGame_of_lt {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, DecidableEq (Y n)]
    [∀ n, Nonempty (M n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n)
    {ε : ℕ → Unit → ℝ≥0} {n : ℕ}
    (hlt : ε n () < (Fintype.card (Y n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, PMF (M k × Y k)) k => zeroQueryGame (seed k) (hash k) (F k))
      (fun _ (_ : Unit) _ => True) ε := by
  intro hsucc
  let F : ∀ k, PMF (M k × Y k) := fun k => PMF.pure (Classical.arbitrary (M k), 0)
  have hle := hsucc n () F trivial
  have heq : Game.succProbability (zeroQueryGame (seed n) (hash n) (F n)) =
      (Fintype.card (Y n) : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_inj, Game.coe_succProbability, zeroQueryGame_apply_true]
    simp
  exact not_lt_of_ge (heq ▸ hle) hlt

/-- **Concrete one-time Carter–Wegman EUF-CMA security (`Game.SuccWithin`)**
([WegmanCarter1981]; [BonehShoup2023], Theorem 7.12). -/
theorem succWithin_oneTimeGame {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, OneTimeForger (M k) (Y k)) n => oneTimeGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  fun n _ F _ => succProbability_le_of_apply_true_le (oneTimeGame_le (hh n) (F n))

/-- **Concrete one-time Carter–Wegman SUF-CMA security (`Game.SuccWithin`)**. -/
theorem succWithin_oneTimeStrongGame {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, OneTimeForger (M k) (Y k)) n => oneTimeStrongGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  fun n _ F _ => succProbability_le_of_apply_true_le (oneTimeStrongGame_le (hh n) (F n))

/-- **Concrete issued-counter Carter–Wegman EUF-CMA security (`Game.SuccWithin`)** with zero query
degradation ([WegmanCarter1981]). -/
theorem succWithin_counterGame {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, CounterForger (M k) (Y k)) n => counterGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  fun n _ F _ => succProbability_le_of_apply_true_le (counterGame_le (hh n) (F n))

/-- **Concrete issued-counter Carter–Wegman SUF-CMA security (`Game.SuccWithin`)** with zero query
degradation. -/
theorem succWithin_counterStrongGame {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, CounterForger (M k) (Y k)) n => counterStrongGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ε n) :=
  fun n _ F _ => succProbability_le_of_apply_true_le (counterStrongGame_le (hh n) (F n))

/-- **Concrete ideal nonce-based Carter–Wegman SUF-CMA security (`Game.SuccWithin`)**
([BonehShoup2023], Attack Game 7.4 / Theorem 7.10 with a truly random function): every unbounded
`NonceForger` succeeds with probability at most `max (ε n) (1 / |Y n|)`. -/
theorem succWithin_nonceStrongGame {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, NonceForger (M k) (N k) (Y k)) n => nonceStrongGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max (ε n) (Fintype.card (Y n) : ℝ≥0)⁻¹) := by
  intro n _ F _
  refine succProbability_le_of_apply_true_le ((nonceStrongGame_le_max (hh n) (F n)).trans_eq ?_)
  simp [ENNReal.coe_max, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Concrete ideal nonce-based Carter–Wegman EUF-CMA security (`Game.SuccWithin`)**. -/
theorem succWithin_nonceGame {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, NonceForger (M k) (N k) (Y k)) n => nonceGame (seed n) (hash n) (F n))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => max (ε n) (Fintype.card (Y n) : ℝ≥0)⁻¹) := by
  intro n _ F _
  refine succProbability_le_of_apply_true_le
    ((nonceGame_le_nonceStrongGame (seed n) (hash n) (F n)).trans
      ((nonceStrongGame_le_max (hh n) (F n)).trans_eq ?_))
  simp [ENNReal.coe_max, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Sharp concrete ideal randomized-nonce Carter–Wegman SUF-CMA security (`Game.SuccWithin`)**
([BonehShoup2023], Theorem 7.9 with a truly random function): any `Q`-query `RandomNonceForger`
succeeds with probability at most `Q.choose 2 / |N n| + max (ε n) (1 / |Y n|)`. -/
theorem succWithin_randomNonceStrongGame_sharp {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) n =>
        randomNonceStrongGame (seed n) (hash n) (F n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceSharpBound (Fintype.card (N n)) (Fintype.card (Y n)) (ε n) Q) := by
  intro n Q F hq
  refine succProbability_le_of_apply_true_le
    ((randomNonceStrongGame_le_sum_add_max (hh n) hq).trans_eq ?_)
  have hsum : ∑ i ∈ Finset.range Q, i = Q.choose 2 := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  rw [hsum]
  simp [randomNonceSharpBound, ENNReal.coe_add, ENNReal.coe_div
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_max,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Concrete ideal randomized-nonce Carter–Wegman SUF-CMA security (`Game.SuccWithin`)** with the
standard `Q ^ 2 / (2 * |N n|) + 1 / |Y n| + ε n` bound. -/
theorem succWithin_randomNonceStrongGame {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) n =>
        randomNonceStrongGame (seed n) (hash n) (F n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceBound (Fintype.card (N n)) (Fintype.card (Y n)) (ε n) Q) := by
  intro n Q F hq
  refine succProbability_le_of_apply_true_le ((randomNonceStrongGame_le (hh n) hq).trans_eq ?_)
  have h2N : (2 * (Fintype.card (N n) : ℝ≥0)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp [randomNonceBound, ENNReal.coe_add, ENNReal.coe_div h2N,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Concrete ideal randomized-nonce Carter–Wegman EUF-CMA security (`Game.SuccWithin`)**. -/
theorem succWithin_randomNonceGame {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n)) :
    Game.SuccWithin
      (fun (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) n =>
        randomNonceGame (seed n) (hash n) (F n))
      WithinRandomNonceQueries
      (fun n Q => randomNonceBound (Fintype.card (N n)) (Fintype.card (Y n)) (ε n) Q) := by
  intro n Q F hq
  refine succProbability_le_of_apply_true_le ((randomNonceGame_le (hh n) hq).trans_eq ?_)
  have h2N : (2 * (Fintype.card (N n) : ℝ≥0)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp [randomNonceBound, ENNReal.coe_add, ENNReal.coe_div h2N,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Growing-family asymptotic recovery for ideal randomized-nonce Carter–Wegman**: when
`1 / |N n|`, `1 / |Y n|`, and `ε n` are negligible, every family of polynomially query-bounded
`RandomNonceForger`s has negligible SUF-CMA forgery probability. -/
theorem indistinguishable_randomNonceStrongGame_of_negligible {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)] [∀ n, DecidableEq (Y n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n) {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (seed n) (hash n) (ε n))
    (hN : Negligible fun n => (Fintype.card (N n) : ℝ≥0)⁻¹)
    (hY : Negligible fun n => (Fintype.card (Y n) : ℝ≥0)⁻¹)
    (hε : Negligible ε) :
    Game.Indistinguishable
      (fun (F : ∀ k, RandomNonceForger (M k) (N k) (Y k)) n =>
        randomNonceStrongGame (seed n) (hash n) (F n))
      (fun _ _ => PMF.pure false)
      (fun F => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, WithinRandomNonceQueries n (Q n) F) :=
  (succWithin_randomNonceStrongGame_sharp seed hash hh).indistinguishable_pure_false
    PolynomiallyBounded
    (fun _ h => h)
    (fun _ hQ => negligible_randomNonceSharpBound hQ hN hY hε)

/-- **1-query difference-forgery witness for `oneTimeGame`**: queries `m₀`, receives `t`, and
outputs `(m₁, d + t)`. -/
@[expose] noncomputable def oneTimeDiffForger {M Y : Type} [AddGroup Y]
    (m₀ m₁ : M) (d : Y) : OneTimeForger M Y where
  query := PMF.pure m₀
  forge _ t := PMF.pure (m₁, d + t)

/-- **Non-vacuity refutation for one-time Carter–Wegman (`¬ Game.SuccWithin`)**: if two distinct
messages `m₀ ≠ m₁` have key-independent left difference `hash n k m₁ - hash n k m₀ = d`, then
`oneTimeDiffForger` wins `oneTimeGame` with probability `1`, refuting any bound `< 1`. -/
theorem not_succWithin_oneTimeGame_of_constDiff {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (M n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n)
    {n : ℕ} (m₀ m₁ : M n) (hne : m₁ ≠ m₀) (d : Y n)
    (hdiff : ∀ k, hash n k m₁ - hash n k m₀ = d)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, OneTimeForger (M k) (Y k)) k => oneTimeGame (seed k) (hash k) (F k))
      (fun _ (_ : Unit) _ => True) ε := by
  classical
  intro hsucc
  let F : ∀ k, OneTimeForger (M k) (Y k) := fun k =>
    if hk : k = n then hk ▸ oneTimeDiffForger m₀ m₁ d
    else oneTimeDiffForger (Classical.arbitrary (M k)) (Classical.arbitrary (M k)) 0
  have hprob : oneTimeGame (seed n) (hash n) (F n) = PMF.pure true := by
    have hFn : F n = oneTimeDiffForger m₀ m₁ d := by simp [F]
    rw [hFn, oneTimeGame_eq_bind_uniform]
    have hver : ∀ (t : Y n) (k : K n),
        verify (hash n) k (-hash n k m₀ + t) m₁ (d + t) = true := fun t k => by
      rw [verify_eq_true_iff, ← add_assoc, ← sub_eq_add_neg, hdiff k]
    simp [oneTimeDiffForger, PMF.pure_bind, hne, hver, PMF.bind_const]
  have hle := hsucc n () F trivial
  dsimp only at hle
  rw [hprob] at hle
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hlt

/-- **Non-vacuity refutation for strong one-time Carter–Wegman (`¬ Game.SuccWithin`)**. -/
theorem not_succWithin_oneTimeStrongGame_of_constDiff {K M Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (M n)]
    (seed : ∀ n, PMF (K n)) (hash : ∀ n, K n → M n → Y n)
    {n : ℕ} (m₀ m₁ : M n) (hne : m₁ ≠ m₀) (d : Y n)
    (hdiff : ∀ k, hash n k m₁ - hash n k m₀ = d)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, OneTimeForger (M k) (Y k)) k => oneTimeStrongGame (seed k) (hash k) (F k))
      (fun _ (_ : Unit) _ => True) ε := by
  simpa only [oneTimeStrongGame_eq_oneTimeGame] using
    not_succWithin_oneTimeGame_of_constDiff seed hash m₀ m₁ hne d hdiff hlt

/-- **1-query difference-forgery witness for nonce-based Carter–Wegman**: queries `(m₀, x₀)`,
receives `t`, and outputs `((m₁, x₀), d + t)` for a predicted left hash difference `d`. -/
@[expose] noncomputable def oneQueryNonceForger {M N Y : Type} [AddGroup Y]
    (m₀ m₁ : M) (x₀ : N) (d : Y) : NonceForger M N Y where
  Coins := Unit
  coins := PMF.pure ()
  forge _ := do
    let t ← OracleComp.query (spec := fun _ : M × N => Y) (m₀, x₀)
    return ((m₁, x₀), d + t)

/-- **Non-vacuity refutation for nonce-based Carter–Wegman against `nonceFnHandler`**: if two
distinct messages `m₀ ≠ m₁` satisfy `hash n k m₁ - hash n k m₀ = d` for all keys, then
`oneQueryNonceForger` passes `checkNonceSUF` with probability `1` under every pad function `rf`. -/
theorem not_succWithin_nonceFn_of_constDiff {K M N Y : ℕ → Type}
    [∀ n, AddGroup (Y n)] [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (N n)]
    [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (M n)] [∀ n, Nonempty (N n)]
    (seed : ∀ n, PMF (K n)) (rfDist : ∀ n, PMF (N n → Y n)) (hash : ∀ n, K n → M n → Y n)
    {n : ℕ} (m₀ m₁ : M n) (hne : m₁ ≠ m₀) (x₀ : N n) (d : Y n)
    (hdiff : ∀ k, hash n k m₁ - hash n k m₀ = d)
    {ε : ℕ → Unit → ℝ≥0} (hlt : ε n () < 1) :
    ¬ Game.SuccWithin
      (fun (F : ∀ k, NonceForger (M k) (N k) (Y k)) k =>
        (seed k).bind fun key => (rfDist k).bind fun rf => ((F k).coins).bind fun s =>
          ((OracleComp.interpret (nonceFnHandler (hash k) key rf)
            ((F k).forge s)).run []).bind fun res =>
              PMF.pure (checkNonceSUF (hash k) key rf res.2 res.1))
      (fun _ (_ : Unit) _ => True) ε := by
  classical
  intro hsucc
  let F : ∀ k, NonceForger (M k) (N k) (Y k) := fun k =>
    if hk : k = n then hk ▸ oneQueryNonceForger m₀ m₁ x₀ d
    else oneQueryNonceForger (Classical.arbitrary (M k)) (Classical.arbitrary (M k))
      (Classical.arbitrary (N k)) 0
  have hprob : ((seed n).bind fun key => (rfDist n).bind fun rf => ((F n).coins).bind fun s =>
      ((OracleComp.interpret (nonceFnHandler (hash n) key rf)
        ((F n).forge s)).run []).bind fun res =>
          PMF.pure (checkNonceSUF (hash n) key rf res.2 res.1)) = PMF.pure true := by
    have hFn : F n = oneQueryNonceForger m₀ m₁ x₀ d := by simp [F]
    rw [hFn]
    have hwin : ∀ (k : K n) (rf : N n → Y n),
        checkNonceSUF (hash n) k rf [((m₀, x₀), sign (hash n) k (rf x₀) m₀)]
          ((m₁, x₀), d + sign (hash n) k (rf x₀) m₀) = true := by
      intro k rf
      have hver : hash n k m₁ + rf x₀ = d + (hash n k m₀ + rf x₀) := by
        rw [← add_assoc, ← eq_add_of_sub_eq (hdiff k)]
      simp [checkNonceSUF, List.contains_eq_mem, verify, sign, hver, hne]
    simp only [oneQueryNonceForger, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const]
    simp only [StateT.run, nonceFnHandler, PMF.pure_bind, List.nil_append, hwin, PMF.bind_const]
  have hle := hsucc n () F trivial
  dsimp only at hle
  rw [hprob] at hle
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hlt

/-- **Zero-entropy nonce collision refutation (`¬ Game.SuccWithin`)**: on a singleton nonce space
`N = Unit` (`|N| = 1`), any 2-query sampling process draws a repeated nonce with probability `1`,
matching `randomNonceSharpBound`'s `2.choose 2 / 1 = 1` birthday term at `Q = 2`. -/
theorem not_succWithin_nonceCollision_singleton {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 2 < 1) :
    ¬ Game.SuccWithin
      (fun (prog : ℕ → ProbComp (List Unit)) k =>
        (ProbComp.eval (prog k)).map fun nonces => !decide nonces.Nodup)
      (fun _ Q prog => ∀ k, ∀ nonces ∈ (ProbComp.eval (prog k)).support, nonces.length = Q)
      ε := by
  intro hsucc
  let prog : ℕ → ProbComp (List Unit) := fun _ => pure [(), ()]
  have hlen : ∀ k, ∀ nonces ∈ (ProbComp.eval (prog k)).support, nonces.length = 2 := by
    intro k nonces hmem
    simp only [prog, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem
    rfl
  have hle := hsucc n 2 prog hlen
  dsimp only at hle
  have hprob : ((ProbComp.eval (prog n)).map fun nonces => !decide nonces.Nodup) =
      PMF.pure true := by
    simp [prog]
  rw [hprob] at hle
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hlt

end InfoTheoretic

/-! ### Section 3: Concrete `(t, q, ε)` Word-Level Carter–Wegman Transfers (Theorems 7.9 & 7.10) -/

section Computational

/-- Concrete halting-time predicate at security parameter `n` for word-level computational DUF
predictors (Attack Game 7.3 with public setup `fun d => pure d`): realized by a halting machine
taking at most `t` steps on `(n, n)`. Note that finite control (`MultiTapePTM` state-space size)
is not budgeted here, so `WithinDUFTime` is used strictly in finite conditional transfers. -/
@[expose] def WithinDUFTime (n t : ℕ)
    (A : ℕ × ℕ → ProbComp (UHF.DifferenceGuess (List Bool) (List Bool))) : Prop :=
  ∃ T : ℕ × ℕ → ℕ, T (n, n) ≤ t ∧
    ComputesInTimeOn (encProd encUnary encUnary) (UHF.encDifferenceGuess encBits encBits) T A

/-- Every uniform strict-PPT computational DUF predictor admits a polynomially bounded step
schedule satisfying `WithinDUFTime`. -/
theorem exists_withinDUFTime_of_isPPTOn
    {A : ℕ × ℕ → ProbComp (UHF.DifferenceGuess (List Bool) (List Bool))}
    (hA : IsPPTOn (encProd encUnary encUnary) (UHF.encDifferenceGuess encBits encBits) A) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ n, WithinDUFTime n (T n) A := by
  obtain ⟨S, hSpoly, hS⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA
  obtain ⟨c, d, hc⟩ := hSpoly.exists_le
  let T : ℕ → ℕ := fun n => c * (3 * n + 2) ^ d
  have hT : PolynomiallyBounded T :=
    (PolynomiallyBounded.const c).mul
      (((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id |>.add
        (PolynomiallyBounded.const 2)).pow d)
  refine ⟨T, hT, fun n => ⟨S, ?_, hS⟩⟩
  have hlen : (encProd encUnary encUnary (n, n)).length = 3 * n + 1 := by
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  exact (hc (n, n)).trans (by rw [hlen])

/-- Schedule extraction for the certified PRF reduction `prfRandomNonceToPrfDistinguisher`:
every strict oracle-PPT `Forger` yields polynomially bounded `(TPrf, QPrf, QSign)` schedules. -/
private theorem exists_withinTimeAndQueries_of_isOraclePPT
    {Operation : Type} [DecidableEq Operation]
    {D : ℕ → List Bool → WordOracleComp Operation Bool}
    (hdist : IsOraclePPT encBool D) :
    ∃ TPrf QPrf : ℕ → ℕ, PolynomiallyBounded TPrf ∧ PolynomiallyBounded QPrf ∧
      ∀ n, Game.WithinTimeAndQueries encBool n (TPrf n, QPrf n) D := by
  obtain ⟨T₀, Q₀, hT₀poly, hQ₀poly, hT₀, hQ₀⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp hdist
  obtain ⟨ct, dt, hct⟩ := hT₀poly.exists_le
  obtain ⟨cq, dq, hcq⟩ := hQ₀poly.exists_le
  refine ⟨fun n => ct * (n + 1) ^ dt, fun n => cq * (n + 1) ^ dq,
    (PolynomiallyBounded.const ct).mul ((PolynomiallyBounded.id.add (.const 1)).pow dt),
    (PolynomiallyBounded.const cq).mul ((PolynomiallyBounded.id.add (.const 1)).pow dq),
    fun n => ⟨Game.withinOracleTime_iff.mpr ⟨T₀, by simpa using hct (n, 0), hT₀⟩,
      (hQ₀ n []).mono (by simpa using hcq (n, 0))⟩⟩

/-- Schedule extraction for the certified PRF reduction `prfRandomNonceToPrfDistinguisher`:
every strict oracle-PPT `Forger` yields polynomially bounded `(TPrf, QPrf, QSign)` schedules. -/
theorem exists_withinTimeAndQueries_prfRandomNonceToPrfDistinguisher
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {adversary : Forger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ TPrf QPrf QSign : ℕ → ℕ,
      PolynomiallyBounded TPrf ∧ PolynomiallyBounded QPrf ∧ PolynomiallyBounded QSign ∧
      (∀ n, (adversary n []).IsQueryBounded (QSign n)) ∧
      (∀ n, Game.WithinTimeAndQueries encBool n (TPrf n, QPrf n)
        (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary)) := by
  obtain ⟨TPrf, QPrf, hTPrf, hQPrf, hW⟩ :=
    exists_withinTimeAndQueries_of_isOraclePPT
      (isOraclePPT_prfRandomNonceToPrfDistinguisher hmsgLen hseed hhash hadversary)
  obtain ⟨QSign, _, hQSign, hqs⟩ := hadversary.exists_computable_queryBound
  exact ⟨TPrf, QPrf, QSign, hTPrf, hQPrf, hQSign, fun n => by simpa using (hqs n []).1, hW⟩

/-- Schedule extraction for the certified DUF reduction `randomNonceToDUF`. -/
theorem exists_withinDUFTime_randomNonceToDUF
    {msgLen : ℕ → ℕ} {adversary : Forger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ n, WithinDUFTime n (T n) (fun p => randomNonceToDUF msgLen adversary p.1) :=
  exists_withinDUFTime_of_isPPTOn
    (IsPPTOn.preprocess (isPPTOn_randomNonceToDUF hmsgLen hadversary)
      (ComputableInPolyTime.fst encUnary encUnary))

/-- Schedule extraction for the certified PRF reduction `prfNonceToPrfDistinguisher`:
every strict oracle-PPT `NonceMACForger` yields polynomially bounded `(TPrf, QPrf)` schedules. -/
theorem exists_withinTimeAndQueries_prfNonceToPrfDistinguisher
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hadversary : IsOraclePPT (encProd (encProd encBits encBits) encBits) adversary) :
    ∃ TPrf QPrf : ℕ → ℕ, PolynomiallyBounded TPrf ∧ PolynomiallyBounded QPrf ∧
      (∀ n, Game.WithinTimeAndQueries encBool n (TPrf n, QPrf n)
        (prfNonceToPrfDistinguisher msgLen seed hash adversary)) :=
  exists_withinTimeAndQueries_of_isOraclePPT
    (isOraclePPT_prfNonceToPrfDistinguisher hmsgLen hseed hhash hadversary)

/-- Schedule extraction for the certified DUF reduction `nonceToDUF`. -/
theorem exists_withinDUFTime_nonceToDUF
    {msgLen : ℕ → ℕ} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT (encProd (encProd encBits encBits) encBits) adversary) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ n, WithinDUFTime n (T n) (fun p => nonceToDUF msgLen adversary p.1) :=
  exists_withinDUFTime_of_isPPTOn
    (IsPPTOn.preprocess (isPPTOn_nonceToDUF hmsgLen hadversary)
      (ComputableInPolyTime.fst encUnary encUnary))

/-- Resource budget `(prfTime, prfQueries, signQueries)` for the conditional
`carterWegmanRandomMAC` (statistical DUF) reduction step helpers. -/
structure RandomNonceMACBudget where
  /-- Step bound for the constructed PRF distinguisher. -/
  prfTime : ℕ
  /-- Query bound for the constructed PRF distinguisher. -/
  prfQueries : ℕ
  /-- Signing query bound on the outer MAC forger. -/
  signQueries : ℕ

/-- Resource budget `(prfTime, prfQueries, dufTime, signQueries)` for the conditional
`carterWegmanRandomMAC` (computational DUF) reduction step helpers. -/
structure RandomNonceMACCompBudget where
  /-- Step bound for the constructed PRF distinguisher. -/
  prfTime : ℕ
  /-- Query bound for the constructed PRF distinguisher. -/
  prfQueries : ℕ
  /-- Step bound for the constructed computational-DUF predictor. -/
  dufTime : ℕ
  /-- Signing query bound on the outer MAC forger. -/
  signQueries : ℕ

/-- Resource budget `(prfTime, prfQueries)` for the conditional `carterWegmanNonceMAC`
(statistical DUF) reduction step helpers. -/
structure NonceMACBudget where
  /-- Step bound for the constructed PRF distinguisher. -/
  prfTime : ℕ
  /-- Query bound for the constructed PRF distinguisher. -/
  prfQueries : ℕ

/-- Resource budget `(prfTime, prfQueries, dufTime)` for the conditional `carterWegmanNonceMAC`
(computational DUF) reduction step helpers. -/
structure NonceMACCompBudget where
  /-- Step bound for the constructed PRF distinguisher. -/
  prfTime : ℕ
  /-- Query bound for the constructed PRF distinguisher. -/
  prfQueries : ℕ
  /-- Step bound for the constructed computational-DUF predictor. -/
  dufTime : ℕ

/-- Reduction-side resource predicate used by the conditional `carterWegmanRandomMAC`
(statistical DUF) reduction step helpers: `adversary n []` makes at most `b.signQueries` signing
queries and the constructed PRF reduction `prfRandomNonceToPrfDistinguisher` lies within
`(b.prfTime, b.prfQueries)`. -/
@[expose] def WithinRandomNonceMACReduction
    (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (b : RandomNonceMACBudget) (adversary : Forger) : Prop :=
  (adversary n []).IsQueryBounded b.signQueries ∧
    Game.WithinTimeAndQueries encBool n (b.prfTime, b.prfQueries)
      (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary)

/-- Reduction-side resource predicate used by the conditional `carterWegmanRandomMAC`
(computational DUF) reduction step helpers. -/
@[expose] def WithinRandomNonceMACCompReduction
    (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (b : RandomNonceMACCompBudget) (adversary : Forger) : Prop :=
  WithinRandomNonceMACReduction msgLen seed hash n
    ⟨b.prfTime, b.prfQueries, b.signQueries⟩ adversary ∧
    WithinDUFTime n b.dufTime (fun p => randomNonceToDUF msgLen adversary p.1)

/-- Reduction-side resource predicate used by the conditional `carterWegmanNonceMAC`
(statistical DUF) reduction step helpers. -/
@[expose] def WithinNonceMACReduction
    (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (b : NonceMACBudget) (adversary : NonceMACForger) : Prop :=
  Game.WithinTimeAndQueries encBool n (b.prfTime, b.prfQueries)
    (prfNonceToPrfDistinguisher msgLen seed hash adversary)

/-- Reduction-side resource predicate used by the conditional `carterWegmanNonceMAC`
(computational DUF) reduction step helpers. -/
@[expose] def WithinNonceMACCompReduction
    (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (b : NonceMACCompBudget) (adversary : NonceMACForger) : Prop :=
  WithinNonceMACReduction msgLen seed hash n ⟨b.prfTime, b.prfQueries⟩ adversary ∧
    WithinDUFTime n b.dufTime (fun p => nonceToDUF msgLen adversary p.1)

private theorem succProbability_le_carterWegmanRandomBound
    {g : ProbComp Bool} {n qSign : ℕ} {εDuf εPrf : ℝ≥0} {dufErr prfAdv : ℝ}
    (hle : Pr[g] ≤
      (qSign : ℝ) ^ 2 / (2 * (2 : ℝ) ^ n) + ((2 : ℝ) ^ n)⁻¹ + dufErr + prfAdv)
    (hduf : dufErr ≤ (εDuf : ℝ)) (hprf : prfAdv ≤ (εPrf : ℝ)) :
    Game.succProbability (ProbComp.eval g) ≤ carterWegmanRandomBound n qSign εDuf εPrf := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  simp only [carterWegmanRandomBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_inv]
  linarith

private theorem succProbability_le_carterWegmanNonceBound
    {g : ProbComp Bool} {n : ℕ} {εDuf εPrf : ℝ≥0} {dufErr prfAdv : ℝ}
    (hle : Pr[g] ≤ dufErr + ((2 : ℝ) ^ n)⁻¹ + prfAdv)
    (hduf : dufErr ≤ (εDuf : ℝ)) (hprf : prfAdv ≤ (εPrf : ℝ)) :
    Game.succProbability (ProbComp.eval g) ≤ carterWegmanNonceBound n εDuf εPrf := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  simp only [carterWegmanNonceBound, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_ofNat]
  linarith

/-- Reduction step helper for concrete `(t, q, ε)` SUF-CMA security of `carterWegmanRandomMAC`
under a statistical DUF ([BonehShoup2023], Theorem 7.9). Because `WithinRandomNonceMACReduction`
constrains the constructed PRF reduction rather than the adversary's own halting time, this serves
as a finite conditional reduction helper alongside the uniform strict-PPT headline
`PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_statisticalDUF`. -/
theorem succWithin_carterWegmanRandomMAC_sufCma_statDUF_of_reduction_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {εDuf : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) (εDuf n))
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
          adversary n))
      (WithinRandomNonceMACReduction msgLen seed hash)
      (fun n b =>
        carterWegmanRandomBound n b.signQueries (εDuf n)
          (εPrf n (b.prfTime, b.prfQueries))) := by
  intro n b adversary ⟨hq, hprfW⟩
  have hle := sufCmaGame_carterWegmanRandomMAC_toReal_le hmsgLen hseed hhash hfamily
    (hh n) ENNReal.coe_ne_top hq
  simp only [ENNReal.coe_toReal] at hle
  exact succProbability_le_carterWegmanRandomBound hle le_rfl
    (NNReal.coe_le_coe.mpr (hprf n (b.prfTime, b.prfQueries)
      (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) hprfW))

/-- Reduction step helper for concrete `(t, q, ε)` EUF-CMA security of `carterWegmanRandomMAC`
under a statistical DUF. Points to the uniform strict-PPT headline
`PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_statisticalDUF`. -/
theorem succWithin_carterWegmanRandomMAC_eufCma_statDUF_of_reduction_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {εDuf : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) (εDuf n))
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).eufCmaGame
          adversary n))
      (WithinRandomNonceMACReduction msgLen seed hash)
      (fun n b =>
        carterWegmanRandomBound n b.signQueries (εDuf n)
          (εPrf n (b.prfTime, b.prfQueries))) :=
  fun n b adversary hw =>
    ((carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash
      hfamily).succProbability_eufCmaGame_le_sufCmaGame adversary n).trans
      (succWithin_carterWegmanRandomMAC_sufCma_statDUF_of_reduction_le hmsgLen hseed hhash
        hfamily hh hprf n b adversary hw)

/-- Reduction step helper for concrete `(t, q, ε)` SUF-CMA security of `carterWegmanRandomMAC`
under a computational DUF ([BonehShoup2023], Theorem 7.9). Because
`WithinRandomNonceMACCompReduction` constrains the constructed PRF and DUF reductions directly, this
serves as a finite conditional reduction helper alongside the uniform strict-PPT headline
`PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_computationalDUF`. -/
theorem succWithin_carterWegmanRandomMAC_sufCma_compDUF_of_reduction_le
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hseedLaw : ∀ n, ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n))
    {εDuf : ℕ → ℕ → ℝ≥0}
    (hduf : Game.SuccWithin
      (fun A n => UHF.differenceGame (fun d => pure d)
        (fun sec _ msg => msg.length == msgLen sec)
        (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
        encBitString A n)
      WithinDUFTime εDuf)
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
          adversary n))
      (WithinRandomNonceMACCompReduction msgLen seed hash)
      (fun n b =>
        carterWegmanRandomBound n b.signQueries (εDuf n b.dufTime)
          (εPrf n (b.prfTime, b.prfQueries))) := by
  intro n b adversary ⟨⟨hq, hprfW⟩, htDuf⟩
  have hle := sufCmaGame_carterWegmanRandomMAC_toReal_le_computationalDUF keyCode hmsgLen hseed
    hhash hfamily (hseedLaw n) hq
  exact succProbability_le_carterWegmanRandomBound hle
    (NNReal.coe_le_coe.mpr
      (hduf n b.dufTime (fun p => randomNonceToDUF msgLen adversary p.1) htDuf))
    (NNReal.coe_le_coe.mpr (hprf n (b.prfTime, b.prfQueries)
      (prfRandomNonceToPrfDistinguisher msgLen seed hash adversary) hprfW))

/-- Reduction step helper for concrete `(t, q, ε)` EUF-CMA security of `carterWegmanRandomMAC`
under a computational DUF. Points to the uniform strict-PPT headline
`PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_computationalDUF`. -/
theorem succWithin_carterWegmanRandomMAC_eufCma_compDUF_of_reduction_le
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hseedLaw : ∀ n, ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n))
    {εDuf : ℕ → ℕ → ℝ≥0}
    (hduf : Game.SuccWithin
      (fun A n => UHF.differenceGame (fun d => pure d)
        (fun sec _ msg => msg.length == msgLen sec)
        (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
        encBitString A n)
      WithinDUFTime εDuf)
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash hfamily).eufCmaGame
          adversary n))
      (WithinRandomNonceMACCompReduction msgLen seed hash)
      (fun n b =>
        carterWegmanRandomBound n b.signQueries (εDuf n b.dufTime)
          (εPrf n (b.prfTime, b.prfQueries))) :=
  fun n b adversary hw =>
    ((carterWegmanRandomMAC msgLen seed hash family hmsgLen hseed hhash
      hfamily).succProbability_eufCmaGame_le_sufCmaGame adversary n).trans
      (succWithin_carterWegmanRandomMAC_sufCma_compDUF_of_reduction_le keyCode hmsgLen hseed hhash
        hfamily hseedLaw hduf hprf n b adversary hw)

/-- Reduction step helper for concrete `(t, q, ε)` SUF-CMA security of `carterWegmanNonceMAC`
under a statistical DUF ([BonehShoup2023], Theorem 7.10). Because `WithinNonceMACReduction`
constrains the constructed PRF reduction directly, this serves as a finite conditional reduction
helper alongside `PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_statisticalDUF`. -/
theorem succWithin_carterWegmanNonceMAC_sufCma_statDUF_of_reduction_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {εDuf : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) (εDuf n))
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
          adversary n))
      (WithinNonceMACReduction msgLen seed hash)
      (fun n b => carterWegmanNonceBound n (εDuf n) (εPrf n (b.prfTime, b.prfQueries))) := by
  intro n b adversary hprfW
  have hle := sufCmaGame_carterWegmanNonceMAC_toReal_le hmsgLen hseed hhash hfamily
    (hh n) ENNReal.coe_ne_top adversary
  simp only [ENNReal.coe_toReal] at hle
  exact succProbability_le_carterWegmanNonceBound hle le_rfl
    (NNReal.coe_le_coe.mpr (hprf n (b.prfTime, b.prfQueries)
      (prfNonceToPrfDistinguisher msgLen seed hash adversary) hprfW))

/-- Reduction step helper for concrete `(t, q, ε)` EUF-CMA security of `carterWegmanNonceMAC`
under a statistical DUF. Points to
`PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_statisticalDUF`. -/
theorem succWithin_carterWegmanNonceMAC_eufCma_statDUF_of_reduction_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {εDuf : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) (εDuf n))
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).eufCmaGame
          adversary n))
      (WithinNonceMACReduction msgLen seed hash)
      (fun n b => carterWegmanNonceBound n (εDuf n) (εPrf n (b.prfTime, b.prfQueries))) :=
  fun n b adversary hw =>
    ((carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash
      hfamily).succProbability_eufCmaGame_le_sufCmaGame adversary n).trans
      (succWithin_carterWegmanNonceMAC_sufCma_statDUF_of_reduction_le hmsgLen hseed hhash hfamily
        hh hprf n b adversary hw)

/-- Reduction step helper for concrete `(t, q, ε)` SUF-CMA security of `carterWegmanNonceMAC`
under a computational DUF ([BonehShoup2023], Theorem 7.10). Points to the uniform strict-PPT
headline `PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_computationalDUF`. -/
theorem succWithin_carterWegmanNonceMAC_sufCma_compDUF_of_reduction_le
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hseedLaw : ∀ n, ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n))
    {εDuf : ℕ → ℕ → ℝ≥0}
    (hduf : Game.SuccWithin
      (fun A n => UHF.differenceGame (fun d => pure d)
        (fun sec _ msg => msg.length == msgLen sec)
        (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
        encBitString A n)
      WithinDUFTime εDuf)
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
          adversary n))
      (WithinNonceMACCompReduction msgLen seed hash)
      (fun n b =>
        carterWegmanNonceBound n (εDuf n b.dufTime) (εPrf n (b.prfTime, b.prfQueries))) := by
  intro n b adversary ⟨hprfW, htDuf⟩
  have hle := sufCmaGame_carterWegmanNonceMAC_toReal_le_computationalDUF keyCode hmsgLen hseed
    hhash hfamily adversary (hseedLaw n)
  exact succProbability_le_carterWegmanNonceBound hle
    (NNReal.coe_le_coe.mpr (hduf n b.dufTime (fun p => nonceToDUF msgLen adversary p.1) htDuf))
    (NNReal.coe_le_coe.mpr (hprf n (b.prfTime, b.prfQueries)
      (prfNonceToPrfDistinguisher msgLen seed hash adversary) hprfW))

/-- Reduction step helper for concrete `(t, q, ε)` SUF-CMA security of `linearHashRandomMAC`
(Boolean-matrix instantiation of Theorem 7.9). Points to the uniform strict-PPT headline
`PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_statisticalDUF`. -/
theorem succWithin_linearHashRandomMAC_sufCma_of_reduction_le
    {msgLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((linearHashRandomMAC msgLen family hmsgLen hfamily).sufCmaGame adversary n))
      (WithinRandomNonceMACReduction msgLen (fun k => BitString.sampleList (k * msgLen k))
        BitString.LinearHash.wordHash)
      (fun n b =>
        carterWegmanRandomBound n b.signQueries (((2 : ℝ≥0) ^ n)⁻¹)
          (εPrf n (b.prfTime, b.prfQueries))) := by
  intro n b adversary ⟨hq, hprfW⟩
  have hle := sufCmaGame_linearHashRandomMAC_toReal_le hmsgLen hfamily hq
  exact succProbability_le_carterWegmanRandomBound hle le_rfl
    (NNReal.coe_le_coe.mpr (hprf n (b.prfTime, b.prfQueries)
      (prfRandomNonceToPrfDistinguisher msgLen (fun k => BitString.sampleList (k * msgLen k))
        BitString.LinearHash.wordHash adversary) hprfW))

/-- Reduction step helper for concrete `(t, q, ε)` SUF-CMA security of `linearHashNonceMAC`
(Boolean-matrix instantiation of Theorem 7.10). Points to the uniform strict-PPT headline
`PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_statisticalDUF`. -/
theorem succWithin_linearHashNonceMAC_sufCma_of_reduction_le
    {msgLen : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {εPrf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame id family D n))
      (fun D n => ProbComp.eval (prfIdealGame id id D n))
      (Game.WithinTimeAndQueries encBool) εPrf) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((linearHashNonceMAC msgLen family hmsgLen hfamily).sufCmaGame adversary n))
      (WithinNonceMACReduction msgLen (fun k => BitString.sampleList (k * msgLen k))
        BitString.LinearHash.wordHash)
      (fun n b =>
        carterWegmanNonceBound n (((2 : ℝ≥0) ^ n)⁻¹) (εPrf n (b.prfTime, b.prfQueries))) := by
  intro n b adversary hprfW
  have hle := sufCmaGame_linearHashNonceMAC_toReal_le hmsgLen hfamily n adversary
  exact succProbability_le_carterWegmanNonceBound hle le_rfl
    (NNReal.coe_le_coe.mpr (hprf n (b.prfTime, b.prfQueries)
      (prfNonceToPrfDistinguisher msgLen (fun k => BitString.sampleList (k * msgLen k))
        BitString.LinearHash.wordHash adversary) hprfW))

end Computational

end Cslib.Crypto.Protocols.CarterWegman
