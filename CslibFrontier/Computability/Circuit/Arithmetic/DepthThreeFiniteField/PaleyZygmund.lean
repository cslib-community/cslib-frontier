/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Fourth-moment Paley–Zygmund tail bound on `q`-ary cubes

Establishes an explicit exponential-ratio lower bound for covering the `q`-ary cube `Fin m → Fin q`
by low-degree monomials and two rank-splitting error sets (`four_pow_le_four_mul_of_cube_cover`),
used in the Grigoriev–Karpinski / Grigoriev–Razborov finite-field depth-3 circuit lower bounds.

## Main results

* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.four_pow_le_four_mul_of_cube_cover`:
  combines the degree-weighted monomial cardinality bound with the fourth-moment Paley–Zygmund
  cube tail to conclude `4 ^ (m / (10000 * q ^ 2)) ≤ 4 * S`.

## Implementation notes

* Coordinates `a : Fin q` are centered to `centeredWeight q a = 2 * a - (q - 1) ∈ ℤ` so that all
  calculations stay in exact integer arithmetic with zero floating-point or rational rounding.
* Sign reversal (`Fin.rev`) gives exact cancellation of all odd moments of `blockSum q B`
  (`sum_blockSum_pow_eq_zero_of_odd`), yielding closed-form second moments and an inductive fourth
  moment bound `q ^ B * E₄ ≤ 4 * E₂ ^ 2` for blocks of length `B = 10000 * q ^ 2`.
* Splitting `m` into `k = m / B` independent blocks plus a remainder `r = m % B` produces at least
  `q ^ m / (2 * 15 ^ k)` points in the upper tail disjoint from the low-degree monomial set.

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthThreeFiniteField

open Finset Fintype

/-! ### Centered `q`-ary weights and block-sum moments -/

section Moments

private def centeredWeight (q : ℕ) (a : Fin q) : ℤ :=
  2 * (a : ℤ) - ((q : ℤ) - 1)

private def finRevEquiv (q : ℕ) : Fin q ≃ Fin q where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv a := Fin.ext (by simp)
  right_inv a := Fin.ext (by simp)

private theorem centeredWeight_rev {q : ℕ} (a : Fin q) :
    centeredWeight q (Fin.rev a) = -centeredWeight q a := by
  have hlt := a.isLt
  simp only [centeredWeight, Fin.val_rev]
  omega

private theorem three_mul_sum_range_centered_sq (n : ℕ) :
    3 * ∑ a ∈ Finset.range n, (2 * (a : ℤ) + 1 - (n : ℤ)) ^ 2 =
      (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  have hzero : ∀ k : ℕ, ∑ a ∈ Finset.range k, (2 * (a : ℤ) + 1 - (k : ℤ)) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      push_cast
      have hstep : ∑ a ∈ Finset.range k, (2 * (a : ℤ) + 1 - ((k : ℤ) + 1)) =
          (∑ a ∈ Finset.range k, (2 * (a : ℤ) + 1 - (k : ℤ))) - (k : ℤ) := by
        sum_ring [Finset.card_range]
      linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hshift : ∑ a ∈ Finset.range n, (2 * (a : ℤ) + 1 - ((n : ℤ) + 1)) ^ 2 =
        (∑ a ∈ Finset.range n, (2 * (a : ℤ) + 1 - (n : ℤ)) ^ 2) -
          2 * (∑ a ∈ Finset.range n, (2 * (a : ℤ) + 1 - (n : ℤ))) + (n : ℤ) := by
      sum_ring [← sub_sub, sub_sq, mul_one, mul_sub, mul_add, Finset.card_range]
    rw [hshift, hzero n]
    linear_combination ih

private theorem three_mul_sum_centeredWeight_sq (q : ℕ) :
    3 * ∑ a : Fin q, (centeredWeight q a) ^ 2 = (q : ℤ) * ((q : ℤ) ^ 2 - 1) := by
  let f : ℕ → ℤ := fun a => (2 * (a : ℤ) + 1 - (q : ℤ)) ^ 2
  have hcongr : ∀ a : Fin q, (centeredWeight q a) ^ 2 = f a := fun a => by
    dsimp only [centeredWeight, f]
    ring
  simp_rw [hcongr]
  rw [Fin.sum_univ_eq_sum_range f q]
  exact three_mul_sum_range_centered_sq q

private def blockSum (q B : ℕ) (u : Fin B → Fin q) : ℤ :=
  ∑ j : Fin B, centeredWeight q (u j)

private theorem blockSum_rev (q B : ℕ) (u : Fin B → Fin q) :
    blockSum q B (fun j => Fin.rev (u j)) = -blockSum q B u := by
  simp only [blockSum, centeredWeight_rev, Finset.sum_neg_distrib]

private theorem sum_blockSum_pow_eq_zero_of_odd (q B k : ℕ) (hk : Odd k) :
    ∑ u : Fin B → Fin q, (blockSum q B u) ^ k = 0 := by
  let revMap : (Fin B → Fin q) ≃ (Fin B → Fin q) :=
    Equiv.piCongrRight (fun _ => finRevEquiv q)
  have h := Fintype.sum_equiv revMap (fun u => (blockSum q B (revMap u)) ^ k)
    (fun u => (blockSum q B u) ^ k) (fun _ => rfl)
  have hrev : ∀ u : Fin B → Fin q, (blockSum q B (revMap u)) ^ k = -(blockSum q B u) ^ k :=
    fun u => by
      have hr : blockSum q B (revMap u) = -blockSum q B u := blockSum_rev q B u
      rw [hr, hk.neg_pow]
  simp_rw [hrev, Finset.sum_neg_distrib] at h
  omega

private theorem sum_blockSum_cons_eq (q B : ℕ) (f : ℤ → ℤ) :
    (∑ u : Fin (B + 1) → Fin q, f (blockSum q (B + 1) u)) =
      ∑ a : Fin q, ∑ v : Fin B → Fin q, f (centeredWeight q a + blockSum q B v) := by
  have heq : ∀ p : Fin q × (Fin B → Fin q),
      f (centeredWeight q p.1 + blockSum q B p.2) =
        f (blockSum q (B + 1) ((Fin.consEquiv (fun _ : Fin (B + 1) => Fin q)) p)) := by
    intro p
    congr 1
    change centeredWeight q p.1 + blockSum q B p.2 =
      blockSum q (B + 1) (Fin.cons (α := fun _ => Fin q) p.1 p.2)
    simp only [blockSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (B + 1) => Fin q))
    (fun p : Fin q × (Fin B → Fin q) => f (centeredWeight q p.1 + blockSum q B p.2))
    (fun u : Fin (B + 1) → Fin q => f (blockSum q (B + 1) u)) heq, Fintype.sum_prod_type]

private theorem q_mul_sum_blockSum_sq (q B : ℕ) :
    (q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2 =
      (B : ℤ) * (q : ℤ) ^ B * ∑ a : Fin q, (centeredWeight q a) ^ 2 := by
  let M₂ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 2
  induction B with
  | zero => simp [blockSum]
  | succ B ih =>
    rw [sum_blockSum_cons_eq q B (fun z => z ^ 2)]
    have hsplit : ∑ a : Fin q, ∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 2 =
        (q : ℤ) ^ B * M₂ + (q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2 := by
      have hexp : ∑ a : Fin q, ∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 2 =
          (q : ℤ) ^ B * M₂ + 2 * (∑ a : Fin q, centeredWeight q a) *
            (∑ v : Fin B → Fin q, blockSum q B v) +
          (q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2 := by
        sum_ring [add_sq, M₂, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have h1 : ∑ v : Fin B → Fin q, blockSum q B v = 0 := by
        simpa using sum_blockSum_pow_eq_zero_of_odd q B 1 odd_one
      rw [hexp, h1, mul_zero, add_zero]
    rw [hsplit, mul_add, ih]
    push_cast
    ring

private theorem sum_blockSum_cons_pow_four (q B : ℕ) :
    ∑ u : Fin (B + 1) → Fin q, (blockSum q (B + 1) u) ^ 4 =
      (q : ℤ) ^ B * (∑ a : Fin q, (centeredWeight q a) ^ 4) +
        6 * (∑ a : Fin q, (centeredWeight q a) ^ 2) *
          (∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) +
        (q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4 := by
  rw [sum_blockSum_cons_eq q B (fun z => z ^ 4)]
  have hpow4 : ∀ x y : ℤ,
      (x + y) ^ 4 = x ^ 4 + 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + y ^ 4 :=
    fun x y => by ring
  have hexp : ∑ a : Fin q, ∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 4 =
      (q : ℤ) ^ B * (∑ a : Fin q, (centeredWeight q a) ^ 4) +
        4 * (∑ a : Fin q, (centeredWeight q a) ^ 3) * (∑ v : Fin B → Fin q, blockSum q B v) +
        6 * (∑ a : Fin q, (centeredWeight q a) ^ 2) *
          (∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) +
        4 * (∑ a : Fin q, centeredWeight q a) * (∑ v : Fin B → Fin q, (blockSum q B v) ^ 3) +
        (q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4 := by
    sum_ring [hpow4, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have h1 : ∑ v : Fin B → Fin q, blockSum q B v = 0 := by
    simpa using sum_blockSum_pow_eq_zero_of_odd q B 1 odd_one
  have h3 : ∑ v : Fin B → Fin q, (blockSum q B v) ^ 3 = 0 :=
    sum_blockSum_pow_eq_zero_of_odd q B 3 (by decide)
  rw [hexp, h1, h3]
  ring

private theorem q_sq_mul_sum_blockSum_pow_four_le (q B : ℕ) :
    (q : ℤ) ^ 2 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4 ≤
      ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ B *
        (∑ a : Fin q, (centeredWeight q a) ^ 2) ^ 2 := by
  let M₂ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 2
  let M₄ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 4
  -- Single-coordinate fourth moment is bounded by the square of the second moment.
  have hM4_le : M₄ ≤ M₂ ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have hp : (centeredWeight q a) ^ 4 = (centeredWeight q a) ^ 2 * (centeredWeight q a) ^ 2 := by
      ring
    rw [hp]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun b _ => sq_nonneg (centeredWeight q b)) (Finset.mem_univ a))
      (sq_nonneg _)
  -- Induct on the block length `B`, bounding the three terms from `sum_blockSum_cons_pow_four`.
  induction B with
  | zero => simp [blockSum]
  | succ B ih =>
    rw [sum_blockSum_cons_pow_four]
    have h1 : (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄) ≤ (q : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by
      calc (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄) = (q : ℤ) ^ (B + 2) * M₄ := by ring
        _ ≤ (q : ℤ) ^ (B + 2) * M₂ ^ 2 := mul_le_mul_of_nonneg_left hM4_le (by positivity)
        _ = (q : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by ring
    have h2 : (q : ℤ) ^ 2 * (6 * M₂ * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) =
        6 * (B : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by
      calc (q : ℤ) ^ 2 * (6 * M₂ * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2)
          = 6 * (q : ℤ) * M₂ * ((q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) := by ring
        _ = 6 * (q : ℤ) * M₂ * ((B : ℤ) * (q : ℤ) ^ B * M₂) := by rw [q_mul_sum_blockSum_sq]
        _ = 6 * (B : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by ring
    have h3 : (q : ℤ) ^ 2 * ((q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4) ≤
        ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by
      calc (q : ℤ) ^ 2 * ((q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4)
          = (q : ℤ) * ((q : ℤ) ^ 2 * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4) := by ring
        _ ≤ (q : ℤ) * (((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ B * M₂ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by ring
    have hcoef : (q : ℤ) + 6 * (B : ℤ) + ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) ≤
        ((B + 1 : ℕ) : ℤ) * (q : ℤ) + 3 * ((B + 1 : ℕ) : ℤ) ^ 2 := by
      push_cast
      linarith
    have hcoef_mul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ (B + 1)))
      (sq_nonneg M₂)
    calc (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄ + 6 * M₂ * ∑ v, (blockSum q B v) ^ 2 +
          (q : ℤ) * ∑ v, (blockSum q B v) ^ 4)
        = (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄) +
            (q : ℤ) ^ 2 * (6 * M₂ * ∑ v, (blockSum q B v) ^ 2) +
            (q : ℤ) ^ 2 * ((q : ℤ) * ∑ v, (blockSum q B v) ^ 4) := by ring
      _ ≤ ((q : ℤ) + 6 * (B : ℤ) + ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2)) *
            (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by linarith
      _ ≤ (((B + 1 : ℕ) : ℤ) * (q : ℤ) + 3 * ((B + 1 : ℕ) : ℤ) ^ 2) *
            (q : ℤ) ^ (B + 1) * M₂ ^ 2 := hcoef_mul

private theorem q_pow_mul_sum_blockSum_pow_four_le (q B : ℕ) (hq : 1 ≤ q) (hqB : q ≤ B) :
    (q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4 ≤
      4 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2 := by
  let M₂ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 2
  have hcoef : (B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2 ≤ 4 * (B : ℤ) ^ 2 := by
    have h1 : (B : ℤ) * (q : ℤ) ≤ (B : ℤ) * (B : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hqB) (by positivity)
    nlinarith
  have hcm : (0 : ℤ) ≤ (q : ℤ) ^ (2 * B) * M₂ ^ 2 := by positivity
  have hstep1 : (q : ℤ) ^ 2 * ((q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4) ≤
      4 * ((q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2 := by
    calc (q : ℤ) ^ 2 * ((q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4)
        = (q : ℤ) ^ B * ((q : ℤ) ^ 2 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4) := by ring
      _ ≤ (q : ℤ) ^ B * (((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ B * M₂ ^ 2) :=
          mul_le_mul_of_nonneg_left (q_sq_mul_sum_blockSum_pow_four_le q B) (by positivity)
      _ = ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * ((q : ℤ) ^ (2 * B) * M₂ ^ 2) := by
          rw [two_mul, pow_add]
          ring
      _ ≤ 4 * (B : ℤ) ^ 2 * ((q : ℤ) ^ (2 * B) * M₂ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hcm
      _ = 4 * ((B : ℤ) * (q : ℤ) ^ B * M₂) ^ 2 := by
          rw [two_mul, pow_add]
          ring
      _ = 4 * ((q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2 := by
          rw [q_mul_sum_blockSum_sq]
  have hstep2 : (q : ℤ) ^ 2 * ((q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4) ≤
      (q : ℤ) ^ 2 * (4 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2) := by
    linarith [hstep1]
  exact le_of_mul_le_mul_left hstep2 (by positivity : (0 : ℤ) < (q : ℤ) ^ 2)

private theorem three_mul_sum_blockSum_sq_eq (q B : ℕ) (hq : 1 ≤ q) :
    3 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) =
      (B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) ^ 2 - 1) := by
  have hmul : (q : ℤ) * (3 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) =
      (q : ℤ) * ((B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) ^ 2 - 1)) := by
    calc (q : ℤ) * (3 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2)
        = 3 * ((q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) := by ring
      _ = (B : ℤ) * (q : ℤ) ^ B * (3 * ∑ a : Fin q, (centeredWeight q a) ^ 2) := by
          rw [q_mul_sum_blockSum_sq]
          ring
      _ = (B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) * ((q : ℤ) ^ 2 - 1)) := by
          rw [three_mul_sum_centeredWeight_sq]
      _ = (q : ℤ) * ((B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) ^ 2 - 1)) := by ring
  exact mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0) hmul

end Moments

/-! ### Paley–Zygmund block tail and cube cover inequality -/

section TailBound

private abbrev pzBlockLen (q : ℕ) : ℕ :=
  10000 * q ^ 2

private abbrev pzThreshold (q : ℕ) : ℤ :=
  25 * (q : ℤ) ^ 2

private theorem card_blockSum_sq_tail_eq_two_mul (q B : ℕ) (θ : ℤ) (hθ0 : 0 ≤ θ) :
    (Finset.univ.filter fun u : Fin B → Fin q => θ ^ 2 < (blockSum q B u) ^ 2).card =
      2 * (Finset.univ.filter fun u : Fin B → Fin q => θ < blockSum q B u).card := by
  classical
  let T : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ < blockSum q B u
  let T_neg : Finset (Fin B → Fin q) := Finset.univ.filter fun u => blockSum q B u < -θ
  let revMap : (Fin B → Fin q) ≃ (Fin B → Fin q) := Equiv.piCongrRight (fun _ => finRevEquiv q)
  have hdisj : Disjoint T T_neg := Finset.disjoint_left.mpr fun u h1 h2 => by
    have hu1 := (Finset.mem_filter.mp h1).2
    have hu2 := (Finset.mem_filter.mp h2).2
    linarith
  -- Partition the two-sided square tail into the positive and negative one-sided tails.
  have hunion : (Finset.univ.filter fun u : Fin B → Fin q => θ ^ 2 < (blockSum q B u) ^ 2) =
      T ∪ T_neg := by
    ext u
    simp only [T, T_neg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hlt
      rcases lt_trichotomy (blockSum q B u) 0 with hneg | hzero | hpos
      · right
        have h1 : (-blockSum q B u) ^ 2 = (blockSum q B u) ^ 2 := by ring
        nlinarith
      · exfalso
        have := sq_nonneg θ
        rw [hzero] at hlt
        linarith
      · left
        nlinarith
    · rintro (hpos | hneg)
      · nlinarith
      · have h1 : (-blockSum q B u) ^ 2 = (blockSum q B u) ^ 2 := by ring
        nlinarith
  -- Reversing every coordinate bijects `T_neg` with `T`.
  have hneg_card : T_neg.card = T.card := by
    refine Finset.card_bij (fun u _ => revMap u) (fun u hu => ?_)
      (fun _ _ _ _ h => revMap.injective h) (fun v hv => ?_)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu' := (Finset.mem_filter.mp hu).2
      have hr : blockSum q B (revMap u) = -blockSum q B u := blockSum_rev q B u
      linarith
    · refine ⟨revMap v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hv' := (Finset.mem_filter.mp hv).2
        have hr : blockSum q B (revMap v) = -blockSum q B v := blockSum_rev q B v
        linarith
      · ext j
        simp [revMap, finRevEquiv]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hneg_card, two_mul]

private theorem four_mul_tail_sum_ge_three_mul (q : ℕ) (hq : 2 ≤ q) :
    3 * (∑ u : Fin (pzBlockLen q) → Fin q, (blockSum q (pzBlockLen q) u) ^ 2) ≤
      4 * ∑ u ∈ Finset.univ.filter (fun u : Fin (pzBlockLen q) → Fin q =>
            pzThreshold q ^ 2 < (blockSum q (pzBlockLen q) u) ^ 2),
          (blockSum q (pzBlockLen q) u) ^ 2 := by
  classical
  let T_sq : Finset (Fin (pzBlockLen q) → Fin q) :=
    Finset.univ.filter fun u => pzThreshold q ^ 2 < (blockSum q (pzBlockLen q) u) ^ 2
  let E₁ : ℤ := ∑ u : Fin (pzBlockLen q) → Fin q, (blockSum q (pzBlockLen q) u) ^ 2
  have hE₁_eq := three_mul_sum_blockSum_sq_eq q (pzBlockLen q) (by omega)
  -- The total second moment exceeds `4 * q ^ B * θ ^ 2`, so the complement holds at most `E₁ / 4`.
  have hlow_tail : 4 * (q : ℤ) ^ pzBlockLen q * pzThreshold q ^ 2 ≤ E₁ := by
    have hq_cast : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hq_ineq : 3 * (q : ℤ) ^ 2 ≤ 4 * ((q : ℤ) ^ 2 - 1) := by nlinarith
    have hB_ineq : 12 * pzThreshold q ^ 2 ≤ (pzBlockLen q : ℤ) * ((q : ℤ) ^ 2 - 1) := by
      calc 12 * pzThreshold q ^ 2
          = 2500 * (3 * (q : ℤ) ^ 2) * (q : ℤ) ^ 2 := by ring
        _ ≤ 2500 * (4 * ((q : ℤ) ^ 2 - 1)) * (q : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_ineq (by positivity))
              (by positivity)
        _ = (pzBlockLen q : ℤ) * ((q : ℤ) ^ 2 - 1) := by
            push_cast
            ring
    nlinarith [mul_le_mul_of_nonneg_right hB_ineq
      (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ pzBlockLen q)]
  have hs : E₁ = ∑ u ∈ T_sq, (blockSum q (pzBlockLen q) u) ^ 2 +
      ∑ u ∈ Finset.univ \ T_sq, (blockSum q (pzBlockLen q) u) ^ 2 := by
    dsimp only [E₁]
    rw [← Finset.sum_sdiff T_sq.subset_univ, add_comm]
  have hcomp :
      ∑ u ∈ Finset.univ \ T_sq, (blockSum q (pzBlockLen q) u) ^ 2 ≤
        (q : ℤ) ^ pzBlockLen q * pzThreshold q ^ 2 := by
    calc ∑ u ∈ Finset.univ \ T_sq, (blockSum q (pzBlockLen q) u) ^ 2
        ≤ ∑ _u ∈ Finset.univ \ T_sq, pzThreshold q ^ 2 := Finset.sum_le_sum fun u hu => by
          have hnot : u ∉ T_sq := (Finset.mem_sdiff.mp hu).2
          simpa only [T_sq, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hnot
      _ = ((Finset.univ \ T_sq).card : ℤ) * pzThreshold q ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.univ : Finset (Fin (pzBlockLen q) → Fin q)).card : ℤ) * pzThreshold q ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
            (sq_nonneg _)
      _ = (q : ℤ) ^ pzBlockLen q * pzThreshold q ^ 2 := by simp [Fintype.card_fin]
  linarith

private theorem sq_sum_le_card_mul_sum_sq_int {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hid : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * ((S.card : ℤ) * ∑ x ∈ S, (f x) ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
    sum_ring [sub_sq]
  linarith

private theorem paleyZygmund_block_tail (q : ℕ) (hq : 2 ≤ q) :
    q ^ pzBlockLen q ≤
      15 * (Finset.univ.filter fun u : Fin (pzBlockLen q) → Fin q =>
        pzThreshold q < blockSum q (pzBlockLen q) u).card := by
  classical
  let T : Finset (Fin (pzBlockLen q) → Fin q) :=
    Finset.univ.filter fun u => pzThreshold q < blockSum q (pzBlockLen q) u
  let T_sq : Finset (Fin (pzBlockLen q) → Fin q) :=
    Finset.univ.filter fun u => pzThreshold q ^ 2 < (blockSum q (pzBlockLen q) u) ^ 2
  let E₁ : ℤ := ∑ u : Fin (pzBlockLen q) → Fin q, (blockSum q (pzBlockLen q) u) ^ 2
  let E₂ : ℤ := ∑ u : Fin (pzBlockLen q) → Fin q, (blockSum q (pzBlockLen q) u) ^ 4
  have hT_sq_card : T_sq.card = 2 * T.card :=
    card_blockSum_sq_tail_eq_two_mul q (pzBlockLen q) (pzThreshold q) (by positivity)
  have hE₁_eq := three_mul_sum_blockSum_sq_eq q (pzBlockLen q) (by omega)
  have hE₁_pos : 0 < E₁ := by
    have hq_sq : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hB_pos : (0 : ℤ) < pzBlockLen q := by positivity
    have hpow_pos : (0 : ℤ) < (q : ℤ) ^ pzBlockLen q :=
      pow_pos (by positivity : (0 : ℤ) < q) (pzBlockLen q)
    have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 - 1 := by nlinarith
    have := mul_pos (mul_pos hB_pos hpow_pos) hq2
    linarith
  -- Combine Cauchy–Schwarz on `T_sq` with the fourth-moment bound `q ^ B * E₂ ≤ 4 * E₁ ^ 2`.
  have hsplit_sum : 3 * E₁ ≤ 4 * ∑ u ∈ T_sq, (blockSum q (pzBlockLen q) u) ^ 2 :=
    four_mul_tail_sum_ge_three_mul q hq
  have hcs := sq_sum_le_card_mul_sum_sq_int T_sq (fun u => (blockSum q (pzBlockLen q) u) ^ 2)
  have hT_sq_E₂ : ∑ u ∈ T_sq, ((blockSum q (pzBlockLen q) u) ^ 2) ^ 2 ≤ E₂ := by
    have hsub : ∑ u ∈ T_sq, (blockSum q (pzBlockLen q) u) ^ 4 ≤ E₂ :=
      Finset.sum_le_univ_sum_of_nonneg fun u => by positivity
    convert hsub using 1
    exact Finset.sum_congr rfl fun u _ => by ring
  have hpz : 9 * (q : ℤ) ^ pzBlockLen q * E₁ ^ 2 ≤ 64 * (T_sq.card : ℤ) * E₁ ^ 2 := by
    have hmom4 : (q : ℤ) ^ pzBlockLen q * E₂ ≤ 4 * E₁ ^ 2 :=
      q_pow_mul_sum_blockSum_pow_four_le q (pzBlockLen q) (by omega) (by nlinarith)
    have hsq_split : 9 * E₁ ^ 2 ≤ 16 * (∑ u ∈ T_sq, (blockSum q (pzBlockLen q) u) ^ 2) ^ 2 := by
      have : 0 ≤ ∑ u ∈ T_sq, (blockSum q (pzBlockLen q) u) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    calc 9 * (q : ℤ) ^ pzBlockLen q * E₁ ^ 2
        = (q : ℤ) ^ pzBlockLen q * (9 * E₁ ^ 2) := by ring
      _ ≤ (q : ℤ) ^ pzBlockLen q * (16 * (∑ u ∈ T_sq, (blockSum q (pzBlockLen q) u) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_split (by positivity)
      _ ≤ (q : ℤ) ^ pzBlockLen q *
            (16 * ((T_sq.card : ℤ) * ∑ u ∈ T_sq, ((blockSum q (pzBlockLen q) u) ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
      _ ≤ (q : ℤ) ^ pzBlockLen q * (16 * ((T_sq.card : ℤ) * E₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hT_sq_E₂ (by positivity)) (by positivity)) (by positivity)
      _ = 16 * (T_sq.card : ℤ) * ((q : ℤ) ^ pzBlockLen q * E₂) := by ring
      _ ≤ 16 * (T_sq.card : ℤ) * (4 * E₁ ^ 2) := mul_le_mul_of_nonneg_left hmom4 (by positivity)
      _ = 64 * (T_sq.card : ℤ) * E₁ ^ 2 := by ring
  -- Cancel `E₁ ^ 2 > 0` and halve `T_sq` to obtain the one-sided tail density `1 / 15`.
  have h9q : 9 * (q : ℤ) ^ pzBlockLen q ≤ 64 * (T_sq.card : ℤ) :=
    le_of_mul_le_mul_right hpz (sq_pos_of_pos hE₁_pos)
  have hz : (q : ℤ) ^ pzBlockLen q ≤ 15 * (T.card : ℤ) := by
    have hT_sq_int : (T_sq.card : ℤ) = 2 * (T.card : ℤ) := by exact_mod_cast hT_sq_card
    omega
  exact_mod_cast hz

private theorem card_rem_blockSum_nonneg (q r : ℕ) :
    q ^ r ≤ 2 * (Finset.univ.filter fun u : Fin r → Fin q => 0 ≤ blockSum q r u).card := by
  let P : Finset (Fin r → Fin q) := Finset.univ.filter fun u => 0 ≤ blockSum q r u
  let revMap : (Fin r → Fin q) ≃ (Fin r → Fin q) :=
    Equiv.piCongrRight (fun _ => finRevEquiv q)
  have huniv : Finset.univ ⊆ P ∪ P.image revMap := by
    intro u _
    rcases le_total 0 (blockSum q r u) with h0 | h0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨revMap u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
      · have hr : blockSum q r (revMap u) = -blockSum q r u := blockSum_rev q r u
        linarith
      · ext j
        simp [revMap, finRevEquiv]
  have hcard : (Finset.univ : Finset (Fin r → Fin q)).card ≤ 2 * P.card := by
    finset_card [huniv]
  simpa [Fintype.card_fin] using hcard

private theorem card_goodBlocks_eq_pow (q B k : ℕ) (θ : ℤ) :
    (Finset.univ.filter fun blocks : Fin k → Fin B → Fin q =>
      ∀ j : Fin k, θ < blockSum q B (blocks j)).card =
      (Finset.univ.filter fun u : Fin B → Fin q => θ < blockSum q B u).card ^ k := by
  classical
  let T : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ < blockSum q B u
  let g : (Fin k → T) → (Fin k → Fin B → Fin q) := fun f j => (f j).val
  have hg_inj : Function.Injective g := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have hg_im : Finset.univ.image g =
      Finset.univ.filter (fun blocks : Fin k → Fin B → Fin q =>
        ∀ j : Fin k, θ < blockSum q B (blocks j)) := by
    ext blocks
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ j
      exact (Finset.mem_filter.mp (f j).property).2
    · intro h
      exact ⟨fun j => ⟨blocks j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j⟩⟩, rfl⟩
  rw [← hg_im, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]

private def blockSplitEquiv (q k B r m : ℕ) (hdiv : k * B + r = m) :
    ((Fin k → Fin B → Fin q) × (Fin r → Fin q)) ≃ (Fin m → Fin q) :=
  let e_idx : (Fin k × Fin B) ⊕ Fin r ≃ Fin m :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hdiv))
  { toFun := fun p i => Sum.elim (fun jb => p.1 jb.1 jb.2) p.2 (e_idx.symm i)
    invFun := fun d => (fun j b => d (e_idx (.inl (j, b))), fun s => d (e_idx (.inr s)))
    left_inv := fun p => by ext <;> simp
    right_inv := fun d => by
      ext i
      obtain ⟨x, rfl⟩ := e_idx.surjective i
      rcases x with ⟨j, b⟩ | s <;> simp }

private theorem blockSum_blockSplitEquiv (q k B r m : ℕ) (hdiv : k * B + r = m)
    (blocks : Fin k → Fin B → Fin q) (rem : Fin r → Fin q) :
    blockSum q m (blockSplitEquiv q k B r m hdiv (blocks, rem)) =
      (∑ j : Fin k, blockSum q B (blocks j)) + blockSum q r rem := by
  let e_idx : (Fin k × Fin B) ⊕ Fin r ≃ Fin m :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hdiv))
  rw [blockSum, ← Fintype.sum_equiv e_idx
    (fun x => centeredWeight q (blockSplitEquiv q k B r m hdiv (blocks, rem) (e_idx x)))
    (fun i => centeredWeight q (blockSplitEquiv q k B r m hdiv (blocks, rem) i)) (fun _ => rfl),
    Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by
      simp [blockSplitEquiv, e_idx]
  · exact Finset.sum_congr rfl fun s _ => by simp [blockSplitEquiv, e_idx]

private theorem card_cube_blockSum_tail (q m : ℕ) (hq : 2 ≤ q) (hm : pzBlockLen q ≤ m) :
    q ^ m ≤ 2 * 15 ^ (m / pzBlockLen q) *
      (Finset.univ.filter fun d : Fin m → Fin q =>
        pzThreshold q * ((m / pzBlockLen q) : ℤ) < blockSum q m d).card := by
  classical
  let k := m / pzBlockLen q
  let r := m % pzBlockLen q
  have hk_pos : 1 ≤ k := Nat.div_pos hm (by positivity)
  have hdiv : k * pzBlockLen q + r = m := by
    dsimp only [k, r]
    rw [mul_comm (m / pzBlockLen q) (pzBlockLen q)]
    exact Nat.div_add_mod m (pzBlockLen q)
  -- Split `Fin m → Fin q` into `k` independent blocks of length `pzBlockLen q` plus `r` remainder.
  let Φ := blockSplitEquiv q k (pzBlockLen q) r m hdiv
  let goodBlocks : Finset (Fin k → Fin (pzBlockLen q) → Fin q) :=
    Finset.univ.filter fun blocks =>
      ∀ j : Fin k, pzThreshold q < blockSum q (pzBlockLen q) (blocks j)
  let goodRem : Finset (Fin r → Fin q) := Finset.univ.filter fun rem => 0 ≤ blockSum q r rem
  let tailSet : Finset (Fin m → Fin q) :=
    Finset.univ.filter fun d => pzThreshold q * (k : ℤ) < blockSum q m d
  have him_sub : (goodBlocks ×ˢ goodRem).image Φ ⊆ tailSet := by
    intro d hd
    obtain ⟨⟨blocks, rem⟩, hmem, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hb, hr⟩ := Finset.mem_product.mp hmem
    have hblocks_ge : (k : ℤ) * (pzThreshold q + 1) ≤
        ∑ j : Fin k, blockSum q (pzBlockLen q) (blocks j) := by
      calc (k : ℤ) * (pzThreshold q + 1) = ∑ _j : Fin k, (pzThreshold q + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin k, blockSum q (pzBlockLen q) (blocks j) := Finset.sum_le_sum fun j _ => by
            have hj := (Finset.mem_filter.mp hb).2 j
            dsimp only at hj
            omega
    have hr_nonneg : 0 ≤ blockSum q r rem := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [blockSum_blockSplitEquiv]
    have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
    nlinarith
  -- Multiply the per-block Paley–Zygmund density bound across `k` blocks and the remainder half.
  have htail_ge : goodBlocks.card * goodRem.card ≤ tailSet.card := by
    rw [← Finset.card_product, ← Finset.card_image_of_injective (goodBlocks ×ˢ goodRem) Φ.injective]
    exact Finset.card_le_card him_sub
  have hpow_blocks : (q ^ pzBlockLen q) ^ k ≤ 15 ^ k * goodBlocks.card := by
    rw [card_goodBlocks_eq_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (paleyZygmund_block_tail q hq) k
  calc q ^ m = q ^ (k * pzBlockLen q + r) := by rw [hdiv]
    _ = (q ^ pzBlockLen q) ^ k * q ^ r := by rw [pow_add, mul_comm k (pzBlockLen q), pow_mul]
    _ ≤ (15 ^ k * goodBlocks.card) * (2 * goodRem.card) :=
        Nat.mul_le_mul hpow_blocks (card_rem_blockSum_nonneg q r)
    _ = 2 * 15 ^ k * (goodBlocks.card * goodRem.card) := by ring
    _ ≤ 2 * 15 ^ k * tailSet.card := Nat.mul_le_mul_left _ htail_ge

private theorem bernoulli_add_one_pow (a n : ℕ) :
    a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) ≤ (a + 1) ^ (n + 2) := by
      calc (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n)
          ≤ (a + 1) * (a + 1) ^ (n + 1) := Nat.mul_le_mul_left (a + 1) ih
        _ = (a + 1) ^ (n + 2) := by ring
    have hexp : a ^ (n + 2) + (n + 2) * a ^ (n + 1) ≤
        (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by
      have hpow : a ^ (n + 2) = a * a ^ (n + 1) := by ring
      have hpow' : a ^ (n + 1) = a * a ^ n := by ring
      calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
          ≤ a ^ (n + 2) + (n + 2) * a ^ (n + 1) + (n + 1) * a ^ n := Nat.le_add_right _ _
        _ = (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by
            rw [hpow, hpow']
            ring
    exact hexp.trans hmul

private theorem two_mul_q_sub_one_pow_le_q_pow (q : ℕ) (hq : 2 ≤ q) :
    2 * (q - 1) ^ q ≤ q ^ q := by
  have hbern := bernoulli_add_one_pow (q - 1) (q - 1)
  have hsub : q - 1 + 1 = q := by omega
  rw [hsub] at hbern
  have hpow : (q - 1) ^ q = (q - 1) * (q - 1) ^ (q - 1) := by
    have h2 : q - 1 + 1 - 1 = q - 1 := by omega
    conv_lhs => rw [← hsub, pow_succ, h2]
    ring
  have h2 : 2 * (q - 1) ≤ (q - 1) + q := by omega
  calc 2 * (q - 1) ^ q = (2 * (q - 1)) * (q - 1) ^ (q - 1) := by
        rw [hpow]
        ring
    _ ≤ ((q - 1) + q) * (q - 1) ^ (q - 1) := Nat.mul_le_mul_right _ h2
    _ = (q - 1) ^ q + q * (q - 1) ^ (q - 1) := by
        rw [hpow]
        ring
    _ ≤ q ^ q := hbern

private theorem disjoint_goodMonoms_tailSet (q m : ℕ) (hq : 2 ≤ q) (hm : pzBlockLen q ≤ m) :
    Disjoint
      (Finset.univ.filter fun d : Fin m → Fin q =>
        2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * ((q - 1) * (m / (1600 * q))))
      (Finset.univ.filter fun d : Fin m → Fin q =>
        pzThreshold q * ((m / pzBlockLen q) : ℤ) < blockSum q m d) := by
  let k := m / pzBlockLen q
  let t := m / (1600 * q)
  have hB_pos : 0 < pzBlockLen q := by positivity
  have hk_pos : 1 ≤ k := Nat.div_pos hm hB_pos
  have hm_lt : m < 2 * k * pzBlockLen q := by
    have hlt : m < (k + 1) * pzBlockLen q := by
      dsimp only [k]
      rw [mul_comm (m / pzBlockLen q + 1) (pzBlockLen q)]
      exact Nat.lt_mul_div_succ m hB_pos
    exact hlt.trans_le (Nat.mul_le_mul_right (pzBlockLen q) (by omega))
  refine Finset.disjoint_left.mpr fun d h1 h2 => ?_
  have hd1 := (Finset.mem_filter.mp h1).2
  have hd2 := (Finset.mem_filter.mp h2).2
  have hsum_rel : blockSum q m d =
      2 * (∑ i : Fin m, (d i : ℤ)) - ((q : ℤ) - 1) * (m : ℤ) := by
    sum_ring [blockSum, centeredWeight, Fintype.card_fin]
  have hd1_int : 2 * (∑ i : Fin m, (d i : ℤ)) ≤
      ((q : ℤ) - 1) * (m : ℤ) + 2 * (((q : ℤ) - 1) * (t : ℤ)) := by
    have hcast : ((2 * (∑ i : Fin m, (d i : ℕ)) : ℕ) : ℤ) ≤
        (((q - 1) * m + 2 * ((q - 1) * t) : ℕ) : ℤ) := by exact_mod_cast hd1
    have hq1 : 1 ≤ q := by omega
    push_cast [hq1] at hcast
    exact hcast
  have ht_bound : (800 : ℕ) * (2 * q * t) ≤ m := by
    have ht_le : 1600 * q * t ≤ m := Nat.mul_div_le m (1600 * q)
    linarith
  have hstrict : 2 * q * t < 25 * q ^ 2 * k := by
    have hm_b : m < 800 * (25 * q ^ 2 * k) := hm_lt.trans_eq (by ring)
    nlinarith
  have hstrict_int : 2 * (q : ℤ) * (t : ℤ) < 25 * (q : ℤ) ^ 2 * (k : ℤ) := by
    exact_mod_cast hstrict
  have ht_nn : (0 : ℤ) ≤ (t : ℤ) := by positivity
  change 25 * (q : ℤ) ^ 2 * (k : ℤ) < blockSum q m d at hd2
  linarith

private theorem sixtyfour_pow_mul_le_q_pow (q m : ℕ) (hq : 2 ≤ q) :
    64 ^ (m / pzBlockLen q) * (q - 1) ^ (m / (1600 * q)) ≤ q ^ (m / (1600 * q)) := by
  let k := m / pzBlockLen q
  let t := m / (1600 * q)
  have hk6_le_t : 6 * q * k ≤ t := by
    have hdiv_le : 1600 * q * (6 * q * k) ≤ m := by
      calc 1600 * q * (6 * q * k) = 9600 * q ^ 2 * k := by ring
        _ ≤ 10000 * q ^ 2 * k := Nat.mul_le_mul_right k (by nlinarith)
        _ = k * pzBlockLen q := by ring
        _ ≤ m := Nat.div_mul_le_self m (pzBlockLen q)
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 1600 * q)).mpr (by linarith)
  have h6k : 64 ^ k * (q - 1) ^ (6 * q * k) ≤ q ^ (6 * q * k) := by
    have hp := Nat.pow_le_pow_left (two_mul_q_sub_one_pow_le_q_pow q hq) (6 * k)
    rw [Nat.mul_pow, ← pow_mul, ← pow_mul] at hp
    have h64 : 2 ^ (6 * k) = 64 ^ k := by
      rw [pow_mul]
      norm_num
    have hexp : q * (6 * k) = 6 * q * k := by ring
    rwa [h64, hexp] at hp
  calc 64 ^ k * (q - 1) ^ t
      = (64 ^ k * (q - 1) ^ (6 * q * k)) * (q - 1) ^ (t - 6 * q * k) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk6_le_t]
    _ ≤ q ^ (6 * q * k) * q ^ (t - 6 * q * k) :=
        Nat.mul_le_mul h6k (Nat.pow_le_pow_left (by omega) _)
    _ = q ^ t := by rw [← pow_add, Nat.add_sub_of_le hk6_le_t]

/-- **Cube-cover lower bound**: if `q ^ m` points are covered by a good set `G` bounded by the
low-degree `q`-ary monomials and two rank-splitting bad sets `E₀, E₁` of density at most
`S * ((q - 1) / q) ^ (m / (1600 * q))`, then `4 ^ (m / (10000 * q ^ 2)) ≤ 4 * S`. -/
theorem four_pow_le_four_mul_of_cube_cover (q m S G_card E0_card E1_card : ℕ)
    (hq : 2 ≤ q) (hm : 10000 * q ^ 2 ≤ m)
    (hG_le : G_card ≤ (Finset.univ.filter fun d : Fin m → Fin q =>
      2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * ((q - 1) * (m / (1600 * q)))).card)
    (hcover : q ^ m ≤ G_card + E0_card + E1_card)
    (hE0 : E0_card * q ^ (m / (1600 * q)) ≤ S * (q - 1) ^ (m / (1600 * q)) * q ^ m)
    (hE1 : E1_card * q ^ (m / (1600 * q)) ≤ S * (q - 1) ^ (m / (1600 * q)) * q ^ m) :
    4 ^ (m / (10000 * q ^ 2)) ≤ 4 * S := by
  classical
  let k := m / pzBlockLen q
  let t := m / (1600 * q)
  let goodMonoms : Finset (Fin m → Fin q) := Finset.univ.filter fun d =>
    2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * ((q - 1) * t)
  let tailSet : Finset (Fin m → Fin q) := Finset.univ.filter fun d =>
    pzThreshold q * (k : ℤ) < blockSum q m d
  -- Since `goodMonoms` and `tailSet` are disjoint, `tailSet.card ≤ E0_card + E1_card`.
  have hdisj : Disjoint goodMonoms tailSet := disjoint_goodMonoms_tailSet q m hq hm
  have hsum_card : goodMonoms.card + tailSet.card ≤ q ^ m := by
    have hcard : goodMonoms.card + tailSet.card ≤ (Finset.univ : Finset (Fin m → Fin q)).card := by
      finset_card [hdisj]
    simpa [Fintype.card_fin] using hcard
  have htail_le : tailSet.card ≤ E0_card + E1_card := by
    have : G_card ≤ goodMonoms.card := hG_le
    omega
  -- Combine the Paley–Zygmund lower bound on `tailSet.card` with the error bounds `hE0`, `hE1`.
  have hpow_step : q ^ m * q ^ t ≤ 4 * 15 ^ k * S * (q - 1) ^ t * q ^ m := by
    calc q ^ m * q ^ t
        ≤ (2 * 15 ^ k * tailSet.card) * q ^ t :=
          Nat.mul_le_mul_right _ (card_cube_blockSum_tail q m hq hm)
      _ ≤ (2 * 15 ^ k * (E0_card + E1_card)) * q ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htail_le)
      _ = 2 * 15 ^ k * (E0_card * q ^ t + E1_card * q ^ t) := by ring
      _ ≤ 2 * 15 ^ k * (S * (q - 1) ^ t * q ^ m + S * (q - 1) ^ t * q ^ m) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hE0 hE1)
      _ = 4 * 15 ^ k * S * (q - 1) ^ t * q ^ m := by ring
  have hqt_le : q ^ t ≤ 4 * 15 ^ k * S * (q - 1) ^ t :=
    Nat.le_of_mul_le_mul_right (by linarith [hpow_step]) (by positivity : 0 < q ^ m)
  -- Compare `4 ^ k * 15 ^ k ≤ 64 ^ k` against `(q / (q - 1)) ^ t` and cancel common factors.
  have h415 : 4 ^ k * 15 ^ k ≤ 64 ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : 4 * 15 ≤ 64) k
  have hfinal_mul : 4 ^ k * (15 ^ k * (q - 1) ^ t) ≤ (4 * S) * (15 ^ k * (q - 1) ^ t) := by
    calc 4 ^ k * (15 ^ k * (q - 1) ^ t) = (4 ^ k * 15 ^ k) * (q - 1) ^ t := by ring
      _ ≤ 64 ^ k * (q - 1) ^ t := Nat.mul_le_mul_right _ h415
      _ ≤ q ^ t := sixtyfour_pow_mul_le_q_pow q m hq
      _ ≤ (4 * S) * (15 ^ k * (q - 1) ^ t) := by linarith [hqt_le]
  exact Nat.le_of_mul_le_mul_right hfinal_mul (by
    have : 0 < q - 1 := by omega
    positivity)

end TailBound

end Cslib.Circuits.Arithmetic.DepthThreeFiniteField
