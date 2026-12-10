/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Levels
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Pruned
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.GeometricTail
import CslibFrontier.Foundations.Combinatorics.FunctionPlaces
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Orders, counts of contributing leaves and sparse query bounds

Defines leaf order and the counting distributions `alpha` and `beta`, proves exact order-wise
counts and geometric decay at `L = 19m`, and combines the per-output and global order counts into
the sparse leaf bound `card_leaves_le_saving`.

## Main definitions

* `order`, `alpha`, `beta`: leaf order and its two counting distributions.
* `saving`: the factor `D^(-1/18)` for `D = 4^m`.

## Main results

* `card_contributing_of_order`, `card_filter_order_eq`, `card_outStr_of_leaf`: exact counts.
* `two_pow_mul_beta_le`: geometric decay when `L = 19m`.
* `card_leaves_le_sum_min`: sum the two order-wise bounds.
* `card_leaves_le_saving`: explicit sparse leaf bound, with no assumed sparse solver.

## References

Adapted selectively from [AlmanWilliams2026, Section 2] and
[Anthropic's pinned formal source](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec2).
Source pin: `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. These are finite mathematical
counts and identities; they give no native program or instruction-cost certificate.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ## Orders and counts of contributing leaves -/

/-- The set of levels at which a leaf chooses `P₀`. -/
def P0Levels {L : ℕ} (τ : Leaf L) : Finset (Fin L) := univ.filter fun ℓ => τ ℓ = Term.P0

/-- The integer difference between `m` and the number of `P0` positions of a leaf. It can be
negative for arbitrary leaves; nonnegativity is proved for leaves contributing to an
output with `m` inner positions. -/
def order {L : ℕ} (m : ℕ) (τ : Leaf L) : ℤ := (m : ℤ) - ((P0Levels τ).card : ℤ)

/-- The quantity `m.choose d * 9 ^ d`, counting order-`d` leaves contributing to one output
with `m` inner positions. -/
def alpha (m d : ℕ) : ℕ := m.choose d * 9 ^ d

/-- The quantity `L.choose (m - d) * 9 ^ (L - m + d)`, using natural-number subtraction. Its
interpretation as the number of order-`d` leaves requires `d ≤ m ≤ L`. -/
def beta (L m d : ℕ) : ℕ := L.choose (m - d) * 9 ^ (L - m + d)

/-! ### One level: which terms contribute to which variables -/

/-- The private term of `z` is `P₀` exactly if `z = z₀`. -/
theorem OutVar.privateTerm_eq_P0_iff (z : OutVar) : z.privateTerm = Term.P0 ↔ z.IsInner := by
  cases z <;> simp [OutVar.IsInner, OutVar.privateTerm]

/-- One term is `P₀`. -/
private theorem card_term_P0 : (univ.filter fun lam : Term => lam = Term.P0).card = 1 := by decide

/-- Nine terms are different from `P₀`. -/
private theorem card_term_ne_P0 : (univ.filter fun lam : Term => ¬ lam = Term.P0).card = 9 := by
  decide

/-- Among the terms contributing to `z`, the number of those equal to `P₀`: one if `z = z₀`, none if
`z = z_ij`. -/
private theorem card_contributing_P0 (z : OutVar) :
    ((univ.filter fun lam : Term => lam.Contributes z).filter fun lam => lam = Term.P0).card
      = if z.IsInner then 1 else 0 := by
  decide +revert

/-- Among the terms contributing to `z`, the number of those different from `P₀`: nine if `z = z₀`,
one if `z = z_ij`. -/
private theorem card_contributing_ne_P0 (z : OutVar) :
    ((univ.filter fun lam : Term => lam.Contributes z).filter fun lam => ¬ lam = Term.P0).card
      = if z.IsInner then 9 else 1 := by
  decide +revert

/-- The number of terms contributing to `z`: ten if `z = z₀`, one if `z = z_ij`. -/
private theorem card_contributing_term (z : OutVar) :
    (univ.filter fun lam : Term => lam.Contributes z).card = if z.IsInner then 10 else 1 := by
  decide +revert

/-- Among the output variables to which `lam` contributes, exactly one is inner. -/
private theorem card_contributed_inner (lam : Term) :
    ((univ.filter fun z : OutVar => lam.Contributes z).filter fun z => z.IsInner).card = 1 := by
  decide +revert

/-- Among the output variables to which `lam` contributes, the number of outer ones: none if
`lam = P₀`, one if `lam = P_ij`. -/
private theorem card_contributed_outer (lam : Term) :
    ((univ.filter fun z : OutVar => lam.Contributes z).filter fun z => ¬ z.IsInner).card
      = if lam = Term.P0 then 0 else 1 := by
  decide +revert

/-! ### The order of a leaf -/

/-- Membership in the set of levels at which a leaf chooses `P₀`. -/
@[simp]
theorem mem_P0Levels {L : ℕ} {τ : Leaf L} {ℓ : Fin L} : ℓ ∈ P0Levels τ ↔ τ ℓ = Term.P0 := by
  simp [P0Levels]

/-- Membership in the inner set of an output string. -/
@[simp]
theorem mem_innerSetO {L : ℕ} {η : OutStr L} {ℓ : Fin L} : ℓ ∈ innerSetO η ↔ (η ℓ).IsInner := by
  simp [innerSetO]

/-- A contributing leaf can use `P0` only at an inner position of the output string. -/
theorem P0Levels_subset {L : ℕ} {τ : Leaf L} {w : OutStr L} (h : Leaf.Contributes τ w) :
    P0Levels τ ⊆ innerSetO w := fun ℓ hℓ =>
  mem_innerSetO.mpr <| ((Term.contributes_iff _ _).mp (h ℓ)).elim id fun hp =>
    (OutVar.privateTerm_eq_P0_iff _).mp (hp.symm.trans (mem_P0Levels.mp hℓ))

/-- A leaf contributing to a string with exactly `m` inner positions has nonnegative order
relative to `m`. -/
theorem order_nonneg {L m : ℕ} {w : OutStr L} (hw : (innerSetO w).card = m) {τ : Leaf L}
    (h : Leaf.Contributes τ w) : 0 ≤ order m τ := by
  have := card_le_card (P0Levels_subset h)
  unfold order
  omega

/-- The order relative to `m` of any leaf is at most `m`, regardless of which outputs it
contributes to. -/
theorem order_le {L : ℕ} (m : ℕ) (τ : Leaf L) : order m τ ≤ m := by
  unfold order
  omega

/-- A leaf has order `d` exactly if it chooses `P₀` at `m - d` levels. -/
theorem order_eq_iff {L : ℕ} (m d : ℕ) (τ : Leaf L) :
    order m τ = d ↔ (P0Levels τ).card + d = m := by
  unfold order
  omega

/-! ### The counts -/

/-- Exactly `10 ^ m` leaves contribute to an output string with `m` inner positions. -/
theorem card_filter_contributes {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w).card = 10 ^ m := by
  -- Ten terms contribute to `z₀` and one to `z_ij`.
  simp only [Leaf.filter_contributes_eq_piFinset, Fintype.card_piFinset, card_contributing_term]
  rw [prod_ite, prod_const, prod_const_one, mul_one, ← hw]; rfl

/-- For a string with `m` inner positions, `alpha m d` leaves of order `d` contribute to it.
The natural parameter `d` is unrestricted; for `d > m` both sides are zero. -/
theorem card_contributing_of_order {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m)
    (d : ℕ) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card = alpha m d := by
  by_cases hd : d ≤ m
  · -- Sort the strings of terms that contribute to `w` level by level and have `P₀` at exactly
    -- `m - d` levels by the set `S` of these levels.
    have hcount := Finset.card_pi_places_card
      (fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ)) (fun lam => lam = Term.P0)
      (m - d)
    simp only [card_contributing_P0, card_contributing_ne_P0] at hcount
    -- Given `S`, there is no such string unless `S ⊆ Q`.  Then there are nine choices at each of
    -- the `|Q| - |S| = d` levels of `Q` outside `S`, and one choice at every other level.
    have hgiven (S) (hS : S ∈ powersetCard (m - d) (univ : Finset (Fin L))) :
        (∏ ℓ, if ℓ ∈ S then (if (w ℓ).IsInner then 1 else 0)
          else (if (w ℓ).IsInner then 9 else 1)) = if S ⊆ innerSetO w then 9 ^ d else 0 := by
      have hQS := prod_ite_ite_subset (innerSetO w) S 9
      rw [hw, (mem_powersetCard.mp hS).2, Nat.sub_sub_self hd] at hQS
      exact (prod_congr rfl fun ℓ _ => by simp).trans hQS
    -- There are `binom(m, m - d) = binom(m, d)` sets `S ⊆ Q`.
    rw [sum_congr rfl hgiven, sum_powersetCard_ite_subset, hw, Nat.choose_symm hd] at hcount
    -- These strings are the leaves of order `d` that contribute to `w`.
    rw [alpha, ← hcount]
    refine congrArg card (Finset.ext fun τ => ?_)
    simp only [mem_filter, mem_univ, true_and, order_eq_iff, P0Levels]
    exact and_congr_right fun _ => by omega
  · -- No leaf has order more than `m`.
    rw [alpha, Nat.choose_eq_zero_of_lt (by omega), zero_mul, card_eq_zero]
    exact filter_eq_empty_iff.mpr fun τ _ _ => by have := order_le m τ; omega

/-- If `d ≤ m ≤ L`, the full leaf index type contains exactly `beta L m d` leaves of order
`d`. -/
theorem card_filter_order_eq {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd : d ≤ m) :
    (univ.filter fun τ : Leaf L => order m τ = d).card = beta L m d := by
  -- The leaves of order `d` are the strings of terms with `P₀` at exactly `m - d` levels.
  have hsort : (univ.filter fun τ : Leaf L => order m τ = d) =
      univ.filter fun τ : Leaf L => (univ.filter fun ℓ => τ ℓ = Term.P0).card = m - d :=
    Finset.ext fun τ => by simp only [mem_filter, mem_univ, true_and, order_eq_iff, P0Levels]; omega
  rw [hsort, Finset.card_places_card (fun lam : Term => lam = Term.P0) (m - d), card_term_P0,
    card_term_ne_P0, one_pow, one_mul, Fintype.card_fin, beta,
    show L - (m - d) = L - m + d by omega]

/-- Evaluate `beta` at order zero. -/
theorem beta_zero (L m : ℕ) : beta L m 0 = L.choose m * 9 ^ (L - m) := by
  simp [beta]

/-- The order-zero count formula equals `M L m`. -/
theorem beta_zero_eq_M (L m : ℕ) : beta L m 0 = M L m := by
  rw [beta_zero, M, K, N0, ← pow_mul, mul_comm (L - m) 2, pow_mul]
  norm_num

/-- Assuming `m ≤ L`, a leaf of natural order `d` contributes to exactly `(L - m + d).choose
d` output strings with `m` inner positions. The order hypothesis forces `d ≤ m`. -/
theorem card_outStr_of_leaf {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (τ : Leaf L)
    (hτ : order m τ = d) :
    (univ.filter fun w : OutStr L => (innerSetO w).card = m ∧ Leaf.Contributes τ w).card
      = (L - m + d).choose d := by
  have hP0 : (P0Levels τ).card + d = m := (order_eq_iff m d τ).mp hτ
  -- Sort the output strings to which `τ` contributes level by level, with `z₀` at exactly `m`
  -- levels, by the set `S` of these levels, which is their inner set.
  have hcount := Finset.card_pi_places_card
    (fun ℓ => univ.filter fun z : OutVar => (τ ℓ).Contributes z) (fun z => z.IsInner) m
  simp only [card_contributed_inner, card_contributed_outer] at hcount
  -- Given `S`, there is one such string if `S` contains the levels at which `τ` chooses `P₀`, and
  -- none otherwise.
  have hgiven (S) (_ : S ∈ powersetCard m (univ : Finset (Fin L))) :
      (∏ ℓ, if ℓ ∈ S then 1 else if τ ℓ = Term.P0 then 0 else 1) =
        if P0Levels τ ⊆ S then 1 else 0 :=
    (prod_congr rfl fun _ _ => by simp).trans (prod_ite_ite_superset _ _)
  -- A set of `m` levels that contains these `m - d` levels is given by the `L - m` levels outside
  -- it, among the other `L - m + d` levels.
  rw [sum_congr rfl hgiven, ← card_filter, card_powersetCard_superset _ (by simpa using hmL),
    Fintype.card_fin, show L - (P0Levels τ).card = L - m + d by omega,
    Nat.choose_symm_add] at hcount
  refine (congrArg card (Finset.ext fun w => ?_)).trans hcount
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

/-- `β_d` is positive when `m ≤ L`. -/
theorem beta_pos {L m : ℕ} (hmL : m ≤ L) (d : ℕ) : 0 < beta L m d :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)

/-- For `1 ≤ d ≤ m ≤ L`, consecutive values of `beta` satisfy the displayed multiplication
identity, without division (cf. [AlmanWilliams2026, equation (5)]). -/
theorem Equation5.ratio_nat {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    beta L m d * (L - m + d) = 9 * (m - d + 1) * beta L m (d - 1) := by
  -- With `k = m - d` this is `binom(L, k) (L - k) = binom(L, k + 1) (k + 1)`, times a power of 9.
  have hchoose : L.choose (m - d + 1) * (m - d + 1) = L.choose (m - d) * (L - m + d) := by
    rw [Nat.choose_succ_right_eq, show L - (m - d) = L - m + d by omega]
  have hpow : 9 ^ (L - m + d) = 9 * 9 ^ (L - m + (d - 1)) := by
    rw [show L - m + d = L - m + (d - 1) + 1 by omega, pow_succ, mul_comm]
  rw [beta, beta, show m - (d - 1) = m - d + 1 by omega, hpow]
  calc L.choose (m - d) * (9 * 9 ^ (L - m + (d - 1))) * (L - m + d)
      = 9 * 9 ^ (L - m + (d - 1)) * (L.choose (m - d) * (L - m + d)) := by ring
    _ = 9 * 9 ^ (L - m + (d - 1)) * (L.choose (m - d + 1) * (m - d + 1)) := by rw [hchoose]
    _ = 9 * (m - d + 1) * (L.choose (m - d + 1) * 9 ^ (L - m + (d - 1))) := by ring

/-- For `1 ≤ d ≤ m ≤ L`, the ratio of consecutive `beta` values is `9 * (m - d + 1) / (L - m +
d)`, with the ratio and subtractions interpreted in `ℚ`. This extends the parameter ranges
used in [AlmanWilliams2026, equations (5) and (7)]. -/
theorem beta_ratio {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    (beta L m d : ℚ) / (beta L m (d - 1) : ℚ)
      = 9 * ((m : ℚ) - (d : ℚ) + 1) / ((L : ℚ) - (m : ℚ) + (d : ℚ)) := by
  have hbeta : (0 : ℚ) < beta L m (d - 1) := mod_cast beta_pos hmL (d - 1)
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (Equation5.ratio_nat hmL d hd1 hd)
  push_cast [Nat.cast_sub hmL, Nat.cast_sub hd] at hnat
  rw [div_eq_div_iff hbeta.ne' (by cast_linarith only [hmL, hd1]), hnat]

/-- At `L = 19 * m` and `1 ≤ d ≤ m`, the ratio of consecutive `beta` values is bounded above
by `9 * m / (18 * m + 1)`, which is strictly below `1 / 2`. All divisions here are in `ℚ`. -/
theorem beta_ratio_lt_half (m d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    (beta (19 * m) m d : ℚ) / (beta (19 * m) m (d - 1) : ℚ) ≤ 9 * (m : ℚ) / (18 * (m : ℚ) + 1)
      ∧ 9 * (m : ℚ) / (18 * (m : ℚ) + 1) < 1 / 2 := by
  refine ⟨?_, ?_⟩
  · -- The numerator is at most `9m` and the denominator at least `18m + 1`, because `d ≥ 1`.
    rw [beta_ratio (by omega) d hd1 hd]
    exact div_le_div₀ (by positivity) (by cast_linarith only [hd1]) (by positivity)
      (by cast_linarith only [hd1])
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith only [hd1, hd]

/-- For `d ≤ m` and `L = 19 * m`, the order count satisfies `2 ^ d * beta L m d ≤ M L m`. This
is the division-free geometric bound from [AlmanWilliams2026, equation (5)]. -/
theorem two_pow_mul_beta_le (m d : ℕ) (hd : d ≤ m) : 2 ^ d * beta (19 * m) m d ≤ M (19 * m) m := by
  induction d with
  | zero => simp [beta_zero_eq_M]
  | succ d ih =>
    -- By the two inequalities of (5), `β_{d+1} < β_d / 2`.
    obtain ⟨hle, hlt⟩ := beta_ratio_lt_half m (d + 1) (by omega) hd
    have hbeta : (0 : ℚ) < beta (19 * m) m d := mod_cast beta_pos (by omega) d
    have hq := (div_lt_iff₀ hbeta).mp ((Nat.add_sub_cancel d 1 ▸ hle).trans_lt hlt)
    have hhalf : 2 * beta (19 * m) m (d + 1) ≤ beta (19 * m) m d := mod_cast (by
      linarith : (2 * beta (19 * m) m (d + 1) : ℚ) ≤ beta (19 * m) m d)
    calc 2 ^ (d + 1) * beta (19 * m) m (d + 1) = 2 ^ d * (2 * beta (19 * m) m (d + 1)) := by ring
      _ ≤ 2 ^ d * beta (19 * m) m d := Nat.mul_le_mul_left _ hhalf
      _ ≤ M (19 * m) m := ih (by omega)

/-! ## Sparse query bounds -/

/-! ### Specialization to `L = 19 * m` -/

/-- At `L = 19 * m`, the outer dimension is `3 ^ (18 * m)`. -/
theorem N0_nineteen_mul (m : ℕ) : N0 (19 * m) m = 3 ^ (18 * m) := by
  unfold N0
  congr 1
  omega

/-- `M` is positive when `m ≤ L`. -/
theorem M_pos {L m : ℕ} (hmL : m ≤ L) : 0 < M L m :=
  Nat.mul_pos (Nat.choose_pos hmL) (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- `D = 4^m = 2^{2m}`. -/
private theorem D_eq_two_pow (m : ℕ) : (D m : ℝ) = (2 : ℝ) ^ (2 * m) := by
  rw [D, pow_mul]
  norm_num

/-- The real square root of `D m` is `2 ^ m`. -/
theorem two_pow_eq_sqrt_D (m : ℕ) : (2 : ℝ) ^ m = Real.sqrt (D m) := by
  rw [D_eq_two_pow, pow_mul', Real.sqrt_sq (by positivity)]

/-- The positive real factor `2 ^ (-m / 9)`, used in the finite leaf and encoding count
bounds. -/
noncomputable def saving (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 9)

/-- `2^{-m/9}` is positive. -/
theorem saving_pos (m : ℕ) : 0 < saving m :=
  Real.rpow_pos_of_pos two_pos _

/-- `2^{-m/9} ≤ 1`. -/
theorem saving_le_one (m : ℕ) : saving m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.cast_nonneg) (by norm_num))

/-- `2^{-m/9} · 2^{m/9} = 1`. -/
theorem saving_mul_two_rpow (m : ℕ) : saving m * (2 : ℝ) ^ ((m : ℝ) / 9) = 1 := by
  real_log [saving]

/-- Express `saving m` as the real power `D^(-1/18)` for `D = D m`. -/
theorem saving_eq_D_rpow (m : ℕ) : saving m = (D m : ℝ) ^ (-(1 / 18 : ℝ)) := by
  rw [D_eq_two_pow]
  real_log [saving]

/-! ### The first inequality -/

/-- If every string in `U` has `m` inner positions, its contributing leaves of natural order
`d` are bounded both by `U.card * alpha m d` and by `beta L m d`. The minimum combines
these bounds without counting a shared leaf more than once. -/
theorem card_leaves_filter_order_le {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) (d : ℕ) :
    ((leaves U).filter fun τ => order m τ = d).card ≤ min (U.card * alpha m d) (beta L m d) := by
  refine le_min ?_ ?_
  · -- Charge each output string of U for its leaves of order d.
    calc _ ≤ (U.biUnion fun w =>
            univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card := by
          refine card_le_card fun τ hτ => ?_
          obtain ⟨hτU, hτd⟩ := mem_filter.mp hτ
          obtain ⟨w, hw, hc⟩ := mem_leaves.mp hτU
          exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hc, hτd⟩⟩
      _ ≤ U.card * alpha m d :=
          card_biUnion_le_card_mul _ _ _ fun w hw =>
            (card_contributing_of_order w (hU w hw) d).le
  · -- There are only β_d leaves of order d in all.
    rcases U.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp [leaves]
    have hmL : m ≤ L := by simpa [hU w₀ hw₀] using card_le_univ (innerSetO w₀)
    rcases le_or_gt d m with hd | hd
    · rw [← card_filter_order_eq hmL d hd]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    · -- No leaf has an order above m.
      rw [filter_false_of_mem fun τ _ h => by have := order_le m τ; omega]
      exact Nat.zero_le _

/-- Bound the cardinality of `leaves U` by summing the smaller of the per-output bound and the
full leaf count over natural orders `0` through `m`. Every string in `U` must have exactly
`m` inner positions; the empty set is permitted (cf. [AlmanWilliams2026, Lemma 11]). -/
theorem card_leaves_le_sum_min {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d) := by
  -- Every leaf of `leaves(U)` has an order between 0 and m.
  have hord (τ : Leaf L) (hτ : τ ∈ leaves U) : 0 ≤ order m τ :=
    let ⟨w, hw, hc⟩ := mem_leaves.mp hτ
    order_nonneg (hU w hw) hc
  have hmaps (τ : Leaf L) (_ : τ ∈ leaves U) : (order m τ).toNat ∈ range (m + 1) := by
    have := order_le m τ
    exact mem_range.mpr (by omega)
  -- Sum the smaller of the two bounds over the orders.
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun d _ => (card_le_card fun τ hτ => ?_).trans
    (card_leaves_filter_order_le U hU d)
  obtain ⟨hτU, hτd⟩ := mem_filter.mp hτ
  have := hord τ hτU
  exact mem_filter.mpr ⟨hτU, by omega⟩

/-! ### The second inequality -/

/-- Equation (5) over the reals: `β_d ≤ M 2^{-d}` for `0 ≤ d ≤ m` and `L = 19m`. -/
private theorem beta_le_M_mul (m d : ℕ) (hd : d ≤ m) :
    (beta (19 * m) m d : ℝ) ≤ (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d := by
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  cast_linarith only [two_pow_mul_beta_le m d hd]

/-- By (5), the orders `d ≥ a` contribute `∑ β_d ≤ M ∑_{d ≥ a} 2^{-d} < 2 · 2^{-a} M`. -/
private theorem sum_beta_lt_of_subset (m a : ℕ) (s : Finset ℕ) (hs : s ⊆ Ico a (m + 1)) :
    ((∑ d ∈ s, beta (19 * m) m d : ℕ) : ℝ) < 2 * (1 / 2 : ℝ) ^ a * (M (19 * m) m : ℝ) := by
  have hM : (0 : ℝ) < (M (19 * m) m : ℝ) := by exact_mod_cast M_pos (show m ≤ 19 * m by omega)
  push_cast
  calc ∑ d ∈ s, (beta (19 * m) m d : ℝ)
      ≤ ∑ d ∈ s, (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d :=
        sum_le_sum fun d hd =>
          beta_le_M_mul m d (by have := mem_Ico.mp (hs hd); omega)
    _ ≤ ∑ d ∈ Ico a (m + 1), (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = (M (19 * m) m : ℝ) * ∑ d ∈ Ico a (m + 1), (1 / 2 : ℝ) ^ d := (mul_sum _ _ _).symm
    _ < (M (19 * m) m : ℝ) * (2 * (1 / 2 : ℝ) ^ a) :=
        mul_lt_mul_of_pos_left
          ((geom_sum_Ico_lt_of_lt_one (by norm_num) (by norm_num) a _).trans_eq (by ring)) hM
    _ = 2 * (1 / 2 : ℝ) ^ a * (M (19 * m) m : ℝ) := by ring

/-- At `L = 19 * m`, the sum of `beta L m d` over `0 ≤ d ≤ m` with `m < 9 * d` is strictly
below `2 * saving m * M L m`. This includes `m = 0`, when the sum is empty. -/
theorem sum_beta_large_orders_lt (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta (19 * m) m d : ℕ) : ℝ)
      < 2 * saving m * (M (19 * m) m : ℝ) := by
  -- The orders d > m/9 are the orders d ≥ ⌊m/9⌋ + 1.
  have hs : (range (m + 1)).filter (fun d => m < 9 * d) ⊆ Ico (m / 9 + 1) (m + 1) := fun d hd => by
    simp only [mem_filter, mem_range, mem_Ico] at hd ⊢; omega
  refine (sum_beta_lt_of_subset m (m / 9 + 1) _ hs).trans_le ?_
  have hpow : (1 / 2 : ℝ) ^ (m / 9 + 1) ≤ saving m := by
    real_log [saving, show (m : ℝ) ≤ 9 * ((m / 9 + 1 : ℕ) : ℝ) by
      exact_mod_cast (show m ≤ 9 * (m / 9 + 1) by omega)]
  -- Multiply `hpow` by `2` and by `M`.
  gcongr

/-- One term of the display in the proof of Lemma 11: `binom(m, d) 9^d = binom(m, d) 72^d 8^{-d}`,
which is at most `72^{m/9} binom(m, d) 8^{-d}` for `d ≤ m/9`.  The factor `1^{m-d}` makes the right
side a term of the expansion of `(1/8 + 1)^m`. -/
private theorem alpha_le (m d : ℕ) (hd : 9 * d ≤ m) :
    (alpha m d : ℝ)
      ≤ (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
  have hpow : (72 : ℝ) ^ d ≤ (72 : ℝ) ^ ((m : ℝ) / 9) := by
    real_log [show (9 * d : ℝ) ≤ m by exact_mod_cast hd]
  calc (alpha m d : ℝ) = (72 : ℝ) ^ d * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
        rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow]
        push_cast
        norm_num [mul_comm]
    _ ≤ _ := by gcongr

/-- The first two steps of the display in the proof of Lemma 11:
`∑_{d ≤ m/9} binom(m, d) 9^d ≤ 72^{m/9} ∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^{m/9} (9/8)^m`. -/
private theorem sum_alpha_small_orders_le_aux (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      ≤ (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
  push_cast
  calc ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), (alpha m d : ℝ)
      ≤ ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m),
          (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum fun d hd => alpha_le m d (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ range (m + 1),
          (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
        rw [← mul_sum, ← add_pow]
        norm_num

/-- For `m ≥ 1`, the sum of `alpha m d` over `0 ≤ d ≤ m` with `9 * d ≤ m` is strictly below `2
^ m * saving m`. For `m = 0`, the two quantities are equal, so the strict inequality needs
the stated positivity hypothesis. -/
theorem sum_alpha_small_orders_lt (m : ℕ) (hm : 1 ≤ m) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      < (2 : ℝ) ^ m * saving m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine (sum_alpha_small_orders_le_aux m).trans_lt ?_
  real_log [saving, show (72 : ℝ) * (9 / 8 : ℝ) ^ (9 : ℕ) < 256 by norm_num]

/-- The bound of `sum_alpha_small_orders_lt` with `≤`, which also holds for `m = 0`. -/
private theorem sum_alpha_small_orders_le (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ m * saving m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [alpha, saving, Finset.filter_singleton]
  · exact (sum_alpha_small_orders_lt m hm).le

/-- Split the order sum at `m / 9`, applying the query-dependent estimate below the cutoff
and the layout-dependent estimate above it. -/
private theorem card_leaves_le_split {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (leaves U).card
      ≤ U.card * ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d
        + ∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta L m d := by
  refine (card_leaves_le_sum_min U hU).trans ?_
  rw [← sum_filter_add_sum_filter_not (range (m + 1)) (fun d => 9 * d ≤ m), mul_sum]
  refine add_le_add (sum_le_sum fun d _ => min_le_left _ _) ?_
  rw [filter_congr fun d _ => (not_le (a := 9 * d) (b := m))]
  exact sum_le_sum fun d _ => min_le_right _ _

/-- For strings of length `19 * m`, each with `m` inner positions, the contributing leaf set
has cardinality at most `saving m * (2 ^ m * U.card + 2 * M (19 * m) m)`. This real bound
permits `m = 0` and `U = ∅`; it makes no execution-cost claim (cf. [AlmanWilliams2026,
Lemma 11]). -/
theorem card_leaves_le_saving {m : ℕ} (U : Finset (OutStr (19 * m)))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    ((leaves U).card : ℝ) ≤ saving m * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M (19 * m) m : ℝ)) := by
  have hsplit : ((leaves U).card : ℝ)
      ≤ (U.card : ℝ) * ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
        + ((∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta (19 * m) m d : ℕ) : ℝ) := by
    exact_mod_cast card_leaves_le_split U hU
  have hsmall :=
    mul_le_mul_of_nonneg_left (sum_alpha_small_orders_le m) (Nat.cast_nonneg (α := ℝ) U.card)
  have hlarge := (sum_beta_large_orders_lt m).le
  calc ((leaves U).card : ℝ) ≤ _ := hsplit
    _ ≤ (U.card : ℝ) * ((2 : ℝ) ^ m * saving m) + 2 * saving m * (M (19 * m) m : ℝ) := by gcongr
    _ = _ := by ring

/-- Combine the order-wise minimum bound on `leaves U` with the explicit real bound available
when `L = 19 * m`. Both conclusions assume only that each requested string has `m` inner
positions; the specialization is conditional on the displayed equality of parameters. -/
theorem sparse_leaf_bounds {L m : ℕ} (U : Finset (OutStr L)) (hU : ∀ w ∈ U, (innerSetO w).card =
  m) :
    (leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d)
      ∧ (L = 19 * m →
          ((leaves U).card : ℝ)
            ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M L m : ℝ))) := by
  refine ⟨card_leaves_le_sum_min U hU, ?_⟩
  rintro rfl
  exact card_leaves_le_saving U hU

end Cslib.Algorithms.MatrixMultiplication.Schonhage
