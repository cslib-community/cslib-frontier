/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryIrreducible
public import CslibFrontier.Foundations.FieldTheory.Finite.SelfDualNormalBasis
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit self-dual normal basis for `Cslib.TrinomialField`

Constructs an explicit, closed-form self-dual normal basis generator
`Cslib.TrinomialField.selfDualNormalGen t` for every binary trinomial field
`Cslib.TrinomialField t` (degree `2 * 3 ^ t`, never divisible by `4`):

`β_t = α ^ (3 ^ t) + ∑ s < t, (α ^ (3 ^ t - 3 ^ s) + α ^ (3 ^ t + 3 ^ s))`,

whose power-basis coordinate code under `Cslib.TrinomialField.equivFin t` is the sparse natural
number `Cslib.TrinomialField.selfDualNormalGenCode t` (`2 * t + 1` set bits).

Writing `β_t = ω * γ_t` with `ω = α ^ (3 ^ t)` (`ω ^ 3 = 1`) and
`γ_t = 1 + ∑ s < t, (α ^ (3 ^ s) + (α ^ (3 ^ s))⁻¹)` (fixed by the half-period Frobenius
`x ↦ x ^ (2 ^ (3 ^ t))`), the odd-shift traces vanish by half-period invariance while the
even-shift traces collapse to a unique `3`-adic valuation match via
`Cslib.orderOf_two_zmod_three_pow`.

## Main definitions

* `Cslib.TrinomialField.selfDualNormalGen`: explicit closed-form self-dual normal generator in
  `Cslib.TrinomialField t`.
* `Cslib.TrinomialField.selfDualNormalGenCode`: natural-number coordinate code of
  `Cslib.TrinomialField.selfDualNormalGen`.
* `Cslib.TrinomialField.selfDualNormalBasis`: explicit self-dual normal basis of
  `Cslib.TrinomialField t`.

## Main results

* `Cslib.TrinomialField.trace_half_sq_mul_add_inv`: exact trace formula for
  `α ^ (2 * 3 ^ t) * (α ^ a + (α ^ a)⁻¹)`.
* `Cslib.TrinomialField.trace_selfDualNormalGen_mul_frob_even`: even-shift Frobenius trace law
  for `Cslib.TrinomialField.selfDualNormalGen t`.
* `Cslib.TrinomialField.isSelfDualNormalElem_selfDualNormalGen`: certification that
  `Cslib.TrinomialField.selfDualNormalGen t` generates a self-dual normal basis for all `t : ℕ`.
* `Cslib.TrinomialField.isSelfDualBasis_selfDualNormalBasis`,
  `Cslib.TrinomialField.selfDualNormalBasis_apply`: bundled self-dual basis API.
* `Cslib.TrinomialField.val_equivFin_root_pow`, `Cslib.TrinomialField.val_equivFin_sum_root_pow`,
  `Cslib.TrinomialField.val_equivFin_selfDualNormalGen`,
  `Cslib.TrinomialField.selfDualNormalGenCode_lt`: exact power-basis coordinate codes and width
  bound.

## References

* [A. Lempel, M. J. Weinberger,
  *Self-Complementary Normal Bases in Finite Fields*][LempelWeinberger1988]
* [R. Lidl, H. Niederreiter, *Finite Fields*, Section 2.3][LidlNiederreiter1997]
* [Z. Ji, A. Natarajan, T. Vidick, J. Wright, H. Yuen, *MIP* = RE*][JNVWY2020]
* Reuses `Cslib.TrinomialField` and `Cslib.orderOf_two_zmod_three_pow` authored by Renfei Zhou in
  `CslibFrontier/Foundations/FieldTheory/Finite/Trinomial.lean`
  (https://github.com/cslib-community/cslib-frontier, Apache-2.0,
  commit `5b42e6c0d7f1867f7bfc181de95160298dd7cf8b`).
-/

public section

namespace Cslib.TrinomialField

open scoped BigOperators

/-- Explicit closed-form self-dual normal basis generator of `TrinomialField t`:
`β_t = α ^ (3 ^ t) + ∑ s < t, (α ^ (3 ^ t - 3 ^ s) + α ^ (3 ^ t + 3 ^ s))`. -/
@[expose] noncomputable def selfDualNormalGen (t : ℕ) : TrinomialField t :=
  (AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ t) +
    ∑ s : Fin t,
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ t - 3 ^ s.val) +
        (AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ t + 3 ^ s.val))

/-- Sparse natural-number coordinate code of `selfDualNormalGen t` in the power basis of
`TrinomialField t`: `2 ^ (3 ^ t) + ∑ s < t, (2 ^ (3 ^ t - 3 ^ s) + 2 ^ (3 ^ t + 3 ^ s))`. -/
@[expose] def selfDualNormalGenCode (t : ℕ) : ℕ :=
  2 ^ (3 ^ t) + ∑ s ∈ Finset.range t, (2 ^ (3 ^ t - 3 ^ s) + 2 ^ (3 ^ t + 3 ^ s))

private theorem root_inv_pow_eq (t a : ℕ) :
    ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ a)⁻¹ =
      (AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ (t + 1) - a % 3 ^ (t + 1)) := by
  have hlt : a % 3 ^ (t + 1) < 3 ^ (t + 1) := Nat.mod_lt a (Nat.pow_pos (by decide))
  refine inv_eq_of_mul_eq_one_right ?_
  rw [root_pow_mod (m := a), ← pow_add, Nat.add_sub_cancel' hlt.le, root_pow_three_pow_succ]

private theorem trace_of_pow_half_eq_self {t : ℕ} {x : TrinomialField t}
    (hx : x ^ (2 ^ (3 ^ t)) = x) : Algebra.trace (ZMod 2) (TrinomialField t) x = 0 := by
  apply (algebraMap (ZMod 2) (TrinomialField t)).injective
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, finrank, Nat.card_zmod, two_mul,
    Finset.sum_range_add]
  have hshift : ∀ i : ℕ, x ^ (2 ^ (3 ^ t + i)) = x ^ (2 ^ i) := fun i => by
    rw [pow_add, pow_mul, hx]
  simp_rw [hshift]
  exact CharTwo.add_self_eq_zero _

/-- Exact trace of `α ^ (2 * 3 ^ t) * (α ^ a + (α ^ a)⁻¹)` in `TrinomialField t`: equals `1` if
and only if `3 ^ t ∣ a` and `3 ^ (t + 1) ∤ a`. -/
theorem trace_half_sq_mul_add_inv (t a : ℕ) :
    Algebra.trace (ZMod 2) (TrinomialField t)
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (2 * 3 ^ t) *
        ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ a +
          ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ a)⁻¹)) =
      if 3 ^ t ∣ a ∧ ¬ 3 ^ (t + 1) ∣ a then 1 else 0 := by
  set α : TrinomialField t := AdjoinRoot.root (trinomial t)
  by_cases h3t1 : 3 ^ (t + 1) ∣ a
  · obtain ⟨q, rfl⟩ := h3t1
    have h1 : α ^ (3 ^ (t + 1) * q) = 1 := by rw [pow_mul, root_pow_three_pow_succ, one_pow]
    rw [h1, inv_one, CharTwo.add_self_eq_zero, mul_zero, map_zero,
      ite_eq_right (fun h => h.2 (dvd_mul_right _ _))]
  · by_cases h3t : 3 ^ t ∣ a
    · obtain ⟨c, rfl⟩ := h3t
      have hc : ¬ 3 ∣ c := fun ⟨q, hq⟩ =>
        h3t1 ⟨q, by
          rw [hq, pow_succ]
          ring⟩
      have hmod3 : c % 3 = 1 ∨ c % 3 = 2 := by
        have := Nat.mod_lt c (by decide : 0 < 3)
        have : c % 3 ≠ 0 := fun h0 => hc (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hsum : α ^ (3 ^ t * c) + (α ^ (3 ^ t * c))⁻¹ = 1 := by
        have hpair : α ^ (3 ^ t) + α ^ (2 * 3 ^ t) = 1 :=
          CharTwo.add_eq_zero.mp (by linear_combination root_sq_half_add t)
        have hinv1 : (α ^ (3 ^ t))⁻¹ = α ^ (2 * 3 ^ t) := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← pow_add,
            show 3 ^ t + 2 * 3 ^ t = 3 ^ (t + 1) by
              rw [pow_succ]
              ring,
            root_pow_three_pow_succ]
        have hinv2 : (α ^ (2 * 3 ^ t))⁻¹ = α ^ (3 ^ t) := by rw [← hinv1, inv_inv]
        rw [root_pow_mod, mul_comm (3 ^ t) c, pow_succ', Nat.mul_mod_mul_right]
        rcases hmod3 with h1 | h2
        · rw [h1, one_mul, hinv1, hpair]
        · rw [h2, hinv2, add_comm, hpair]
      rw [hsum, mul_one, ite_eq_left ⟨dvd_mul_right _ _, h3t1⟩]
      refine trace_root_pow_of_dvd (dvd_mul_left _ 2) fun ⟨q, hq⟩ => ?_
      have hval : 3 ^ t * 2 = 3 ^ t * (3 * q) := by
        rw [pow_succ] at hq
        linarith
      have h23 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hval
      omega
    · rw [ite_eq_right (fun h => h3t h.1), root_inv_pow_eq, mul_add, ← pow_add, ← pow_add, map_add]
      have hnd1 : ¬ 3 ^ t ∣ 2 * 3 ^ t + a := fun hd =>
        h3t ((Nat.dvd_add_right (dvd_mul_left (3 ^ t) 2)).mp hd)
      have hnd2 : ¬ 3 ^ t ∣ 2 * 3 ^ t + (3 ^ (t + 1) - a % 3 ^ (t + 1)) := fun hd => by
        have hsub : 3 ^ t ∣ 3 ^ (t + 1) - a % 3 ^ (t + 1) :=
          (Nat.dvd_add_right (dvd_mul_left (3 ^ t) 2)).mp hd
        have hle : a % 3 ^ (t + 1) ≤ 3 ^ (t + 1) := (Nat.mod_lt a (Nat.pow_pos (by decide))).le
        have h3td : 3 ^ t ∣ 3 ^ (t + 1) := ⟨3, by rw [pow_succ]⟩
        have hmod : 3 ^ t ∣ a % 3 ^ (t + 1) := by
          have := Nat.dvd_sub h3td hsub
          rwa [Nat.sub_sub_self hle] at this
        have hdiv : 3 ^ t ∣ 3 ^ (t + 1) * (a / 3 ^ (t + 1)) := dvd_mul_of_dvd_left h3td _
        exact h3t (Nat.div_add_mod a (3 ^ (t + 1)) ▸ dvd_add hdiv hmod)
      rw [trace_root_pow_of_not_dvd hnd1, trace_root_pow_of_not_dvd hnd2, add_zero]

private theorem three_pow_not_dvd_of_lt {t s m : ℕ} (hs : s < t) (hm : ¬ 3 ∣ m) :
    ¬ 3 ^ t ∣ 3 ^ s * m := by
  intro ⟨q, hq⟩
  have h1 : 3 ^ s * m = 3 ^ s * (3 ^ (t - s) * q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hs.le, hq]
  have hm_eq : m = 3 ^ (t - s) * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1
  exact hm (dvd_trans (dvd_pow_self 3 (by omega : t - s ≠ 0)) ⟨q, hm_eq⟩)

private theorem root_sym_mul_sym (t a b : ℕ) :
    ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ a +
        ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ a)⁻¹) *
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ b +
        ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ b)⁻¹) =
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (a + b) +
        ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (a + b))⁻¹) +
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (if a ≤ b then b - a else a - b) +
        ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^
          (if a ≤ b then b - a else a - b))⁻¹) := by
  set α : TrinomialField t := AdjoinRoot.root (trinomial t)
  have hα0 : α ≠ 0 := root_ne_zero t
  have hmul : (α ^ a + (α ^ a)⁻¹) * (α ^ b + (α ^ b)⁻¹) =
      (α ^ (a + b) + (α ^ (a + b))⁻¹) + (α ^ a * (α ^ b)⁻¹ + (α ^ a)⁻¹ * α ^ b) := by
    rw [pow_add, mul_inv]
    ring
  rw [hmul]
  congr 1
  split_ifs with hle
  · have h1 : (α ^ a)⁻¹ * α ^ b = α ^ (b - a) := by
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero a hα0), ← pow_add, Nat.add_sub_of_le hle]
    have h2 : α ^ a * (α ^ b)⁻¹ = (α ^ (b - a))⁻¹ := by rw [← h1, mul_inv, inv_inv, mul_comm]
    rw [h1, h2, add_comm]
  · have h1 : α ^ a * (α ^ b)⁻¹ = α ^ (a - b) := by
      rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero b hα0), ← pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : (α ^ a)⁻¹ * α ^ b = (α ^ (a - b))⁻¹ := by rw [← h1, mul_inv, inv_inv, mul_comm]
    rw [h1, h2]

/-- Distinct `3`-power symmetric pairs `(α ^ (3 ^ s) + α ^ (-3 ^ s))` and
`(α ^ (3 ^ u * 2 ^ j) + α ^ (-3 ^ u * 2 ^ j))` (`s ≠ u`) are trace-orthogonal against
`α ^ (2 * 3 ^ t)`. -/
theorem trace_cross_terms_zero {t j : ℕ} (s u : Fin t) (hsu : s ≠ u) :
    Algebra.trace (ZMod 2) (TrinomialField t)
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (2 * 3 ^ t) *
        (((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val) +
            ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val))⁻¹) *
          ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ u.val * 2 ^ j) +
            ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ u.val * 2 ^ j))⁻¹))) =
      0 := by
  rw [root_sym_mul_sym, mul_add, map_add, trace_half_sq_mul_add_inv, trace_half_sq_mul_add_inv]
  have hnot3 : ∀ k : ℕ, ¬ 3 ∣ 2 ^ k := fun k h =>
    absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
  have hnot_add : ¬ 3 ^ t ∣ 3 ^ s.val + 3 ^ u.val * 2 ^ j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsu) with hlt | hgt
    · rw [show 3 ^ s.val + 3 ^ u.val * 2 ^ j = 3 ^ s.val * (1 + 3 ^ (u.val - s.val) * 2 ^ j) by
        rw [mul_add, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]]
      refine three_pow_not_dvd_of_lt s.isLt fun hd => ?_
      have h3d : 3 ∣ 3 ^ (u.val - s.val) * 2 ^ j :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : u.val - s.val ≠ 0)) _
      exact absurd ((Nat.dvd_add_left h3d).mp hd) (by decide)
    · rw [show 3 ^ s.val + 3 ^ u.val * 2 ^ j = 3 ^ u.val * (3 ^ (s.val - u.val) + 2 ^ j) by
        rw [mul_add, ← pow_add, Nat.add_sub_of_le hgt.le]]
      refine three_pow_not_dvd_of_lt u.isLt fun hd => ?_
      exact hnot3 j ((Nat.dvd_add_right (dvd_pow_self 3 (by omega : s.val - u.val ≠ 0))).mp hd)
  have hnot_diff : ¬ 3 ^ t ∣ (if 3 ^ s.val ≤ 3 ^ u.val * 2 ^ j then
      3 ^ u.val * 2 ^ j - 3 ^ s.val else 3 ^ s.val - 3 ^ u.val * 2 ^ j) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsu) with hlt | hgt
    · have hle : 3 ^ s.val ≤ 3 ^ u.val * 2 ^ j :=
        le_trans (Nat.pow_le_pow_right (by decide) hlt.le)
          (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j))
      rw [ite_eq_left hle, show 3 ^ u.val * 2 ^ j - 3 ^ s.val =
        3 ^ s.val * (3 ^ (u.val - s.val) * 2 ^ j - 1) by
        rw [Nat.mul_sub, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]]
      refine three_pow_not_dvd_of_lt s.isLt fun hd => ?_
      have h3d : 3 ∣ 3 ^ (u.val - s.val) * 2 ^ j :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : u.val - s.val ≠ 0)) _
      have hpos : 1 ≤ 3 ^ (u.val - s.val) * 2 ^ j :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos j)
      exact absurd ((Nat.dvd_sub_iff_right hpos h3d).mp hd) (by decide)
    · have h3d : 3 ∣ 3 ^ (s.val - u.val) := dvd_pow_self 3 (by omega : s.val - u.val ≠ 0)
      split_ifs with hle
      · rw [show 3 ^ u.val * 2 ^ j - 3 ^ s.val = 3 ^ u.val * (2 ^ j - 3 ^ (s.val - u.val)) by
          rw [Nat.mul_sub, ← pow_add, Nat.add_sub_of_le hgt.le]]
        refine three_pow_not_dvd_of_lt u.isLt fun hd => ?_
        have hmul : 3 ^ u.val * 3 ^ (s.val - u.val) ≤ 3 ^ u.val * 2 ^ j := by
          rwa [← pow_add, Nat.add_sub_of_le hgt.le]
        have hle2 : 3 ^ (s.val - u.val) ≤ 2 ^ j :=
          Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
        exact hnot3 j ((Nat.dvd_sub_iff_left hle2 h3d).mp hd)
      · rw [show 3 ^ s.val - 3 ^ u.val * 2 ^ j = 3 ^ u.val * (3 ^ (s.val - u.val) - 2 ^ j) by
          rw [Nat.mul_sub, ← pow_add, Nat.add_sub_of_le hgt.le]]
        refine three_pow_not_dvd_of_lt u.isLt fun hd => ?_
        have hmul : 3 ^ u.val * 2 ^ j ≤ 3 ^ u.val * 3 ^ (s.val - u.val) := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le]
          omega
        have hle2 : 2 ^ j ≤ 3 ^ (s.val - u.val) :=
          Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
        exact hnot3 j ((Nat.dvd_sub_iff_right hle2 h3d).mp hd)
  rw [ite_eq_right (fun h => hnot_add h.1), ite_eq_right (fun h => hnot_diff h.1), add_zero]

private theorem two_pow_even_mod_three {j : ℕ} (hj : Even j) : 2 ^ j % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hj
  have hpow : 2 ^ (m + m) = 4 ^ m := by
    rw [← two_mul, pow_mul]
    rfl
  rw [hpow]
  clear hpow
  induction m with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem trace_diag_term_even {t j : ℕ} (hj_even : Even j) (s : Fin t) :
    Algebra.trace (ZMod 2) (TrinomialField t)
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (2 * 3 ^ t) *
        (((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val) +
            ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val))⁻¹) *
          ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val * 2 ^ j) +
            ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val * 2 ^ j))⁻¹))) =
      if 3 ^ t ∣ 3 ^ s.val * (2 ^ j - 1) ∧ ¬ 3 ^ (t + 1) ∣ 3 ^ s.val * (2 ^ j - 1) then 1
      else 0 := by
  have hle : 3 ^ s.val ≤ 3 ^ s.val * 2 ^ j :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  rw [root_sym_mul_sym, ite_eq_left hle, mul_add, map_add, trace_half_sq_mul_add_inv,
    trace_half_sq_mul_add_inv]
  have hadd : 3 ^ s.val + 3 ^ s.val * 2 ^ j = 3 ^ s.val * (1 + 2 ^ j) := by ring
  have hsub : 3 ^ s.val * 2 ^ j - 3 ^ s.val = 3 ^ s.val * (2 ^ j - 1) := by
    rw [Nat.mul_sub, mul_one]
  have hnot3 : ¬ 3 ∣ 1 + 2 ^ j := by
    have h2mod := two_pow_even_mod_three hj_even
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    omega
  rw [hadd, hsub, ite_eq_right (fun h => three_pow_not_dvd_of_lt s.isLt hnot3 h.1), zero_add]

/-- For every nonzero even `j < 2 * 3 ^ t`, exactly one `s < t` satisfies
`3 ^ t ∣ 3 ^ s * (2 ^ j - 1)` and `3 ^ (t + 1) ∤ 3 ^ s * (2 ^ j - 1)`. -/
theorem sum_diag_even_nonzero {t j : ℕ} (hj_even : Even j) (hj0 : j ≠ 0)
    (hjlt : j < 2 * 3 ^ t) :
    (∑ s : Fin t,
      if 3 ^ t ∣ 3 ^ s.val * (2 ^ j - 1) ∧ ¬ 3 ^ (t + 1) ∣ 3 ^ s.val * (2 ^ j - 1)
      then (1 : ZMod 2) else 0) = 1 := by
  have hpos : 0 < 2 ^ j - 1 := by
    have : 1 < 2 ^ j := Nat.one_lt_two_pow hj0
    omega
  have h3_dvd : 3 ∣ 2 ^ j - 1 := by
    have h2mod := two_pow_even_mod_three hj_even
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hnot_full : ¬ 3 ^ (t + 1) ∣ 2 ^ j - 1 := by
    intro hd
    have hcast : ((2 : ZMod (3 ^ (t + 1))) ^ j) = 1 := by
      have hsub : ((2 ^ j - 1 : ℕ) : ZMod (3 ^ (t + 1))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hsub
      exact sub_eq_zero.mp hsub
    have hord_dvd := orderOf_dvd_of_pow_eq_one hcast
    rw [orderOf_two_zmod_three_pow] at hord_dvd
    exact hj0 (Nat.eq_zero_of_dvd_of_lt hord_dvd hjlt)
  set v := Nat.factorization (2 ^ j - 1) 3
  have hv_ge : 1 ≤ v :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mp (by simpa using h3_dvd)
  have hv_le : v ≤ t := by
    by_contra hgt
    exact hnot_full ((Nat.pow_dvd_pow 3 (by omega : t + 1 ≤ v)).trans (Nat.ordProj_dvd _ 3))
  let target : Fin t := ⟨t - v, by omega⟩
  have hiff : ∀ s : Fin t,
      (3 ^ t ∣ 3 ^ s.val * (2 ^ j - 1) ∧ ¬ 3 ^ (t + 1) ∣ 3 ^ s.val * (2 ^ j - 1)) ↔
        s = target := fun s => by
    have hne : 3 ^ s.val * (2 ^ j - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by decide)) hpos.ne'
    have hfac : (3 ^ s.val * (2 ^ j - 1)).factorization 3 = s.val + v := by
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hpos.ne', add_apply,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    rw [Nat.prime_three.pow_dvd_iff_le_factorization hne,
      Nat.prime_three.pow_dvd_iff_le_factorization hne, hfac, Fin.ext_iff]
    change (t ≤ s.val + v ∧ ¬ t + 1 ≤ s.val + v) ↔ s.val = t - v
    omega
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ target]
  simp

/-- Even-shift Frobenius trace law for `selfDualNormalGen t`: for even `j < 2 * 3 ^ t`,
`Tr(β_t * β_t ^ (2 ^ j)) = if j = 0 then 1 else 0`. -/
theorem trace_selfDualNormalGen_mul_frob_even {t j : ℕ} (hj_even : Even j)
    (hjlt : j < 2 * 3 ^ t) :
    Algebra.trace (ZMod 2) (TrinomialField t)
      ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (2 * 3 ^ t) *
        ((1 + ∑ s : Fin t,
            ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val) +
              ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ s.val))⁻¹)) *
          (1 + ∑ u : Fin t,
            ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ u.val * 2 ^ j) +
              ((AdjoinRoot.root (trinomial t) : TrinomialField t) ^
                (3 ^ u.val * 2 ^ j))⁻¹)))) =
      if j = 0 then 1 else 0 := by
  set α : TrinomialField t := AdjoinRoot.root (trinomial t)
  set S1 := ∑ s : Fin t, (α ^ (3 ^ s.val) + (α ^ (3 ^ s.val))⁻¹)
  set S2 := ∑ u : Fin t, (α ^ (3 ^ u.val * 2 ^ j) + (α ^ (3 ^ u.val * 2 ^ j))⁻¹)
  rw [show α ^ (2 * 3 ^ t) * ((1 + S1) * (1 + S2)) =
      α ^ (2 * 3 ^ t) + α ^ (2 * 3 ^ t) * S1 + α ^ (2 * 3 ^ t) * S2 +
        α ^ (2 * 3 ^ t) * (S1 * S2) by ring,
    map_add, map_add, map_add]
  have htr_base : Algebra.trace (ZMod 2) (TrinomialField t) (α ^ (2 * 3 ^ t)) = 1 := by
    refine trace_root_pow_of_dvd (dvd_mul_left _ 2) fun ⟨q, hq⟩ => ?_
    have hval : 3 ^ t * 2 = 3 ^ t * (3 * q) := by
      rw [pow_succ] at hq
      linarith
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hval
    omega
  have htr_S1 : Algebra.trace (ZMod 2) (TrinomialField t) (α ^ (2 * 3 ^ t) * S1) = 0 := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun s _ => by
      rw [trace_half_sq_mul_add_inv, ite_eq_right]
      exact fun h => three_pow_not_dvd_of_lt s.isLt (by decide : ¬ 3 ∣ 1) (by simpa using h.1)
  have htr_S2 : Algebra.trace (ZMod 2) (TrinomialField t) (α ^ (2 * 3 ^ t) * S2) = 0 := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun u _ => by
      rw [trace_half_sq_mul_add_inv, ite_eq_right]
      exact fun h => three_pow_not_dvd_of_lt u.isLt
        (fun hd => absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by decide)) h.1
  have htr_prod : Algebra.trace (ZMod 2) (TrinomialField t) (α ^ (2 * 3 ^ t) * (S1 * S2)) =
      ∑ s : Fin t,
        if 3 ^ t ∣ 3 ^ s.val * (2 ^ j - 1) ∧ ¬ 3 ^ (t + 1) ∣ 3 ^ s.val * (2 ^ j - 1)
        then 1 else 0 := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single s]
    · exact trace_diag_term_even hj_even s
    · exact fun u _ hus => trace_cross_terms_zero s u hus.symm
    · exact fun hm => absurd (Finset.mem_univ _) hm
  rw [htr_base, htr_S1, htr_S2, add_zero, add_zero, htr_prod]
  by_cases hj0 : j = 0
  · simp only [hj0, pow_zero, Nat.sub_self, mul_zero, dvd_zero, not_true_eq_false, and_false,
      ↓reduceIte, Finset.sum_const_zero, add_zero]
  · rw [ite_eq_right hj0, sum_diag_even_nonzero hj_even hj0 hjlt]
    exact CharTwo.add_self_eq_zero _

/-- **Explicit self-dual normal basis certification for `TrinomialField t`**: for every `t : ℕ`,
`selfDualNormalGen t` generates a self-dual normal basis of `TrinomialField t` over `ZMod 2`. -/
theorem isSelfDualNormalElem_selfDualNormalGen (t : ℕ) :
    IsSelfDualNormalElem (TrinomialField t) (selfDualNormalGen t) := by
  set α : TrinomialField t := AdjoinRoot.root (trinomial t)
  set ω : TrinomialField t := α ^ (3 ^ t)
  set γ : TrinomialField t := 1 + ∑ s : Fin t, (α ^ (3 ^ s.val) + (α ^ (3 ^ s.val))⁻¹)
  have hβ_eq : selfDualNormalGen t = ω * γ := by
    dsimp only [selfDualNormalGen, ω, γ]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have hle : 3 ^ s.val ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) s.isLt.le
    have hsub : α ^ (3 ^ t) * (α ^ (3 ^ s.val))⁻¹ = α ^ (3 ^ t - 3 ^ s.val) := by
      rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (root_ne_zero t)), ← pow_add,
        Nat.sub_add_cancel hle]
    rw [mul_add, ← pow_add, hsub, add_comm]
  have hγ_fix : γ ^ (2 ^ (3 ^ t)) = γ := by
    dsimp only [γ]
    rw [add_pow_char_pow, one_pow, sum_pow_two_pow]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [add_pow_char_pow, inv_pow, ← pow_mul, mul_comm (3 ^ s.val), pow_mul,
      root_pow_two_pow_half, inv_pow, inv_inv, add_comm]
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← pow_mul, ← pow_succ, root_pow_three_pow_succ]
  have hω_pow : ∀ j : ℕ, ω ^ (2 ^ j) = if Even j then ω else ω ^ 2 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, ih]
      by_cases hj : Even j
      · simp [hj, show ¬ Even (j + 1) by simpa [Nat.even_add_one] using hj]
      · have h4 : (ω ^ 2) ^ 2 = ω := by
          calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
            _ = ω := by rw [hω3, one_mul]
        simp [hj, show Even (j + 1) by simpa [Nat.even_add_one] using hj, h4]
  rw [isSelfDualNormalElem_iff_zero]
  intro j
  rw [hβ_eq, mul_pow, show ω * γ * (ω ^ (2 ^ j.val) * γ ^ (2 ^ j.val)) =
    (ω * ω ^ (2 ^ j.val)) * (γ * γ ^ (2 ^ j.val)) by ring, hω_pow j.val]
  by_cases hj_even : Even j.val
  · simp only [hj_even, ↓reduceIte]
    have hω2 : ω * ω = α ^ (2 * 3 ^ t) := by
      dsimp only [ω]
      rw [← pow_add, two_mul]
    have hγ_pow : γ ^ (2 ^ j.val) =
        1 + ∑ u : Fin t, (α ^ (3 ^ u.val * 2 ^ j.val) + (α ^ (3 ^ u.val * 2 ^ j.val))⁻¹) := by
      dsimp only [γ]
      rw [add_pow_char_pow, one_pow, sum_pow_two_pow]
      congr 1
      refine Finset.sum_congr rfl fun u _ => by rw [add_pow_char_pow, inv_pow, ← pow_mul]
    rw [hω2, hγ_pow]
    exact trace_selfDualNormalGen_mul_frob_even hj_even (by simpa [finrank] using j.isLt)
  · simp only [hj_even, ↓reduceIte]
    rw [ite_eq_right (fun h : j.val = 0 => hj_even (h ▸ Even.zero)),
      show ω * ω ^ 2 = ω ^ 3 by ring, hω3, one_mul]
    refine trace_of_pow_half_eq_self ?_
    rw [mul_pow, ← pow_mul γ (2 ^ j.val), mul_comm (2 ^ j.val), pow_mul γ (2 ^ (3 ^ t)),
      hγ_fix]

/-- Explicit self-dual normal `Module.Basis` of `TrinomialField t` over `ZMod 2`. -/
@[expose] noncomputable def selfDualNormalBasis (t : ℕ) :
    Module.Basis (Fin (Module.finrank (ZMod 2) (TrinomialField t))) (ZMod 2) (TrinomialField t) :=
  (isSelfDualNormalElem_selfDualNormalGen t).basis

/-- `selfDualNormalBasis t` is a self-dual basis of `TrinomialField t` over `ZMod 2`. -/
theorem isSelfDualBasis_selfDualNormalBasis (t : ℕ) :
    IsSelfDualBasis (selfDualNormalBasis t) :=
  (isSelfDualNormalElem_selfDualNormalGen t).isSelfDualBasis

/-- The `i`-th element of `selfDualNormalBasis t` is `(selfDualNormalGen t) ^ (2 ^ i.val)`. -/
@[simp, scoped grind =]
theorem selfDualNormalBasis_apply (t : ℕ)
    (i : Fin (Module.finrank (ZMod 2) (TrinomialField t))) :
    selfDualNormalBasis t i = (selfDualNormalGen t) ^ (2 ^ i.val) :=
  (isSelfDualNormalElem_selfDualNormalGen t).basis_apply i

/-- The power-basis coordinate code of `α ^ j` (`j < 2 * 3 ^ t`) is `2 ^ j`. -/
theorem val_equivFin_root_pow {t j : ℕ} (hj : j < 2 * 3 ^ t) :
    (equivFin t ((AdjoinRoot.root (trinomial t)) ^ j)).val = 2 ^ j := by
  have hbit : ∀ i : Fin (2 * 3 ^ t),
      equivBits t ((AdjoinRoot.root (trinomial t)) ^ j) i = decide (i.val = j) := fun i => by
    rw [equivBits_apply, ← basis_apply t ⟨j, hj⟩, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i.val = j
    · have : i = (⟨j, hj⟩ : Fin (2 * 3 ^ t)) := Fin.ext hij
      rw [ite_eq_left this, decide_eq_true hij]
      rfl
    · have : i ≠ (⟨j, hj⟩ : Fin (2 * 3 ^ t)) := fun heq => hij (congrArg Fin.val heq)
      rw [ite_eq_right this, decide_eq_false hij]
      rfl
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 2 * 3 ^ t
  · have htb : (equivFin t ((AdjoinRoot.root (trinomial t)) ^ j)).val.testBit k =
        equivBits t ((AdjoinRoot.root (trinomial t)) ^ j) ⟨k, hk⟩ := by
      have h := congrFun
        ((BitString.equivFin (2 * 3 ^ t)).symm_apply_apply
          (equivBits t ((AdjoinRoot.root (trinomial t)) ^ j))).symm ⟨k, hk⟩
      rw [h, BitString.equivFin_symm_apply]
      rfl
    rw [htb, hbit, Nat.testBit_two_pow]
    simp [eq_comm]
  · rw [Nat.testBit_lt_two_pow ((equivFin t _).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_two_pow, decide_eq_false (by omega)]

private theorem add_two_pow_eq_xor_of_testBit_false :
    ∀ {j n : ℕ}, n.testBit j = false → 2 ^ j + n = 2 ^ j ^^^ n
  | 0, n, h => by
    have hmod : n % 2 = 0 := by
      rw [Nat.testBit_zero] at h
      simpa using h
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [pow_zero, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have h1 : (1 + n) % 2 = 1 := by omega
      simp [hmod, h1]
    | succ k =>
      rw [pow_zero, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (1 + n) / 2 = n / 2 := by omega
      simp [hdiv]
  | j + 1, n, h => by
    have hhalf : (n / 2).testBit j = false := by
      rwa [Nat.testBit_succ] at h
    have ih := add_two_pow_eq_xor_of_testBit_false hhalf
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have hpow2 : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]
        omega
      have hadd2 : (2 ^ (j + 1) + n) % 2 = n % 2 := by omega
      simp [hpow2, hadd2]
    | succ k =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv1 : (2 ^ (j + 1) + n) / 2 = 2 ^ j + n / 2 := by
        rw [pow_succ]
        omega
      have hdiv2 : 2 ^ (j + 1) / 2 = 2 ^ j := by
        rw [pow_succ]
        omega
      rw [hdiv1, hdiv2, ih, Nat.testBit_xor]

private theorem testBit_sum_two_pow (S : Finset ℕ) :
    ∀ k : ℕ, (∑ j ∈ S, 2 ^ j).testBit k = decide (k ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp
  | insert a S ha ih =>
    intro k
    rw [Finset.sum_insert ha, add_two_pow_eq_xor_of_testBit_false (by
      rw [ih a]
      simp [ha]),
      Nat.testBit_xor, Nat.testBit_two_pow, ih k]
    by_cases hka : k = a
    · subst hka
      simp [ha]
    · simp [hka, Ne.symm hka]

/-- Any sum of distinct power-basis elements `α ^ j` (`j ∈ S ⊆ [0, 2 * 3 ^ t)`) has coordinate
code `∑ j ∈ S, 2 ^ j`. -/
theorem val_equivFin_sum_root_pow {t : ℕ} (S : Finset ℕ)
    (hS : ∀ j ∈ S, j < 2 * 3 ^ t) :
    (equivFin t (∑ j ∈ S, (AdjoinRoot.root (trinomial t)) ^ j)).val = ∑ j ∈ S, 2 ^ j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 2 * 3 ^ t
    · have h := congrFun
        ((BitString.equivFin (2 * 3 ^ t)).symm_apply_apply (equivBits t 0)).symm ⟨k, hk⟩
      have htb : (equivFin t 0).val.testBit k = equivBits t 0 ⟨k, hk⟩ := by
        rw [h, BitString.equivFin_symm_apply]
        rfl
      rw [htb, map_zero, Nat.zero_testBit]
      rfl
    · rw [Nat.testBit_lt_two_pow ((equivFin t 0).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_equivFin_add,
      val_equivFin_root_pow (hS a (Finset.mem_insert_self a S)),
      ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)),
      add_two_pow_eq_xor_of_testBit_false (by
        rw [testBit_sum_two_pow]
        simp [ha])]

/-- The power-basis coordinate code of `selfDualNormalGen t` equals `selfDualNormalGenCode t`. -/
theorem val_equivFin_selfDualNormalGen (t : ℕ) :
    (equivFin t (selfDualNormalGen t)).val = selfDualNormalGenCode t := by
  classical
  let S : Finset ℕ := insert (3 ^ t)
    ((Finset.range t).biUnion fun s => {3 ^ t - 3 ^ s, 3 ^ t + 3 ^ s})
  have hdisj_pair : ∀ s ∈ Finset.range t, 3 ^ t - 3 ^ s ≠ 3 ^ t + 3 ^ s := fun s hs => by
    have hpos : 0 < 3 ^ s := Nat.pow_pos (by decide)
    have hle : 3 ^ s ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hs).le
    omega
  have hdisj_bi : Set.PairwiseDisjoint (Finset.range t : Set ℕ)
      (fun s => ({3 ^ t - 3 ^ s, 3 ^ t + 3 ^ s} : Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint ({3 ^ t - 3 ^ s₁, 3 ^ t + 3 ^ s₁} : Finset ℕ) {3 ^ t - 3 ^ s₂, 3 ^ t + 3 ^ s₂}
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hlt₁ : 3 ^ s₁ < 3 ^ t := Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hs₁)
    have hlt₂ : 3 ^ s₂ < 3 ^ t := Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hs₂)
    have hpos₁ : 0 < 3 ^ s₁ := Nat.pow_pos (by decide)
    have hpos₂ : 0 < 3 ^ s₂ := Nat.pow_pos (by decide)
    have hpow_ne : 3 ^ s₁ ≠ 3 ^ s₂ := fun h =>
      hne (Nat.pow_right_injective (by decide : 1 < 3) h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
  have hnot_mem : 3 ^ t ∉ (Finset.range t).biUnion fun s => {3 ^ t - 3 ^ s, 3 ^ t + 3 ^ s} := by
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      not_exists, not_and]
    intro s hs h
    have hpos : 0 < 3 ^ s := Nat.pow_pos (by decide)
    have hlt : 3 ^ s < 3 ^ t := Nat.pow_lt_pow_right (by decide) hs
    rcases h with h | h <;> omega
  have hS_lt : ∀ j ∈ S, j < 2 * 3 ^ t := by
    intro j hj
    simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_singleton] at hj
    rcases hj with rfl | ⟨s, hs, rfl | rfl⟩
    · exact three_pow_lt_two_mul_three_pow t
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (three_pow_lt_two_mul_three_pow t)
    · have hlt : 3 ^ s < 3 ^ t := Nat.pow_lt_pow_right (by decide) hs
      omega
  have hgen : selfDualNormalGen t = ∑ j ∈ S, (AdjoinRoot.root (trinomial t)) ^ j := by
    dsimp only [selfDualNormalGen, S]
    rw [Finset.sum_insert hnot_mem, Finset.sum_biUnion hdisj_bi,
      Fin.sum_univ_eq_sum_range (fun s =>
        (AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ t - 3 ^ s) +
          (AdjoinRoot.root (trinomial t) : TrinomialField t) ^ (3 ^ t + 3 ^ s))]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_pair (hdisj_pair s hs)]
  have hcode : selfDualNormalGenCode t = ∑ j ∈ S, 2 ^ j := by
    dsimp only [selfDualNormalGenCode, S]
    rw [Finset.sum_insert hnot_mem, Finset.sum_biUnion hdisj_bi]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_pair (hdisj_pair s hs)]
  rw [hgen, hcode]
  exact val_equivFin_sum_root_pow S hS_lt

/-- `selfDualNormalGenCode t` is strictly less than `2 ^ (2 * 3 ^ t)`. -/
theorem selfDualNormalGenCode_lt (t : ℕ) : selfDualNormalGenCode t < 2 ^ (2 * 3 ^ t) := by
  rw [← val_equivFin_selfDualNormalGen]
  exact (equivFin t (selfDualNormalGen t)).isLt

end Cslib.TrinomialField
