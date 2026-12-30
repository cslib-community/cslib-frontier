/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Ring

/-!
# Explicit binary irreducible trinomials and Frobenius trace on `TrinomialField`

Builds on `CslibFrontier.Foundations.FieldTheory.Finite.Trinomial` (where `Cslib.trinomial t`
equals `X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1 = Φ_{3 ^ (t + 1)}(X)` and is proved irreducible over
`ZMod 2` for every `t : ℕ`) to supply:

1. Explicit coefficient bit-list (`Cslib.trinomialBits`) and natural-code
   (`Cslib.trinomialPolyCode`) representations of the degree-`2 * 3 ^ t` irreducible trinomial
   family, together with degree density (`Cslib.exists_trinomial_degree_between`) and
   non-divisibility by `4` (`Cslib.not_four_dvd_two_mul_three_pow`).
2. Root-of-unity and Frobenius structure of `Cslib.TrinomialField t`: the generator
   `α = AdjoinRoot.root (trinomial t)` satisfies `α ^ (3 ^ (t + 1)) = 1` and
   `α ^ (2 ^ (3 ^ t)) = α⁻¹`, with exact trace
   `Algebra.trace (ZMod 2) (TrinomialField t) (α ^ m) = 1 ↔ 3 ^ t ∣ m ∧ ¬ 3 ^ (t + 1) ∣ m`.
3. Single-bit Frobenius trace law (`Cslib.TrinomialField.trace_eq_testBit_equivFin`): in the power
   basis of `TrinomialField t`, the field trace of any element is bit `3 ^ t` of its `equivFin`
   coordinate word.

For odd prime degrees `q ≥ 3`, deterministic irreducible polynomials over `𝔽₂` are already proved
in `CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupIrreducible` ([Shoup1990]).

## Main definitions

* `Cslib.trinomialBits`: coefficient bit list of `X ^ (2 * r) + X ^ r + 1`.
* `Cslib.trinomialPolyCode`: natural-number code `2 ^ (2 * r) + 2 ^ r + 1` of
  `X ^ (2 * r) + X ^ r + 1`.

## Main results

* `Cslib.polyOfBits_trinomialBits_three_pow`, `Cslib.irreducible_polyOfBits_trinomialBits`,
  `Cslib.natDegree_polyOfBits_trinomialBits`: bit-list irreducibility and degree `2 * 3 ^ t`.
* `Cslib.polyOfCode_trinomialPolyCode_three_pow`: natural-code agreement with `Cslib.trinomial t`.
* `Cslib.not_four_dvd_two_mul_three_pow`, `Cslib.exists_trinomial_degree_between`: every `n ≥ 1`
  admits a trinomial degree `k = 2 * 3 ^ t ∈ [n, 3 * n]` with `4 ∤ k`.
* `Cslib.TrinomialField.root_pow_three_pow_succ`, `Cslib.TrinomialField.root_pow_two_pow_half`:
  `α ^ (3 ^ (t + 1)) = 1` and `α ^ (2 ^ (3 ^ t)) = α⁻¹`.
* `Cslib.TrinomialField.trace_root_pow_of_not_dvd`, `Cslib.TrinomialField.trace_root_pow_of_dvd`,
  `Cslib.TrinomialField.trace_root_pow`: exact trace of every power `α ^ m`.
* `Cslib.TrinomialField.trace_eq_equivBits_half`, `Cslib.TrinomialField.trace_eq_testBit_equivFin`:
  the trace over `ZMod 2` on `TrinomialField t` is the single coordinate bit at index `3 ^ t`.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*, Section 2.4 and Chapter 3][LidlNiederreiter1997]
* [V. Shoup, *New algorithms for finding irreducible polynomials over finite fields*][Shoup1990]
* Directly reuses `Cslib.trinomial`, `Cslib.irreducible_trinomial`,
  `Cslib.orderOf_two_zmod_three_pow`, and `Cslib.TrinomialField` authored by Renfei Zhou in
  `CslibFrontier/Foundations/FieldTheory/Finite/Trinomial.lean`
  (https://github.com/cslib-community/cslib-frontier, Apache-2.0,
  commit `5b42e6c0d7f1867f7bfc181de95160298dd7cf8b`).
* Part of the broader `MIP* = RE` formalization architecture referencing Thomas Vidick's
  `vidick/MIPRE-formalization` (https://github.com/vidick/MIPRE-formalization, Apache-2.0,
  commit `5926bdff5db621f44682a101007ef2fe3ae8d970`; used strictly as a mathematical/architecture
  reference, with no code copied in this module).
-/

public section

namespace Cslib

open BitString Polynomial

/-! ### Explicit bit-list and code representations of `X ^ (2 * r) + X ^ r + 1` -/

/-- Coefficient bit list (constant term first) of the binary trinomial `X ^ (2 * r) + X ^ r + 1`
for `r > 0`. -/
@[expose] def trinomialBits (r : ℕ) : List Bool :=
  (List.range (2 * r + 1)).map fun i => decide (i = 0 ∨ i = r ∨ i = 2 * r)

/-- Natural-number polynomial code `2 ^ (2 * r) + 2 ^ r + 1` of `X ^ (2 * r) + X ^ r + 1`
for `r > 0`. -/
@[expose] def trinomialPolyCode (r : ℕ) : ℕ :=
  2 ^ (2 * r) + 2 ^ r + 1

/-- The coefficient bit list of the degree-`2 * r` trinomial has length `2 * r + 1`. -/
@[simp, scoped grind =]
theorem length_trinomialBits (r : ℕ) : (trinomialBits r).length = 2 * r + 1 := by
  simp [trinomialBits]

/-- In-bounds bit lookup in `trinomialBits r`. -/
@[simp, scoped grind =]
theorem getElem_trinomialBits (r i : ℕ) (hi : i < (trinomialBits r).length) :
    (trinomialBits r)[i] = decide (i = 0 ∨ i = r ∨ i = 2 * r) := by
  simp [trinomialBits]

/-- Optional bit lookup in `trinomialBits r`. -/
@[simp, scoped grind =]
theorem getElem?_trinomialBits (r i : ℕ) :
    (trinomialBits r)[i]? =
      if i < 2 * r + 1 then some (decide (i = 0 ∨ i = r ∨ i = 2 * r)) else none := by
  by_cases hi : i < 2 * r + 1
  · simp [trinomialBits, hi]
  · simp [trinomialBits, hi]

/-- Bit lookup with default `false` in `trinomialBits r`. -/
theorem getD_trinomialBits (r i : ℕ) :
    (trinomialBits r).getD i false = decide (i = 0 ∨ i = r ∨ i = 2 * r) := by
  rw [List.getD_eq_getElem?_getD, getElem?_trinomialBits]
  by_cases hi : i < 2 * r + 1
  · simp [hi]
  · simp only [hi, ↓reduceIte, Option.getD_none]
    symm
    exact decide_eq_false (by omega)

/-- For `r > 0`, `polyOfBits (trinomialBits r)` is `X ^ (2 * r) + X ^ r + 1`. -/
theorem polyOfBits_trinomialBits {r : ℕ} (hr : 0 < r) :
    polyOfBits (trinomialBits r) = (X : (ZMod 2)[X]) ^ (2 * r) + X ^ r + 1 := by
  ext i
  rw [coeff_polyOfBits, getD_trinomialBits, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow,
    coeff_one]
  by_cases h0 : i = 0
  · simp [h0, show (0 : ℕ) ≠ r by omega, show (0 : ℕ) ≠ 2 * r by omega]
  · by_cases hr' : i = r
    · simp [hr', show r ≠ 0 by omega, show r ≠ 2 * r by omega]
    · by_cases h2r : i = 2 * r
      · simp [h2r, show 2 * r ≠ r by omega, show r ≠ 0 by omega]
      · simp [h0, hr', h2r]

/-- At `r = 3 ^ t`, `polyOfBits (trinomialBits (3 ^ t))` equals `trinomial t`. -/
@[simp]
theorem polyOfBits_trinomialBits_three_pow (t : ℕ) :
    polyOfBits (trinomialBits (3 ^ t)) = trinomial t :=
  polyOfBits_trinomialBits (Nat.pow_pos (by decide))

/-- `polyOfBits (trinomialBits (3 ^ t))` is irreducible over `ZMod 2` for every `t : ℕ`. -/
theorem irreducible_polyOfBits_trinomialBits (t : ℕ) :
    Irreducible (polyOfBits (trinomialBits (3 ^ t))) := by
  rw [polyOfBits_trinomialBits_three_pow]
  exact irreducible_trinomial t

/-- `polyOfBits (trinomialBits (3 ^ t))` has degree `2 * 3 ^ t`. -/
theorem natDegree_polyOfBits_trinomialBits (t : ℕ) :
    (polyOfBits (trinomialBits (3 ^ t))).natDegree = 2 * 3 ^ t := by
  rw [polyOfBits_trinomialBits_three_pow]
  exact natDegree_trinomial t

private theorem polyOfCode_add_of_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) :
    polyOfCode (b * 2 ^ k + a) = X ^ k * polyOfCode b + polyOfCode a := by
  have hsp := polyOfCode_eq_and_add_shiftRight (b * 2 ^ k + a) k
  have hand : (b * 2 ^ k + a) &&& (2 ^ k - 1) = a := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
  have hshr : (b * 2 ^ k + a) >>> k = b := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm b (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, add_zero]
  rw [hand, hshr] at hsp
  exact hsp.trans (add_comm _ _)

/-- For `r > 0`, `polyOfCode (trinomialPolyCode r)` equals `X ^ (2 * r) + X ^ r + 1`. -/
theorem polyOfCode_trinomialPolyCode {r : ℕ} (hr : 0 < r) :
    polyOfCode (trinomialPolyCode r) = (X : (ZMod 2)[X]) ^ (2 * r) + X ^ r + 1 := by
  have h1 : 1 < 2 ^ r := Nat.one_lt_two_pow hr.ne'
  have h2 : 2 ^ r + 1 < 2 ^ (2 * r) := by
    have hr1 : 2 ≤ 2 ^ r := h1
    rw [two_mul, pow_add]
    nlinarith
  have hlow : polyOfCode (2 ^ r + 1) = X ^ r + 1 := by
    simpa [polyOfCode_one] using polyOfCode_add_of_lt_two_pow (b := 1) h1
  have hfull : polyOfCode (2 ^ (2 * r) + (2 ^ r + 1)) = X ^ (2 * r) + polyOfCode (2 ^ r + 1) := by
    simpa [polyOfCode_one] using polyOfCode_add_of_lt_two_pow (b := 1) h2
  rw [trinomialPolyCode, add_assoc, hfull, hlow, ← add_assoc]

/-- At `r = 3 ^ t`, `polyOfCode (trinomialPolyCode (3 ^ t))` equals `trinomial t`. -/
@[simp]
theorem polyOfCode_trinomialPolyCode_three_pow (t : ℕ) :
    polyOfCode (trinomialPolyCode (3 ^ t)) = trinomial t :=
  polyOfCode_trinomialPolyCode (Nat.pow_pos (by decide))

/-! ### Non-divisibility by `4` and degree density of `2 * 3 ^ t` -/

/-- No trinomial degree `2 * 3 ^ t` is divisible by `4`. -/
theorem not_four_dvd_two_mul_three_pow (t : ℕ) : ¬ 4 ∣ 2 * 3 ^ t := by
  intro ⟨q, hq⟩
  have h2 : 2 ∣ 3 ^ t := ⟨q, by omega⟩
  exact absurd (Nat.prime_two.dvd_of_dvd_pow h2) (by decide)

/-- Every target degree `n ≥ 1` admits a trinomial degree `k = 2 * 3 ^ t` in `[n, 3 * n]` with
`4 ∤ k`. -/
theorem exists_trinomial_degree_between {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℕ, n ≤ 2 * 3 ^ t ∧ 2 * 3 ^ t ≤ 3 * n ∧ ¬ 4 ∣ 2 * 3 ^ t := by
  classical
  have hex : ∃ t : ℕ, n ≤ 2 * 3 ^ t :=
    ⟨n, le_trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3))) (by omega)⟩
  set t := Nat.find hex
  have hge : n ≤ 2 * 3 ^ t := Nat.find_spec hex
  refine ⟨t, hge, ?_, not_four_dvd_two_mul_three_pow t⟩
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · rw [ht0]
    omega
  · have hlt : 2 * 3 ^ (t - 1) < n := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
    have hpow : 3 ^ t = 3 ^ (t - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel htpos]
    omega

/-! ### Root-of-unity structure and exact Frobenius trace in `TrinomialField t` -/

namespace TrinomialField

/-- `TrinomialField t` has `ZMod 2`-dimension `2 * 3 ^ t`. -/
@[simp]
theorem finrank (t : ℕ) : Module.finrank (ZMod 2) (TrinomialField t) = 2 * 3 ^ t := by
  rw [Module.finrank_eq_card_basis (basis t), Fintype.card_fin]

/-- The defining trinomial relation `α ^ (2 * 3 ^ t) + α ^ (3 ^ t) + 1 = 0`. -/
theorem root_sq_half_add (t : ℕ) :
    (AdjoinRoot.root (trinomial t)) ^ (2 * 3 ^ t) +
      (AdjoinRoot.root (trinomial t)) ^ (3 ^ t) + 1 = 0 := by
  have h : AdjoinRoot.mk (trinomial t) (X ^ (2 * 3 ^ t) + X ^ (3 ^ t) + 1) = 0 :=
    AdjoinRoot.mk_self
  simpa only [map_add, map_pow, AdjoinRoot.mk_X, map_one] using h

/-- The root `α` of `trinomial t` satisfies `α ^ (3 ^ (t + 1)) = 1`. -/
theorem root_pow_three_pow_succ (t : ℕ) :
    (AdjoinRoot.root (trinomial t)) ^ (3 ^ (t + 1)) = 1 := by
  have h := congrArg (AdjoinRoot.mk (trinomial t)) (mul_trinomial_eq t)
  simp only [map_mul, map_add, map_pow, AdjoinRoot.mk_X, map_one, AdjoinRoot.mk_self,
    mul_zero] at h
  exact CharTwo.add_eq_zero.mp h.symm

/-- The root `α` of `trinomial t` is nonzero. -/
theorem root_ne_zero (t : ℕ) : AdjoinRoot.root (trinomial t) ≠ 0 := by
  intro h0
  have h := root_pow_three_pow_succ t
  rw [h0, zero_pow (pow_ne_zero (t + 1) (by decide : (3 : ℕ) ≠ 0))] at h
  exact zero_ne_one h

/-- Exponents of `AdjoinRoot.root (trinomial t)` depend only on their residue modulo
`3 ^ (t + 1)`. -/
theorem root_pow_mod (t m : ℕ) :
    (AdjoinRoot.root (trinomial t)) ^ m =
      (AdjoinRoot.root (trinomial t)) ^ (m % 3 ^ (t + 1)) := by
  conv_lhs => rw [← Nat.div_add_mod m (3 ^ (t + 1))]
  rw [pow_add, pow_mul, root_pow_three_pow_succ, one_pow, one_mul]

/-- The half-power `α ^ (3 ^ t)` is not equal to `1`. -/
theorem root_pow_half_ne_one (t : ℕ) :
    (AdjoinRoot.root (trinomial t)) ^ (3 ^ t) ≠ 1 := by
  intro h1
  have hrel := root_sq_half_add t
  rw [two_mul, pow_add, h1, mul_one, CharTwo.add_self_eq_zero, zero_add] at hrel
  exact one_ne_zero hrel

/-- The square of `α ^ (3 ^ t)` is not equal to `1`. -/
theorem root_pow_two_mul_half_ne_one (t : ℕ) :
    (AdjoinRoot.root (trinomial t)) ^ (2 * 3 ^ t) ≠ 1 := by
  intro h1
  have hrel := root_sq_half_add t
  rw [h1, add_comm 1 _, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hrel
  exact pow_ne_zero (3 ^ t) (root_ne_zero t) hrel

private theorem isUnit_zmod_three_pow_of_cast_ne_zero {t : ℕ} {z : ZMod (3 ^ (t + 1))}
    (hz : ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero t)) (ZMod 3) z ≠ 0) : IsUnit z := by
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
  refine ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 => hz ?_).symm).pow_right (t + 1)
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_eq_zero_iff z.val 3).mpr h3

private theorem zmod_three_pow_two_pow_half (t : ℕ) :
    (2 : ZMod (3 ^ (t + 1))) ^ (3 ^ t) = -1 := by
  have hord := orderOf_two_zmod_three_pow t
  have hsq : ((2 : ZMod (3 ^ (t + 1))) ^ (3 ^ t)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one]
  set y : ZMod (3 ^ (t + 1)) := (2 : ZMod (3 ^ (t + 1))) ^ (3 ^ t)
  have hmul : (y - 1) * (y + 1) = 0 := by linear_combination hsq
  have hpow3 : ∀ k : ℕ, (2 : ZMod 3) ^ (3 ^ k) = 2 := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, pow_mul, ih]
      decide
  have hy3 : ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero t)) (ZMod 3) y = 2 := by
    dsimp only [y]
    rw [map_pow, map_ofNat]
    exact hpow3 t
  have hy_sub_unit : IsUnit (y - 1) := isUnit_zmod_three_pow_of_cast_ne_zero <| by
    rw [map_sub, map_one, hy3]
    decide
  exact eq_neg_of_add_eq_zero_left (hy_sub_unit.mul_right_eq_zero.mp hmul)

/-- Half-period Frobenius inverts the trinomial generator: `α ^ (2 ^ (3 ^ t)) = α⁻¹`. -/
theorem root_pow_two_pow_half (t : ℕ) :
    (AdjoinRoot.root (trinomial t)) ^ (2 ^ (3 ^ t)) = (AdjoinRoot.root (trinomial t))⁻¹ := by
  have hmod : (2 ^ (3 ^ t) + 1) % 3 ^ (t + 1) = 0 := by
    have h0 : ((2 ^ (3 ^ t) + 1 : ℕ) : ZMod (3 ^ (t + 1))) = 0 := by
      push_cast
      rw [zmod_three_pow_two_pow_half, neg_add_cancel]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, root_pow_mod, hmod, pow_zero]

private theorem two_coprime_three_pow (t : ℕ) : Nat.Coprime 2 (3 ^ (t + 1)) :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
    absurd (Nat.prime_two.dvd_of_dvd_pow h2) (by decide)

private theorem pow_two_bijective_units (t : ℕ) :
    Function.Bijective (fun i : Fin (2 * 3 ^ t) =>
      (ZMod.unitOfCoprime 2 (two_coprime_three_pow t) : (ZMod (3 ^ (t + 1)))ˣ) ^ i.val) := by
  set u : (ZMod (3 ^ (t + 1)))ˣ := ZMod.unitOfCoprime 2 (two_coprime_three_pow t)
  have hord : orderOf u = 2 * 3 ^ t := by
    rw [← orderOf_injective (Units.coeHom (ZMod (3 ^ (t + 1)))) Units.coeHom_injective]
    exact orderOf_two_zmod_three_pow t
  have hinj : Function.Injective (fun i : Fin (2 * 3 ^ t) => u ^ i.val) := fun i j hij =>
    Fin.ext (pow_injOn_Iio_orderOf
      (Nat.lt_of_lt_of_eq i.isLt hord.symm) (Nat.lt_of_lt_of_eq j.isLt hord.symm) hij)
  have hcard : Fintype.card (Fin (2 * 3 ^ t)) = Fintype.card (ZMod (3 ^ (t + 1)))ˣ := by
    rw [Fintype.card_fin, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos t), Nat.succ_sub_one, mul_comm]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem sum_frob_root_pow_eq_units_sum (t m : ℕ) :
    ∑ i ∈ Finset.range (2 * 3 ^ t), ((AdjoinRoot.root (trinomial t)) ^ m) ^ (2 ^ i) =
      ∑ u : (ZMod (3 ^ (t + 1)))ˣ,
        (AdjoinRoot.root (trinomial t)) ^ ((u : ZMod (3 ^ (t + 1))).val * m) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective _ (pow_two_bijective_units t) _ _ fun i => ?_
  rw [← pow_mul, mul_comm m (2 ^ i.val), root_pow_mod, root_pow_mod (m := _ * m)]
  have hval : ((ZMod.unitOfCoprime 2 (two_coprime_three_pow t) ^ i.val :
      (ZMod (3 ^ (t + 1)))ˣ) : ZMod (3 ^ (t + 1))).val = 2 ^ i.val % 3 ^ (t + 1) := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.val_natCast]
  rw [hval, Nat.mod_mul_mod]

private theorem shift_unit_of_dvd_three {t d : ℕ} (hd : 3 ∣ d) (u : (ZMod (3 ^ (t + 1)))ˣ) :
    IsUnit ((u : ZMod (3 ^ (t + 1))) + (d : ZMod (3 ^ (t + 1)))) := by
  refine isUnit_zmod_three_pow_of_cast_ne_zero fun hcast => ?_
  have hd0 : (d : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff d 3).mpr hd
  rw [map_add, map_natCast, hd0, add_zero] at hcast
  have hu := Units.isUnit
    (Units.map (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero t)) (ZMod 3)).toMonoidHom u)
  exact (isUnit_iff_ne_zero.mp hu) (by simpa using hcast)

/-- If `3 ^ t ∤ m`, then `Tr_{𝔽_{2^(2*3^t)}/𝔽₂}(α ^ m) = 0`. -/
theorem trace_root_pow_of_not_dvd {t m : ℕ} (hndvd : ¬ 3 ^ t ∣ m) :
    Algebra.trace (ZMod 2) (TrinomialField t) ((AdjoinRoot.root (trinomial t)) ^ m) = 0 := by
  apply (algebraMap (ZMod 2) (TrinomialField t)).injective
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, finrank, Nat.card_zmod,
    sum_frob_root_pow_eq_units_sum]
  have hm0 : m ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  let s := Nat.factorization m 3
  have hs_lt : s < t := by_contra fun hge =>
    hndvd ((Nat.pow_dvd_pow 3 (not_lt.mp hge)).trans (Nat.ordProj_dvd m 3))
  obtain ⟨m', hm'⟩ := Nat.ordProj_dvd m 3
  have hm'_ndvd3 : ¬ 3 ∣ m' := fun ⟨q, hq⟩ =>
    absurd ((Nat.prime_three.pow_dvd_iff_le_factorization hm0).mp
      ⟨q, by
        rw [hm', hq, pow_succ]
        ring⟩) (by omega)
  let d : ℕ := 3 ^ (t - s)
  let shift : (ZMod (3 ^ (t + 1)))ˣ → (ZMod (3 ^ (t + 1)))ˣ :=
    fun u => (shift_unit_of_dvd_three (dvd_pow_self 3 (by omega : t - s ≠ 0)) u).unit
  have hshift_bij : Function.Bijective shift :=
    (Fintype.bijective_iff_injective_and_card shift).mpr
      ⟨fun _ _ h => Units.ext (add_right_cancel (congrArg Units.val h)), rfl⟩
  let ζ : TrinomialField t := (AdjoinRoot.root (trinomial t)) ^ (d * m)
  have hdm : d * m = m' * 3 ^ t := by
    rw [hm', show 3 ^ (t - s) * (3 ^ s * m') = m' * (3 ^ (t - s) * 3 ^ s) by ring,
      ← pow_add, Nat.sub_add_cancel hs_lt.le]
  have hζ_ne_one : ζ ≠ 1 := by
    have hmod3 : m' % 3 = 1 ∨ m' % 3 = 2 := by
      have := Nat.mod_lt m' (by decide : 0 < 3)
      have : m' % 3 ≠ 0 := fun h0 => hm'_ndvd3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    dsimp only [ζ]
    rw [root_pow_mod, hdm, pow_succ', Nat.mul_mod_mul_right]
    rcases hmod3 with h1 | h2
    · rw [h1, one_mul]
      exact root_pow_half_ne_one t
    · rw [h2]
      exact root_pow_two_mul_half_ne_one t
  set S : TrinomialField t :=
    ∑ u : (ZMod (3 ^ (t + 1)))ˣ,
      (AdjoinRoot.root (trinomial t)) ^ ((u : ZMod (3 ^ (t + 1))).val * m)
  have hS : ζ * S = S := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective shift hshift_bij _ _ fun u => ?_
    dsimp only [ζ]
    rw [← pow_add, root_pow_mod, root_pow_mod (m := (shift u : ZMod (3 ^ (t + 1))).val * m)]
    congr 1
    change (d * m + (u : ZMod (3 ^ (t + 1))).val * m) % 3 ^ (t + 1) =
      (((u : ZMod (3 ^ (t + 1))) + (d : ZMod (3 ^ (t + 1)))).val * m) % 3 ^ (t + 1)
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mul_mod, Nat.add_mul,
      Nat.add_mod ((u : ZMod (3 ^ (t + 1))).val * m), Nat.mod_mul_mod, ← Nat.add_mod,
      Nat.add_comm]
  exact mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne_one) (by linear_combination hS)

private theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc]

/-- If `3 ^ t ∣ m` and `3 ^ (t + 1) ∤ m`, then `Tr_{𝔽_{2^(2*3^t)}/𝔽₂}(α ^ m) = 1`. -/
theorem trace_root_pow_of_dvd {t m : ℕ} (hdvd : 3 ^ t ∣ m) (hndvd : ¬ 3 ^ (t + 1) ∣ m) :
    Algebra.trace (ZMod 2) (TrinomialField t) ((AdjoinRoot.root (trinomial t)) ^ m) = 1 := by
  apply (algebraMap (ZMod 2) (TrinomialField t)).injective
  rw [map_one, FiniteField.algebraMap_trace_eq_sum_pow, finrank, Nat.card_zmod]
  obtain ⟨c, rfl⟩ := hdvd
  have hc_ndvd : ¬ 3 ∣ c := fun ⟨q, hq⟩ =>
    hndvd ⟨q, by
      rw [hq, pow_succ]
      ring⟩
  set ω : TrinomialField t := (AdjoinRoot.root (trinomial t)) ^ (3 ^ t * c)
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← pow_mul,
      show 3 ^ t * c * 3 = 3 ^ (t + 1) * c by
        rw [pow_succ]
        ring,
      pow_mul, root_pow_three_pow_succ, one_pow]
  have hω_ne1 : ω ≠ 1 := by
    have hmod3 : c % 3 = 1 ∨ c % 3 = 2 := by
      have := Nat.mod_lt c (by decide : 0 < 3)
      have : c % 3 ≠ 0 := fun h0 => hc_ndvd (Nat.dvd_of_mod_eq_zero h0)
      omega
    dsimp only [ω]
    rw [root_pow_mod, mul_comm (3 ^ t) c, pow_succ', Nat.mul_mod_mul_right]
    rcases hmod3 with h1 | h2
    · rw [h1, one_mul]
      exact root_pow_half_ne_one t
    · rw [h2]
      exact root_pow_two_mul_half_ne_one t
  have hω_sum : ω + ω ^ 2 = 1 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    have h0 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    exact CharTwo.add_eq_zero.mp (by linear_combination h0)
  have hω_even : ∀ j : ℕ, ω ^ (2 ^ (2 * j)) = ω := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, pow_mul, ih, show 2 ^ 2 = 4 by decide]
      calc ω ^ 4 = ω ^ 3 * ω := by ring
        _ = ω := by rw [hω3, one_mul]
  have hterm (j : ℕ) : ω ^ (2 ^ (2 * j)) + ω ^ (2 ^ (2 * j + 1)) = 1 := by
    rw [pow_succ, pow_mul ω (2 ^ (2 * j)) 2, hω_even j, hω_sum]
  rw [sum_range_two_mul (fun i => ω ^ (2 ^ i))]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h3 : (3 : TrinomialField t) = 1 := by
    have h2 : (2 : TrinomialField t) = 0 := CharTwo.two_eq_zero
    linear_combination h2
  rw [Nat.cast_pow, Nat.cast_ofNat, h3, one_pow]

/-- **Exact trace of every power `α ^ m` in `TrinomialField t`**: `Tr(α ^ m) = 1` if and only if
`3 ^ t ∣ m` and `3 ^ (t + 1) ∤ m`. -/
theorem trace_root_pow (t m : ℕ) :
    Algebra.trace (ZMod 2) (TrinomialField t) ((AdjoinRoot.root (trinomial t)) ^ m) =
      if 3 ^ t ∣ m ∧ ¬ 3 ^ (t + 1) ∣ m then 1 else 0 := by
  split_ifs with h
  · exact trace_root_pow_of_dvd h.1 h.2
  · by_cases hdvd : 3 ^ t ∣ m
    · obtain ⟨q, rfl⟩ := not_not.mp fun hn => h ⟨hdvd, hn⟩
      apply (algebraMap (ZMod 2) (TrinomialField t)).injective
      rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, finrank, Nat.card_zmod]
      have hpow (i : ℕ) : ((AdjoinRoot.root (trinomial t)) ^ (3 ^ (t + 1) * q)) ^ (2 ^ i) = 1 := by
        rw [pow_mul, root_pow_three_pow_succ, one_pow, one_pow]
      simp only [hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
    · exact trace_root_pow_of_not_dvd hdvd

/-- `3 ^ t` is strictly less than the field degree `2 * 3 ^ t`. -/
theorem three_pow_lt_two_mul_three_pow (t : ℕ) : 3 ^ t < 2 * 3 ^ t := by
  have h := Nat.pow_pos (a := 3) (n := t) (by decide)
  omega

/-- **Single-bit trace formula (bit-string form)**: in `TrinomialField t`, the `ZMod 2`-trace of
any element equals its power-basis coordinate at index `3 ^ t`. -/
theorem trace_eq_equivBits_half (t : ℕ) (x : TrinomialField t) :
    Algebra.trace (ZMod 2) (TrinomialField t) x =
      bitEquiv.symm (equivBits t x ⟨3 ^ t, three_pow_lt_two_mul_three_pow t⟩) := by
  have hx : x = ∑ j : Fin (2 * 3 ^ t), bitEquiv.symm (equivBits t x j) • basis t j :=
    ((equivBits t).symm_apply_apply x).symm.trans (equivBits_symm_apply t (equivBits t x))
  conv_lhs => rw [hx]
  rw [map_sum]
  let idx : Fin (2 * 3 ^ t) := ⟨3 ^ t, three_pow_lt_two_mul_three_pow t⟩
  rw [Finset.sum_eq_single idx]
  · rw [map_smul, basis_apply, trace_root_pow, ite_eq_left, smul_eq_mul, mul_one]
    refine ⟨dvd_rfl, fun ⟨q, hq⟩ => ?_⟩
    have hval : 3 ^ t * 1 = 3 ^ t * (3 * q) := by
      have : 3 ^ t = 3 ^ (t + 1) * q := hq
      rw [pow_succ] at this
      linarith
    have hq1 : 1 = 3 * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hval
    omega
  · intro j _ hj
    rw [map_smul, basis_apply, trace_root_pow, smul_eq_mul, ite_eq_right, mul_zero]
    rintro ⟨⟨q, hq⟩, hndvd⟩
    have hpos : 0 < 3 ^ t := Nat.pow_pos (by decide)
    have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left (a := 3 ^ t) (by linarith [j.isLt])
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · exact hndvd (by simp [hq])
    · exact hj (Fin.ext (by simpa [idx] using hq))
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- **Single-bit trace formula (numeric-code form)**: in `TrinomialField t`, the `ZMod 2`-trace of
any element `x` is bit `3 ^ t` of its `equivFin t` coordinate code. -/
theorem trace_eq_testBit_equivFin (t : ℕ) (x : TrinomialField t) :
    Algebra.trace (ZMod 2) (TrinomialField t) x =
      bitEquiv.symm ((equivFin t x).val.testBit (3 ^ t)) := by
  rw [trace_eq_equivBits_half]
  congr 1
  have h := congrFun ((BitString.equivFin (2 * 3 ^ t)).symm_apply_apply (equivBits t x)).symm
    ⟨3 ^ t, three_pow_lt_two_mul_three_pow t⟩
  rw [h, BitString.equivFin_symm_apply]
  rfl

/-- Squaring in `TrinomialField t` corresponds to carryless squaring followed by 4-limb trinomial
reduction on `equivFin t` coordinates. -/
theorem val_equivFin_sq (t : ℕ) (x : TrinomialField t) :
    (equivFin t (x ^ 2)).val =
      reduceTrinomialCode t (clmul (equivFin t x).val (equivFin t x).val) := by
  rw [sq, val_equivFin_mul]

end TrinomialField

end Cslib
