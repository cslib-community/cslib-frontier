/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.StringArith

/-!
# RSUV Flat Binary Shift/Halving Primitives and `numToStr`

This module builds RSUV flat-model binary-string primitives inside any two-sorted `V^r` model `N`
on top of the shared `ViModel` string-arithmetic API in
`CslibFrontier/Logics/BoundedArithmetic/TwoSorted/StringArith.lean` ([CookNguyen2010], §4C eq. (47)
and §8H.2 Definition 8.110): halving (`strHalf`), left shift (`shiftLeft`), powers of two
(`pow2Str`), their interaction laws with `ViModel.strAdd` and `ViModel.strSucc`, and in any
`V^{r+1}` model the `Σ₁ᴮ`-definable unary-to-binary numeral embedding `numToStr : N.Num → N.Str`
via a shared zero-initialized 2D bit-table recursion principle (`exists_zeroInit_bitTable`).

Remaining gap for the full bidirectional Theorem 8.112 RSUV isomorphism (left open for follow-up
modules): multiplication/smash and `N^b ⊨ BASIC`
(`CslibFrontier/Logics/BoundedArithmetic/RSUV/FlatMulSmash.lean`), the sharp syntactic
translation `ψ ↦ ψ^#` (§8H.3), `N^b ⊨ S^i_2 / T^i_2` (§8H.2 Theorem 8.112), and the round-trip
model isomorphisms `(M^#)^b ≅ M` and `(N^b)^# ≅ N` (§8H.5 Corollary 8.121).

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

- `Cslib.Logic.BoundedArithmetic.RSUV.strHalf`, `shiftLeft`, `pow2Str`: `Σ₀ᴮ`-comprehension
  halving, left-shift, and power-of-two string primitives in any `V^r` model.
- `Cslib.Logic.BoundedArithmetic.RSUV.IsZeroInitBitTable`: zero-initialized 2D bit-table
  recurrence specification for `Σ₁ᴮ` table constructions in `V^{r+1}` models.
- `Cslib.Logic.BoundedArithmetic.RSUV.isNumToStrF`, `IsNumToStr`, `numToStr`: `Σ₁ᴮ`-definable
  unary-to-binary numeral embedding `N.Num → N.Str` ([CookNguyen2010], §8H.2 Definition 8.110).

## Main results

- `Cslib.Logic.BoundedArithmetic.RSUV.strAdd_self`, `len_strSucc_shiftLeft_one`,
  `strHalf_eq_iff`, `shiftLeft_strAdd`: shift, halving, and doubling laws in `V^r`.
- `Cslib.Logic.BoundedArithmetic.RSUV.exists_zeroInit_bitTable`: `Σ₁ᴮ`-induction existence of
  zero-initialized 2D bit tables in `V^{r+1}`.
- `Cslib.Logic.BoundedArithmetic.RSUV.numToStr_add`, `numToStr_strLt_iff`, `numToStr_strLe_iff`,
  `numToStr_inj`: homomorphism and order-embedding properties of `numToStr`.

## References

- G. Takeuti, *RSUV Isomorphisms*, in *Arithmetic, Proof Theory, and Computational Complexity*
  (1993), pp. 364-386 (`Takeuti1993`); [S. Cook and P. Nguyen, *Logical Foundations of Proof
  Complexity*][CookNguyen2010] (September 3, 2008 author draft), §4C eq. (47) and §8H.2 Definition
  8.110.
- Direct repository dependencies and references (`cslib-frontier`,
  `https://github.com/cslib-community/cslib-frontier`, Apache-2.0):
  - Edward Lockhart: `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`
    (commit `aae92eda7e6abbb9c14209be41845f4b5377d89f`) and
    `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` / `Arith.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`): `L2Interp`,
    `L2NumTerm`, `BoundedFormula2`, `ViModel`, and binary-string arithmetic reused via
    `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/StringArith.lean`.
-/

namespace Cslib.Logic.BoundedArithmetic.RSUV

open Cslib.Logic.BoundedArithmetic

universe u

public section

/-! ### 1. `V^r` Binary Halving, Left Shift, Powers of Two, and Doubling Laws -/

section FlatArithV0

variable {r : ℕ} (N : ViModel.{u} r)

private lemma exists_strHalf (X : N.Str) :
    ∃ H : N.Str, N.le (N.len H) (N.len X) ∧ ∀ i : N.Num, N.bit H i ↔ N.bit X (N.add i N.one) := by
  obtain ⟨H, hlen, hbit⟩ := N.comp0 (.bit (.there .here) (.add (.var .here) .one)) (by trivial)
    (ScopedEnv.cons X ScopedEnv.empty) (N.len X)
  exact ⟨H, hlen, fun i => (hbit i).trans ⟨(·.2), fun h =>
    ⟨N.lt_trans (N.lt_succ_self i) (N.l1 X _ h), h⟩⟩⟩

/-- Binary right-shift (halving) `⌊X / 2⌋` on `N.Str`. -/
noncomputable def strHalf (X : N.Str) : N.Str := (exists_strHalf N X).choose

/-- `|strHalf N X| ≤ |X|`. -/
theorem strHalf_len_le (X : N.Str) : N.le (N.len (strHalf N X)) (N.len X) :=
  (exists_strHalf N X).choose_spec.1

/-- Bit specification of `strHalf N X`. -/
@[simp, scoped grind =]
theorem strHalf_bit (X : N.Str) (i : N.Num) :
    N.bit (strHalf N X) i ↔ N.bit X (N.add i N.one) := (exists_strHalf N X).choose_spec.2 i

/-- `strHalf N N.emptyStr = N.emptyStr`. -/
@[simp, scoped grind =]
theorem strHalf_empty : strHalf N N.emptyStr = N.emptyStr :=
  N.str_ext fun i => by simp [strHalf_bit, N.emptyStr_bit]

/-- Monotonicity of `strHalf` in `strLe`. -/
theorem strHalf_mono {X Y : N.Str} (h : N.strLe X Y) : N.strLe (strHalf N X) (strHalf N Y) := by
  refine N.strLe_iff_not_strLt.mpr fun ⟨m, hnYm, hXm, hhi⟩ => N.strLe_iff_not_strLt.mp h ?_
  refine ⟨N.add m N.one, fun h => hnYm ((strHalf_bit N Y m).mpr h),
    (strHalf_bit N X m).mp hXm, fun j hj => ?_⟩
  obtain ⟨p, _, hp⟩ := N.b12 (x := j) fun e => N.not_lt_zero (N.add m N.one) (e ▸ hj)
  have hmp : N.lt m p := N.not_le_iff_lt.mp fun hpm =>
    N.not_lt_of_le (N.add_le_add hpm (N.le_refl N.one)) (hp ▸ hj)
  rw [← hp, ← strHalf_bit N Y p, ← strHalf_bit N X p]
  exact hhi p hmp

private lemma exists_shiftLeft (X : N.Str) (k : N.Num) :
    ∃ S : N.Str, N.le (N.len S) (N.add (N.len X) k) ∧
      ∀ i : N.Num, N.bit S i ↔ ∃ j : N.Num, N.add j k = i ∧ N.bit X j := by
  let φ : BoundedFormula2 [.num, .str, .num] :=
    .bExNum (.add (.len (.there .here)) .one)
      (.and (.eqNum (.add (.var .here) (.var (.there (.there (.there .here)))))
          (.var (.there .here)))
        (.bit (.there (.there .here)) (.var .here)))
  obtain ⟨S, hlen, hbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons X (ScopedEnv.cons k ScopedEnv.empty)) (N.add (N.len X) k)
  refine ⟨S, hlen, fun i => (hbit i).trans ⟨fun ⟨_, j, _, hj, hXj⟩ => ⟨j, hj, hXj⟩,
    fun ⟨j, hj, hXj⟩ => ?_⟩⟩
  have hjl : N.lt j (N.len X) := N.l1 X j hXj
  exact ⟨hj ▸ N.add_lt_add_right hjl k, j, N.lt_trans hjl (N.lt_succ_self _), hj, hXj⟩

/-- Binary left-shift `X · 2^k` on `N.Str`. -/
noncomputable def shiftLeft (X : N.Str) (k : N.Num) : N.Str := (exists_shiftLeft N X k).choose

/-- `|shiftLeft N X k| ≤ |X| + k`. -/
theorem shiftLeft_len_le (X : N.Str) (k : N.Num) :
    N.le (N.len (shiftLeft N X k)) (N.add (N.len X) k) := (exists_shiftLeft N X k).choose_spec.1

/-- Bit specification of `shiftLeft N X k`. -/
theorem shiftLeft_bit (X : N.Str) (k i : N.Num) :
    N.bit (shiftLeft N X k) i ↔ ∃ j : N.Num, N.add j k = i ∧ N.bit X j :=
  (exists_shiftLeft N X k).choose_spec.2 i

/-- `(shiftLeft N X k)(j + k) ↔ X(j)`. -/
@[simp, scoped grind =]
theorem shiftLeft_bit_add (X : N.Str) (k j : N.Num) :
    N.bit (shiftLeft N X k) (N.add j k) ↔ N.bit X j :=
  (shiftLeft_bit N X k _).trans
    ⟨fun ⟨_, heq, h⟩ => N.add_right_cancel heq ▸ h, fun h => ⟨j, rfl, h⟩⟩

/-- `i < k → ¬ (shiftLeft N X k)(i)`. -/
theorem shiftLeft_bit_of_lt (X : N.Str) {k i : N.Num} (h : N.lt i k) :
    ¬ N.bit (shiftLeft N X k) i := fun hi => by
  obtain ⟨j, hj, _⟩ := (shiftLeft_bit N X k i).mp hi
  exact N.not_lt_of_le (hj ▸ N.le_add_left j k) h

/-- `shiftLeft N X 0 = X`. -/
@[simp, scoped grind =]
theorem shiftLeft_zero (X : N.Str) : shiftLeft N X N.zero = X := N.str_ext fun i => by
  simpa only [N.add_zero] using shiftLeft_bit_add N X N.zero i

/-- `shiftLeft N N.emptyStr k = N.emptyStr`. -/
@[simp, scoped grind =]
theorem shiftLeft_empty (k : N.Num) : shiftLeft N N.emptyStr k = N.emptyStr :=
  N.str_ext fun i => by
    rw [shiftLeft_bit]
    exact ⟨fun ⟨_, _, h⟩ => absurd h (N.emptyStr_bit _), fun h => absurd h (N.emptyStr_bit i)⟩

/-- `X ≠ N.emptyStr → |shiftLeft N X k| = |X| + k`. -/
theorem shiftLeft_len {X : N.Str} (hX : X ≠ N.emptyStr) (k : N.Num) :
    N.len (shiftLeft N X k) = N.add (N.len X) k := by
  refine N.b7 _ _ (shiftLeft_len_le N X k) ?_
  obtain ⟨p, _, hp⟩ := N.b12 (fun h0 => hX (N.eq_emptyStr_iff.mpr h0))
  have hbit : N.bit (shiftLeft N X k) (N.add p k) :=
    (shiftLeft_bit_add N X k p).mpr (N.l2 X p hp)
  have hle := N.succ_le_of_lt (N.l1 _ _ hbit)
  rwa [← N.succ_add, hp] at hle

/-- `shiftLeft N (shiftLeft N X a) b = shiftLeft N X (a + b)`. -/
theorem shiftLeft_shiftLeft (X : N.Str) (a b : N.Num) :
    shiftLeft N (shiftLeft N X a) b = shiftLeft N X (N.add a b) := N.str_ext fun i => by
  simp only [shiftLeft_bit]
  exact ⟨fun ⟨j, hj, r, hr, hXr⟩ => ⟨r, by rw [← N.add_assoc, hr, hj], hXr⟩,
    fun ⟨r, hr, hXr⟩ => ⟨N.add r a, by rw [N.add_assoc, hr], r, rfl, hXr⟩⟩

/-- `strHalf N (shiftLeft N X 1) = X`. -/
@[simp, scoped grind =]
theorem strHalf_shiftLeft_one (X : N.Str) : strHalf N (shiftLeft N X N.one) = X :=
  N.str_ext fun i => by rw [strHalf_bit, shiftLeft_bit_add]

private lemma exists_pow2Str (k : N.Num) :
    ∃ P : N.Str, N.le (N.len P) (N.add k N.one) ∧ ∀ i : N.Num, N.bit P i ↔ i = k := by
  obtain ⟨P, hlen, hbit⟩ := N.comp0 (.eqNum (.var .here) (.var (.there .here))) (by trivial)
    (ScopedEnv.cons k ScopedEnv.empty) (N.add k N.one)
  exact ⟨P, hlen, fun i => (hbit i).trans ⟨(·.2), fun h => ⟨h ▸ N.lt_succ_self k, h⟩⟩⟩

/-- Single-bit power-of-two string `2^k` in `N.Str`. -/
noncomputable def pow2Str (k : N.Num) : N.Str := (exists_pow2Str N k).choose

/-- Bit specification of `pow2Str N k`. -/
@[simp, scoped grind =]
theorem pow2Str_bit (k i : N.Num) : N.bit (pow2Str N k) i ↔ i = k :=
  (exists_pow2Str N k).choose_spec.2 i

/-- `|pow2Str N k| = k + 1`. -/
@[simp, scoped grind =]
theorem pow2Str_len (k : N.Num) : N.len (pow2Str N k) = N.add k N.one :=
  N.b7 _ _ (exists_pow2Str N k).choose_spec.1
    (N.succ_le_of_lt (N.l1 _ k ((pow2Str_bit N k k).mpr rfl)))

/-- `pow2Str N 0 = N.oneStr`. -/
@[simp, scoped grind =]
theorem pow2Str_zero : pow2Str N N.zero = N.oneStr :=
  N.str_ext fun i => by rw [pow2Str_bit, N.oneStr_bit]

/-- `pow2Str N k = shiftLeft N N.oneStr k`. -/
theorem pow2Str_eq_shiftLeft (k : N.Num) : pow2Str N k = shiftLeft N N.oneStr k :=
  N.str_ext fun i => by
    rw [pow2Str_bit, shiftLeft_bit]
    exact ⟨fun h => ⟨N.zero, by rw [N.zero_add, h], (N.oneStr_bit N.zero).mpr rfl⟩,
      fun ⟨j, hj, h1⟩ => by
        rw [(N.oneStr_bit j).mp h1, N.zero_add] at hj
        exact hj.symm⟩

/-- `N.strAdd X X = shiftLeft N X 1`. -/
theorem strAdd_self (X : N.Str) : N.strAdd X X = shiftLeft N X N.one := N.str_ext fun i => by
  rw [N.strAdd_bit, shiftLeft_bit]
  have hcarry : N.strCarry X X i ↔ ∃ j : N.Num, N.add j N.one = i ∧ N.bit X j := by
    constructor
    · rintro ⟨j, hji, hXj, _, hprop⟩
      obtain ⟨p, _, hp⟩ := N.b12 (x := i) fun e => N.not_lt_zero j (e ▸ hji)
      refine ⟨p, hp, ?_⟩
      by_cases hjp : j = p
      · exact hjp ▸ hXj
      · exact (hprop p ⟨N.le_of_lt_succ (hp.symm ▸ hji), hjp⟩ (hp ▸ N.lt_succ_self p)).elim id id
    · rintro ⟨p, hp, hXp⟩
      exact ⟨p, hp ▸ N.lt_succ_self p, hXp, hXp, fun k hpk hki =>
        absurd (N.le_of_lt_succ (hp.symm ▸ hki)) (N.not_le_of_lt hpk)⟩
  rw [hcarry]
  by_cases hX : N.bit X i <;> simp [hX]

/-- Bit specification of `N.strSucc (shiftLeft N X 1)`. -/
theorem strSucc_shiftLeft_one_bit (X : N.Str) (i : N.Num) :
    N.bit (N.strSucc (shiftLeft N X N.one)) i ↔
      i = N.zero ∨ ∃ j : N.Num, N.add j N.one = i ∧ N.bit X j := by
  rw [N.strSucc_eq_strAdd, N.strAdd_bit, N.oneStr_bit, shiftLeft_bit]
  have hnc : ¬ N.strCarry (shiftLeft N X N.one) N.oneStr i := fun ⟨j, _, hSj, h1j, _⟩ =>
    shiftLeft_bit_of_lt N X (k := N.one) ((N.oneStr_bit j).mp h1j ▸ N.zero_lt_one) hSj
  by_cases hi0 : i = N.zero
  · subst hi0
    have hnS : ¬ ∃ j : N.Num, N.add j N.one = N.zero ∧ N.bit X j := fun ⟨j, hj, _⟩ => N.b1 j hj
    simp [hnc, hnS]
  · simp [hi0, hnc]

/-- `|N.strSucc (shiftLeft N X 1)| = |X| + 1`. -/
@[simp, scoped grind =]
theorem len_strSucc_shiftLeft_one (X : N.Str) :
    N.len (N.strSucc (shiftLeft N X N.one)) = N.add (N.len X) N.one := by
  by_cases hX : X = N.emptyStr
  · subst hX
    rw [shiftLeft_empty, N.strSucc_empty, N.oneStr_len, N.emptyStr_len, N.zero_add]
  · refine N.b7 _ _ ?_ ?_
    · refine N.not_lt_iff_le.mp fun hlt => ?_
      obtain ⟨m, _, hm⟩ := N.b12 (x := N.len (N.strSucc (shiftLeft N X N.one))) fun e =>
        N.not_lt_zero _ (e ▸ hlt)
      have hle : N.le (N.add (N.len X) N.one) m := N.le_of_lt_succ (hm.symm ▸ hlt)
      rcases (strSucc_shiftLeft_one_bit N X m).mp (N.l2 _ m hm) with hm0 | ⟨j, hj, hXj⟩
      · exact N.b1 (N.len X) (N.eq_zero_of_le_zero (hm0 ▸ hle))
      · exact N.not_lt_of_le hle (hj ▸ N.add_lt_add_right (N.l1 X j hXj) N.one)
    · obtain ⟨p, _, hp⟩ := N.b12 (x := N.len X) fun h0 => hX (N.eq_emptyStr_iff.mpr h0)
      have hbit : N.bit (N.strSucc (shiftLeft N X N.one)) (N.add p N.one) :=
        (strSucc_shiftLeft_one_bit N X _).mpr (Or.inr ⟨p, rfl, N.l2 X p hp⟩)
      exact hp ▸ N.succ_le_of_lt (N.l1 _ _ hbit)

/-- Halving characterization: `half(X) = Y ↔ Y + Y = X ∨ S(Y + Y) = X`. -/
theorem strHalf_eq_iff (X Y : N.Str) :
    strHalf N X = Y ↔ N.strAdd Y Y = X ∨ N.strSucc (N.strAdd Y Y) = X := by
  rw [strAdd_self]
  constructor
  · rintro rfl
    have hhi {i : N.Num} (hi0 : i ≠ N.zero) :
        (∃ j : N.Num, N.add j N.one = i ∧ N.bit (strHalf N X) j) ↔ N.bit X i := by
      obtain ⟨p, _, hp⟩ := N.b12 (x := i) hi0
      exact ⟨fun ⟨j, hj, hXj⟩ => by
          rw [← hp, ← N.b2 j p (hj.trans hp.symm)]
          exact (strHalf_bit N X j).mp hXj,
        fun hXi => ⟨p, hp, (strHalf_bit N X p).mpr (hp.symm ▸ hXi)⟩⟩
    by_cases h0 : N.bit X N.zero
    · refine Or.inr (N.str_ext fun i => ?_)
      rw [strSucc_shiftLeft_one_bit]
      by_cases hi0 : i = N.zero
      · simp [hi0, h0]
      · simp only [hi0, false_or, hhi hi0]
    · refine Or.inl (N.str_ext fun i => ?_)
      rw [shiftLeft_bit]
      by_cases hi0 : i = N.zero
      · subst hi0
        exact ⟨fun ⟨j, hj, _⟩ => absurd hj (N.b1 j), fun h => absurd h h0⟩
      · exact hhi hi0
  · rintro (rfl | rfl)
    · exact strHalf_shiftLeft_one N Y
    · refine N.str_ext fun i => ?_
      rw [strHalf_bit, strSucc_shiftLeft_one_bit]
      simp only [N.b1 i, false_or]
      exact ⟨fun ⟨j, hj, hYj⟩ => N.b2 j i hj ▸ hYj, fun hYi => ⟨i, rfl, hYi⟩⟩

/-- `shiftLeft` distributes over `ViModel.strAdd`. -/
theorem shiftLeft_strAdd (X Y : N.Str) (k : N.Num) :
    shiftLeft N (N.strAdd X Y) k = N.strAdd (shiftLeft N X k) (shiftLeft N Y k) := by
  have hc_lt (i : N.Num) (hi : N.lt i k) : ¬ N.strCarry (shiftLeft N X k) (shiftLeft N Y k) i :=
    fun ⟨j, hji, hXj, _, _⟩ => shiftLeft_bit_of_lt N X (N.lt_trans hji hi) hXj
  have hc_add (j : N.Num) : N.strCarry (shiftLeft N X k) (shiftLeft N Y k) (N.add j k) ↔
      N.strCarry X Y j := by
    constructor
    · rintro ⟨r, hr, hXr, hYr, hprop⟩
      obtain ⟨r', hr', hXr'⟩ := (shiftLeft_bit N X k r).mp hXr
      have hYr' : N.bit Y r' := (shiftLeft_bit_add N Y k r').mp (hr' ▸ hYr)
      have hr'j : N.lt r' j := N.not_le_iff_lt.mp fun hjr' =>
        N.not_lt_of_le (hr' ▸ N.add_le_add hjr' (N.le_refl k)) hr
      refine ⟨r', hr'j, hXr', hYr', fun t ht1 ht2 => ?_⟩
      rcases hprop (N.add t k) (hr' ▸ N.add_lt_add_right ht1 k)
          (N.add_lt_add_right ht2 k) with h | h
      · exact Or.inl ((shiftLeft_bit_add N X k t).mp h)
      · exact Or.inr ((shiftLeft_bit_add N Y k t).mp h)
    · rintro ⟨r, hrj, hXr, hYr, hprop⟩
      refine ⟨N.add r k, N.add_lt_add_right hrj k, (shiftLeft_bit_add N X k r).mpr hXr,
        (shiftLeft_bit_add N Y k r).mpr hYr, fun t ht1 ht2 => ?_⟩
      obtain ⟨t', ht'⟩ := N.exists_add_eq_of_le (N.le_trans (N.le_add_left r k) ht1.1)
      have hrt' : N.lt r t' := N.not_le_iff_lt.mp fun h =>
        N.not_lt_of_le (ht' ▸ N.add_le_add h (N.le_refl k)) ht1
      have ht'j : N.lt t' j := N.not_le_iff_lt.mp fun h =>
        N.not_lt_of_le (ht' ▸ N.add_le_add h (N.le_refl k)) ht2
      exact (hprop t' hrt' ht'j).elim
        (fun h => Or.inl (ht' ▸ (shiftLeft_bit_add N X k t').mpr h))
        (fun h => Or.inr (ht' ▸ (shiftLeft_bit_add N Y k t').mpr h))
  refine N.str_ext fun i => ?_
  rcases N.b10 k i with hki | hik
  · obtain ⟨j, rfl⟩ := N.exists_add_eq_of_le hki
    rw [shiftLeft_bit_add, N.strAdd_bit, N.strAdd_bit, shiftLeft_bit_add, shiftLeft_bit_add, hc_add]
  · by_cases heq : i = k
    · subst heq
      have hL := shiftLeft_bit_add N (N.strAdd X Y) i N.zero
      have hX := shiftLeft_bit_add N X i N.zero
      have hY := shiftLeft_bit_add N Y i N.zero
      have hC := hc_add N.zero
      rw [N.zero_add] at hL hX hY hC
      rw [hL, N.strAdd_bit, N.strAdd_bit, hX, hY, hC]
    · have hlt : N.lt i k := ⟨hik, heq⟩
      rw [N.strAdd_bit]
      simp [shiftLeft_bit_of_lt N _ hlt, hc_lt i hlt]

end FlatArithV0

/-! ### 2. Shared 2D Bit-Table Recursion and `numToStr` in `V^{r+1}` -/

section FlatArithV1

/-- Variable renaming embedding context `[.str, .num]` into `Γ`. -/
@[expose] def renStrNum {Γ : List Sort2} (vS : ScopedVar Γ .str) (vN : ScopedVar Γ .num) :
    ∀ {s : Sort2}, ScopedVar [.str, .num] s → ScopedVar Γ s
  | .str, .here => vS
  | .num, .there .here => vN

/-- Zero-initialized `(n + 1) × W` bit-table specification with row recurrence `Step T W k j`. -/
@[expose] def IsZeroInitBitTable {r : ℕ} (N : ViModel.{u} r)
    (Step : N.Str → N.Num → N.Num → N.Num → Prop) (T : N.Str) (W n : N.Num) : Prop :=
  N.le (N.len T) (N.mul (N.add n N.one) W) ∧
  (∀ j : N.Num, N.lt j W → ¬ N.bit T j) ∧
  ∀ k : N.Num, N.lt k n → ∀ j : N.Num, N.lt j W →
    (N.bit T (N.add (N.mul (N.add k N.one) W) j) ↔ Step T W k j)

private def renTableStep {Δ : List Sort2} {s : Sort2} :
    ScopedVar (.num :: .num :: .num :: .str :: Δ) s →
      ScopedVar (.num :: .num :: .str :: .num :: .num :: Δ) s
  | .here => .here
  | .there .here => .there .here
  | .there (.there .here) => .there (.there (.there (.there .here)))
  | .there (.there (.there .here)) => .there (.there .here)
  | .there (.there (.there (.there v))) => .there (.there (.there (.there (.there v))))

private def renStepComp {Δ : List Sort2} {s : Sort2} :
    ScopedVar (.num :: .num :: .num :: .str :: Δ) s →
      ScopedVar (.num :: .num :: .num :: .num :: .str :: Δ) s
  | .here => .here
  | .there .here => .there (.there .here)
  | .there (.there .here) => .there (.there (.there .here))
  | .there (.there (.there .here)) => .there (.there (.there (.there .here)))
  | .there (.there (.there (.there v))) => .there (.there (.there (.there (.there v))))

private def zeroInitBitTableF {Δ : List Sort2}
    (stepF : BoundedFormula2 (.num :: .num :: .num :: .str :: Δ)) :
    BoundedFormula2 (.str :: .num :: .num :: Δ) :=
  .and (.leNum (.len .here) (.mul (.add (.var (.there .here)) .one) (.var (.there (.there .here)))))
    (.and (.bAllNum (.var (.there (.there .here))) (.not (.bit (.there .here) (.var .here))))
      (.bAllNum (.var (.there .here)) (.bAllNum (.var (.there (.there (.there .here))))
        (.iff (.bit (.there (.there .here)) (.add (.mul (.add (.var (.there .here)) .one)
            (.var (.there (.there (.there (.there .here)))))) (.var .here)))
          (stepF.ren renTableStep)))))

private lemma realize_renStepComp {r : ℕ} (N : ViModel.{u} r) {Δ : List Sort2}
    (stepF : BoundedFormula2 (.num :: .num :: .num :: .str :: Δ)) (ρ : Env N.Num N.Str Δ)
    (j idx m W : N.Num) (T : N.Str) :
    (stepF.ren renStepComp).Realize N.toL2Interp
      (ScopedEnv.cons j (ScopedEnv.cons idx (ScopedEnv.cons m
        (ScopedEnv.cons W (ScopedEnv.cons T ρ))))) ↔
      stepF.Realize N.toL2Interp
        (ScopedEnv.cons j (ScopedEnv.cons m (ScopedEnv.cons W (ScopedEnv.cons T ρ)))) := by
  let ρ₂ : Env N.Num N.Str (.num :: .num :: .num :: .str :: Δ) :=
    ScopedEnv.cons j (ScopedEnv.cons m (ScopedEnv.cons W (ScopedEnv.cons T ρ)))
  rw [BoundedFormula2.realize_ren, BoundedFormula2.envPull_eq renStepComp ρ₂
    (fun {s} v => by cases s <;> rcases v with _ | _ | _ | _ | _ <;> rfl)]

private lemma realize_renTableStep {r : ℕ} (N : ViModel.{u} r) {Δ : List Sort2}
    (stepF : BoundedFormula2 (.num :: .num :: .num :: .str :: Δ)) (ρ : Env N.Num N.Str Δ)
    (j a k W : N.Num) (T : N.Str) :
    (stepF.ren renTableStep).Realize N.toL2Interp
      (ScopedEnv.cons j (ScopedEnv.cons a (ScopedEnv.cons T
        (ScopedEnv.cons k (ScopedEnv.cons W ρ))))) ↔
      stepF.Realize N.toL2Interp
        (ScopedEnv.cons j (ScopedEnv.cons a (ScopedEnv.cons W (ScopedEnv.cons T ρ)))) := by
  let ρ₂ : Env N.Num N.Str (.num :: .num :: .num :: .str :: Δ) :=
    ScopedEnv.cons j (ScopedEnv.cons a (ScopedEnv.cons W (ScopedEnv.cons T ρ)))
  rw [BoundedFormula2.realize_ren, BoundedFormula2.envPull_eq renTableStep ρ₂
    (fun {s} v => by cases s <;> rcases v with _ | _ | _ | _ | _ <;> rfl)]

private lemma exists_zeroInit_bitTable_step {r : ℕ} (N : ViModel.{u} (r + 1)) {Δ : List Sort2}
    (stepF : BoundedFormula2 (.num :: .num :: .num :: .str :: Δ)) (hstepF : stepF.IsSigma0B)
    (ρ : Env N.Num N.Str Δ) (Step : N.Str → N.Num → N.Num → N.Num → Prop)
    (hreal : ∀ (T : N.Str) (W k j : N.Num),
      stepF.Realize N.toL2Interp
        (ScopedEnv.cons j (ScopedEnv.cons k (ScopedEnv.cons W (ScopedEnv.cons T ρ)))) ↔
        Step T W k j)
    (hcongr : ∀ T T' W m k j, N.le k m → N.lt j W →
      (∀ a, N.le a m → ∀ t, N.lt t W →
        (N.bit T' (N.add (N.mul a W) t) ↔ N.bit T (N.add (N.mul a W) t))) →
      (Step T W k j ↔ Step T' W k j))
    {W m : N.Num} {T : N.Str} (hT : IsZeroInitBitTable N Step T W m) :
    ∃ T' : N.Str, IsZeroInitBitTable N Step T' W (N.add m N.one) := by
  let m1 := N.add m N.one
  let ψ : BoundedFormula2 (.num :: .num :: .num :: .str :: Δ) :=
    .or (.and (.ltNum (.var .here) (.mul (.add (.var (.there .here)) .one)
        (.var (.there (.there .here))))) (.bit (.there (.there (.there .here))) (.var .here)))
      (.bExNum (.var (.there (.there .here))) (.and (.eqNum (.add (.mul
          (.add (.var (.there (.there .here))) .one) (.var (.there (.there (.there .here)))))
          (.var .here)) (.var (.there .here))) (stepF.ren renStepComp)))
  obtain ⟨T', hT'len, hT'bit⟩ := N.comp0 ψ
    ⟨⟨by trivial, by trivial⟩, ⟨by trivial, hstepF.ren renStepComp⟩⟩
    (ScopedEnv.cons m (ScopedEnv.cons W (ScopedEnv.cons T ρ))) (N.mul (N.add m1 N.one) W)
  have hT'spec (idx : N.Num) : N.bit T' idx ↔
      N.lt idx (N.mul (N.add m1 N.one) W) ∧
      ((N.lt idx (N.mul m1 W) ∧ N.bit T idx) ∨
        ∃ j : N.Num, N.lt j W ∧ N.add (N.mul m1 W) j = idx ∧ Step T W m j) := by
    rw [hT'bit idx]
    simp only [ψ, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum, realize_renStepComp,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here, hreal]
    rfl
  have hlow (a : N.Num) (ha : N.le a m) (j : N.Num) (hj : N.lt j W) :
      N.bit T' (N.add (N.mul a W) j) ↔ N.bit T (N.add (N.mul a W) j) := by
    have hlt1 : N.lt (N.add (N.mul a W) j) (N.mul m1 W) :=
      N.lt_of_lt_of_le (N.add_lt_add_left hj _) (by
        rw [← N.succ_mul]
        exact N.mul_le_mul ((N.b11 a m).mp ha |> N.succ_le_of_lt) (N.le_refl W))
    have hlt2 := N.lt_of_lt_of_le hlt1 (N.mul_le_mul (N.b8 m1 N.one) (N.le_refl W))
    rw [hT'spec]
    exact ⟨fun ⟨_, h⟩ => h.elim (·.2) fun ⟨_, _, heq, _⟩ =>
        absurd (heq ▸ hlt1) (N.not_lt_of_le (N.b8 (N.mul m1 W) _)),
      fun h => ⟨hlt2, Or.inl ⟨hlt1, h⟩⟩⟩
  refine ⟨T', hT'len, fun j hj => by
      have h0 : ¬ N.bit T (N.add (N.mul N.zero W) j) := by
        simpa [N.zero_mul, N.zero_add] using hT.2.1 j hj
      simpa [N.zero_mul, N.zero_add] using (hlow N.zero (N.b9 m) j hj).not.mpr h0,
    fun k hk j hj => ?_⟩
  by_cases hkm : k = m
  · subst hkm
    have hlt2 : N.lt (N.add (N.mul m1 W) j) (N.mul (N.add m1 N.one) W) :=
      N.succ_mul m1 W ▸ N.add_lt_add_left hj _
    rw [hT'spec]
    exact ⟨fun ⟨_, h⟩ => h.elim (fun h1 => absurd h1.1 (N.not_lt_of_le (N.b8 _ j)))
        fun ⟨_, _, heq, hs⟩ => (hcongr T T' W k k j (N.le_refl k) hj hlow).mp
          (N.add_left_cancel heq ▸ hs),
      fun h => ⟨hlt2, Or.inr ⟨j, hj, rfl, (hcongr T T' W k k j (N.le_refl k) hj hlow).mpr h⟩⟩⟩
  · have hklt : N.lt k m := ⟨N.le_of_lt_succ hk, hkm⟩
    rw [hlow (N.add k N.one) (N.succ_le_of_lt hklt) j hj, hT.2.2 k hklt j hj,
      hcongr T T' W m k j hklt.1 hj hlow]

/-- Existence of a zero-initialized 2D bit table in any `V^{r+1}` model by `Σ₁ᴮ-IND`. -/
theorem exists_zeroInit_bitTable {r : ℕ} (N : ViModel.{u} (r + 1)) {Δ : List Sort2}
    (stepF : BoundedFormula2 (.num :: .num :: .num :: .str :: Δ)) (hstepF : stepF.IsSigma0B)
    (ρ : Env N.Num N.Str Δ) (Step : N.Str → N.Num → N.Num → N.Num → Prop)
    (hreal : ∀ (T : N.Str) (W k j : N.Num),
      stepF.Realize N.toL2Interp
        (ScopedEnv.cons j (ScopedEnv.cons k (ScopedEnv.cons W (ScopedEnv.cons T ρ)))) ↔
        Step T W k j)
    (hcongr : ∀ T T' W m k j, N.le k m → N.lt j W →
      (∀ a, N.le a m → ∀ t, N.lt t W →
        (N.bit T' (N.add (N.mul a W) t) ↔ N.bit T (N.add (N.mul a W) t))) →
      (Step T W k j ↔ Step T' W k j))
    (W n : N.Num) : ∃ T : N.Str, IsZeroInitBitTable N Step T W n := by
  let φ : BoundedFormula2 (.num :: .num :: Δ) :=
    .bExStr (.mul (.add (.var .here) .one) (.var (.there .here))) (zeroInitBitTableF stepF)
  have htab0 : (zeroInitBitTableF stepF).IsSigma0B :=
    ⟨by trivial, by trivial, ⟨⟨by trivial, hstepF.ren renTableStep⟩,
      ⟨(BoundedFormula2.isPiB_zero_iff _).mpr (hstepF.ren renTableStep), by trivial⟩⟩⟩
  have hφ (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k (ScopedEnv.cons W ρ)) ↔
      ∃ T : N.Str, IsZeroInitBitTable N Step T W k := by
    simp only [φ, zeroInitBitTableF, IsZeroInitBitTable, BoundedFormula2.Realize,
      BoundedFormula2.realize_iff, realize_renTableStep, L2NumTerm.eval2, env_cons_num_here,
      env_cons_num_there, env_cons_str_here, hreal]
    exact exists_congr fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
  exact (hφ n).mp (N.sigmaIB_ind φ
    ((BoundedFormula2.hasRank_bExStr_succ _).mpr (htab0.toSigmaB (r + 1))) (ScopedEnv.cons W ρ)
    ((hφ N.zero).mpr ⟨N.emptyStr, by simp [N.emptyStr_len],
      fun j _ => N.emptyStr_bit j, fun k hk => absurd hk (N.not_lt_zero k)⟩)
    (fun m ih => (hφ (N.add m N.one)).mpr (by
      obtain ⟨T, hT⟩ := (hφ m).mp ih
      exact exists_zeroInit_bitTable_step N stepF hstepF ρ Step hreal hcongr hT)) n)

private def isSuccTableF {Γ : List Sort2} (vT : ScopedVar Γ .str) (vW vn : L2NumTerm Γ) :
    BoundedFormula2 Γ :=
  let vW2 := (vW.ren .there).ren .there
  let vK2 : L2NumTerm (.num :: .num :: Γ) := .var (.there .here)
  let vT2 := ScopedVar.there (.there vT)
  .and (.leNum (.len vT) (.mul (.add vn .one) vW))
    (.and (.bAllNum vW (.not (.bit (.there vT) (.var .here))))
      (.bAllNum vn (.bAllNum (vW.ren .there)
        (.iff (.bit vT2 (.add (.mul (.add vK2 .one) vW2) (.var .here)))
          (.iff (.bit vT2 (.add (.mul vK2 vW2) (.var .here)))
            (.not (.bAllNum (.var .here) (.bit (.there vT2)
              (.add (.mul (vK2.ren .there) (vW2.ren .there)) (.var .here))))))))))

/-- `Σ₁ᴮ` formula expressing `IsNumToStr` in context `[.str, .num]` (`0=X, 1=n`). -/
def isNumToStrF : BoundedFormula2 [.str, .num] :=
  let vX : ScopedVar ([Sort2.str, .num] : List Sort2) .str := .here
  let vN : L2NumTerm [.str, .num] := .var (.there .here)
  let W : L2NumTerm [.str, .num] := .add vN .one
  .and (.leNum (.len vX) vN)
    (.bExStr (.mul W W)
      (.and (isSuccTableF .here (W.ren .there) (vN.ren .there))
        (.bAllNum (vN.ren .there)
          (.iff (.bit (.there (.there vX)) (.var .here))
            (.bit (.there .here)
              (.add (.mul (vN.ren (.there ∘ .there)) (W.ren (.there ∘ .there))) (.var .here)))))))

/-- `isNumToStrF` is `Σ₁ᴮ`. -/
theorem isNumToStrF_isSigmaB {i : ℕ} : isNumToStrF.IsSigmaB (i + 1) := by
  unfold isNumToStrF
  exact ⟨by trivial, (BoundedFormula2.hasRank_bExStr_succ _).mpr
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (i + 1))⟩

variable {r : ℕ} (N : ViModel.{u} (r + 1))

private def succStep (T : N.Str) (W k j : N.Num) : Prop :=
  N.bit T (N.add (N.mul k W) j) ↔ ¬ ∀ t : N.Num, N.lt t j → N.bit T (N.add (N.mul k W) t)

private abbrev isSuccTableAt (T : N.Str) (W n : N.Num) : Prop :=
  IsZeroInitBitTable N (succStep N) T W n

private lemma realize_isSuccTableF {Γ : List Sort2} (vT : ScopedVar Γ .str) (vW vn : L2NumTerm Γ)
    (ρ : Env N.Num N.Str Γ) :
    (isSuccTableF vT vW vn).Realize N.toL2Interp ρ ↔
      isSuccTableAt N (ρ vT) (vW.eval2 N.toL2Interp ρ) (vn.eval2 N.toL2Interp ρ) := by
  simp only [isSuccTableF, isSuccTableAt, IsZeroInitBitTable, succStep, BoundedFormula2.Realize,
    BoundedFormula2.realize_iff, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    L2NumTerm.eval2_ren_num1]

private lemma succTable_row_bound {T : N.Str} {W n : N.Num} (hT : isSuccTableAt N T W n)
    (hW : N.lt n W) :
    ∀ k : N.Num, N.le k n → ∀ j : N.Num, N.lt j W → N.bit T (N.add (N.mul k W) j) → N.lt j k := by
  let φ : BoundedFormula2 [.num, .num, .num, .str] :=
    .imp (.leNum (.var .here) (.var (.there .here)))
      (.bAllNum (.var (.there (.there .here)))
        (.imp (.bit (.there (.there (.there (.there .here))))
            (.add (.mul (.var (.there .here)) (.var (.there (.there (.there .here)))))
              (.var .here)))
          (.ltNum (.var .here) (.var (.there .here)))))
  let ρ : Env N.Num N.Str [.num, .num, .str] :=
    ScopedEnv.cons n (ScopedEnv.cons W (ScopedEnv.cons T ScopedEnv.empty))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (N.le k n → ∀ j : N.Num, N.lt j W → N.bit T (N.add (N.mul k W) j) → N.lt j k) := by
    simp only [φ, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here]
  intro k
  refine (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB (r + 1)) ρ
    ((hreal N.zero).mpr fun _ j hj hbit => absurd (by simpa [N.zero_mul, N.zero_add] using hbit)
      (hT.2.1 j hj))
    (fun m ih => (hreal (N.add m N.one)).mpr fun hm1 j hj hbit => by
      have hm : N.lt m n := N.succ_le_iff_lt.mp hm1
      have hih := (hreal m).mp ih hm.1
      rw [hT.2.2 m hm j hj] at hbit
      by_cases hjm : N.lt j m
      · exact N.lt_trans hjm (N.lt_succ_self m)
      · have hnbit : ¬ N.bit T (N.add (N.mul m W) j) := fun h => hjm (hih j hj h)
        have hall : ∀ t : N.Num, N.lt t j → N.bit T (N.add (N.mul m W) t) :=
          Classical.byContradiction fun h => hnbit (hbit.mpr h)
        have hmj : N.le m j := N.not_lt_iff_le.mp hjm
        by_cases heq : m = j
        · exact heq ▸ N.lt_succ_self m
        · exact absurd (hih m (N.lt_trans hm hW) (hall m ⟨hmj, heq⟩)) (N.lt_irrefl m)) k)

private lemma succTable_unique {T₁ T₂ : N.Str} {W₁ W₂ n₁ n₂ n : N.Num}
    (h1 : isSuccTableAt N T₁ W₁ n₁) (h2 : isSuccTableAt N T₂ W₂ n₂)
    (hn₁ : N.le n n₁) (hn₂ : N.le n n₂) (hW₁ : N.lt n W₁) (hW₂ : N.lt n W₂) :
    ∀ k : N.Num, N.le k n → ∀ j : N.Num, N.lt j n →
      (N.bit T₁ (N.add (N.mul k W₁) j) ↔ N.bit T₂ (N.add (N.mul k W₂) j)) := by
  let vK : L2NumTerm [.num, .num, .num, .num, .num, .str, .str] := .var (.there .here)
  let vW1 : L2NumTerm [.num, .num, .num, .num, .num, .str, .str] :=
    .var (.there (.there (.there .here)))
  let vW2 : L2NumTerm [.num, .num, .num, .num, .num, .str, .str] :=
    .var (.there (.there (.there (.there .here))))
  let φ : BoundedFormula2 [.num, .num, .num, .num, .str, .str] :=
    .imp (.leNum (.var .here) (.var (.there .here)))
      (.bAllNum (.var (.there .here))
        (.iff (.bit (.there (.there (.there (.there (.there .here)))))
            (.add (.mul vK vW1) (.var .here)))
          (.bit (.there (.there (.there (.there (.there (.there .here))))))
            (.add (.mul vK vW2) (.var .here)))))
  let ρ : Env N.Num N.Str [.num, .num, .num, .str, .str] :=
    ScopedEnv.cons n (ScopedEnv.cons W₁ (ScopedEnv.cons W₂
      (ScopedEnv.cons T₁ (ScopedEnv.cons T₂ ScopedEnv.empty))))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (N.le k n → ∀ j : N.Num, N.lt j n →
        (N.bit T₁ (N.add (N.mul k W₁) j) ↔ N.bit T₂ (N.add (N.mul k W₂) j))) := by
    simp only [φ, vK, vW1, vW2, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
      L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
  intro k
  refine (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB (r + 1)) ρ
    ((hreal N.zero).mpr fun _ j hj => by
      simp only [N.zero_mul, N.zero_add]
      exact iff_of_false (h1.2.1 j (N.lt_trans hj hW₁)) (h2.2.1 j (N.lt_trans hj hW₂)))
    (fun m ih => (hreal (N.add m N.one)).mpr fun hm1 j hj => by
      have hm : N.lt m n := N.succ_le_iff_lt.mp hm1
      have hih := (hreal m).mp ih hm.1
      rw [h1.2.2 m (N.lt_of_lt_of_le hm hn₁) j (N.lt_trans hj hW₁),
        h2.2.2 m (N.lt_of_lt_of_le hm hn₂) j (N.lt_trans hj hW₂)]
      unfold succStep
      rw [hih j hj]
      exact iff_congr Iff.rfl (not_congr (forall_congr' fun t =>
        imp_congr_right fun htj => hih t (N.lt_trans htj hj)))) k)

private def succStepF : BoundedFormula2 [.num, .num, .num, .str] :=
  let vJ : L2NumTerm [.num, .num, .num, .str] := .var .here
  let vK : L2NumTerm [.num, .num, .num, .str] := .var (.there .here)
  let vW : L2NumTerm [.num, .num, .num, .str] := .var (.there (.there .here))
  let vT : ScopedVar ([Sort2.num, .num, .num, .str] : List Sort2) .str :=
    .there (.there (.there .here))
  .iff (.bit vT (.add (.mul vK vW) vJ))
    (.not (.bAllNum vJ (.bit (.there vT) (.add (.mul (vK.ren .there) (vW.ren .there))
      (.var .here)))))

/-- `Σ₁ᴮ` graph relation `IsNumToStr N n X`: string `X` is the binary numeral of `n : N.Num`. -/
def IsNumToStr (n : N.Num) (X : N.Str) : Prop :=
  N.le (N.len X) n ∧
  ∃ T : N.Str, isSuccTableAt N T (N.add n N.one) n ∧
    ∀ j : N.Num, N.lt j n → (N.bit X j ↔ N.bit T (N.add (N.mul n (N.add n N.one)) j))

/-- Satisfaction of `isNumToStrF` coincides with `IsNumToStr N`. -/
@[simp]
theorem realize_isNumToStrF (n : N.Num) (X : N.Str) :
    isNumToStrF.Realize N.toL2Interp (ScopedEnv.cons X (ScopedEnv.cons n ScopedEnv.empty)) ↔
      IsNumToStr N n X := by
  simp only [isNumToStrF, IsNumToStr, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
    realize_isSuccTableF, L2NumTerm.eval2, L2NumTerm.eval2_ren, env_cons_num_here,
    env_cons_num_there, env_cons_str_here, env_cons_str_there]
  refine and_congr_right fun _ => exists_congr fun T => ?_
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.1, h1, h2⟩⟩

/-- Realization of renamed `isNumToStrF`. -/
theorem realize_isNumToStrF_ren {Γ : List Sort2} (vS : ScopedVar Γ .str)
    (vN : ScopedVar Γ .num) (ρ : Env N.Num N.Str Γ) :
    (isNumToStrF.ren (renStrNum vS vN)).Realize N.toL2Interp ρ ↔
      IsNumToStr N (ρ vN) (ρ vS) := by
  rw [BoundedFormula2.realize_ren,
    BoundedFormula2.envPull_eq _ (ScopedEnv.cons (ρ vS) (ScopedEnv.cons (ρ vN) ScopedEnv.empty))
      (fun {s} v => match s, v with | .str, .here => rfl | .num, .there .here => rfl)]
  exact realize_isNumToStrF N (ρ vN) (ρ vS)

private lemma exists_isNumToStr (n : N.Num) : ∃ X : N.Str, IsNumToStr N n X := by
  obtain ⟨T, hT⟩ := exists_zeroInit_bitTable N succStepF (by trivial) ScopedEnv.empty (succStep N)
    (fun T W k j => by
      simp only [succStepF, succStep, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
        L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here,
        L2NumTerm.eval2_ren_num1])
    (fun T T' W m k j hkm hj hlow => iff_congr (hlow k hkm j hj).symm
      (not_congr (forall_congr' fun t =>
        imp_congr_right fun htj => (hlow k hkm t (N.lt_trans htj hj)).symm)))
    (N.add n N.one) n
  let φ : BoundedFormula2 [.num, .num, .str] :=
    .bit (.there (.there .here))
      (.add (.mul (.var (.there .here)) (.add (.var (.there .here)) .one)) (.var .here))
  obtain ⟨X, hXlen, hXbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons n (ScopedEnv.cons T ScopedEnv.empty)) n
  exact ⟨X, hXlen, T, hT, fun j hj => by
    rw [hXbit j]
    simp only [φ, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
      env_cons_str_here, hj, true_and]⟩

private lemma isNumToStr_unique {n : N.Num} {X₁ X₂ : N.Str}
    (h1 : IsNumToStr N n X₁) (h2 : IsNumToStr N n X₂) : X₁ = X₂ := by
  obtain ⟨hX₁, T₁, hT₁, hb₁⟩ := h1
  obtain ⟨hX₂, T₂, hT₂, hb₂⟩ := h2
  refine N.str_eq_of_len_le_of_bit_iff hX₁ hX₂ fun j hj => ?_
  rw [hb₁ j hj, hb₂ j hj]
  exact succTable_unique N hT₁ hT₂ (N.le_refl n) (N.le_refl n)
    (N.lt_succ_self n) (N.lt_succ_self n) n (N.le_refl n) j hj

/-- Canonical embedding `numToStr N : N.Num → N.Str` sending a unary number to its binary string
([CookNguyen2010], §8H.2 Definition 8.110). -/
noncomputable def numToStr (n : N.Num) : N.Str := (exists_isNumToStr N n).choose

/-- `IsNumToStr N n (numToStr N n)`. -/
theorem isNumToStr_numToStr (n : N.Num) : IsNumToStr N n (numToStr N n) :=
  (exists_isNumToStr N n).choose_spec

/-- `IsNumToStr N n X ↔ X = numToStr N n`. -/
@[simp, scoped grind =]
theorem isNumToStr_iff (n : N.Num) (X : N.Str) : IsNumToStr N n X ↔ X = numToStr N n :=
  ⟨fun h => isNumToStr_unique N h (isNumToStr_numToStr N n), fun h => h ▸ isNumToStr_numToStr N n⟩

/-- `|numToStr N n| ≤ n`. -/
theorem numToStr_len_le (n : N.Num) : N.le (N.len (numToStr N n)) n :=
  (isNumToStr_numToStr N n).1

/-- `numToStr N 0 = N.emptyStr`. -/
@[simp, scoped grind =]
theorem numToStr_zero : numToStr N N.zero = N.emptyStr :=
  N.eq_emptyStr_iff.mpr (N.eq_zero_of_le_zero (numToStr_len_le N N.zero))

/-- `numToStr N (n + 1) = N.strSucc (numToStr N n)`. -/
theorem numToStr_succ (n : N.Num) : numToStr N (N.add n N.one) = N.strSucc (numToStr N n) := by
  obtain ⟨hX1, T1, hT1, hb1⟩ := isNumToStr_numToStr N (N.add n N.one)
  obtain ⟨hX0, T0, hT0, hb0⟩ := isNumToStr_numToStr N n
  let W1 := N.add (N.add n N.one) N.one
  have hrow0 (j : N.Num) (hj : N.lt j (N.add n N.one)) :
      N.bit (numToStr N n) j ↔ N.bit T1 (N.add (N.mul n W1) j) := by
    by_cases hjn : N.lt j n
    · rw [hb0 j hjn]
      exact succTable_unique N hT0 hT1 (N.le_refl n) (N.b8 n N.one) (N.lt_succ_self n)
        (N.lt_trans (N.lt_succ_self n) (N.lt_succ_self _)) n (N.le_refl n) j hjn
    · exact iff_of_false (fun h => hjn (N.lt_of_lt_of_le (N.l1 _ j h) hX0)) fun h =>
        hjn (succTable_row_bound N hT1 (N.lt_succ_self _) n (N.b8 n N.one) j
          (N.lt_trans hj (N.lt_succ_self _)) h)
  refine N.str_ext fun j => ?_
  rw [N.strSucc_bit_iff]
  by_cases hj : N.lt j (N.add n N.one)
  · rw [hb1 j hj, hT1.2.2 n (N.lt_succ_self n) j (N.lt_trans hj (N.lt_succ_self _))]
    unfold succStep
    rw [← hrow0 j hj]
    exact iff_congr Iff.rfl (not_congr (forall_congr' fun t =>
      imp_congr_right fun htj => (hrow0 t (N.lt_trans htj hj)).symm))
  · have hn1 : ¬ N.bit (numToStr N (N.add n N.one)) j :=
      fun h => hj (N.lt_of_lt_of_le (N.l1 _ j h) hX1)
    have hn0 : ¬ N.bit (numToStr N n) j :=
      fun h => hj (N.lt_trans (N.lt_of_lt_of_le (N.l1 _ j h) hX0) (N.lt_succ_self n))
    have hnall : ¬ ∀ t : N.Num, N.lt t j → N.bit (numToStr N n) t := fun hall =>
      N.not_lt_of_le hX0 (N.l1 _ n (hall n (N.not_le_iff_lt.mp fun hjn =>
        hj ((N.b11 j n).mp hjn))))
    simp [hn1, hn0, hnall]

/-- `numToStr N 1 = N.oneStr`. -/
@[simp, scoped grind =]
theorem numToStr_one : numToStr N N.one = N.oneStr := by
  rw [← N.zero_add N.one, numToStr_succ, numToStr_zero, N.strSucc_empty]

private def numToStrAddF : BoundedFormula2 [.num, .num, .str] :=
  .bExStr (.add (.var (.there .here)) (.var .here))
    (.bExStr (.var (.there .here))
      (.and (isNumToStrF.ren (renStrNum .here (.there (.there .here))))
        (.and (.bExNum (.add (.add (.var (.there (.there (.there .here))))
            (.var (.there (.there .here)))) .one)
            (.and (.eqNum (.var .here) (.add (.var (.there (.there (.there (.there .here)))))
                (.var (.there (.there (.there .here))))))
              (isNumToStrF.ren (renStrNum (.there (.there .here)) .here))))
          (strAddEqF (.there .here) (.there (.there (.there (.there .here)))) .here
            (.add (.add (.var (.there (.there (.there .here))))
              (.var (.there (.there .here)))) .one)))))

/-- `numToStr N (a + b) = N.strAdd (numToStr N a) (numToStr N b)`. -/
theorem numToStr_add (a b : N.Num) :
    numToStr N (N.add a b) = N.strAdd (numToStr N a) (numToStr N b) := by
  let A := numToStr N a
  let ρ : Env N.Num N.Str [.num, .str] := ScopedEnv.cons a (ScopedEnv.cons A ScopedEnv.empty)
  have hχ_rank : numToStrAddF.IsSigmaB (r + 1) :=
    (BoundedFormula2.hasRank_bExStr_succ _).mpr ((BoundedFormula2.hasRank_bExStr_succ _).mpr
      ⟨isNumToStrF_isSigmaB.ren _,
        ⟨⟨by trivial, isNumToStrF_isSigmaB.ren _⟩,
          (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1)⟩⟩)
  have hreal (k : N.Num) : numToStrAddF.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      numToStr N (N.add a k) = N.strAdd A (numToStr N k) := by
    have hSlen : N.le (N.len (numToStr N (N.add a k))) (N.add (N.add a k) N.one) :=
      N.le_trans (numToStr_len_le N _) (N.b8 _ _)
    have hAB : N.le (N.len (N.strAdd A (numToStr N k))) (N.add (N.add a k) N.one) :=
      N.strAdd_len_le_of_le (N.le_trans (numToStr_len_le N a) (N.b8 a k))
        (N.le_trans (numToStr_len_le N k) (N.le_add_left a k))
    simp only [numToStrAddF, ρ, BoundedFormula2.Realize, realize_isNumToStrF_ren, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there, isNumToStr_iff]
    exact ⟨fun ⟨_, _, _, _, rfl, ⟨_, _, rfl, rfl⟩, hadd⟩ =>
        (N.realize_strAddEqF _ _ _ _ _ hSlen hAB).mp hadd,
      fun heq => ⟨numToStr N (N.add a k), numToStr_len_le N _, numToStr N k, numToStr_len_le N k,
        rfl, ⟨N.add a k, N.lt_succ_self _, rfl, rfl⟩,
        (N.realize_strAddEqF _ _ _ _ _ hSlen hAB).mpr heq⟩⟩
  exact (hreal b).mp (N.sigmaIB_ind numToStrAddF hχ_rank ρ
    ((hreal N.zero).mpr (by rw [N.add_zero, numToStr_zero, N.strAdd_empty]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [N.b4, numToStr_succ, (hreal k).mp ih, numToStr_succ, N.strAdd_strSucc])) b)

/-- `numToStr N` is strictly order-preserving: `numToStr a < numToStr b ↔ a < b`. -/
theorem numToStr_strLt_iff (a b : N.Num) :
    N.strLt (numToStr N a) (numToStr N b) ↔ N.lt a b := by
  have hfwd : ∀ x y : N.Num, N.lt x y → N.strLt (numToStr N x) (numToStr N y) := fun x y hxy => by
    obtain ⟨d, hd⟩ := N.exists_add_eq_of_le (N.succ_le_of_lt hxy)
    have hsum : y = N.add x (N.add d N.one) := by rw [← hd, N.add_left_comm]
    rw [hsum, numToStr_add, numToStr_succ]
    refine N.strLt_strAdd_of_ne_zero _ fun h0 => ?_
    have h1 := N.strLt_strSucc (numToStr N d)
    rw [h0] at h1
    exact N.strLe_iff_not_strLt.mp (N.emptyStr_strLe _) h1
  refine ⟨fun h => N.not_le_iff_lt.mp fun hba => ?_, hfwd a b⟩
  by_cases heq : b = a
  · exact N.strLt_irrefl _ (heq ▸ h)
  · exact N.strLt_asymm h (hfwd b a ⟨hba, heq⟩)

/-- `numToStr N` is order-preserving: `numToStr a ≤ numToStr b ↔ a ≤ b`. -/
theorem numToStr_strLe_iff (a b : N.Num) :
    N.strLe (numToStr N a) (numToStr N b) ↔ N.le a b := by
  rw [N.strLe_iff_not_strLt, numToStr_strLt_iff, N.not_lt_iff_le]

/-- Injectivity of `numToStr N`. -/
theorem numToStr_inj {a b : N.Num} (h : numToStr N a = numToStr N b) : a = b :=
  N.b7 a b ((numToStr_strLe_iff N a b).mp (Or.inl h))
    ((numToStr_strLe_iff N b a).mp (Or.inl h.symm))

end FlatArithV1

end

end Cslib.Logic.BoundedArithmetic.RSUV
