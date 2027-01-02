/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Models

/-!
# RSUV Flat Binary Arithmetic and `numToStr`

This module builds intermediate binary-string arithmetic infrastructure inside any two-sorted `V^r`
model `N` (`N.Str`) for the flat-model direction (`N ↦ N^b`) of the RSUV isomorphism
([CookNguyen2010], §4C eq. (47) and §8H.2 Definition 8.110): zero (`emptyStr`), one (`oneStr`),
prefix truncation (`cutStr`), halving (`strHalf`), left shift (`shiftLeft`), powers of two
(`pow2Str`), carry-lookahead addition (`strAdd`) with commutative monoid and strict order laws,
borrow-lookahead subtraction (`strSub`), and in any `V^{r+1}` model the `Σ₁ᴮ`-definable
unary-to-binary numeral embedding `numToStr : N.Num → N.Str` via a shared zero-initialized 2D
bit-table recursion principle (`exists_zeroInit_bitTable`).

Remaining gap for the full bidirectional Theorem 8.112 RSUV isomorphism (left open for follow-up
modules): multiplication/smash and `N^b ⊨ BASIC`
(`CslibFrontier/Logics/BoundedArithmetic/RSUV/FlatMulSmash.lean`), the sharp syntactic
translation `ψ ↦ ψ^#` (§8H.3), `N^b ⊨ S^i_2 / T^i_2` (§8H.2 Theorem 8.112), and the round-trip
model isomorphisms `(M^#)^b ≅ M` and `(N^b)^# ≅ N` (§8H.5 Corollary 8.121).

All `[CookNguyen2010]` locators follow the September 3, 2008 author draft numbering recorded in
`manual/sources/bounded-arithmetic.md`.

## Main definitions

- `Cslib.Logic.BoundedArithmetic.RSUV.emptyStr`, `oneStr`, `cutStr`, `strHalf`, `shiftLeft`,
  `pow2Str`: `Σ₀ᴮ`-comprehension binary string primitives in any `V^r` model.
- `Cslib.Logic.BoundedArithmetic.RSUV.strCarry`, `strAdd`, `strSucc`, `strSub`: carry- and
  borrow-lookahead binary addition, successor, and subtraction on `N.Str`.
- `Cslib.Logic.BoundedArithmetic.RSUV.IsZeroInitBitTable`: zero-initialized 2D bit-table
  recurrence specification for `Σ₁ᴮ` table constructions in `V^{r+1}` models.
- `Cslib.Logic.BoundedArithmetic.RSUV.isNumToStrF`, `IsNumToStr`, `numToStr`: `Σ₁ᴮ`-definable
  unary-to-binary numeral embedding `N.Num → N.Str` ([CookNguyen2010], §8H.2 Definition 8.110).

## Main results

- `Cslib.Logic.BoundedArithmetic.RSUV.strAdd_comm`, `strAdd_assoc`, `strAdd_strLe_strAdd_iff`,
  `strSub_add_cancel`, `isStrSucc_iff_eq_strSucc`, `strHalf_eq_iff`, `shiftLeft_strAdd`: binary
  string arithmetic laws in `V^r`.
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
    `L2NumTerm`, `BoundedFormula2`, `ViModel`, `ViModel.strLe_trans`, and carry-lookahead
    binary-string addition conventions.
-/

namespace Cslib.Logic.BoundedArithmetic.RSUV

open Cslib.Logic.BoundedArithmetic

universe u

public section

/-! ### 1. `V^r` Binary String Primitives, Carry-Lookahead Addition, and Subtraction -/

/-- Evaluation of a weakened number term ignores the freshly pushed number binding. -/
theorem eval2_ren_num1 (N : L2Interp.{u}) {Γ : List Sort2} (t : L2NumTerm Γ) (a : N.Num)
    (ρ : Env N.Num N.Str Γ) :
    (t.ren ScopedVar.there).eval2 N
      (ScopedEnv.cons (D := SortCarrier N.Num N.Str) (i := .num) a ρ) =
      t.eval2 N ρ := by
  rw [L2NumTerm.eval2_ren]
  exact congrArg (t.eval2 N) (BoundedFormula2.envPull_eq _ ρ fun _ => rfl)

section FlatArithV0

variable {r : ℕ} (N : ViModel.{u} r)

/-- Two strings of length `≤ L` that agree on all bits `< L` are equal. -/
theorem str_eq_of_len_le_of_bit_iff {X Y : N.Str} {L : N.Num}
    (hX : N.le (N.len X) L) (hY : N.le (N.len Y) L)
    (h : ∀ j : N.Num, N.lt j L → (N.bit X j ↔ N.bit Y j)) : X = Y :=
  N.str_ext fun j => by
    by_cases hj : N.lt j L
    · exact h j hj
    · exact iff_of_false (fun hx => hj (N.lt_of_lt_of_le (N.l1 X j hx) hX))
        (fun hy => hj (N.lt_of_lt_of_le (N.l1 Y j hy) hY))

/-- Empty string `∅` in `N`. -/
noncomputable def emptyStr : N.Str := N.exists_emptyStr.choose

/-- `|emptyStr N| = 0`. -/
@[simp, scoped grind =]
theorem emptyStr_len : N.len (emptyStr N) = N.zero := N.exists_emptyStr.choose_spec.1

/-- Every bit of `emptyStr N` is false. -/
@[simp]
theorem emptyStr_bit (i : N.Num) : ¬ N.bit (emptyStr N) i := N.exists_emptyStr.choose_spec.2 i

/-- `X = emptyStr N ↔ |X| = 0`. -/
theorem eq_emptyStr_iff {X : N.Str} : X = emptyStr N ↔ N.len X = N.zero :=
  ⟨fun h => h ▸ emptyStr_len N, fun h => N.str_ext fun i =>
    ⟨fun hi => absurd (h ▸ N.l1 X i hi) (N.not_lt_zero i), fun hi => absurd hi (emptyStr_bit N i)⟩⟩

/-- `emptyStr N ≤ X` in the binary string order. -/
theorem emptyStr_strLe (X : N.Str) : N.strLe (emptyStr N) X :=
  N.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ => emptyStr_bit N m hEm

private lemma exists_oneStr :
    ∃ O : N.Str, N.le (N.len O) N.one ∧ ∀ z : N.Num, N.bit O z ↔ z = N.zero := by
  obtain ⟨O, hlen, hbit⟩ := N.comp0 (.eqNum (.var .here) .zero) (by trivial) ScopedEnv.empty N.one
  exact ⟨O, hlen, fun z => (hbit z).trans ⟨(·.2), fun h => ⟨h ▸ N.zero_lt_one, h⟩⟩⟩

/-- Singleton string `{0}` representing `1` in binary. -/
noncomputable def oneStr : N.Str := (exists_oneStr N).choose

/-- Bit specification of `oneStr N`. -/
@[simp, scoped grind =]
theorem oneStr_bit (i : N.Num) : N.bit (oneStr N) i ↔ i = N.zero :=
  (exists_oneStr N).choose_spec.2 i

/-- `|oneStr N| = 1`. -/
@[simp, scoped grind =]
theorem oneStr_len : N.len (oneStr N) = N.one :=
  N.b7 _ _ (exists_oneStr N).choose_spec.1
    (N.succ_le_of_lt (N.l1 _ N.zero ((oneStr_bit N N.zero).mpr rfl)) |> fun h => by
      rwa [N.zero_add] at h)

/-- `oneStr N ≠ emptyStr N`. -/
theorem oneStr_ne_emptyStr : oneStr N ≠ emptyStr N := fun h =>
  emptyStr_bit N N.zero (h ▸ (oneStr_bit N N.zero).mpr rfl)

/-- `X ≠ emptyStr N → oneStr N ≤ X`. -/
theorem oneStr_strLe_of_ne_empty {X : N.Str} (hX : X ≠ emptyStr N) : N.strLe (oneStr N) X := by
  refine N.strLe_iff_not_strLt.mpr fun ⟨m, hnXm, h1m, hhi⟩ => hX (N.str_ext fun j => ?_)
  have hm0 : m = N.zero := (oneStr_bit N m).mp h1m
  subst hm0
  by_cases hj0 : j = N.zero
  · subst hj0
    exact ⟨fun h => absurd h hnXm, fun h => absurd h (emptyStr_bit N N.zero)⟩
  · have h0j : N.lt N.zero j := N.zero_lt_of_ne_zero hj0
    rw [hhi j h0j, oneStr_bit]
    exact ⟨fun h => absurd h hj0, fun h => absurd h (emptyStr_bit N j)⟩

private lemma exists_cutStr (X : N.Str) (k : N.Num) :
    ∃ C : N.Str, N.le (N.len C) k ∧ ∀ i : N.Num, N.bit C i ↔ N.lt i k ∧ N.bit X i :=
  N.comp0 (.bit (.there .here) (.var .here)) (by trivial) (ScopedEnv.cons X ScopedEnv.empty) k

/-- Prefix truncation `cutStr N X k` keeping bits `< k`. -/
noncomputable def cutStr (X : N.Str) (k : N.Num) : N.Str := (exists_cutStr N X k).choose

/-- `|cutStr N X k| ≤ k`. -/
theorem cutStr_len_le (X : N.Str) (k : N.Num) : N.le (N.len (cutStr N X k)) k :=
  (exists_cutStr N X k).choose_spec.1

/-- Bit specification of `cutStr N X k`. -/
@[simp, scoped grind =]
theorem cutStr_bit (X : N.Str) (k i : N.Num) :
    N.bit (cutStr N X k) i ↔ N.lt i k ∧ N.bit X i := (exists_cutStr N X k).choose_spec.2 i

/-- `cutStr N X 0 = emptyStr N`. -/
@[simp, scoped grind =]
theorem cutStr_zero (X : N.Str) : cutStr N X N.zero = emptyStr N :=
  (eq_emptyStr_iff N).mpr (N.eq_zero_of_le_zero (cutStr_len_le N X N.zero))

/-- `|X| ≤ k → cutStr N X k = X`. -/
theorem cutStr_of_len_le {X : N.Str} {k : N.Num} (h : N.le (N.len X) k) : cutStr N X k = X :=
  N.str_ext fun i => (cutStr_bit N X k i).trans
    ⟨(·.2), fun hi => ⟨N.lt_of_lt_of_le (N.l1 X i hi) h, hi⟩⟩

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

/-- `strHalf N (emptyStr N) = emptyStr N`. -/
@[simp, scoped grind =]
theorem strHalf_empty : strHalf N (emptyStr N) = emptyStr N :=
  N.str_ext fun i => by simp [strHalf_bit, emptyStr_bit]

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

/-- `shiftLeft N (emptyStr N) k = emptyStr N`. -/
@[simp, scoped grind =]
theorem shiftLeft_empty (k : N.Num) : shiftLeft N (emptyStr N) k = emptyStr N :=
  N.str_ext fun i => by
    rw [shiftLeft_bit]
    exact ⟨fun ⟨_, _, h⟩ => absurd h (emptyStr_bit N _), fun h => absurd h (emptyStr_bit N i)⟩

/-- `X ≠ emptyStr N → |shiftLeft N X k| = |X| + k`. -/
theorem shiftLeft_len {X : N.Str} (hX : X ≠ emptyStr N) (k : N.Num) :
    N.len (shiftLeft N X k) = N.add (N.len X) k := by
  refine N.b7 _ _ (shiftLeft_len_le N X k) ?_
  obtain ⟨p, _, hp⟩ := N.b12 (fun h0 => hX ((eq_emptyStr_iff N).mpr h0))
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

/-- `pow2Str N 0 = oneStr N`. -/
@[simp, scoped grind =]
theorem pow2Str_zero : pow2Str N N.zero = oneStr N :=
  N.str_ext fun i => by rw [pow2Str_bit, oneStr_bit]

/-- `pow2Str N k = shiftLeft N (oneStr N) k`. -/
theorem pow2Str_eq_shiftLeft (k : N.Num) : pow2Str N k = shiftLeft N (oneStr N) k :=
  N.str_ext fun i => by
    rw [pow2Str_bit, shiftLeft_bit]
    exact ⟨fun h => ⟨N.zero, by rw [N.zero_add, h], (oneStr_bit N N.zero).mpr rfl⟩,
      fun ⟨j, hj, h1⟩ => by
        rw [(oneStr_bit N j).mp h1, N.zero_add] at hj
        exact hj.symm⟩

/-- Carry-lookahead predicate `Carry(X, Y, i)` in `N` ([CookNguyen2010], §4C eq. (47)). -/
@[expose] def strCarry (X Y : N.Str) (i : N.Num) : Prop :=
  ∃ j : N.Num, N.lt j i ∧ N.bit X j ∧ N.bit Y j ∧
    ∀ k : N.Num, N.lt j k → N.lt k i → N.bit X k ∨ N.bit Y k

/-- `Σ₀ᴮ` formula for carry-lookahead `Carry(X, Y, i)` in context `Γ`. -/
@[expose] def strCarryF {Γ : List Sort2} (vi : L2NumTerm Γ) (vX vY : ScopedVar Γ .str) :
    BoundedFormula2 Γ :=
  .bExNum vi (.and (.and (.bit (.there vX) (.var .here)) (.bit (.there vY) (.var .here)))
    (.bAllNum (vi.ren .there) (.imp (.ltNum (.var (.there .here)) (.var .here))
      (.or (.bit (.there (.there vX)) (.var .here)) (.bit (.there (.there vY)) (.var .here))))))

/-- `strCarryF` is `Σ₀ᴮ`. -/
theorem strCarryF_isSigma0B {Γ : List Sort2} (vi : L2NumTerm Γ) (vX vY : ScopedVar Γ .str) :
    (strCarryF vi vX vY).IsSigma0B := by trivial

/-- Realization of `strCarryF` coincides with `strCarry`. -/
theorem realize_strCarryF {Γ : List Sort2} (vi : L2NumTerm Γ) (vX vY : ScopedVar Γ .str)
    (ρ : Env N.Num N.Str Γ) :
    (strCarryF vi vX vY).Realize N.toL2Interp ρ ↔
      strCarry N (ρ vX) (ρ vY) (vi.eval2 N.toL2Interp ρ) := by
  simp only [strCarryF, strCarry, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, eval2_ren_num1]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun k hjk hki => h3 k hki hjk⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun k hki hjk => h3 k hjk hki⟩⟩

/-- `¬ strCarry N X Y 0`. -/
@[simp] theorem strCarry_zero (X Y : N.Str) : ¬ strCarry N X Y N.zero :=
  fun ⟨j, hj, _⟩ => N.not_lt_zero j hj

/-- Disjoint bitsets never generate a carry. -/
theorem strCarry_disjoint {A B : N.Str} (hdisj : ∀ j : N.Num, ¬ (N.bit A j ∧ N.bit B j))
    (i : N.Num) : ¬ strCarry N A B i := by
  rintro ⟨u, _, hAu, hBu, _⟩
  exact hdisj u ⟨hAu, hBu⟩

/-- Carry vanishes at positions `≥ L + 1` whenever both summands have length `≤ L`. -/
theorem not_strCarry_of_len_le {X Y : N.Str} {L i : N.Num}
    (hX : N.le (N.len X) L) (hY : N.le (N.len Y) L) (hi : N.le (N.add L N.one) i) :
    ¬ strCarry N X Y i := by
  rintro ⟨j, _, hXj, _, hprop⟩
  exact (hprop L (N.lt_of_lt_of_le (N.l1 X j hXj) hX)
    (N.lt_of_lt_of_le (N.lt_succ_self L) hi)).elim
    (fun h => N.not_lt_of_le hX (N.l1 X L h)) (fun h => N.not_lt_of_le hY (N.l1 Y L h))

/-- Step recurrence for `strCarry`. -/
theorem strCarry_succ_iff (X Y : N.Str) (k : N.Num) :
    strCarry N X Y (N.add k N.one) ↔
      (N.bit X k ∧ N.bit Y k) ∨ ((N.bit X k ∨ N.bit Y k) ∧ strCarry N X Y k) := by
  constructor
  · rintro ⟨j, hjk1, hXj, hYj, hprop⟩
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ ⟨hXj, hYj⟩)
    · have hjlt : N.lt j k := ⟨N.le_of_lt_succ hjk1, hjk⟩
      exact Or.inr ⟨hprop k hjlt (N.lt_succ_self k), j, hjlt, hXj, hYj,
        fun t hjt htk => hprop t hjt (N.lt_trans htk (N.lt_succ_self k))⟩
  · rintro (⟨hXk, hYk⟩ | ⟨hor, j, hjk, hXj, hYj, hprop⟩)
    · exact ⟨k, N.lt_succ_self k, hXk, hYk, fun t hkt htk1 =>
        absurd (N.le_of_lt_succ htk1) (N.not_le_of_lt hkt)⟩
    · refine ⟨j, N.lt_trans hjk (N.lt_succ_self k), hXj, hYj, fun t hjt htk1 => ?_⟩
      by_cases htk : t = k
      · exact htk ▸ hor
      · exact hprop t hjt ⟨N.le_of_lt_succ htk1, htk⟩

/-- Symmetry of `strCarry`. -/
theorem strCarry_comm (X Y : N.Str) (i : N.Num) : strCarry N X Y i ↔ strCarry N Y X i := by
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨hX, hY, hp⟩ => ⟨hY, hX, fun k h1 h2 => (hp k h1 h2).symm⟩,
    fun ⟨hY, hX, hp⟩ => ⟨hX, hY, fun k h1 h2 => (hp k h1 h2).symm⟩⟩

private lemma exists_strAdd (X Y : N.Str) :
    ∃ S : N.Str, N.le (N.len S) (N.add (N.add (N.len X) (N.len Y)) N.one) ∧
      ∀ i : N.Num, N.bit S i ↔
        ((N.bit X i ↔ ¬ N.bit Y i) ↔ ¬ strCarry N X Y i) := by
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .iff (.iff (.bit (.there .here) (.var .here))
        (.not (.bit (.there (.there .here)) (.var .here))))
      (.not (strCarryF (.var .here) (.there .here) (.there (.there .here))))
  let b := N.add (N.add (N.len X) (N.len Y)) N.one
  obtain ⟨S, hlen, hbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty)) b
  refine ⟨S, hlen, fun i => ?_⟩
  have hreal : φ.Realize N.toL2Interp
      (ScopedEnv.cons i (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty))) ↔
      ((N.bit X i ↔ ¬ N.bit Y i) ↔ ¬ strCarry N X Y i) := by
    simp only [φ, BoundedFormula2.Realize, BoundedFormula2.realize_iff, realize_strCarryF,
      L2NumTerm.eval2, env_cons_num_here]
    rfl
  rw [hbit i, hreal]
  refine ⟨(·.2), fun h => ⟨N.not_le_iff_lt.mp fun hge => ?_, h⟩⟩
  have hnx : ¬ N.bit X i := fun hX =>
    N.not_lt_of_le (N.le_trans (N.le_trans (N.b8 _ _) (N.b8 _ _)) hge) (N.l1 X i hX)
  have hny : ¬ N.bit Y i := fun hY =>
    N.not_lt_of_le (N.le_trans (N.le_trans (N.le_add_left _ _) (N.b8 _ _)) hge) (N.l1 Y i hY)
  have hnc := not_strCarry_of_len_le N (N.b8 (N.len X) (N.len Y))
    (N.le_add_left (N.len X) (N.len Y)) hge
  simp [hnx, hny, hnc] at h

/-- Carry-lookahead binary string addition on `N.Str`. -/
noncomputable def strAdd (X Y : N.Str) : N.Str := (exists_strAdd N X Y).choose

/-- Bit specification of `strAdd N X Y`. -/
theorem strAdd_bit (X Y : N.Str) (i : N.Num) :
    N.bit (strAdd N X Y) i ↔ ((N.bit X i ↔ ¬ N.bit Y i) ↔ ¬ strCarry N X Y i) :=
  (exists_strAdd N X Y).choose_spec.2 i

/-- `Σ₀ᴮ` formula asserting `S = strAdd N A B` on all bits `< vBnd`. -/
@[expose] def strAddEqF {Γ : List Sort2} (vS vA vB : ScopedVar Γ .str) (vBnd : L2NumTerm Γ) :
    BoundedFormula2 Γ :=
  .bAllNum vBnd
    (.iff (.bit (.there vS) (.var .here))
      (.iff (.iff (.bit (.there vA) (.var .here)) (.not (.bit (.there vB) (.var .here))))
        (.not (strCarryF (.var .here) (.there vA) (.there vB)))))

/-- Realization of `strAddEqF` coincides with `ρ vS = strAdd N (ρ vA) (ρ vB)` under length
bounds `≤ vBnd`. -/
theorem realize_strAddEqF {Γ : List Sort2} (vS vA vB : ScopedVar Γ .str)
    (vBnd : L2NumTerm Γ) (ρ : Env N.Num N.Str Γ)
    (hS : N.le (N.len (ρ vS)) (vBnd.eval2 N.toL2Interp ρ))
    (hAB : N.le (N.len (strAdd N (ρ vA) (ρ vB))) (vBnd.eval2 N.toL2Interp ρ)) :
    (strAddEqF vS vA vB vBnd).Realize N.toL2Interp ρ ↔
      ρ vS = strAdd N (ρ vA) (ρ vB) := by
  let S : N.Str := ρ vS
  let A : N.Str := ρ vA
  let B : N.Str := ρ vB
  simp only [strAddEqF, BoundedFormula2.Realize, BoundedFormula2.realize_iff, realize_strCarryF,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there]
  change (∀ z : N.Num, N.lt z (vBnd.eval2 N.toL2Interp ρ) →
      (N.bit S z ↔ ((N.bit A z ↔ ¬ N.bit B z) ↔ ¬ strCarry N A B z))) ↔ S = strAdd N A B
  exact ⟨fun h => str_eq_of_len_le_of_bit_iff N hS hAB fun i hi =>
      (h i hi).trans (strAdd_bit N A B i).symm,
    fun h i _ => by rw [h, strAdd_bit]⟩

/-- If `|X| ≤ L` and `|Y| ≤ L`, then `|strAdd N X Y| ≤ L + 1`. -/
theorem strAdd_len_le_of_le {X Y : N.Str} {L : N.Num} (hX : N.le (N.len X) L)
    (hY : N.le (N.len Y) L) : N.le (N.len (strAdd N X Y)) (N.add L N.one) := by
  refine N.not_lt_iff_le.mp fun hlt => ?_
  obtain ⟨m, _, hm⟩ := N.b12 (x := N.len (strAdd N X Y)) fun e => N.not_lt_zero _ (e ▸ hlt)
  have hLm : N.le (N.add L N.one) m := N.le_of_lt_succ (hm.symm ▸ hlt)
  have hnx : ¬ N.bit X m := fun h =>
    N.not_lt_of_le (N.le_trans hX (N.le_trans (N.b8 L N.one) hLm)) (N.l1 X m h)
  have hny : ¬ N.bit Y m := fun h =>
    N.not_lt_of_le (N.le_trans hY (N.le_trans (N.b8 L N.one) hLm)) (N.l1 Y m h)
  have hnc := not_strCarry_of_len_le N hX hY hLm
  have hmbit := (strAdd_bit N X Y m).mp (N.l2 _ m hm)
  simp [hnx, hny, hnc] at hmbit

/-- Commutativity of `strAdd`. -/
theorem strAdd_comm (X Y : N.Str) : strAdd N X Y = strAdd N Y X := N.str_ext fun i => by
  rw [strAdd_bit, strAdd_bit, strCarry_comm]
  by_cases hX : N.bit X i <;> by_cases hY : N.bit Y i <;> by_cases hc : strCarry N Y X i <;>
    simp [hX, hY, hc]

/-- `strAdd N X (emptyStr N) = X`. -/
@[simp, scoped grind =]
theorem strAdd_empty (X : N.Str) : strAdd N X (emptyStr N) = X := N.str_ext fun i => by
  rw [strAdd_bit]
  have hnc : ¬ strCarry N X (emptyStr N) i := fun ⟨_, _, _, h, _⟩ => emptyStr_bit N _ h
  by_cases hX : N.bit X i <;> simp [emptyStr_bit, hnc, hX]

/-- `strAdd N (emptyStr N) X = X`. -/
@[simp, scoped grind =]
theorem empty_strAdd (X : N.Str) : strAdd N (emptyStr N) X = X :=
  (strAdd_comm N _ X).trans (strAdd_empty N X)

private lemma carry3_step_bool (x y z c1 c2 d1 d2 : Bool)
    (h1 : (c1 && c2) = (d1 && d2)) (h2 : (c1 || c2) = (d1 || d2)) :
    let s1 := xor (xor x y) c1
    let s2 := xor (xor y z) d1
    let c1' := (x && y) || ((x || y) && c1)
    let c2' := (s1 && z) || ((s1 || z) && c2)
    let d1' := (y && z) || ((y || z) && d1)
    let d2' := (x && s2) || ((x || s2) && d2)
    ((c1' && c2') = (d1' && d2')) ∧ ((c1' || c2') = (d1' || d2')) ∧
      (xor (xor s1 z) c2 = xor (xor x s2) d2) := by
  revert x y z c1 c2 d1 d2 h1 h2
  decide

private lemma decide_strAdd_bit (A B : N.Str) (k : N.Num)
    [Decidable (N.bit (strAdd N A B) k)] [Decidable (N.bit A k)]
    [Decidable (N.bit B k)] [Decidable (strCarry N A B k)] :
    decide (N.bit (strAdd N A B) k) =
      xor (xor (decide (N.bit A k)) (decide (N.bit B k))) (decide (strCarry N A B k)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, strAdd_bit]
  by_cases ha : N.bit A k <;> by_cases hb : N.bit B k <;> by_cases hc : strCarry N A B k <;>
    simp [ha, hb, hc]

private lemma decide_strCarry_succ (A B : N.Str) (k : N.Num)
    [Decidable (strCarry N A B (N.add k N.one))] [Decidable (N.bit A k)]
    [Decidable (N.bit B k)] [Decidable (strCarry N A B k)] :
    decide (strCarry N A B (N.add k N.one)) =
      ((decide (N.bit A k) && decide (N.bit B k)) ||
        ((decide (N.bit A k) || decide (N.bit B k)) && decide (strCarry N A B k))) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, strCarry_succ_iff]
  simp

/-- Associativity of binary string addition `strAdd`. -/
theorem strAdd_assoc (X Y Z : N.Str) :
    strAdd N (strAdd N X Y) Z = strAdd N X (strAdd N Y Z) := by
  let S1 := strAdd N X Y
  let S2 := strAdd N Y Z
  let c1F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there .here) (.there (.there .here))
  let c2F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there (.there (.there (.there .here))))
      (.there (.there (.there .here)))
  let d1F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there (.there .here)) (.there (.there (.there .here)))
  let d2F : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    strCarryF (.var .here) (.there .here) (.there (.there (.there (.there (.there .here)))))
  let φ : BoundedFormula2 [.num, .str, .str, .str, .str, .str] :=
    .and (.iff (.and c1F c2F) (.and d1F d2F)) (.iff (.or c1F c2F) (.or d1F d2F))
  let ρ : Env N.Num N.Str [.str, .str, .str, .str, .str] :=
    ScopedEnv.cons X (ScopedEnv.cons Y (ScopedEnv.cons Z
      (ScopedEnv.cons S1 (ScopedEnv.cons S2 ScopedEnv.empty))))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      ((strCarry N X Y k ∧ strCarry N S1 Z k ↔ strCarry N Y Z k ∧ strCarry N X S2 k) ∧
        (strCarry N X Y k ∨ strCarry N S1 Z k ↔ strCarry N Y Z k ∨ strCarry N X S2 k)) := by
    simp only [φ, c1F, c2F, d1F, d2F, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_iff,
      realize_strCarryF, L2NumTerm.eval2, env_cons_num_here]
    rfl
  have hind (k : N.Num) :
      (strCarry N X Y k ∧ strCarry N S1 Z k ↔ strCarry N Y Z k ∧ strCarry N X S2 k) ∧
      (strCarry N X Y k ∨ strCarry N S1 Z k ↔ strCarry N Y Z k ∨ strCarry N X S2 k) :=
    (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB r) ρ
      ((hreal N.zero).mpr (by simp [strCarry_zero]))
      (fun k ih => (hreal (N.add k N.one)).mpr (by
        classical
        obtain ⟨h1, h2⟩ := (hreal k).mp ih
        have hb := carry3_step_bool (decide (N.bit X k)) (decide (N.bit Y k)) (decide (N.bit Z k))
          (decide (strCarry N X Y k)) (decide (strCarry N S1 Z k))
          (decide (strCarry N Y Z k)) (decide (strCarry N X S2 k))
          (Bool.eq_iff_iff.mpr (by simpa using h1)) (Bool.eq_iff_iff.mpr (by simpa using h2))
        have h1' := hb.1
        have h2' := hb.2.1
        dsimp only [S1, S2] at h1' h2'
        simp only [← decide_strAdd_bit N, ← decide_strCarry_succ N] at h1' h2'
        exact ⟨by simpa using Bool.eq_iff_iff.mp h1', by simpa using Bool.eq_iff_iff.mp h2'⟩)) k)
  refine N.str_ext fun k => ?_
  classical
  obtain ⟨h1, h2⟩ := hind k
  have hb := (carry3_step_bool (decide (N.bit X k)) (decide (N.bit Y k)) (decide (N.bit Z k))
    (decide (strCarry N X Y k)) (decide (strCarry N S1 Z k))
    (decide (strCarry N Y Z k)) (decide (strCarry N X S2 k))
    (Bool.eq_iff_iff.mpr (by simpa using h1)) (Bool.eq_iff_iff.mpr (by simpa using h2))).2.2
  dsimp only [S1, S2] at hb
  simp only [← decide_strAdd_bit N] at hb
  exact (decide_eq_true_iff.symm.trans (iff_of_eq (congrArg (· = true) hb))).trans
    decide_eq_true_iff

/-- `strAdd N X X = shiftLeft N X 1`. -/
theorem strAdd_self (X : N.Str) : strAdd N X X = shiftLeft N X N.one := N.str_ext fun i => by
  rw [strAdd_bit, shiftLeft_bit]
  have hcarry : strCarry N X X i ↔ ∃ j : N.Num, N.add j N.one = i ∧ N.bit X j := by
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

/-- Binary string successor `strSucc N X = X + 1`. -/
noncomputable def strSucc (X : N.Str) : N.Str := strAdd N X (oneStr N)

/-- Defining equation of `strSucc`. -/
theorem strSucc_eq_strAdd (X : N.Str) : strSucc N X = strAdd N X (oneStr N) := by rfl

/-- `strSucc N (emptyStr N) = oneStr N`. -/
@[simp, scoped grind =]
theorem strSucc_empty : strSucc N (emptyStr N) = oneStr N := empty_strAdd N (oneStr N)

/-- `strAdd N X (strSucc N Y) = strSucc N (strAdd N X Y)`. -/
theorem strAdd_strSucc (X Y : N.Str) : strAdd N X (strSucc N Y) = strSucc N (strAdd N X Y) :=
  (strAdd_assoc N X Y (oneStr N)).symm

/-- Bit specification of `strSucc N A`: bit `j` flips iff all lower bits `< j` of `A` are `1`. -/
theorem strSucc_bit_iff (A : N.Str) (j : N.Num) :
    N.bit (strSucc N A) j ↔ (N.bit A j ↔ ¬ ∀ t : N.Num, N.lt t j → N.bit A t) := by
  unfold strSucc
  rw [strAdd_bit, oneStr_bit]
  have hc : strCarry N A (oneStr N) j ↔ N.lt N.zero j ∧ ∀ t : N.Num, N.lt t j → N.bit A t := by
    constructor
    · rintro ⟨u, huj, hAu, h1u, hprop⟩
      have hu0 : u = N.zero := (oneStr_bit N u).mp h1u
      subst hu0
      refine ⟨huj, fun t htj => ?_⟩
      by_cases ht0 : t = N.zero
      · exact ht0 ▸ hAu
      · exact (hprop t (N.zero_lt_of_ne_zero ht0) htj).resolve_right
          fun h => ht0 ((oneStr_bit N t).mp h)
    · rintro ⟨h0j, hall⟩
      exact ⟨N.zero, h0j, hall N.zero h0j, (oneStr_bit N N.zero).mpr rfl,
        fun t _ htj => Or.inl (hall t htj)⟩
  rw [hc]
  by_cases hj0 : j = N.zero
  · subst hj0
    simp [N.not_lt_zero]
  · have h0j := N.zero_lt_of_ne_zero hj0
    by_cases hA : N.bit A j <;> by_cases hall : ∀ t : N.Num, N.lt t j → N.bit A t <;>
      simp [hj0, h0j, hA, hall]

/-- Bit specification of `strSucc N (shiftLeft N X 1)`. -/
theorem strSucc_shiftLeft_one_bit (X : N.Str) (i : N.Num) :
    N.bit (strSucc N (shiftLeft N X N.one)) i ↔
      i = N.zero ∨ ∃ j : N.Num, N.add j N.one = i ∧ N.bit X j := by
  unfold strSucc
  rw [strAdd_bit, oneStr_bit, shiftLeft_bit]
  have hnc : ¬ strCarry N (shiftLeft N X N.one) (oneStr N) i := fun ⟨j, _, hSj, h1j, _⟩ =>
    shiftLeft_bit_of_lt N X (k := N.one) ((oneStr_bit N j).mp h1j ▸ N.zero_lt_one) hSj
  by_cases hi0 : i = N.zero
  · subst hi0
    have hnS : ¬ ∃ j : N.Num, N.add j N.one = N.zero ∧ N.bit X j := fun ⟨j, hj, _⟩ => N.b1 j hj
    simp [hnc, hnS]
  · simp [hi0, hnc]

/-- `|strSucc N (shiftLeft N X 1)| = |X| + 1`. -/
@[simp, scoped grind =]
theorem len_strSucc_shiftLeft_one (X : N.Str) :
    N.len (strSucc N (shiftLeft N X N.one)) = N.add (N.len X) N.one := by
  by_cases hX : X = emptyStr N
  · subst hX
    rw [shiftLeft_empty, strSucc_empty, oneStr_len, emptyStr_len, N.zero_add]
  · refine N.b7 _ _ ?_ ?_
    · refine N.not_lt_iff_le.mp fun hlt => ?_
      obtain ⟨m, _, hm⟩ := N.b12 (x := N.len (strSucc N (shiftLeft N X N.one))) fun e =>
        N.not_lt_zero _ (e ▸ hlt)
      have hle : N.le (N.add (N.len X) N.one) m := N.le_of_lt_succ (hm.symm ▸ hlt)
      rcases (strSucc_shiftLeft_one_bit N X m).mp (N.l2 _ m hm) with hm0 | ⟨j, hj, hXj⟩
      · exact N.b1 (N.len X) (N.eq_zero_of_le_zero (hm0 ▸ hle))
      · exact N.not_lt_of_le hle (hj ▸ N.add_lt_add_right (N.l1 X j hXj) N.one)
    · obtain ⟨p, _, hp⟩ := N.b12 (x := N.len X) fun h0 => hX ((eq_emptyStr_iff N).mpr h0)
      have hbit : N.bit (strSucc N (shiftLeft N X N.one)) (N.add p N.one) :=
        (strSucc_shiftLeft_one_bit N X _).mpr (Or.inr ⟨p, rfl, N.l2 X p hp⟩)
      exact hp ▸ N.succ_le_of_lt (N.l1 _ _ hbit)

/-- Halving characterization: `half(X) = Y ↔ Y + Y = X ∨ S(Y + Y) = X`. -/
theorem strHalf_eq_iff (X Y : N.Str) :
    strHalf N X = Y ↔ strAdd N Y Y = X ∨ strSucc N (strAdd N Y Y) = X := by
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

/-- Strict positivity of addition: `D ≠ 0 → A < A + D`. -/
theorem strLt_strAdd_of_ne_zero (A : N.Str) {D : N.Str} (hD : D ≠ emptyStr N) :
    N.strLt A (strAdd N A D) := by
  have hexD : ∃ p : N.Num, N.bit D p := by
    obtain ⟨p, _, hp⟩ := N.b12 (x := N.len D) fun h0 => hD ((eq_emptyStr_iff N).mpr h0)
    exact ⟨p, N.l2 D p hp⟩
  obtain ⟨p, hDp⟩ := hexD
  let b := N.add (N.add (N.len A) (N.len D)) N.one
  have hpb : N.le p b := N.le_trans (N.le_trans (N.l1 D p hDp).1 (N.le_add_left _ _)) (N.b8 _ _)
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .or (.bit (.there (.there .here)) (.var .here))
      (strCarryF (.var .here) (.there .here) (.there (.there .here)))
  let ρ : Env N.Num N.Str [.str, .str] := ScopedEnv.cons A (ScopedEnv.cons D ScopedEnv.empty)
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      N.bit D k ∨ strCarry N A D k := by
    simp only [φ, ρ, BoundedFormula2.Realize, realize_strCarryF, L2NumTerm.eval2, env_cons_num_here]
    rfl
  obtain ⟨m, _, hmφ, hmax⟩ := N.sigmaIB_max φ ((by trivial : φ.IsSigma0B).toSigmaB r) ρ hpb
    ((hreal p).mpr (Or.inl hDp))
  have hhi (j : N.Num) (hmj : N.lt m j) : ¬ N.bit D j ∧ ¬ strCarry N A D j := by
    rcases N.b10 j b with hjb | hbj
    · exact not_or.mp (fun h => hmax j hmj hjb ((hreal j).mpr h))
    · exact ⟨fun h => N.not_lt_of_le (N.le_trans (N.le_trans (N.le_add_left _ _) (N.b8 _ _)) hbj)
          (N.l1 D j h), not_strCarry_of_len_le N (N.b8 _ _) (N.le_add_left _ _) hbj⟩
  have hnc1 : ¬ strCarry N A D (N.add m N.one) := (hhi _ (N.lt_succ_self m)).2
  rw [strCarry_succ_iff] at hnc1
  have hmor := (hreal m).mp hmφ
  have hnAm : ¬ N.bit A m := fun hAm => hnc1 (hmor.elim (fun hDm => Or.inl ⟨hAm, hDm⟩)
    (fun hcm => Or.inr ⟨Or.inl hAm, hcm⟩))
  have hSDm : N.bit (strAdd N A D) m := by
    rw [strAdd_bit]
    rcases hmor with hDm | hcm
    · have hncm : ¬ strCarry N A D m := fun hcm => hnc1 (Or.inr ⟨Or.inr hDm, hcm⟩)
      simp [hnAm, hDm, hncm]
    · have hnDm : ¬ N.bit D m := fun hDm => hnc1 (Or.inr ⟨Or.inr hDm, hcm⟩)
      simp [hnAm, hnDm, hcm]
  refine ⟨m, hnAm, hSDm, fun j hmj => ?_⟩
  obtain ⟨hnDj, hncj⟩ := hhi j hmj
  rw [strAdd_bit]
  by_cases hAj : N.bit A j <;> simp [hAj, hnDj, hncj]

private def strBorrow (Z Y : N.Str) (i : N.Num) : Prop :=
  ∃ j : N.Num, N.lt j i ∧ ¬ N.bit Z j ∧ N.bit Y j ∧
    ∀ k : N.Num, N.lt j k → N.lt k i → (N.bit Z k → N.bit Y k)

private def strBorrowF {Γ : List Sort2} (vi : L2NumTerm Γ) (vZ vY : ScopedVar Γ .str) :
    BoundedFormula2 Γ :=
  .bExNum vi (.and (.and (.not (.bit (.there vZ) (.var .here))) (.bit (.there vY) (.var .here)))
    (.bAllNum (vi.ren .there) (.imp (.ltNum (.var (.there .here)) (.var .here))
      (.imp (.bit (.there (.there vZ)) (.var .here)) (.bit (.there (.there vY)) (.var .here))))))

private lemma realize_strBorrowF {Γ : List Sort2} (vi : L2NumTerm Γ) (vZ vY : ScopedVar Γ .str)
    (ρ : Env N.Num N.Str Γ) :
    (strBorrowF vi vZ vY).Realize N.toL2Interp ρ ↔
      strBorrow N (ρ vZ) (ρ vY) (vi.eval2 N.toL2Interp ρ) := by
  simp only [strBorrowF, strBorrow, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, eval2_ren_num1]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun k hjk hki => h3 k hki hjk⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun k hki hjk => h3 k hjk hki⟩⟩

private lemma strBorrow_succ_iff (Z Y : N.Str) (k : N.Num) :
    strBorrow N Z Y (N.add k N.one) ↔
      (¬ N.bit Z k ∧ N.bit Y k) ∨ ((N.bit Z k → N.bit Y k) ∧ strBorrow N Z Y k) := by
  constructor
  · rintro ⟨j, hjk1, hnZj, hYj, hprop⟩
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ ⟨hnZj, hYj⟩)
    · have hjlt : N.lt j k := ⟨N.le_of_lt_succ hjk1, hjk⟩
      exact Or.inr ⟨hprop k hjlt (N.lt_succ_self k), j, hjlt, hnZj, hYj,
        fun t hjt htk => hprop t hjt (N.lt_trans htk (N.lt_succ_self k))⟩
  · rintro (⟨hnZk, hYk⟩ | ⟨himp, j, hjk, hnZj, hYj, hprop⟩)
    · exact ⟨k, N.lt_succ_self k, hnZk, hYk, fun t hkt htk1 =>
        absurd (N.le_of_lt_succ htk1) (N.not_le_of_lt hkt)⟩
    · refine ⟨j, N.lt_trans hjk (N.lt_succ_self k), hnZj, hYj, fun t hjt htk1 => ?_⟩
      by_cases htk : t = k
      · exact htk ▸ himp
      · exact hprop t hjt ⟨N.le_of_lt_succ htk1, htk⟩

private lemma strBorrow_of_len_le {Z Y : N.Str} (hYZ : N.strLe Y Z) {i : N.Num}
    (hi : N.le (N.len Z) i) : ¬ strBorrow N Z Y i := by
  rintro ⟨j, hji, hnZj, hYj, hprop⟩
  rcases hYZ with rfl | ⟨m, hnYm, hZm, hhi⟩
  · exact hnZj hYj
  · have hjm : N.lt j m := N.not_le_iff_lt.mp fun hmj => by
      by_cases heq : m = j
      · exact hnZj (heq ▸ hZm)
      · exact hnZj ((hhi j ⟨hmj, heq⟩).mp hYj)
    exact hnYm (hprop m hjm (N.lt_of_lt_of_le (N.l1 Z m hZm) hi) hZm)

private lemma exists_strSub (Z Y : N.Str) :
    ∃ D : N.Str, N.le (N.len D) (N.len Z) ∧
      ∀ i : N.Num, N.lt i (N.len Z) →
        (N.bit D i ↔ ((N.bit Z i ↔ ¬ N.bit Y i) ↔ ¬ strBorrow N Z Y i)) := by
  let φ : BoundedFormula2 [.num, .str, .str] :=
    .iff (.iff (.bit (.there .here) (.var .here))
        (.not (.bit (.there (.there .here)) (.var .here))))
      (.not (strBorrowF (.var .here) (.there .here) (.there (.there .here))))
  obtain ⟨D, hlen, hbit⟩ := N.comp0 φ (by trivial)
    (ScopedEnv.cons Z (ScopedEnv.cons Y ScopedEnv.empty)) (N.len Z)
  refine ⟨D, hlen, fun i hi => ?_⟩
  rw [hbit i]
  simp only [φ, BoundedFormula2.Realize, BoundedFormula2.realize_iff, realize_strBorrowF,
    L2NumTerm.eval2, env_cons_num_here, hi, true_and]
  rfl

/-- Borrow-lookahead binary string difference `strSub N Z Y` (exact when `Y ≤ Z`). -/
noncomputable def strSub (Z Y : N.Str) : N.Str := (exists_strSub N Z Y).choose

/-- `Y ≤ Z → strAdd N (strSub N Z Y) Y = Z`. -/
theorem strSub_add_cancel {Y Z : N.Str} (hYZ : N.strLe Y Z) :
    strAdd N (strSub N Z Y) Y = Z := by
  let D := strSub N Z Y
  have hDbit (i : N.Num) : N.bit D i ↔ ((N.bit Z i ↔ ¬ N.bit Y i) ↔ ¬ strBorrow N Z Y i) := by
    by_cases hi : N.lt i (N.len Z)
    · exact (exists_strSub N Z Y).choose_spec.2 i hi
    · have hge : N.le (N.len Z) i := N.not_lt_iff_le.mp hi
      have hnD : ¬ N.bit D i := fun h =>
        hi (N.lt_of_lt_of_le (N.l1 D i h) (exists_strSub N Z Y).choose_spec.1)
      have hnZ : ¬ N.bit Z i := fun h => hi (N.l1 Z i h)
      have hnY : ¬ N.bit Y i := fun h => hi (N.lt_of_lt_of_le (N.l1 Y i h) (N.len_le_of_strLe hYZ))
      have hnb : ¬ strBorrow N Z Y i := strBorrow_of_len_le N hYZ hge
      simp [hnD, hnZ, hnY, hnb]
  let φ : BoundedFormula2 [.num, .str, .str, .str] :=
    .iff (strCarryF (.var .here) (.there .here) (.there (.there .here)))
      (strBorrowF (.var .here) (.there (.there (.there .here))) (.there (.there .here)))
  let ρ : Env N.Num N.Str [.str, .str, .str] :=
    ScopedEnv.cons D (ScopedEnv.cons Y (ScopedEnv.cons Z ScopedEnv.empty))
  have hreal (k : N.Num) : φ.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      (strCarry N D Y k ↔ strBorrow N Z Y k) := by
    simp only [φ, ρ, BoundedFormula2.realize_iff, realize_strCarryF, realize_strBorrowF,
      L2NumTerm.eval2, env_cons_num_here]
    rfl
  have hcb (k : N.Num) : strCarry N D Y k ↔ strBorrow N Z Y k :=
    (hreal k).mp (N.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB r) ρ
      ((hreal N.zero).mpr (by simp [strCarry_zero, strBorrow, N.not_lt_zero]))
      (fun k ih => (hreal (N.add k N.one)).mpr (by
        rw [strCarry_succ_iff, strBorrow_succ_iff, hDbit k, (hreal k).mp ih]
        by_cases hZ : N.bit Z k <;> by_cases hY : N.bit Y k <;>
          by_cases hb : strBorrow N Z Y k <;> simp [hZ, hY, hb])) k)
  refine N.str_ext fun i => ?_
  rw [strAdd_bit, hDbit i, hcb i]
  by_cases hZ : N.bit Z i <;> by_cases hY : N.bit Y i <;>
    by_cases hb : strBorrow N Z Y i <;> simp [hZ, hY, hb]

/-- Strict addition compatibility of `strLt`. -/
theorem strAdd_strLt_strAdd_right {X Y : N.Str} (hXY : N.strLt X Y) (Z : N.Str) :
    N.strLt (strAdd N X Z) (strAdd N Y Z) := by
  have hDne : strSub N Y X ≠ emptyStr N := fun h0 =>
    N.strLt_irrefl X
      (((strSub_add_cancel N (Or.inr hXY)).symm.trans (by rw [h0, empty_strAdd])) ▸ hXY)
  have hY : strAdd N Y Z = strAdd N (strAdd N X Z) (strSub N Y X) :=
    calc strAdd N Y Z
      _ = strAdd N (strAdd N (strSub N Y X) X) Z := by rw [strSub_add_cancel N (Or.inr hXY)]
      _ = strAdd N (strAdd N X Z) (strSub N Y X) := by
        rw [strAdd_comm N (strSub N Y X) X, strAdd_assoc,
          strAdd_comm N (strSub N Y X) Z, ← strAdd_assoc]
  rw [hY]
  exact strLt_strAdd_of_ne_zero N (strAdd N X Z) hDne

/-- Bidirectional addition compatibility `X + Z ≤ Y + Z ↔ X ≤ Y`. -/
theorem strAdd_strLe_strAdd_iff (X Y Z : N.Str) :
    N.strLe (strAdd N X Z) (strAdd N Y Z) ↔ N.strLe X Y :=
  ⟨fun h => (N.strLt_trichotomy X Y).elim Or.inl fun h' => h'.elim Or.inr fun hyx =>
      absurd (strAdd_strLt_strAdd_right N hyx Z) (N.strLe_iff_not_strLt.mp h),
    fun h => h.elim (· ▸ Or.inl rfl) fun hxy => Or.inr (strAdd_strLt_strAdd_right N hxy Z)⟩

/-- `X < strSucc N X`. -/
theorem strLt_strSucc (X : N.Str) : N.strLt X (strSucc N X) :=
  strLt_strAdd_of_ne_zero N X (oneStr_ne_emptyStr N)

/-- `strSucc N X ≤ Z ↔ X < Z`. -/
theorem strLe_strSucc_iff (X Z : N.Str) : N.strLe (strSucc N X) Z ↔ N.strLt X Z := by
  refine ⟨fun h => h.elim (· ▸ strLt_strSucc N X) (N.strLt_trans (strLt_strSucc N X)), fun h => ?_⟩
  have hDne : strSub N Z X ≠ emptyStr N := fun h0 =>
    N.strLt_irrefl X (((strSub_add_cancel N (Or.inr h)).symm.trans (by rw [h0, empty_strAdd])) ▸ h)
  have h1D : N.strLe (oneStr N) (strSub N Z X) := oneStr_strLe_of_ne_empty N hDne
  have hsum := (strAdd_strLe_strAdd_iff N (oneStr N) (strSub N Z X) X).mpr h1D
  rwa [strAdd_comm N (oneStr N) X, strSub_add_cancel N (Or.inr h)] at hsum

/-- `N.IsStrSucc X Y ↔ Y = strSucc N X`. -/
theorem isStrSucc_iff_eq_strSucc (X Y : N.Str) : N.IsStrSucc X Y ↔ Y = strSucc N X :=
  ⟨fun ⟨hXY, hmin⟩ => N.strLe_antisymm
      (hmin _ (strLt_strSucc N X)) ((strLe_strSucc_iff N X Y).mpr hXY),
    fun h => h ▸ ⟨strLt_strSucc N X, fun _ hZ => (strLe_strSucc_iff N X _).mpr hZ⟩⟩

/-- `shiftLeft` distributes over `strAdd`. -/
theorem shiftLeft_strAdd (X Y : N.Str) (k : N.Num) :
    shiftLeft N (strAdd N X Y) k = strAdd N (shiftLeft N X k) (shiftLeft N Y k) := by
  have hc_lt (i : N.Num) (hi : N.lt i k) : ¬ strCarry N (shiftLeft N X k) (shiftLeft N Y k) i :=
    fun ⟨j, hji, hXj, _, _⟩ => shiftLeft_bit_of_lt N X (N.lt_trans hji hi) hXj
  have hc_add (j : N.Num) : strCarry N (shiftLeft N X k) (shiftLeft N Y k) (N.add j k) ↔
      strCarry N X Y j := by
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
    rw [shiftLeft_bit_add, strAdd_bit, strAdd_bit, shiftLeft_bit_add, shiftLeft_bit_add, hc_add]
  · by_cases heq : i = k
    · subst heq
      have hL := shiftLeft_bit_add N (strAdd N X Y) i N.zero
      have hX := shiftLeft_bit_add N X i N.zero
      have hY := shiftLeft_bit_add N Y i N.zero
      have hC := hc_add N.zero
      rw [N.zero_add] at hL hX hY hC
      rw [hL, strAdd_bit, strAdd_bit, hX, hY, hC]
    · have hlt : N.lt i k := ⟨hik, heq⟩
      rw [strAdd_bit]
      simp [shiftLeft_bit_of_lt N _ hlt, hc_lt i hlt]

end FlatArithV0

/-! ### 2. Shared 2D Bit-Table Recursion and `numToStr` in `V^{r+1}` -/

section FlatArithV1

/-- Variable renaming embedding context `[.str, .num]` into `Γ`. -/
@[expose] def renStrNum {Γ : List Sort2} (vS : ScopedVar Γ .str) (vN : ScopedVar Γ .num) :
    ∀ {s : Sort2}, ScopedVar [.str, .num] s → ScopedVar Γ s
  | .str, .here => vS
  | .num, .there .here => vN

/-- Variable renaming embedding context `[.str, .str]` into `Γ`. -/
@[expose] def renStrStr {Γ : List Sort2} (v1 v2 : ScopedVar Γ .str) :
    ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar Γ s
  | .str, .here => v1
  | .str, .there .here => v2

/-- Realization of renamed `ViModel.strLe2`. -/
theorem realize_strLe2_ren {r : ℕ} (N : ViModel.{u} r) {Γ : List Sort2}
    (v1 v2 : ScopedVar Γ .str) (ρ : Env N.Num N.Str Γ) :
    (ViModel.strLe2.ren (renStrStr v1 v2)).Realize N.toL2Interp ρ ↔
      N.strLe (ρ v1) (ρ v2) := by
  rw [BoundedFormula2.realize_ren,
    BoundedFormula2.envPull_eq _ (ScopedEnv.cons (ρ v1) (ScopedEnv.cons (ρ v2) ScopedEnv.empty))
      (fun {s} v => match s, v with | .str, .here => rfl | .str, .there .here => rfl)]
  exact N.realize_strLe2 (ρ v1) (ρ v2)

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
    ((hφ N.zero).mpr ⟨emptyStr N, by simp [emptyStr_len],
      fun j _ => emptyStr_bit N j, fun k hk => absurd hk (N.not_lt_zero k)⟩)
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
    eval2_ren_num1]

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
        L2NumTerm.eval2, env_cons_num_here, env_cons_num_there, env_cons_str_here, eval2_ren_num1])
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
  refine str_eq_of_len_le_of_bit_iff N hX₁ hX₂ fun j hj => ?_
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

/-- `numToStr N 0 = emptyStr N`. -/
@[simp, scoped grind =]
theorem numToStr_zero : numToStr N N.zero = emptyStr N :=
  (eq_emptyStr_iff N).mpr (N.eq_zero_of_le_zero (numToStr_len_le N N.zero))

/-- `numToStr N (n + 1) = strSucc N (numToStr N n)`. -/
theorem numToStr_succ (n : N.Num) : numToStr N (N.add n N.one) = strSucc N (numToStr N n) := by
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
  rw [strSucc_bit_iff]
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

/-- `numToStr N 1 = oneStr N`. -/
@[simp, scoped grind =]
theorem numToStr_one : numToStr N N.one = oneStr N := by
  rw [← N.zero_add N.one, numToStr_succ, numToStr_zero, strSucc_empty]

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

/-- `numToStr N (a + b) = strAdd N (numToStr N a) (numToStr N b)`. -/
theorem numToStr_add (a b : N.Num) :
    numToStr N (N.add a b) = strAdd N (numToStr N a) (numToStr N b) := by
  let A := numToStr N a
  let ρ : Env N.Num N.Str [.num, .str] := ScopedEnv.cons a (ScopedEnv.cons A ScopedEnv.empty)
  have hχ_rank : numToStrAddF.IsSigmaB (r + 1) :=
    (BoundedFormula2.hasRank_bExStr_succ _).mpr ((BoundedFormula2.hasRank_bExStr_succ _).mpr
      ⟨isNumToStrF_isSigmaB.ren _,
        ⟨⟨by trivial, isNumToStrF_isSigmaB.ren _⟩,
          (by trivial : BoundedFormula2.IsSigma0B _).toSigmaB (r + 1)⟩⟩)
  have hreal (k : N.Num) : numToStrAddF.Realize N.toL2Interp (ScopedEnv.cons k ρ) ↔
      numToStr N (N.add a k) = strAdd N A (numToStr N k) := by
    have hSlen : N.le (N.len (numToStr N (N.add a k))) (N.add (N.add a k) N.one) :=
      N.le_trans (numToStr_len_le N _) (N.b8 _ _)
    have hAB : N.le (N.len (strAdd N A (numToStr N k))) (N.add (N.add a k) N.one) :=
      strAdd_len_le_of_le N (N.le_trans (numToStr_len_le N a) (N.b8 a k))
        (N.le_trans (numToStr_len_le N k) (N.le_add_left a k))
    simp only [numToStrAddF, ρ, BoundedFormula2.Realize, realize_isNumToStrF_ren, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there, isNumToStr_iff]
    exact ⟨fun ⟨_, _, _, _, rfl, ⟨_, _, rfl, rfl⟩, hadd⟩ =>
        (realize_strAddEqF N _ _ _ _ _ hSlen hAB).mp hadd,
      fun heq => ⟨numToStr N (N.add a k), numToStr_len_le N _, numToStr N k, numToStr_len_le N k,
        rfl, ⟨N.add a k, N.lt_succ_self _, rfl, rfl⟩,
        (realize_strAddEqF N _ _ _ _ _ hSlen hAB).mpr heq⟩⟩
  exact (hreal b).mp (N.sigmaIB_ind numToStrAddF hχ_rank ρ
    ((hreal N.zero).mpr (by rw [N.add_zero, numToStr_zero, strAdd_empty]))
    (fun k ih => (hreal (N.add k N.one)).mpr (by
      rw [N.b4, numToStr_succ, (hreal k).mp ih, numToStr_succ, strAdd_strSucc])) b)

/-- `numToStr N` is strictly order-preserving: `numToStr a < numToStr b ↔ a < b`. -/
theorem numToStr_strLt_iff (a b : N.Num) :
    N.strLt (numToStr N a) (numToStr N b) ↔ N.lt a b := by
  have hfwd : ∀ x y : N.Num, N.lt x y → N.strLt (numToStr N x) (numToStr N y) := fun x y hxy => by
    obtain ⟨d, hd⟩ := N.exists_add_eq_of_le (N.succ_le_of_lt hxy)
    have hsum : y = N.add x (N.add d N.one) := by rw [← hd, N.add_left_comm]
    rw [hsum, numToStr_add, numToStr_succ]
    refine strLt_strAdd_of_ne_zero N _ fun h0 => ?_
    have h1 := strLt_strSucc N (numToStr N d)
    rw [h0] at h1
    exact N.strLe_iff_not_strLt.mp (emptyStr_strLe N _) h1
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
