/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.MajorityTree
public import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Algebra.BigOperators.Fin

/-!
# General recursive majority functions

The depth-`d` recursive majority of arity `n`, `Maj_n^{⊗d} : {0, 1}^{n^d} → {0, 1}`
[O'Donnell, Definition 2.6][ODonnell2014], applies `Cslib.majority n` recursively to `n`
disjoint blocks of `n ^ (d - 1)` inputs, with `Maj_n^{⊗0}` as the single-bit projection and
`Maj_n^{⊗1} = Maj_n` (up to `finCongr (pow_one n)`).

For arity `n = 3`, `Cslib.recursiveMajority 3 d` coincides identically with the ternary majority
tree `Cslib.majTree d` from `Foundations.Combinatorics.MajorityTree`
(`Cslib.recursiveMajority_three_eq_majTree`). As noted in [O'Donnell, Example 2.9][ODonnell2014],
every recursive majority is monotone (`Cslib.monotone_recursiveMajority`), unanimous when `n ≥ 1`
(`Cslib.recursiveMajority_const`), and odd when `n` is odd (`Cslib.recursiveMajority_not`).

## Main definitions

* `Cslib.blockSplit`: equivalence `Fin n × Fin (n ^ d) ≃ Fin (n ^ (d + 1))` splitting `n ^ (d + 1)`
  coordinates into `n` blocks of size `n ^ d`.
* `Cslib.recursiveMajority`: depth-`d` recursive majority `Maj_n^{⊗d}` of arity `n`.

## Main results

* `Cslib.recursiveMajority_one`: depth-1 recursive majority agrees with `Cslib.majority n`.
* `Cslib.monotone_recursiveMajority`: `Maj_n^{⊗d}` is monotone.
* `Cslib.recursiveMajority_const`: `Maj_n^{⊗d}` is unanimous for `n ≥ 1`.
* `Cslib.recursiveMajority_not`: `Maj_n^{⊗d}` is odd for odd `n`.
* `Cslib.recursiveMajority_three_eq_majTree`: at arity `3`, `recursiveMajority 3 d` agrees with
  `Cslib.majTree d`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.1, Definition 2.6 and
  Example 2.9, pp. 44–45.
-/

public section

namespace Cslib

open BitString

/-- Splitting `n ^ (d + 1)` coordinates into `n` contiguous blocks of size `n ^ d`. -/
@[expose] def blockSplit (n d : ℕ) : Fin n × Fin (n ^ d) ≃ Fin (n ^ (d + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' n d).symm)

/-- At arity `3`, `blockSplit 3 d` is identically `Cslib.tripleEquiv d`. -/
theorem blockSplit_three_eq_tripleEquiv (d : ℕ) : blockSplit 3 d = tripleEquiv d :=
  rfl

/-- **Depth-`d` recursive majority of arity `n`**, denoted `Maj_n^{⊗d}`
[O'Donnell, Definition 2.6][ODonnell2014]: `Maj_n^{⊗0}` is the single-bit dictator, and
`Maj_n^{⊗(d + 1)}` takes `Cslib.majority n` of `Maj_n^{⊗d}` applied to the `n` blocks of
`n ^ d` coordinates. -/
@[expose] def recursiveMajority (n : ℕ) : (d : ℕ) → BooleanFunction (n ^ d)
  | 0, x => x ⟨0, by simp⟩
  | d + 1, x => majority n fun i => recursiveMajority n d fun k => x (blockSplit n d (i, k))

/-- Depth-`0` recursive majority reads its unique bit. -/
@[simp] theorem recursiveMajority_zero (n : ℕ) (x : BitString (n ^ 0)) :
    recursiveMajority n 0 x = x ⟨0, Nat.one_pos⟩ :=
  rfl

/-- Unfolding equation for depth `d + 1` recursive majority. -/
theorem recursiveMajority_succ (n d : ℕ) (x : BitString (n ^ (d + 1))) :
    recursiveMajority n (d + 1) x =
      majority n fun i => recursiveMajority n d fun k => x (blockSplit n d (i, k)) :=
  rfl

/-- Depth-`1` recursive majority is `Cslib.majority n` up to the index cast `n ^ 1 = n`
[O'Donnell, Definition 2.6][ODonnell2014]. -/
theorem recursiveMajority_one (n : ℕ) (x : BitString (n ^ 1)) :
    recursiveMajority n 1 x = majority n (x ∘ finCongr (pow_one n).symm) := by
  rw [recursiveMajority_succ]
  congr 1
  funext i
  rw [recursiveMajority_zero]
  congr 1
  ext
  simp only [blockSplit, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
    Equiv.coe_fn_mk, pow_zero, one_mul, zero_add]

/-- **Recursive majority is monotone** [O'Donnell, Example 2.9][ODonnell2014]. -/
theorem monotone_recursiveMajority (n d : ℕ) : Monotone (recursiveMajority n d) := by
  induction d with
  | zero =>
    intro x y hxy
    exact hxy ⟨0, Nat.one_pos⟩
  | succ d ih =>
    intro x y hxy
    exact monotone_majority fun i => ih fun k => hxy (blockSplit n d (i, k))

/-- **Recursive majority is unanimous** for `n ≥ 1` [O'Donnell, Example 2.9][ODonnell2014]. -/
theorem recursiveMajority_const {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (b : Bool) :
    recursiveMajority n d (fun _ => b) = b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [recursiveMajority_succ]
    simp only [ih]
    cases b with
    | false =>
      rw [← Bool.not_eq_true, majority_eq_true_iff]
      have hw : weight (fun _ : Fin n => false) = 0 := by simp [weight]
      omega
    | true =>
      rw [majority_eq_true_iff]
      have hw : weight (fun _ : Fin n => true) = n := by simp [weight]
      omega

/-- **Recursive majority is odd** for odd arity `n` [O'Donnell, Example 2.9][ODonnell2014]. -/
theorem recursiveMajority_not {n : ℕ} (hn : Odd n) (d : ℕ) (x : BitString (n ^ d)) :
    recursiveMajority n d (fun j => !x j) = !recursiveMajority n d x := by
  obtain ⟨m, rfl⟩ := hn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [recursiveMajority_succ, recursiveMajority_succ]
    simp only [ih, majority_eq_strictMajority m, strictMajority_not]

/-- **Ternary recursive majority equals `Cslib.majTree`**: for every depth `d`,
`recursiveMajority 3 d` coincides identically with `Cslib.majTree d`. -/
theorem recursiveMajority_three_eq_majTree (d : ℕ) (x : BitString (3 ^ d)) :
    recursiveMajority 3 d x = majTree d x := by
  have hmaj3 (v : BitString 3) : majority 3 v = maj3 (v 0) (v 1) (v 2) := by
    have hw : weight v =
        (if v 0 = true then 1 else 0) + (if v 1 = true then 1 else 0) +
          (if v 2 = true then 1 else 0) := by
      rw [weight, Finset.card_filter, Fin.sum_univ_three]
    rw [majority, threshold_apply, hw, maj3]
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> decide
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [recursiveMajority_succ, hmaj3, majTree]
    simp only [blockSplit_three_eq_tripleEquiv, ih]

end Cslib
