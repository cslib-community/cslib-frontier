/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Basic
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Flattened butterfly bitonic sorting network

An explicit layer-by-layer 2D butterfly formulation (`flatBitonicSort`) of Batcher's bitonic
sorting network on `Fin (2 ^ d)` indexed directly by XOR-bit partner wires, proved equivalent to
the recursive formulation `Cslib.BitonicSort.sort`.

## Main definitions

* `Cslib.BitonicSort.xorBit`: partner wire obtained by flipping bit `j < d`.
* `Cslib.BitonicSort.flatCompareLayer`: one butterfly compare-swap layer at bit distance
  `j`.
* `Cslib.BitonicSort.flatBitonicLayer`: layer `(s, sub)` of the `d × L` flattened network.
* `Cslib.BitonicSort.flatBitonicSort`: full `d × L` flattened Batcher bitonic sorter.

## Main results

* `Cslib.BitonicSort.flatBitonicSort_eq_bitonicSort`: exact equivalence with
  `Cslib.BitonicSort.sort` for any `L ≥ d`.
* `Cslib.BitonicSort.monotone_flatBitonicSort`: ascending key monotonicity.
* `Cslib.BitonicSort.flatBitonicSort_perm`: preservation of the full multiset of records.
* `Cslib.BitonicSort.flatBitonicSort_of_layers`: sequential 1D layer-index unfolding.
-/

public section

namespace Cslib.BitonicSort

open Cslib.BitonicSort

/-- Canonical index equivalence between `Fin (arity d)` and `Fin (2 ^ d)`. -/
@[expose] def finArityEquiv (d : ℕ) : Fin (arity d) ≃ Fin (2 ^ d) :=
  finCongr (arity_eq_two_pow d)

/-- Partner index obtained by flipping bit `j < d` of `i : Fin (2 ^ d)`. -/
@[expose] def xorBit {d : ℕ} (j : ℕ) (hj : j < d) (i : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨i.val ^^^ 2 ^ j, Nat.xor_lt_two_pow i.isLt (Nat.pow_lt_pow_right Nat.one_lt_two hj)⟩

theorem xorBit_testBit_self {d j : ℕ} (hj : j < d) (i : Fin (2 ^ d)) :
    (xorBit j hj i).val.testBit j = !i.val.testBit j := by
  simp [xorBit, Nat.testBit_xor, Nat.testBit_two_pow_self]

theorem xorBit_testBit_of_ne {d j k : ℕ} (hj : j < d) (hne : j ≠ k) (i : Fin (2 ^ d)) :
    (xorBit j hj i).val.testBit k = i.val.testBit k := by
  simp [xorBit, Nat.testBit_xor, hne]

theorem xorBit_involutive {d j : ℕ} (hj : j < d) (i : Fin (2 ^ d)) :
    xorBit j hj (xorBit j hj i) = i := by
  ext
  simp [xorBit, Nat.xor_assoc]

private lemma add_two_pow_eq_xor_of_testBit_false {x j : ℕ} (h : x.testBit j = false) :
    x + 2 ^ j = x ^^^ 2 ^ j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have hdiv_even : (x / 2 ^ j) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have hne : x / 2 ^ j % 2 ≠ 1 := of_decide_eq_false h
    omega
  by_cases hkj : k < j
  · have hne : j ≠ k := by omega
    rw [show decide (j = k) = false from decide_eq_false hne, Bool.xor_false]
    have h2 : 2 ^ j = 2 ^ k * (2 * 2 ^ (j - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h2,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    simp
  · by_cases heq : j = k
    · subst heq
      rw [show decide (j = j) = true from decide_eq_true rfl, h, Bool.false_xor,
        Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x + 2 ^ j) / 2 ^ j = x / 2 ^ j + 1 := by simp
      rw [hdiv]
      exact decide_eq_true (by omega)
    · have hgt : j < k := by omega
      rw [show decide (j = k) = false from decide_eq_false heq, Bool.xor_false]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hdiv1 : (x + 2 ^ j) / 2 ^ j = x / 2 ^ j + 1 := by simp
      rw [hdiv1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hhalf : (x / 2 ^ j + 1) / 2 = (x / 2 ^ j) / 2 := by omega
      rw [hhalf]

private lemma add_two_pow_eq_xor {d x : ℕ} (hx : x < 2 ^ d) : 2 ^ d + x = 2 ^ d ^^^ x := by
  rw [Nat.add_comm, add_two_pow_eq_xor_of_testBit_false (Nat.testBit_lt_two_pow hx), Nat.xor_comm]

theorem val_xorBit_of_testBit_false {d j : ℕ} (hj : j < d) {i : Fin (2 ^ d)}
    (h : i.val.testBit j = false) :
    (xorBit j hj i).val = i.val + 2 ^ j :=
  (add_two_pow_eq_xor_of_testBit_false h).symm

theorem val_xorBit_of_testBit_true {d j : ℕ} (hj : j < d) {i : Fin (2 ^ d)}
    (h : i.val.testBit j = true) :
    (xorBit j hj i).val + 2 ^ j = i.val := by
  have hfalse : (xorBit j hj i).val.testBit j = false := by
    rw [xorBit_testBit_self, h]; rfl
  have h1 := val_xorBit_of_testBit_false hj hfalse
  rw [xorBit_involutive] at h1
  exact h1.symm

/-- Single butterfly compare-swap layer at bit distance `j < d`, with per-pair direction `ascOf`
evaluated on the lower wire of each pair. -/
@[expose] def flatCompareLayer {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d : ℕ} (j : ℕ) (hj : j < d) (ascOf : Fin (2 ^ d) → Bool)
    (v : Fin (2 ^ d) → α) (i : Fin (2 ^ d)) : α :=
  let hi := i.val.testBit j
  let loIdx := if hi then xorBit j hj i else i
  let hiIdx := if hi then i else xorBit j hj i
  let outOfOrder := decide (key (v hiIdx) < key (v loIdx))
  let exchange := if ascOf loIdx then outOfOrder else !outOfOrder
  if hi then
    if exchange then v loIdx else v hiIdx
  else
    if exchange then v hiIdx else v loIdx

private def lowHalf {α : Type*} {d : ℕ} (v : Fin (2 ^ (d + 1)) → α) : Fin (2 ^ d) → α :=
  fun i => v ⟨i.val, i.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self d))⟩

private def highHalf {α : Type*} {d : ℕ} (v : Fin (2 ^ (d + 1)) → α) : Fin (2 ^ d) → α :=
  fun i => v ⟨2 ^ d + i.val, by rw [Nat.pow_succ, Nat.mul_two]; omega⟩

private def joinHalves {α : Type*} {d : ℕ} (v₀ v₁ : Fin (2 ^ d) → α) : Fin (2 ^ (d + 1)) → α :=
  fun i =>
    if h : i.val < 2 ^ d then v₀ ⟨i.val, h⟩
    else v₁ ⟨i.val - 2 ^ d, by
      have hi : i.val < 2 ^ d + 2 ^ d := i.isLt.trans_eq (by rw [Nat.pow_succ, Nat.mul_two])
      omega⟩

private lemma lowHalf_joinHalves {α : Type*} {d : ℕ} (v₀ v₁ : Fin (2 ^ d) → α) :
    lowHalf (joinHalves v₀ v₁) = v₀ := by
  funext i; simp [lowHalf, joinHalves, i.isLt]

private lemma highHalf_joinHalves {α : Type*} {d : ℕ} (v₀ v₁ : Fin (2 ^ d) → α) :
    highHalf (joinHalves v₀ v₁) = v₁ := by
  funext i
  simp only [highHalf, joinHalves, Nat.not_lt.mpr (Nat.le_add_right (2 ^ d) i.val), ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private lemma joinHalves_low_high {α : Type*} {d : ℕ} (v : Fin (2 ^ (d + 1)) → α) :
    joinHalves (lowHalf v) (highHalf v) = v := by
  funext i
  simp only [joinHalves, lowHalf, highHalf]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

private lemma testBit_top_iff_ge {d : ℕ} (i : Fin (2 ^ (d + 1))) :
    i.val.testBit d = true ↔ 2 ^ d ≤ i.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : i.val < 2 ^ d + 2 ^ d := i.isLt.trans_eq (by rw [Nat.pow_succ, Nat.mul_two])
  by_cases h : 2 ^ d ≤ i.val
  · have hdiv : i.val / 2 ^ d = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    simp [h, hdiv]
  · have hdiv : i.val / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, hdiv]

private lemma testBit_top_eq_false_iff {d : ℕ} (i : Fin (2 ^ (d + 1))) :
    i.val.testBit d = false ↔ i.val < 2 ^ d := by
  cases hb : i.val.testBit d
  · simp only [true_iff]
    by_contra hge
    have := (testBit_top_iff_ge i).mpr (Nat.le_of_not_lt hge)
    rw [hb] at this; exact Bool.noConfusion this
  · simp only [Bool.true_eq_false, false_iff, not_lt]
    exact (testBit_top_iff_ge i).mp hb

private lemma flatCompareLayer_top {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d : ℕ} (asc : Bool) (v : Fin (arity (d + 1)) → α) :
    flatCompareLayer key d (Nat.lt_succ_self d) (fun _ => asc)
        (v ∘ (finArityEquiv (d + 1)).symm) =
      compareLayer key (n := arity d) asc v ∘ (finArityEquiv (d + 1)).symm := by
  funext i
  have har : arity d = 2 ^ d := arity_eq_two_pow d
  have hi2 : i.val < 2 ^ d + 2 ^ d := i.isLt.trans_eq (by rw [Nat.pow_succ, Nat.mul_two])
  have har2 : 2 ^ (d + 1) = arity d + arity d := (arity_eq_two_pow (d + 1)).symm
  let v' : Fin (arity d + arity d) → α := v
  change flatCompareLayer key d (Nat.lt_succ_self d) (fun _ => asc)
      (fun j => v' (Fin.cast har2 j)) i =
    v' (compareLayer.source key (n := arity d) asc v' (Fin.cast har2 i))
  dsimp only [flatCompareLayer, compareLayer.source]
  by_cases hlt : i.val < 2 ^ d
  · have hbf : i.val.testBit d = false := (testBit_top_eq_false_iff i).mpr hlt
    have hxor : (xorBit d (Nat.lt_succ_self d) i).val = i.val + 2 ^ d :=
      val_xorBit_of_testBit_false (Nat.lt_succ_self d) hbf
    let i0 : Fin (arity d) := ⟨i.val, by omega⟩
    have hcast : Fin.cast har2 i = Fin.castAdd (arity d) i0 := by ext; rfl
    have hnat : Fin.cast har2 (xorBit d (Nat.lt_succ_self d) i) = Fin.natAdd (arity d) i0 := by
      ext; simp [Fin.natAdd, hxor, i0, Nat.add_comm]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [hcast, hnat, Fin.addCases_left]
    cases asc <;> simp [apply_ite v']
  · have hge : 2 ^ d ≤ i.val := Nat.le_of_not_lt hlt
    have hbt : i.val.testBit d = true := (testBit_top_iff_ge i).mpr hge
    have hxor : (xorBit d (Nat.lt_succ_self d) i).val + 2 ^ d = i.val :=
      val_xorBit_of_testBit_true (Nat.lt_succ_self d) hbt
    let i0 : Fin (arity d) := ⟨i.val - 2 ^ d, by omega⟩
    have hcast : Fin.cast har2 (xorBit d (Nat.lt_succ_self d) i) = Fin.castAdd (arity d) i0 := by
      ext; simp [Fin.castAdd, i0]; omega
    have hnat : Fin.cast har2 i = Fin.natAdd (arity d) i0 := by
      ext; simp [Fin.natAdd, i0]; omega
    simp only [hbt, ↓reduceIte]
    rw [hcast, hnat, Fin.addCases_right]
    cases asc <;> simp [apply_ite v']

private lemma flatCompareLayer_split {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d j : ℕ} (hj : j < d) (ascOf : Fin (2 ^ (d + 1)) → Bool)
    (v : Fin (2 ^ (d + 1)) → α) :
    flatCompareLayer key j (hj.trans (Nat.lt_succ_self d)) ascOf v =
      joinHalves
        (flatCompareLayer key j hj (lowHalf ascOf) (lowHalf v))
        (flatCompareLayer key j hj (highHalf ascOf) (highHalf v)) := by
  funext i
  have hne : j ≠ d := hj.ne
  have hi2 : i.val < 2 ^ d + 2 ^ d := i.isLt.trans_eq (by rw [Nat.pow_succ, Nat.mul_two])
  by_cases hlt : i.val < 2 ^ d
  · simp only [joinHalves, hlt, ↓reduceDIte, flatCompareLayer, lowHalf]
    have hx_eq : (⟨(xorBit j hj ⟨i.val, hlt⟩).val,
        (xorBit j hj ⟨i.val, hlt⟩).isLt.trans
          (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self d))⟩ : Fin (2 ^ (d + 1))) =
        xorBit j (hj.trans (Nat.lt_succ_self d)) i := by ext; rfl
    rcases Bool.eq_false_or_eq_true (i.val.testBit j) with hb | hb <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hx_eq]
  · have hge : 2 ^ d ≤ i.val := Nat.le_of_not_lt hlt
    have hsub_lt : i.val - 2 ^ d < 2 ^ d := by omega
    have hi_xor : i.val = 2 ^ d ^^^ (i.val - 2 ^ d) := by
      rw [← add_two_pow_eq_xor hsub_lt, Nat.add_sub_of_le hge]
    have hsub_tb : (i.val - 2 ^ d).testBit j = i.val.testBit j := by
      conv_rhs => rw [hi_xor]
      rw [Nat.testBit_xor, Nat.testBit_two_pow,
        show decide (d = j) = false from decide_eq_false hne.symm, Bool.false_xor]
    have hxor_sub : (xorBit j (hj.trans (Nat.lt_succ_self d)) i).val =
        2 ^ d + (xorBit j hj ⟨i.val - 2 ^ d, hsub_lt⟩).val := by
      rw [add_two_pow_eq_xor (xorBit j hj ⟨i.val - 2 ^ d, hsub_lt⟩).isLt]
      apply Nat.eq_of_testBit_eq; intro k
      dsimp only [xorBit]
      conv_lhs => rw [hi_xor]
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Bool.xor_assoc]
    have h2p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    have hi_eq : (⟨2 ^ d + (i.val - 2 ^ d), by omega⟩ : Fin (2 ^ (d + 1))) = i := by
      ext; dsimp only; omega
    have hxi_lt := (xorBit j hj ⟨i.val - 2 ^ d, hsub_lt⟩).isLt
    have hxi_eq : (⟨2 ^ d + (xorBit j hj ⟨i.val - 2 ^ d, hsub_lt⟩).val, by omega⟩ :
        Fin (2 ^ (d + 1))) = xorBit j (hj.trans (Nat.lt_succ_self d)) i := by
      ext; exact hxor_sub.symm
    simp only [joinHalves, hlt, ↓reduceDIte, flatCompareLayer, highHalf, hsub_tb]
    rcases Bool.eq_false_or_eq_true (i.val.testBit j) with hb | hb <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hi_eq, hxi_eq]

/-- Apply butterfly compare-swap layers `r = rem - 1, ..., 0` with direction function `ascOf`. -/
@[expose] def flatMergeLoop {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d : ℕ} (ascOf : Fin (2 ^ d) → Bool) :
    (rem : ℕ) → rem ≤ d → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | 0, _, v => v
  | r + 1, hr, v =>
    flatMergeLoop key ascOf r (Nat.le_of_succ_le hr)
      (flatCompareLayer key r hr ascOf v)

private lemma flatMergeLoop_split {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d : ℕ} (ascOf : Fin (2 ^ (d + 1)) → Bool) (rem : ℕ) (hrem : rem ≤ d)
    (v : Fin (2 ^ (d + 1)) → α) :
    flatMergeLoop key ascOf rem (hrem.trans (Nat.le_succ d)) v =
      joinHalves
        (flatMergeLoop key (lowHalf ascOf) rem hrem (lowHalf v))
        (flatMergeLoop key (highHalf ascOf) rem hrem (highHalf v)) := by
  induction rem generalizing v with
  | zero => exact (joinHalves_low_high v).symm
  | succ r ih =>
    simp only [flatMergeLoop]
    rw [flatCompareLayer_split key hrem ascOf v, ih (Nat.le_of_succ_le hrem),
      lowHalf_joinHalves, highHalf_joinHalves]

private lemma joinHalves_eq_append {α : Type*} {d : ℕ} (v₀ v₁ : Fin (arity d) → α) :
    joinHalves (v₀ ∘ (finArityEquiv d).symm) (v₁ ∘ (finArityEquiv d).symm) =
      Fin.append v₀ v₁ ∘ (finArityEquiv (d + 1)).symm := by
  funext i
  have har : arity d = 2 ^ d := arity_eq_two_pow d
  have hi2 : i.val < 2 ^ d + 2 ^ d := i.isLt.trans_eq (by rw [Nat.pow_succ, Nat.mul_two])
  have har2 : 2 ^ (d + 1) = arity d + arity d := (arity_eq_two_pow (d + 1)).symm
  change joinHalves (fun j => v₀ (Fin.cast (arity_eq_two_pow d).symm j))
      (fun j => v₁ (Fin.cast (arity_eq_two_pow d).symm j)) i =
    Fin.append v₀ v₁ (Fin.cast har2 i)
  simp only [joinHalves, Fin.append]
  by_cases h : i.val < 2 ^ d
  · have hcast : Fin.cast har2 i = Fin.castAdd (arity d) ⟨i.val, by omega⟩ := by ext; rfl
    rw [dite_eq_left h, hcast, Fin.addCases_left]
    rfl
  · have hcast : Fin.cast har2 i = Fin.natAdd (arity d) ⟨i.val - 2 ^ d, by omega⟩ := by
      ext; simp [Fin.natAdd]; omega
    rw [dite_eq_right h, hcast, Fin.addCases_right]
    rfl

private lemma lowHalf_comp_equiv {α : Type*} {d : ℕ} (v : Fin (arity (d + 1)) → α) :
    lowHalf (v ∘ (finArityEquiv (d + 1)).symm) =
      (v ∘ Fin.castAdd (arity d)) ∘ (finArityEquiv d).symm := by
  funext i; rfl

private lemma highHalf_comp_equiv {α : Type*} {d : ℕ} (v : Fin (arity (d + 1)) → α) :
    highHalf (v ∘ (finArityEquiv (d + 1)).symm) =
      (v ∘ Fin.natAdd (arity d)) ∘ (finArityEquiv d).symm := by
  funext i
  simp only [highHalf, Function.comp_apply, finArityEquiv, finCongr_symm, finCongr_apply]
  congr 1; ext; simp [Fin.natAdd, arity_eq_two_pow]

private lemma flatMergeLoop_eq_merge {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (v : Fin (arity d) → α) :
    flatMergeLoop key (fun _ => asc) d le_rfl (v ∘ (finArityEquiv d).symm) =
      merge key d asc v ∘ (finArityEquiv d).symm := by
  induction d generalizing asc with
  | zero => rfl
  | succ d ih =>
    simp only [flatMergeLoop, merge]
    rw [flatCompareLayer_top, flatMergeLoop_split key (fun _ => asc) d le_rfl]
    let cmpV : Fin (arity (d + 1)) → α := compareLayer key (n := arity d) asc v
    have hloV := lowHalf_comp_equiv cmpV
    have hhiV := highHalf_comp_equiv cmpV
    change joinHalves (flatMergeLoop key (fun _ => asc) d le_rfl
        (lowHalf (cmpV ∘ (finArityEquiv (d + 1)).symm)))
      (flatMergeLoop key (fun _ => asc) d le_rfl
        (highHalf (cmpV ∘ (finArityEquiv (d + 1)).symm))) = _
    rw [hloV, hhiV, ih asc, ih asc]
    exact joinHalves_eq_append _ _

/-- Direction predicate at stage `s` of a `d`-bit bitonic sort with top direction `ascTop`. -/
@[expose] def flatBitonicDir (d s : ℕ) (ascTop : Bool) (i : Fin (2 ^ d)) : Bool :=
  if s + 1 = d then ascTop else !i.val.testBit (s + 1)

/-- One layer `(s, sub)` of the `d × L` flattened bitonic network: active compare-swap at bit
distance `s - sub` when `sub ≤ s ∧ s < d`, identity otherwise. -/
@[expose] def flatBitonicLayer {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s sub : ℕ) (ascTop : Bool) (v : Fin (2 ^ d) → α) : Fin (2 ^ d) → α :=
  if h : sub ≤ s ∧ s < d then
    flatCompareLayer key (s - sub) (by omega) (flatBitonicDir d s ascTop) v
  else v

/-- Apply sublayers `sub = 0, ..., n - 1` of stage `s`. -/
@[expose] def flatStageSub {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s : ℕ) (ascTop : Bool) : ℕ → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | 0, v => v
  | n + 1, v => flatBitonicLayer key d s n ascTop (flatStageSub key d s ascTop n v)

private lemma flatStageSub_eq_mergeLoop {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s : ℕ) (hs : s < d) (ascTop : Bool) (n : ℕ) (hn : n ≤ s + 1)
    (v : Fin (2 ^ d) → α) :
    flatMergeLoop key (flatBitonicDir d s ascTop) (s + 1 - n) (by omega)
        (flatStageSub key d s ascTop n v) =
      flatMergeLoop key (flatBitonicDir d s ascTop) (s + 1) (by omega) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hns : n ≤ s := by omega
    rw [flatStageSub, flatBitonicLayer, dite_eq_left ⟨hns, hs⟩, ← ih (by omega)]
    have hml : ∀ (k : ℕ) (hk : k + 1 ≤ d) (u : Fin (2 ^ d) → α),
        flatMergeLoop key (flatBitonicDir d s ascTop) (k + 1) hk u =
          flatMergeLoop key (flatBitonicDir d s ascTop) k (Nat.le_of_succ_le hk)
            (flatCompareLayer key k hk (flatBitonicDir d s ascTop) u) := fun _ _ _ => rfl
    have heq1 : flatMergeLoop key (flatBitonicDir d s ascTop) (s + 1 - n) (by omega)
          (flatStageSub key d s ascTop n v) =
        flatMergeLoop key (flatBitonicDir d s ascTop) ((s - n) + 1) (by omega)
          (flatStageSub key d s ascTop n v) := by
      congr 1; omega
    rw [heq1, hml (s - n) (by omega)]
    congr 1; omega

private lemma flatStageSub_eq_mergeLoop_of_ge {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s : ℕ) (hs : s < d) (ascTop : Bool) (n : ℕ) (hn : s + 1 ≤ n)
    (v : Fin (2 ^ d) → α) :
    flatStageSub key d s ascTop n v =
      flatMergeLoop key (flatBitonicDir d s ascTop) (s + 1) (by omega) v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : s + 1 ≤ n
    · rw [flatStageSub, flatBitonicLayer, dite_eq_right (by omega), ih h]
    · have hns : n = s := by omega
      subst hns
      have h0 := flatStageSub_eq_mergeLoop key d n hs ascTop (n + 1) le_rfl v
      have hzero : ∀ (k : ℕ) (hk : k ≤ d), k = 0 →
          flatMergeLoop key (flatBitonicDir d n ascTop) k hk
            (flatStageSub key d n ascTop (n + 1) v) =
            flatStageSub key d n ascTop (n + 1) v := by
        rintro _ _ rfl; rfl
      exact (hzero _ _ (Nat.sub_self _)).symm.trans h0

/-- Apply stages `s = 0, ..., m - 1` of the `d × L` flattened bitonic network. -/
@[expose] def flatBitonicStages {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool) : ℕ → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | 0, v => v
  | m + 1, v => flatStageSub key d m ascTop L (flatBitonicStages key d L ascTop m v)

/-- Full flattened Batcher bitonic sorter on `Fin (2 ^ d)` with `d` stages of `L` sublayers each
(`d ≤ L`). -/
@[expose] def flatBitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool) (v : Fin (2 ^ d) → α) : Fin (2 ^ d) → α :=
  flatBitonicStages key d L ascTop d v

private lemma flatBitonicStages_split {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d L : ℕ} (hL : d + 1 ≤ L) (ascTop : Bool) (m : ℕ) (hm : m ≤ d)
    (v : Fin (2 ^ (d + 1)) → α) :
    flatBitonicStages key (d + 1) L ascTop m v =
      joinHalves
        (flatBitonicStages key d L true m (lowHalf v))
        (flatBitonicStages key d L false m (highHalf v)) := by
  induction m with
  | zero => exact (joinHalves_low_high v).symm
  | succ m ih =>
    simp only [flatBitonicStages]
    rw [ih (Nat.le_of_succ_le hm)]
    rw [flatStageSub_eq_mergeLoop_of_ge key (d + 1) m (by omega) ascTop L (by omega),
      flatStageSub_eq_mergeLoop_of_ge key d m (by omega) true L (by omega),
      flatStageSub_eq_mergeLoop_of_ge key d m (by omega) false L (by omega)]
    rw [flatMergeLoop_split key (flatBitonicDir (d + 1) m ascTop) (m + 1) hm,
      lowHalf_joinHalves, highHalf_joinHalves]
    have hdir_lo : lowHalf (flatBitonicDir (d + 1) m ascTop) = flatBitonicDir d m true := by
      funext i
      simp only [lowHalf, flatBitonicDir, show m + 1 ≠ d + 1 by omega, ↓reduceIte]
      by_cases hmd : m + 1 = d
      · simp only [hmd, ↓reduceIte, Nat.testBit_lt_two_pow i.isLt]; rfl
      · simp only [hmd, ↓reduceIte]
    have hdir_hi : highHalf (flatBitonicDir (d + 1) m ascTop) = flatBitonicDir d m false := by
      funext i
      simp only [highHalf, flatBitonicDir, show m + 1 ≠ d + 1 by omega, ↓reduceIte]
      by_cases hmd : m + 1 = d
      · simp only [hmd, ↓reduceIte]
        have hbt : (⟨2 ^ d + i.val, by rw [Nat.pow_succ, Nat.mul_two]; omega⟩ :
            Fin (2 ^ (d + 1))).val.testBit d = true :=
          (testBit_top_iff_ge _).mpr (Nat.le_add_right _ _)
        simp [hbt]
      · simp only [hmd, ↓reduceIte]
        rw [add_two_pow_eq_xor i.isLt, Nat.testBit_xor, Nat.testBit_two_pow,
          show decide (d = m + 1) = false from decide_eq_false (by omega), Bool.false_xor]
    rw [hdir_lo, hdir_hi]

/-- Equivalence with `Cslib.BitonicSort.sort`: for any `L ≥ d`, the flattened `d × L` butterfly
bitonic network computes the exact same tuple as `Cslib.BitonicSort.sort`. -/
theorem flatBitonicSort_eq_bitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (hL : d ≤ L) (ascTop : Bool) (v : Fin (arity d) → α) :
    flatBitonicSort key d L ascTop (v ∘ (finArityEquiv d).symm) =
      sort key d ascTop v ∘ (finArityEquiv d).symm := by
  induction d generalizing ascTop with
  | zero => rfl
  | succ d ih =>
    simp only [flatBitonicSort, flatBitonicStages, sort]
    rw [flatStageSub_eq_mergeLoop_of_ge key (d + 1) d (Nat.lt_succ_self d) ascTop L hL]
    have hdir : flatBitonicDir (d + 1) d ascTop = fun _ => ascTop := by
      funext i; simp [flatBitonicDir]
    rw [hdir, flatBitonicStages_split key hL ascTop d le_rfl]
    rw [lowHalf_comp_equiv, highHalf_comp_equiv]
    change flatMergeLoop key (fun _ => ascTop) (d + 1) le_rfl
      (joinHalves (flatBitonicSort key d L true _) (flatBitonicSort key d L false _)) = _
    rw [ih (Nat.le_of_succ_le hL) true, ih (Nat.le_of_succ_le hL) false, joinHalves_eq_append]
    let w : Fin (arity (d + 1)) → α :=
      Fin.append (sort key d true (v ∘ Fin.castAdd (arity d)))
        (sort key d false (v ∘ Fin.natAdd (arity d)))
    exact flatMergeLoop_eq_merge key (d + 1) ascTop w

/-- The flattened `d × L` bitonic network (`d ≤ L`) sorts keys in ascending order. -/
theorem monotone_flatBitonicSort {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (hL : d ≤ L) (v : Fin (2 ^ d) → α) :
    Monotone (key ∘ flatBitonicSort key d L true v) := by
  let v' : Fin (arity d) → α := v ∘ finArityEquiv d
  have hv : v' ∘ (finArityEquiv d).symm = v := by funext i; simp [v']
  rw [← hv, flatBitonicSort_eq_bitonicSort key d L hL true v']
  intro i j hij
  exact monotone_sort key d v'
    (show ((finArityEquiv d).symm i) ≤ (finArityEquiv d).symm j from hij)

/-- The flattened `d × L` bitonic network (`d ≤ L`) preserves the multiset of full records. -/
theorem flatBitonicSort_perm {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (hL : d ≤ L) (v : Fin (2 ^ d) → α) :
    (List.ofFn (flatBitonicSort key d L true v)).Perm (List.ofFn v) := by
  let v' : Fin (arity d) → α := v ∘ finArityEquiv d
  have hv : v' ∘ (finArityEquiv d).symm = v := by funext i; simp [v']
  rw [← hv, flatBitonicSort_eq_bitonicSort key d L hL true v']
  have heq : ∀ (f : Fin (arity d) → α),
      List.ofFn (f ∘ (finArityEquiv d).symm) = List.ofFn f := by
    intro f
    apply List.ext_getElem (by simp [arity_eq_two_pow])
    intro i h1 h2
    simp [finArityEquiv]
  rw [heq, heq]
  exact sort_perm key d true v'

/-- Layer-index unfolding: step `ℓ = s * L + sub` (`s < d`, `sub < L`) advances a 1D layer sequence
indexed by `0 .. d * L`. -/
theorem flatBitonicSort_of_layers {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d L : ℕ) (ascTop : Bool)
    (lay : ℕ → Fin (2 ^ d) → α)
    (hstep : ∀ s < d, ∀ sub < L,
      lay (s * L + sub + 1) = flatBitonicLayer key d s sub ascTop (lay (s * L + sub))) :
    lay (d * L) = flatBitonicSort key d L ascTop (lay 0) := by
  have hsub : ∀ s < d, ∀ n ≤ L,
      lay (s * L + n) = flatStageSub key d s ascTop n (lay (s * L)) := by
    intro s hs n hn
    induction n with
    | zero => simp [flatStageSub]
    | succ n ih =>
      rw [flatStageSub, ← ih (Nat.le_of_succ_le hn), ← Nat.add_assoc, hstep s hs n hn]
  have hst : ∀ m ≤ d, lay (m * L) = flatBitonicStages key d L ascTop m (lay 0) := by
    intro m hm
    induction m with
    | zero => simp [flatBitonicStages]
    | succ m ih =>
      rw [Nat.succ_mul, hsub m hm L le_rfl, ih (Nat.le_of_succ_le hm)]
      rfl
  exact hst d le_rfl

end Cslib.BitonicSort
