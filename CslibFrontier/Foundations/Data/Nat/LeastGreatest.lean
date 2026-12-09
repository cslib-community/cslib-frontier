/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `ℕ` counterpart to `Mathlib.Order.Int.LeastGreatest`)

public import CslibFrontier.Init
import Mathlib.Data.Nat.Find

/-!
# Least witnesses, greatest witnesses, and predicate transitions on `ℕ`

Classical well-ordering, bounded extremal witnesses, and discrete predicate transitions on `ℕ`
without `[DecidablePred P]` assumptions (the `ℕ` counterpart to `Mathlib.Order.Int.LeastGreatest`).
Unlike `CslibFrontier.Foundations.Data.Nat.IntermediateValue`, which treats unit-step `ℕ → ℕ`
sequences and coordinate updates, this module extracts extremal indices and single-step
truth-value flips for arbitrary predicates `P : ℕ → Prop`.

## Main results

* `Nat.exists_least`: well-ordering principle for arbitrary predicates on `ℕ`.
* `Nat.exists_least_le`: least witness bounded above by a given witness `b`.
* `Nat.exists_least_between`: least witness in `[a, b]` when `P b` holds.
* `Nat.exists_greatest_between`: greatest witness in `[a, b]` when `P a` holds.
* `Nat.exists_and_not_succ`: discrete transition from `P a` to `¬ P b` at some `k ∈ [a, b)`.
* `Nat.exists_not_and_succ`: discrete transition from `¬ P a` to `P b` at some `k ∈ [a, b)`.
-/

public section

namespace Nat

/-- **Well-ordering principle:** every nonempty predicate on `ℕ` has a least witness. -/
theorem exists_least {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m :=
  open Classical in
  ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min h⟩

/-- Every witness `b` of `P` lies above a least witness `n ≤ b` of `P`. -/
theorem exists_least_le {P : ℕ → Prop} {b : ℕ} (hb : P b) :
    ∃ n ≤ b, P n ∧ ∀ m < n, ¬ P m :=
  open Classical in
  ⟨Nat.find ⟨b, hb⟩, Nat.find_min' ⟨b, hb⟩ hb, Nat.find_spec ⟨b, hb⟩,
    fun _ => Nat.find_min ⟨b, hb⟩⟩

/-- If `P` holds at `b` with `a ≤ b`, there is a least `n` with `a ≤ n ≤ b` satisfying `P`. -/
theorem exists_least_between {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (hb : P b) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ P n ∧ ∀ m, a ≤ m → m < n → ¬ P m :=
  open Classical in
  have h : ∃ n, a ≤ n ∧ P n := ⟨b, hab, hb⟩
  ⟨Nat.find h, (Nat.find_spec h).1, Nat.find_min' h ⟨hab, hb⟩, (Nat.find_spec h).2,
    fun _ ham hmn hPm => Nat.find_min h hmn ⟨ham, hPm⟩⟩

/-- If `P` holds at `a` with `a ≤ b`, there is a greatest `n` with `a ≤ n ≤ b` satisfying `P`. -/
theorem exists_greatest_between {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : P a) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ P n ∧ ∀ m, n < m → m ≤ b → ¬ P m :=
  open Classical in
  ⟨Nat.findGreatest P b, Nat.le_findGreatest hab ha, Nat.findGreatest_le b,
    Nat.findGreatest_spec hab ha, fun _ => Nat.findGreatest_is_greatest⟩

/-- **Discrete transition (true to false):** if `P a` holds and `P b` fails for `a ≤ b`, then `P`
switches from true to false at some step `k ∈ [a, b)`. -/
theorem exists_and_not_succ {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ k, a ≤ k ∧ k < b ∧ P k ∧ ¬ P (k + 1) :=
  let ⟨k, hak, hkb, hk, hmax⟩ := exists_greatest_between hab ha
  have hklt : k < b := Nat.lt_of_le_of_ne hkb fun h => hb (h ▸ hk)
  ⟨k, hak, hklt, hk, hmax (k + 1) (Nat.lt_succ_self k) hklt⟩

/-- **Discrete transition (false to true):** if `P a` fails and `P b` holds for `a ≤ b`, then `P`
switches from false to true at some step `k ∈ [a, b)`. -/
theorem exists_not_and_succ {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : ¬ P a) (hb : P b) :
    ∃ k, a ≤ k ∧ k < b ∧ ¬ P k ∧ P (k + 1) :=
  let ⟨k, hak, hkb, hnk, hnnk⟩ := exists_and_not_succ (P := (¬ P ·)) hab ha (fun h => h hb)
  ⟨k, hak, hkb, hnk, Classical.byContradiction hnnk⟩

end Nat
