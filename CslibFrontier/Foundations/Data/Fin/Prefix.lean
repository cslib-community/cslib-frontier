/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

/-!
# Prefix step lemmas for `Fin n`

One-step splitting lemmas for quantifiers, filtered cardinalities and sums over
`{v : Fin n | v.val < k + 1}` in terms of `{v : Fin n | v.val < k}` and `⟨k, hk⟩`.

## Main results

* `Fin.forall_val_lt_succ`: splits a universal quantifier over `v.val < k + 1`.
* `Fin.exists_val_lt_succ`: splits an existential quantifier over `v.val < k + 1`.
* `Fin.card_filter_val_lt_succ`: increments `(S.filter fun v => v.val < k).card` by one index.
* `Fin.sum_filter_val_lt_succ`: extends a filtered prefix sum by one index.
-/

public section

namespace Fin

/-- Splitting a universal quantifier over `v : Fin n` with `v.val < k + 1`. -/
theorem forall_val_lt_succ {n k : ℕ} (hk : k < n) {P : Fin n → Prop} :
    (∀ v : Fin n, v.val < k + 1 → P v) ↔ (∀ v : Fin n, v.val < k → P v) ∧ P ⟨k, hk⟩ :=
  ⟨fun h => ⟨fun v hv => h v (by omega), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
   fun ⟨hprev, hlast⟩ v hv => by
     rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
     · exact hprev v hlt
     · exact (Fin.ext heq : v = ⟨k, hk⟩) ▸ hlast⟩

/-- Splitting an existential quantifier over `v : Fin n` with `v.val < k + 1`. -/
theorem exists_val_lt_succ {n k : ℕ} (hk : k < n) {P : Fin n → Prop} :
    (∃ v : Fin n, v.val < k + 1 ∧ P v) ↔ (∃ v : Fin n, v.val < k ∧ P v) ∨ P ⟨k, hk⟩ :=
  ⟨fun ⟨v, hv, hp⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hv).elim
      (fun hlt => Or.inl ⟨v, hlt, hp⟩) (fun heq => Or.inr ((Fin.ext heq : v = ⟨k, hk⟩) ▸ hp)),
   fun h => h.elim (fun ⟨v, hv, hp⟩ => ⟨v, by omega, hp⟩)
      fun hp => ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩⟩

/-- Incrementing the prefix-cardinality of a `Finset (Fin n)` by one index. -/
theorem card_filter_val_lt_succ {n k : ℕ} (hk : k < n) (S : Finset (Fin n)) :
    (S.filter fun v => v.val < k + 1).card =
      (S.filter fun v => v.val < k).card + if ⟨k, hk⟩ ∈ S then 1 else 0 := by
  let x : Fin n := ⟨k, hk⟩
  by_cases h : x ∈ S
  · rw [ite_eq_left h, ← Finset.card_insert_of_notMem (a := x) (by simp [x])]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, x]
    exact ⟨fun ⟨hv, hlt⟩ =>
        (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h' => Or.inr ⟨hv, h'⟩) Or.inl,
      fun hc => hc.elim (fun heq => ⟨(Fin.ext heq : v = x) ▸ h, by omega⟩)
        fun ⟨hv, hlt⟩ => ⟨hv, by omega⟩⟩
  · rw [ite_eq_right h, Nat.add_zero]
    congr 1; ext v; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hv, hlt⟩ => ⟨hv, (Nat.lt_succ_iff_lt_or_eq.mp hlt).resolve_right
        fun heq => h ((Fin.ext heq : v = x) ▸ hv)⟩,
      fun ⟨hv, hlt⟩ => ⟨hv, by omega⟩⟩

open Finset in
/-- Extending a filtered prefix sum by one index adds its weight if it satisfies `P`. -/
theorem sum_filter_val_lt_succ {n k : ℕ} {M : Type*} [AddCommMonoid M] (hk : k < n)
    (P : Fin n → Prop) [DecidablePred P] (weight : Fin n → M) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + 1 ∧ P i), weight i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k ∧ P i), weight i) +
        if P ⟨k, hk⟩ then weight ⟨k, hk⟩ else 0 := by
  simp only [Finset.sum_filter]
  rw [← sum_erase_add _ _ (mem_univ (⟨k, hk⟩ : Fin n)),
    ← sum_erase_add (s := univ) (f := fun σ : Fin n => if σ.val < k ∧ P σ then weight σ else 0)
      (mem_univ (⟨k, hk⟩ : Fin n))]
  simp only [Nat.lt_succ_self, true_and, lt_irrefl, false_and, ite_false, add_zero]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  have hne : σ.val ≠ k := fun h => (ne_of_mem_erase hσ) (Fin.ext h)
  have hlt : σ.val < k + 1 ↔ σ.val < k := by omega
  simp only [hlt]

end Fin
