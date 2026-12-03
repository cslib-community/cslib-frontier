/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Fintype/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card

/-!
# Prefix step lemmas for `Fin n`

One-step splitting lemmas for quantifiers and `Finset.filter` cardinalities over index prefixes
`{v : Fin n | v.val < k + 1}` in terms of `{v : Fin n | v.val < k}` and `⟨k, hk⟩`.

## Main results

* `Fin.forall_val_lt_succ`: splits a universal quantifier over `v.val < k + 1`.
* `Fin.exists_val_lt_succ`: splits an existential quantifier over `v.val < k + 1`.
* `Fin.card_filter_val_lt_succ`: increments `(S.filter fun v => v.val < k).card` by one index.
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

end Fin
