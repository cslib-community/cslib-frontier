/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic

/-!
# Computable Spans over `ZMod p` and Pivot-Based `finrank` Certification

This module provides two lightweight tools for certifying the dimension (`Module.finrank`) of
concrete subspaces of `Fin m → K`:

1. **Computable deduplicated spans over `ZMod p`** (`Cslib.LinearAlgebra.spanList`): enumerates
   the exact elements of `Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))` without
   duplicates (`mem_spanList_iff`, `spanList_nodup`), allowing `Module.finrank` to be certified
   from `(spanList vs).length = p ^ k` (`finrank_span_eq_of_spanList_length`).
2. **Upper-triangular pivot criterion over any division ring `K`**
   (`Cslib.LinearAlgebra.linearIndependent_of_pivot`, `Cslib.LinearAlgebra.finrank_eq_of_pivot`):
   if `b : Fin k → (Fin m → K)` admits pivot coordinates `j : Fin k → Fin m` with `b r (j r) ≠ 0`
   and `b s (j r) = 0` for `r < s`, then `b` is linearly independent and any submodule `U`
   containing `b` and contained in `Submodule.span K (Set.range b)` has `finrank K U = k`.
-/

public section

namespace Cslib.LinearAlgebra

open scoped BigOperators

/-- Computable deduplicated span list of vectors in `Fin m → ZMod p`. -/
@[expose] def spanList {p m : ℕ} [NeZero p] : List (Fin m → ZMod p) → List (Fin m → ZMod p)
  | [] => [0]
  | v :: vs =>
      let prev := spanList vs
      (prev.flatMap fun u => (List.finRange p).map fun c => u + (c.val : ZMod p) • v).dedup

/-- Membership in `spanList vs` agrees with membership in the `ZMod p`-span of `vs`. -/
theorem mem_spanList_iff {p m : ℕ} [Fact (Nat.Prime p)]
    (vs : List (Fin m → ZMod p)) (x : Fin m → ZMod p) :
    x ∈ spanList vs ↔ x ∈ Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p)) := by
  induction vs generalizing x with
  | nil =>
      simp only [spanList, List.mem_singleton, List.toFinset_nil, Finset.coe_empty,
        Submodule.span_empty, Submodule.mem_bot]
  | cons v vs ih =>
      simp only [spanList, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and]
      have hset : ((v :: vs).toFinset : Set (Fin m → ZMod p)) =
          insert v (vs.toFinset : Set (Fin m → ZMod p)) := by
        ext y
        simp
      rw [hset, Submodule.mem_span_insert]
      constructor
      · rintro ⟨u, hu, c, rfl⟩
        exact ⟨(c.val : ZMod p), u, (ih u).mp hu, add_comm _ _⟩
      · rintro ⟨a, y, hy, rfl⟩
        refine ⟨y, (ih y).mpr hy, ⟨a.val, ZMod.val_lt a⟩, ?_⟩
        simp only [ZMod.natCast_zmod_val, add_comm]

/-- `spanList vs` contains no duplicate elements. -/
theorem spanList_nodup {p m : ℕ} [NeZero p] (vs : List (Fin m → ZMod p)) :
    (spanList vs).Nodup := by
  cases vs with
  | nil => simp [spanList]
  | cons _ _ => exact List.nodup_dedup _

/-- Certifies `Module.finrank` of the `ZMod p`-span of `vs` from `(spanList vs).length = p ^ k`. -/
theorem finrank_span_eq_of_spanList_length {p m k : ℕ} [Fact (Nat.Prime p)]
    (vs : List (Fin m → ZMod p)) (hlen : (spanList vs).length = p ^ k) :
    Module.finrank (ZMod p)
      ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))) = k := by
  classical
  have hcard_eq :
      Fintype.card ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))) =
        (spanList vs).length := by
    rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup (spanList_nodup vs)]
    congr 1
    ext x
    simp [mem_spanList_iff]
  have hpow :
      p ^ Module.finrank (ZMod p)
          ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))) = p ^ k := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p)
      (V := ↥(Submodule.span (ZMod p) (vs.toFinset : Set (Fin m → ZMod p))))
    rw [ZMod.card, hcard_eq] at hc
    rw [← hc]
    exact hlen
  exact Nat.pow_right_injective (Nat.Prime.one_lt Fact.out) hpow

/-- Upper-triangular pivot criterion for linear independence in `Fin m → K` over any division ring
`K`: if `b r (j r) ≠ 0` for each `r` and `b s (j r) = 0` whenever `r < s`, then `b` is linearly
independent. -/
theorem linearIndependent_of_pivot {K : Type*} [DivisionRing K] {m k : ℕ}
    (b : Fin k → (Fin m → K)) (j : Fin k → Fin m)
    (hdiag : ∀ r, b r (j r) ≠ 0) (htri : ∀ r s, r < s → b s (j r) = 0) :
    LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : ∀ n : ℕ, ∀ hn : n < k, g ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        let r : Fin k := ⟨n, hn⟩
        have heval : (∑ i : Fin k, g i • b i) (j r) = 0 := congrFun hg (j r)
        rw [Finset.sum_apply] at heval
        have hsum : ∑ i : Fin k, (g i • b i) (j r) = g r * b r (j r) := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro i _ hir
            rcases lt_or_gt_of_ne hir with hlt | hgt
            · have hgi : g i = 0 := ih i.val hlt i.isLt
              simp [hgi]
            · simp [htri r i hgt]
          · intro hr
            exact absurd (Finset.mem_univ r) hr
        rw [hsum] at heval
        exact (mul_eq_zero.mp heval).resolve_right (hdiag r)
  intro i
  exact hzero i.val i.isLt

/-- Certifies `Module.finrank K ↥U = k` for a submodule `U ≤ (Fin m → K)` spanned by a family
`b : Fin k → (Fin m → K)` satisfying the upper-triangular pivot criterion. -/
theorem finrank_eq_of_pivot {K : Type*} [DivisionRing K] {m k : ℕ}
    {b : Fin k → (Fin m → K)} {U : Submodule K (Fin m → K)}
    (hsub : ∀ i, b i ∈ U) (hU : U ≤ Submodule.span K (Set.range b))
    (j : Fin k → Fin m) (hdiag : ∀ r, b r (j r) ≠ 0) (htri : ∀ r s, r < s → b s (j r) = 0) :
    Module.finrank K ↥U = k := by
  have hsp : Submodule.span K (Set.range b) = U :=
    le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)) hU
  rw [← hsp, finrank_span_eq_card (linearIndependent_of_pivot b j hdiag htri), Fintype.card_fin]

/-- Any submodule `V` of `Fin m → K` containing a full submodule `U = ⊤` has `finrank K ↥V = m`. -/
theorem finrank_eq_of_top_le {K : Type*} [DivisionRing K] {m : ℕ}
    {U V : Submodule K (Fin m → K)} (hUV : U = ⊤) (hle : U ≤ V) :
    Module.finrank K ↥V = m := by
  have htop : V = ⊤ := top_unique (hUV ▸ hle)
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

end Cslib.LinearAlgebra
