/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.DepthReduction
import CslibFrontier.Foundations.Data.Nat.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Depth reduction for Valiant series-parallel DAGs

This module proves the combinatorial depth-reduction step for Valiant series-parallel DAGs, lifted
to Valiant series-parallel circuits in `CslibFrontier.Computability.Circuit.ValiantSeriesParallel`
and to the conditional `¬NSETH` lower bound in
`CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB` (after
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1(2); [Valiant1977] is paywalled and
uninspected locally, so no internal theorem locator in [Valiant1977] is claimed).

A directed edge set `E` admits a *Valiant series-parallel labeling* (`IsValiantSPLabeling`) when
there is a (not necessarily injective) vertex labeling `ℓ : V → ℕ` that strictly increases along
every edge and has no crossing pair of edges `ℓ e₁.1 < ℓ e₂.1 < ℓ e₁.2 < ℓ e₂.2`. This class is
incomparable with undirected Duffin two-terminal series-parallel graphs (treewidth at most `2`):
non-injective level labelings capture arbitrarily large synchronous layers such as `K_{m, m}`,
whereas the 4-vertex path with two crossing chords (whose underlying undirected graph is the
diamond graph `K_4 - {0, 3}`) admits no `IsValiantSPLabeling`.

`IsValiantSPLabeling.exists_sdiff_grading` proves the depth-reduction step for such graphs: for
every `k ≥ 1`, removing at most `1 / k` of the edges leaves a grading
`Cslib.IsGrading (E \ F) (2 ^ k - 1) g` into `2 ^ k - 1` levels. Because `g` takes values in
`{0, …, 2 ^ k - 2}` and strictly increases along every edge of `E \ F`, every directed path in
`E \ F` visits at most `2 ^ k - 1` vertices and traverses at most `2 ^ k - 2` edges, bounding the
residual DAG depth independently of the initial height of `ℓ`.

The proof uses the midpoint-start construction of Cheraghchi–Lyu, Lemma 12
([hexagon:2701.00419v1](https://hexagonmath.org/2701.00419v1)).
Split each interval at the furthest interior neighbor of its left endpoint, or at the next
level if there is no such neighbor. Halving the increments modulo `2 ^ k - 1` at each split
gives `k` labelings. The label sums at the two ends agree by cyclic reindexing; the increments
sum to the modulus, so exactly one labeling fails on each edge. Counting failures directly
on `E` also covers multiple edges with the same pair of levels.

## Main definitions

* `Cslib.IsValiantSPLabeling`: a strictly edge-increasing, non-crossing `ℕ`-labeling of a directed
  edge set.

## Main results

* `Cslib.IsValiantSPLabeling.exists_sdiff_grading`: combinatorial depth-reduction lemma for
  Valiant series-parallel DAGs; removing at most `1 / k` of the edges leaves a `(2 ^ k - 1)`-level
  grading (`Cslib.IsGrading`), bounding every remaining directed path to at most `2 ^ k - 1`
  vertices (`2 ^ k - 2` edges).

## References

* [L. G. Valiant, *Graph-Theoretic Arguments in Low-Level Complexity*][Valiant1977] (paywalled;
  uninspected locally, historical credit only)
* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]
-/

public section

namespace Cslib

open Finset

/-- A vertex labeling `ℓ : V → ℕ` is a *Valiant series-parallel labeling* of a directed edge set
`E` if `ℓ` strictly increases along every edge and no two edges cross in the `ℓ`-order. -/
@[expose] def IsValiantSPLabeling {V : Type*} (E : Finset (V × V)) (ℓ : V → ℕ) : Prop :=
  (∀ e ∈ E, ℓ e.1 < ℓ e.2) ∧
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (ℓ e₁.1 < ℓ e₂.1 ∧ ℓ e₂.1 < ℓ e₁.2 ∧ ℓ e₁.2 < ℓ e₂.2)

namespace IsValiantSPLabeling

/-- A Valiant series-parallel labeling restricts to any subset of edges. -/
theorem mono {V : Type*} {E₁ E₂ : Finset (V × V)} {ℓ : V → ℕ}
    (h : IsValiantSPLabeling E₂ ℓ) (hsub : E₁ ⊆ E₂) : IsValiantSPLabeling E₁ ℓ :=
  ⟨fun e he => h.1 e (hsub he), fun e₁ he₁ e₂ he₂ => h.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

private theorem exists_split {V : Type*} {E : Finset (V × V)} {ℓ : V → ℕ}
    (h : IsValiantSPLabeling E ℓ) {a b : ℕ} (hab : a + 1 < b) :
    ∃ m, a < m ∧ m < b ∧
      ∀ e ∈ E, a ≤ ℓ e.1 → ℓ e.2 ≤ b →
        (ℓ e.1 = a ∧ ℓ e.2 = b) ∨ ℓ e.2 ≤ m ∨ m ≤ ℓ e.1 := by
  let S := E.filter fun e => ℓ e.1 = a ∧ a < ℓ e.2 ∧ ℓ e.2 < b
  by_cases hS : S.Nonempty
  · obtain ⟨f, hf, hmax⟩ := exists_max_image S (fun e => ℓ e.2) hS
    obtain ⟨hfE, hfa, ham, hmb⟩ := mem_filter.1 hf
    refine ⟨ℓ f.2, ham, hmb, fun e he ha hb => by_contra fun hn => ?_⟩
    by_cases h' : ℓ e.1 = a
    · exact (not_le_of_gt (by omega)) (hmax e (mem_filter.2 ⟨he, h', by omega, by omega⟩))
    · exact h.2 f hfE e he ⟨by omega, by omega, by omega⟩
  · refine ⟨a + 1, by omega, hab, fun e he ha hb => by_contra fun hn => ?_⟩
    exact hS ⟨e, mem_filter.2 ⟨he, by omega, by omega, by omega⟩⟩

/-! ### Midpoint shifts -/

private theorem two_pow_pred_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 2 ^ k - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))

private def rotation {k : ℕ} (j : Fin k) (z : ℕ) : ℕ :=
  (2 ^ j.val * z) % (2 ^ k - 1)

private def midpointLabel {k : ℕ} (j : Fin k) (z : ℕ) : ℕ :=
  (2 ^ (k - 1) - 1 + rotation j z) % (2 ^ k - 1)

private theorem rotation_next {k : ℕ} (j : Fin k) (z : ℕ) :
    rotation j (2 * z) = rotation (finRotate k j) z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  simp only [rotation, coe_finRotate, ← mul_assoc, ← pow_succ]
  split_ifs with h
  · subst j
    rw [Fin.val_last, pow_zero, one_mul,
      show 2 ^ (n + 1) * z = (2 ^ (n + 1) - 1) * z + z by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel Nat.one_le_two_pow],
      Nat.mul_add_mod_self_left]
  · rfl

-- Adding the midpoint and rotating again both wrap at the same threshold.
private theorem sum_midpointLabel {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    ∑ j : Fin k, midpointLabel j z = k * (2 ^ (k - 1) - 1) := by
  let D := 2 ^ k - 1
  let H := 2 ^ (k - 1)
  have hD : D = H * 2 - 1 := by
    dsimp only [D, H]
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hH : 0 < H := Nat.two_pow_pos _
  have hbal (j : Fin k) : midpointLabel j z + rotation j z = H - 1 + rotation j (2 * z) := by
    change (H - 1 + rotation j z) % D + rotation j z = H - 1 + rotation j (2 * z)
    have hr : rotation j z < D := Nat.mod_lt _ (two_pow_pred_pos hk)
    have hrot : rotation j (2 * z) = (rotation j z + rotation j z) % D := by
      simp only [rotation, D, two_mul, mul_add, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [hrot]
    by_cases h : rotation j z < H
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hsum := sum_congr (s₁ := univ) rfl fun j _ => hbal j
  simpa only [rotation_next, sum_add_distrib, Equiv.sum_comp (finRotate k) (rotation · z),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_right_cancel_iff] using hsum

-- The endpoint sums agree, and the increments sum to the modulus: exactly one wrap.
private theorem sum_midpoint_failures {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    ∑ j : Fin k, (if midpointLabel j (z + 1) ≤ midpointLabel j z then 1 else 0) = 1 := by
  let D := 2 ^ k - 1
  have hD : 0 < D := two_pow_pred_pos hk
  have hstep (j : Fin k) :
      midpointLabel j (z + 1) + D * (if midpointLabel j (z + 1) ≤ midpointLabel j z then 1 else 0) =
        midpointLabel j z + 2 ^ j.val := by
    let a : ℕ := 2 ^ j.val
    have ha : 0 < a := Nat.two_pow_pos _
    have haD : a ≤ D := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) j.isLt
      rw [pow_succ] at this
      omega
    have hmod : midpointLabel j (z + 1) = (midpointLabel j z + a) % D := by
      simp only [midpointLabel, rotation, Nat.add_mod_mod, Nat.mod_add_mod, D, a, mul_add, mul_one,
        add_assoc]
    have hx : midpointLabel j z < D := Nat.mod_lt _ hD
    rw [hmod, mul_ite, mul_one, mul_zero]
    by_cases h : midpointLabel j z + a < D
    · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega), add_zero]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      omega
  apply Nat.eq_of_mul_eq_mul_left hD
  simpa only [sum_add_distrib, sum_midpointLabel hk, Nat.sum_fin_two_pow, ← mul_sum,
    Nat.add_left_cancel_iff, mul_one] using sum_congr (s₁ := univ) rfl fun j _ => hstep j

/-! ### Strong induction over intervals -/

private theorem exists_interval_grading_family {V : Type*} {E : Finset (V × V)} {ℓ : V → ℕ}
    (h : IsValiantSPLabeling E ℓ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ n a b, b - a = n → a < b → ∀ z,
      ∃ g : Fin k → ℕ → ℕ,
        (∀ j t, g j t < 2 ^ k - 1) ∧
        (∀ j, g j a = midpointLabel j z) ∧ (∀ j, g j b = midpointLabel j (z + 1)) ∧
        ∀ e ∈ E, a ≤ ℓ e.1 → ℓ e.2 ≤ b →
          ∑ j : Fin k, (if g j (ℓ e.2) ≤ g j (ℓ e.1) then 1 else 0) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hlen hab z
    by_cases hsplit : a + 1 < b
    · obtain ⟨m, ham, hmb, hsplit⟩ := exists_split h hsplit
      -- Halving the increment doubles the endpoint coefficients; the split uses `2 * z + 1`.
      obtain ⟨g₁, h₁, hg₁a, hg₁m, hf₁⟩ := ih (m - a) (by omega) a m rfl ham (2 * z)
      obtain ⟨g₂, h₂, hg₂m, hg₂b, hf₂⟩ := ih (b - m) (by omega) m b rfl hmb (2 * z + 1)
      let prev := (finRotate k).symm
      let g (j : Fin k) (t : ℕ) :=
        if t ≤ m then g₁ (prev j) t else g₂ (prev j) t
      have hleft (j : Fin k) {t : ℕ} (ht : t ≤ m) : g j t = g₁ (prev j) t := ite_eq_left ht
      have hright (j : Fin k) {t : ℕ} (ht : m ≤ t) : g j t = g₂ (prev j) t := by
        rcases ht.eq_or_lt with rfl | ht
        · rw [hleft j le_rfl, hg₁m, hg₂m]
        · exact ite_eq_right (not_le_of_gt ht)
      have ha j : g j a = midpointLabel j z := by
        simp only [hleft j ham.le, hg₁a, midpointLabel, rotation_next, prev, Equiv.apply_symm_apply]
      have hb j : g j b = midpointLabel j (z + 1) := by
        rw [hright j hmb.le, hg₂b, show 2 * z + 1 + 1 = 2 * (z + 1) by omega]
        simp only [midpointLabel, rotation_next, prev, Equiv.apply_symm_apply]
      refine ⟨g, ?_, ha, hb, fun e he hL hR => ?_⟩
      · intro j t
        by_cases ht : t ≤ m
        · simpa only [g, ite_eq_left ht] using h₁ (prev j) t
        · simpa only [g, ite_eq_right ht] using h₂ (prev j) t
      · have he' := h.1 e he
        rcases hsplit e he hL hR with ⟨rfl, rfl⟩ | hm | hm
        · simpa only [ha, hb] using sum_midpoint_failures hk z
        · simpa only [hleft _ hm, hleft _ (he'.le.trans hm)] using
            (prev.sum_comp _).trans (hf₁ e he hL hm)
        · simpa only [hright _ hm, hright _ (hm.trans he'.le)] using
            (prev.sum_comp _).trans (hf₂ e he hm hR)
    · obtain rfl : b = a + 1 := by omega
      have hbound (j : Fin k) (t : ℕ) : midpointLabel j t < 2 ^ k - 1 :=
        Nat.mod_lt _ (two_pow_pred_pos hk)
      refine ⟨fun j t => if t ≤ a then midpointLabel j z else midpointLabel j (z + 1),
        ?_, fun _ => ite_eq_left le_rfl,
        fun _ => ite_eq_right (by omega), fun e he hL hR => ?_⟩
      · intro j t
        by_cases ht : t ≤ a
        · simpa only [ite_eq_left ht] using hbound j z
        · simpa only [ite_eq_right ht] using hbound j (z + 1)
      · have he' := h.1 e he
        simpa only [show ℓ e.1 ≤ a by omega, show ¬ ℓ e.2 ≤ a by omega, ↓reduceIte] using
          sum_midpoint_failures hk z

/-! ### Depth-reduction step -/

/-- Combinatorial depth-reduction lemma for Valiant series-parallel DAGs (after [Valiant1977],
uninspected locally, used for the [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1(2)
circuit lower bound in `BoundedTreewidthCircuitLB`):
if `E` admits a Valiant series-parallel labeling, then for every `k ≥ 1`, removing a subset
`F ⊆ E` with `k * #F ≤ #E` (at most `1 / k` of the edges) leaves a `(2 ^ k - 1)`-level grading
`Cslib.IsGrading (E \ F) (2 ^ k - 1) g`. Since `g` takes values `< 2 ^ k - 1` and strictly
increases along every edge of `E \ F`, every directed path in `E \ F` visits at most `2 ^ k - 1`
vertices (at most `2 ^ k - 2` edges). -/
theorem exists_sdiff_grading {V : Type*} [DecidableEq V] {E : Finset (V × V)} {ℓ : V → ℕ}
    (h : IsValiantSPLabeling E ℓ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F ⊆ E, k * #F ≤ #E ∧ ∃ g : V → ℕ, IsGrading (E \ F) (2 ^ k - 1) g := by
  let M := E.sup (fun e => ℓ e.2) + 1
  obtain ⟨g, hg, _, _, hfail⟩ := exists_interval_grading_family h hk M 0 M rfl (Nat.succ_pos _) 0
  let F (j : Fin k) := E.filter fun e => g j (ℓ e.2) ≤ g j (ℓ e.1)
  have hsum : ∑ j : Fin k, #(F j) = #E := by
    simp only [F, Finset.card_filter]
    rw [sum_comm, card_eq_sum_ones E]
    exact sum_congr rfl fun e he =>
      hfail e he (Nat.zero_le _) ((le_sup (f := fun e => ℓ e.2) he).trans (Nat.le_succ _))
  obtain ⟨j, -, hj⟩ := exists_min_image univ (fun j => #(F j)) ⟨⟨0, hk⟩, mem_univ _⟩
  refine ⟨F j, filter_subset _ _, ?_, fun v => g j (ℓ v), fun v => hg j _, fun e he => ?_⟩
  · simpa only [card_univ, Fintype.card_fin, smul_eq_mul, hsum] using
      card_nsmul_le_sum univ (fun i => #(F i)) #(F j) hj
  · exact lt_of_not_ge fun hle => (mem_sdiff.1 he).2 (mem_filter.2 ⟨(mem_sdiff.1 he).1, hle⟩)

end IsValiantSPLabeling

/-! ### Non-vacuity and concrete quantitative witnesses -/

/-- Positive non-injective witness: `K_{2,2}` admits a 2-level Valiant series-parallel labeling. -/
private example :
    IsValiantSPLabeling ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4))
      (fun v => if v.val < 2 then 0 else 1) := by
  unfold IsValiantSPLabeling
  decide

/-- Negative witness: a 4-vertex path with two crossing chords (whose underlying undirected graph is
the diamond graph `K_4 - {0, 3}`) admits no Valiant series-parallel labeling at all. -/
private example (ℓ : Fin 4 → ℕ) :
    ¬ IsValiantSPLabeling ({(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)} : Finset (Fin 4 × Fin 4))
      ℓ := by
  intro h
  have h01 : ℓ 0 < ℓ 1 := h.1 (0, 1) (by simp)
  have h12 : ℓ 1 < ℓ 2 := h.1 (1, 2) (by simp)
  have h23 : ℓ 2 < ℓ 3 := h.1 (2, 3) (by simp)
  exact h.2 (0, 2) (by simp) (1, 3) (by simp) ⟨h01, h12, h23⟩

/-- Concrete `k = 2` instantiation on a 4-edge directed path: removing at most `2` edges leaves a
`3`-level grading. -/
private example :
    let E : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 3), (3, 4)}
    ∃ F ⊆ E, 2 * #F ≤ 4 ∧ ∃ g : Fin 5 → ℕ, IsGrading (E \ F) 3 g := by
  intro E
  have hsp : IsValiantSPLabeling E Fin.val := by
    unfold IsValiantSPLabeling
    decide
  simpa only [show 2 ^ 2 - 1 = 3 by decide, show #E = 4 by decide] using
    hsp.exists_sdiff_grading (k := 2) (by decide)

end Cslib
