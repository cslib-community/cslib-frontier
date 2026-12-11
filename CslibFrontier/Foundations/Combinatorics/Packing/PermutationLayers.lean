/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite

/-!
# Placing integral demands on permutation layers

A nonnegative integral demand matrix `a : X → X → ℕ` whose row and column sums are all at most `n`
is dominated entrywise by a sum of `n` permutation matrices (`Cslib.Packing.permutation_layers`).
At each step, allowing a zero-demand edge between any unsaturated row and any unsaturated column
satisfies Hall's marriage condition by counting either saturated rows or saturated columns, yielding
a permutation whose removal decreases the maximum row and column sum by `1`.

Rounding each entry `a i j` up to a multiple of `w` then embeds the `a i j` requested units for
each ordered pair `(i, j)` into `{t // σ t i = j} × Fin w` using `U / w + Fintype.card X`
permutation layers (`Cslib.Packing.rotor_placement`).

## Main results

* `Cslib.Packing.permutation_layers`: a nonnegative integral matrix with row and column sums at
  most `n` is dominated entrywise by a sum of `n` permutations.
* `Cslib.Packing.rotor_placement`: bounded-sum integral demands embed into `U / w + Fintype.card X`
  permutation layers of port width `w`.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Packing.Projection` (lines 22–130).
-/

public section

namespace Cslib.Packing

open Finset

variable {X : Type*} [Fintype X]

private theorem saturated (a : X → X → ℕ) (n : ℕ) (hn : 0 < n)
    (cols : ∀ j, ∑ i, a i j ≤ n) (s t : Finset X)
    (full : ∀ i ∈ s, ∑ j, a i j = n)
    (supp : ∀ i ∈ s, ∀ j ∉ t, a i j = 0) : s.card ≤ t.card := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    s.card * n = ∑ i ∈ s, ∑ j ∈ t, a i j := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi =>
        ((sum_subset (subset_univ t) (fun j _ hj => supp i hi j hj)).trans (full i hi)).symm
    _ ≤ ∑ j ∈ t, n := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (sum_le_sum_of_subset (subset_univ s)).trans (cols j)
    _ = t.card * n := by simp

private theorem match_full (a : X → X → ℕ) (n : ℕ) (hn : 0 < n)
    (rows : ∀ i, ∑ j, a i j ≤ n) (cols : ∀ j, ∑ i, a i j ≤ n) :
    ∃ σ : Equiv.Perm X, ∀ i,
      0 < a i (σ i) ∨ (∑ j, a i j) < n ∧ (∑ k, a k (σ i)) < n := by
  classical
  let f (i : X) := univ.filter fun j => 0 < a i j ∨ (∑ k, a i k) < n ∧ (∑ k, a k j) < n
  have hall (s : Finset X) : s.card ≤ (s.biUnion f).card := by
    let t := s.biUnion f
    have no_edge i (hi : i ∈ s) j (hj : j ∉ t) :
        a i j = 0 ∧ ((∑ k, a i k) < n → (∑ k, a k j) = n) := by
      have h : j ∉ f i := fun e => hj (mem_biUnion.mpr ⟨i, hi, e⟩)
      simp only [f, mem_filter, mem_univ, true_and] at h
      have := cols j
      omega
    change s.card ≤ t.card
    by_cases full : ∀ i ∈ s, ∑ j, a i j = n
    · exact saturated a n hn cols s t full (fun i hi j hj => (no_edge i hi j hj).1)
    · push Not at full
      obtain ⟨i, hi, hdef⟩ := full
      have hb := saturated (fun j k => a k j) n hn rows tᶜ sᶜ
        (fun j hj => (no_edge i hi j (mem_compl.mp hj)).2 (lt_of_le_of_ne (rows i) hdef))
        (fun j hj k hk => (no_edge k (by simpa using hk) j (mem_compl.mp hj)).1)
      rw [card_compl, card_compl] at hb
      have := card_le_univ s
      have := card_le_univ t
      omega
  obtain ⟨g, hg, hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
    fun i => (mem_filter.mp (hs i)).2⟩

/-- A nonnegative integral demand matrix with row and column sums at most `n` is dominated
entrywise by a sum of `n` permutation matrices. -/
theorem permutation_layers [DecidableEq X] (a : X → X → ℕ) (n : ℕ)
    (rows : ∀ i, ∑ j, a i j ≤ n) (cols : ∀ j, ∑ i, a i j ≤ n) :
    ∃ σ : Fin n → Equiv.Perm X, ∀ i j, a i j ≤ ∑ t, if σ t i = j then 1 else 0 := by
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h := (single_le_sum (fun k _ => Nat.zero_le (a i k)) (mem_univ j)).trans (rows i)
    exact h.trans (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := match_full a (n + 1) (by omega) rows cols
    let b (i j : X) := a i j - if τ i = j then 1 else 0
    have cut (f g : X → ℕ) (x : X) (cap : ∑ i, f i ≤ n + 1)
        (hfg : ∀ i, g i ≤ f i) (dec : g x = f x - 1)
        (tight : 0 < f x ∨ ∑ i, f i < n + 1) : (∑ i, g i) ≤ n := by
      rcases tight with hx | hs
      · have := sum_lt_sum (fun i (_ : i ∈ univ) => hfg i)
          ⟨x, mem_univ x, by omega⟩
        omega
      · exact (sum_le_sum (fun i _ => hfg i)).trans (Nat.le_of_lt_succ hs)
    have hr i : ∑ j, b i j ≤ n :=
      cut (a i) (b i) (τ i) (rows i) (fun _ => Nat.sub_le _ _) (by simp [b])
        ((hτ i).imp_right And.left)
    have hc j : ∑ i, b i j ≤ n := by
      refine cut (fun i => a i j) (fun i => b i j) (τ.symm j) (cols j)
        (fun _ => Nat.sub_le _ _) (by simp [b]) ?_
      simpa only [Equiv.apply_symm_apply] using (hτ (τ.symm j)).imp_right And.right
    obtain ⟨σ, hσ⟩ := ih b hr hc
    refine ⟨Fin.cons τ σ, ?_⟩
    intro i j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hi := hσ i j
    unfold b at hi
    omega

/-- Place each requested unit on a layer and port carrying its ordered pair of terminals.
Different pairs cannot collide at a terminal, since each layer routes a permutation. -/
theorem rotor_placement (a : X → X → ℕ) (U w : ℕ) (hw : 0 < w)
    (rows : ∀ i, ∑ j, a i j ≤ U) (cols : ∀ j, ∑ i, a i j ≤ U) :
    ∃ σ : Fin (U / w + Fintype.card X) → Equiv.Perm X, ∀ i j,
      Nonempty (Fin (a i j) ↪ {t // σ t i = j} × Fin w) := by
  classical
  have round (f : X → ℕ) (hf : ∑ i, f i ≤ U) :
      (∑ i, (f i / w + 1)) ≤ U / w + Fintype.card X := by
    rw [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
    apply Nat.add_le_add_right
    rw [Nat.le_div_iff_mul_le hw, sum_mul]
    exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (f i) w)).trans hf
  obtain ⟨σ, hs⟩ := permutation_layers (fun i j => a i j / w + 1) _
    (fun i => round _ (rows i)) (fun j => round _ (cols j))
  refine ⟨σ, fun i j => Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  calc
    _ ≤ (a i j / w + 1) * w := by
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add hw).le
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa only [sum_boole, Nat.cast_id] using hs i j)

end Cslib.Packing
