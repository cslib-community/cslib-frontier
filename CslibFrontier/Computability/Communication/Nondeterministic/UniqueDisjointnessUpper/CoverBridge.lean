/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.UniqueDisjointnessUpper.Partition
import CslibFrontier.Foundations.Combinatorics.LovaszSteinCover
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lovász–Stein and permutation-symmetry bridge for unique disjointness covers

This internal support module establishes the hypergeometric mode inequality, disjoint weight-pair
and weight-triple counting identities, and the permutation-invariant Lovász–Stein greedy covering
bridges (`exists_coverNumber_weightSlice_le_of_perm_invariant` and
`exists_coverNumber_weightSlice_le_of_powersetCard`) used across the weight regimes of Sergeev's
Theorem 2 [Sergeev2026UniqueDisjointness, §3].

## References

* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §3 (Theorem 2)
-/

public section

namespace Cslib.Communication

namespace Nondeterministic

open Finset

section CoverBridge

/-- Hypergeometric mode inequality via Vandermonde's identity: if `m₁ + m₂ = n` and `w` satisfies
the integer mode conditions for `i ↦ C(m₁, i) C(m₂, k - i)`, then
`C(n, k) ≤ (k + 1) C(m₁, w) C(m₂, k - w)`. -/
theorem hypergeom_choose_le {n m₁ m₂ k w : ℕ} (hm : m₁ + m₂ = n) (hwk : w ≤ k)
    (hwm₁ : w ≤ m₁) (hkwm₂ : k - w ≤ m₂)
    (h_hi : (m₁ - w) * (k - w) ≤ (w + 1) * (m₂ - (k - w) + 1))
    (h_lo : w * (m₂ - (k - w)) ≤ (m₁ - w + 1) * (k - w + 1)) :
    n.choose k ≤ (k + 1) * (m₁.choose w * m₂.choose (k - w)) := by
  let g : ℕ → ℕ := fun i => m₁.choose i * m₂.choose (k - i)
  have hstep : ∀ i < k, i < m₁ → k - i - 1 < m₂ →
      g (i + 1) * ((i + 1) * (m₂ - (k - i - 1))) = g i * ((m₁ - i) * (k - i)) := by
    intro i hik him₁ _hkim₂
    have h1 := Nat.choose_succ_right_eq m₁ i
    have h2 := Nat.choose_succ_right_eq m₂ (k - i - 1)
    rw [show k - i - 1 + 1 = k - i by omega] at h2
    dsimp only [g]
    rw [show k - (i + 1) = k - i - 1 by omega]
    calc m₁.choose (i + 1) * m₂.choose (k - i - 1) * ((i + 1) * (m₂ - (k - i - 1)))
        = (m₁.choose (i + 1) * (i + 1)) * (m₂.choose (k - i - 1) * (m₂ - (k - i - 1))) := by ring
      _ = (m₁.choose i * (m₁ - i)) * (m₂.choose (k - i) * (k - i)) := by rw [h1, ← h2]
      _ = m₁.choose i * m₂.choose (k - i) * ((m₁ - i) * (k - i)) := by ring
  have hdown : ∀ i, w ≤ i → i < k → g (i + 1) ≤ g i := by
    intro i hwi hik
    rcases le_or_gt m₁ i with hm₁i | him₁
    · simp only [g, Nat.choose_eq_zero_of_lt (show m₁ < i + 1 by omega), zero_mul, Nat.zero_le]
    · have hkim₂ : k - i - 1 < m₂ := by omega
      have hpos : 0 < (i + 1) * (m₂ - (k - i - 1)) := Nat.mul_pos (by omega) (by omega)
      have hcmp : (m₁ - i) * (k - i) ≤ (i + 1) * (m₂ - (k - i - 1)) :=
        calc (m₁ - i) * (k - i)
            ≤ (m₁ - w) * (k - w) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (w + 1) * (m₂ - (k - w) + 1) := h_hi
          _ ≤ (i + 1) * (m₂ - (k - i - 1)) := Nat.mul_le_mul (by omega) (by omega)
      have heq := hstep i hik him₁ hkim₂
      exact Nat.le_of_mul_le_mul_right (heq ▸ Nat.mul_le_mul_left (g i) hcmp) hpos
  have hup : ∀ i < w, g i ≤ g (i + 1) := by
    intro i hiw
    rcases lt_or_ge m₂ (k - i) with hm₂ki | hkim₂
    · simp only [g, Nat.choose_eq_zero_of_lt hm₂ki, mul_zero, Nat.zero_le]
    · have hik : i < k := by omega
      have him₁ : i < m₁ := by omega
      have hpos : 0 < (m₁ - i) * (k - i) := Nat.mul_pos (by omega) (by omega)
      have hcmp : (i + 1) * (m₂ - (k - i - 1)) ≤ (m₁ - i) * (k - i) :=
        calc (i + 1) * (m₂ - (k - i - 1))
            ≤ w * (m₂ - (k - w)) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (m₁ - w + 1) * (k - w + 1) := h_lo
          _ ≤ (m₁ - i) * (k - i) := Nat.mul_le_mul (by omega) (by omega)
      have heq := hstep i hik him₁ (by omega)
      exact Nat.le_of_mul_le_mul_right (heq ▸ Nat.mul_le_mul_left (g (i + 1)) hcmp) hpos
  have hle_mode : ∀ i ≤ k, g i ≤ g w := by
    intro i hik
    rcases le_total i w with hiw | hwi
    · exact monotoneOn_of_le_add_one Set.ordConnected_Iic (fun j _ _ hj => hup j hj)
        (Set.mem_Iic.2 hiw) (Set.mem_Iic.2 le_rfl) hiw
    · exact antitoneOn_of_add_one_le Set.ordConnected_Icc (fun j _ hj hj1 => hdown j hj.1 hj1.2)
        ⟨le_rfl, hwk⟩ ⟨hwi, hik⟩ hwi
  calc n.choose k
      = (m₁ + m₂).choose k := by rw [hm]
    _ = ∑ ij ∈ antidiagonal k, m₁.choose ij.1 * m₂.choose ij.2 := Nat.add_choose_eq m₁ m₂ k
    _ = ∑ i ∈ range (k + 1), g i := Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => m₁.choose i * m₂.choose j) k
    _ ≤ ∑ _i ∈ range (k + 1), g w :=
          sum_le_sum fun i hi => hle_mode i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    _ = (k + 1) * (m₁.choose w * m₂.choose (k - w)) := by
          rw [sum_const, card_range, smul_eq_mul]

/-- Counting `(u, syn) : U × Y` where `syn` is uniquely pinned down when `good u` holds. -/
private theorem card_filter_prod_unique_syn {ι Y : Type*} [Fintype Y] {U : Finset ι}
    (P : U × Y → Prop) [DecidablePred P] (good : ι → Prop) [DecidablePred good]
    (synOf : ι → Y) (hiff : ∀ (u : U) (syn : Y), P (u, syn) ↔ good u.val ∧ syn = synOf u.val) :
    (univ.filter P).card = (U.filter good).card := by
  refine card_bij (fun x _ => x.1.val) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun u hu => ?_)
  · exact mem_filter.2 ⟨x.1.property, ((hiff x.1 x.2).1 (mem_filter.1 hx).2).1⟩
  · refine Prod.ext (Subtype.ext h) ?_
    rw [((hiff x.1 x.2).1 (mem_filter.1 hx).2).2, ((hiff y.1 y.2).1 (mem_filter.1 hy).2).2, h]
  · obtain ⟨huU, hg⟩ := mem_filter.1 hu
    exact ⟨(⟨u, huU⟩, synOf u), mem_filter.2 ⟨mem_univ _, (hiff _ _).2 ⟨hg, rfl⟩⟩, rfl⟩

/-- Disjoint subset pairs `(a, b)` of weights `(p, q)` (the `1`-entries of `U_n^{p, q}`). -/
def disjointWeightPairs (α : Type*) [Fintype α] [DecidableEq α] (p q : ℕ) :
    Finset (Finset α × Finset α) :=
  ((univ : Finset α).powersetCard p ×ˢ (univ : Finset α).powersetCard q).filter
    fun ab => Disjoint ab.1 ab.2

/-- Membership characterization for `disjointWeightPairs`. -/
theorem mem_disjointWeightPairs {α : Type*} [Fintype α] [DecidableEq α]
    {p q : ℕ} {a b : Finset α} :
    (a, b) ∈ disjointWeightPairs α p q ↔ a.card = p ∧ b.card = q ∧ Disjoint a b := by
  simp only [disjointWeightPairs, mem_filter, mem_product, mem_powersetCard, subset_univ,
    true_and, and_assoc]

/-- Pairwise disjoint subset triples `(X₀, X₁, X₂)` of cardinalities `(k₀, k₁, k₂)`. -/
def disjointWeightTriples (α : Type*) [Fintype α] [DecidableEq α] (k₀ k₁ k₂ : ℕ) :
    Finset (Finset α × Finset α × Finset α) :=
  ((univ : Finset α).powersetCard k₀ ×ˢ
    ((univ : Finset α).powersetCard k₁ ×ˢ (univ : Finset α).powersetCard k₂)).filter
    fun ⟨X₀, X₁, X₂⟩ => Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ Disjoint X₁ X₂

/-- Membership characterization for `disjointWeightTriples`. -/
theorem mem_disjointWeightTriples {α : Type*} [Fintype α] [DecidableEq α]
    {k₀ k₁ k₂ : ℕ} {X₀ X₁ X₂ : Finset α} :
    (X₀, X₁, X₂) ∈ disjointWeightTriples α k₀ k₁ k₂ ↔
      X₀.card = k₀ ∧ X₁.card = k₁ ∧ X₂.card = k₂ ∧
        Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ ∧ Disjoint X₁ X₂ := by
  simp only [disjointWeightTriples, mem_filter, mem_product, mem_powersetCard, subset_univ,
    true_and, and_assoc]

/-- `disjointWeightTriples α k₀ k₁ k₂` is nonempty whenever `k₀ + k₁ + k₂ ≤ |α|`. -/
theorem disjointWeightTriples_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {k₀ k₁ k₂ : ℕ} (hsum : k₀ + k₁ + k₂ ≤ Fintype.card α) :
    (disjointWeightTriples α k₀ k₁ k₂).Nonempty := by
  have h0 : k₀ ≤ (univ : Finset α).card := by
    rw [card_univ]
    omega
  obtain ⟨X₀, -, hX₀⟩ := exists_subset_card_eq h0
  have h1 : k₁ ≤ (univ \ X₀).card := by
    rw [card_univ_sdiff, hX₀]
    omega
  obtain ⟨X₁, hX₁, hX₁c⟩ := exists_subset_card_eq h1
  have hd01 : Disjoint X₀ X₁ := (subset_sdiff.1 hX₁).2.symm
  have h2 : k₂ ≤ (univ \ (X₀ ∪ X₁)).card := by
    rw [card_univ_sdiff, card_union_of_disjoint hd01, hX₀, hX₁c]
    omega
  obtain ⟨X₂, hX₂, hX₂c⟩ := exists_subset_card_eq h2
  rw [subset_sdiff, disjoint_union_right] at hX₂
  exact ⟨_, mem_disjointWeightTriples.2 ⟨hX₀, hX₁c, hX₂c, hd01, hX₂.2.1.symm, hX₂.2.2.symm⟩⟩

/-- Permutation symmetry of [Sergeev2026UniqueDisjointness, §3]: if a family `D` of
configurations and a predicate `good` are invariant under relabelling by permutations, then the
number of configurations that are `good` for a disjoint weight pair does not depend on the pair. -/
private theorem card_filter_eq_of_perm_invariant {α β : Type*} [Fintype α] [DecidableEq α]
    (D : Finset β) (act : Equiv.Perm α → β → β) (hD : ∀ σ, ∀ t ∈ D, act σ t ∈ D)
    (hact : ∀ σ t, act σ.symm (act σ t) = t) (good : β → Finset α → Finset α → Prop)
    [∀ t a b, Decidable (good t a b)]
    (hgood : ∀ σ t a b, good (act σ t) (a.map σ.toEmbedding) (b.map σ.toEmbedding) ↔ good t a b)
    {p q : ℕ} {a₁ b₁ a₂ b₂ : Finset α}
    (hw₁ : (a₁, b₁) ∈ disjointWeightPairs α p q) (hw₂ : (a₂, b₂) ∈ disjointWeightPairs α p q) :
    (D.filter fun t => good t a₁ b₁).card = (D.filter fun t => good t a₂ b₂).card := by
  obtain ⟨ha₁, hb₁, hd₁⟩ := mem_disjointWeightPairs.1 hw₁
  obtain ⟨ha₂, hb₂, hd₂⟩ := mem_disjointWeightPairs.1 hw₂
  obtain ⟨σ, rfl, rfl⟩ :=
    Equiv.Perm.exists_map_disjoint_eq (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm) hd₁ hd₂
  have hinv : ∀ t, act σ (act σ.symm t) = t := fun t => by simpa using hact σ.symm t
  let e : Equiv.Perm β := ⟨act σ, act σ.symm, hact σ, hinv⟩
  refine card_equiv e fun t => ?_
  simp only [mem_filter]
  refine and_congr ⟨hD σ t, fun h => ?_⟩ (hgood σ t a₁ b₁).symm
  simpa only [hact] using hD σ.symm (act σ t) h

/-- Cardinality of `disjointWeightPairs α p q` as `C(|α|, p) * C(|α| - p, q)`. -/
theorem card_disjointWeightPairs {α : Type*} [Fintype α] [DecidableEq α] (p q : ℕ) :
    (disjointWeightPairs α p q).card =
      (Fintype.card α).choose p * (Fintype.card α - p).choose q := by
  let dom := ((univ : Finset α).powersetCard p).sigma fun a => (univ \ a).powersetCard q
  have hcard : dom.card = (Fintype.card α).choose p * (Fintype.card α - p).choose q := by
    rw [card_sigma]
    have hcongr : ∀ a ∈ (univ : Finset α).powersetCard p,
        ((univ \ a).powersetCard q).card = (Fintype.card α - p).choose q := by
      intro a ha
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ a), card_univ,
        (mem_powersetCard.1 ha).2]
    rw [sum_congr rfl hcongr, sum_const, card_powersetCard, card_univ, smul_eq_mul]
  rw [← hcard]
  refine (card_bij (fun x _ => (x.1, x.2)) (fun x hx => ?_)
    (fun x₁ _ x₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
    (fun ⟨a, b⟩ hab => ?_)).symm
  · rw [mem_sigma, mem_powersetCard, mem_powersetCard] at hx
    exact mem_disjointWeightPairs.2 ⟨hx.1.2, hx.2.2, disjoint_sdiff_self_right.mono_right hx.2.1⟩
  · obtain ⟨ha, hb, hd⟩ := mem_disjointWeightPairs.1 hab
    refine ⟨⟨a, b⟩, mem_sigma.2 ⟨mem_powersetCard.2 ⟨subset_univ a, ha⟩,
      mem_powersetCard.2 ⟨subset_sdiff.2 ⟨subset_univ b, hd.symm⟩, hb⟩⟩, rfl⟩

/-- Cardinality of `disjointWeightPairs α p q` as `C(|α|, p + q) * C(p + q, p)`. -/
theorem card_disjointWeightPairs_eq_choose_add {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) :
    (disjointWeightPairs α p q).card =
      (Fintype.card α).choose (p + q) * (p + q).choose p := by
  rw [card_disjointWeightPairs p q]
  have h := Nat.choose_mul (n := Fintype.card α) (k := p + q) (s := p) (by omega)
  simpa only [Nat.add_sub_cancel_left] using h.symm

private theorem disjointWeightPairs_subset_disjointPairs {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) : disjointWeightPairs α p q ⊆ disjointPairs (univ : Finset α) := by
  intro ⟨a, b⟩ hab
  exact mem_disjointPairs.2 ⟨subset_univ a, subset_univ b, (mem_disjointWeightPairs.1 hab).2.2⟩

/-- Total number of disjoint weight-`(p, q)` pairs is at most `3 ^ |α|`. -/
theorem card_disjointWeightPairs_le_three_pow {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) : (disjointWeightPairs α p q).card ≤ 3 ^ Fintype.card α := by
  simpa only [card_disjointPairs, card_univ] using
    card_le_card (disjointWeightPairs_subset_disjointPairs (α := α) p q)

private theorem one_add_log_card_disjointWeightPairs_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : ℕ) :
    1 + Real.log (disjointWeightPairs α p q).card ≤ 2 * (Fintype.card α + 1 : ℝ) := by
  rcases Nat.eq_zero_or_pos (disjointWeightPairs α p q).card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith [(Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ Fintype.card α)]
  · have hle3 : ((disjointWeightPairs α p q).card : ℝ) ≤ (3 : ℝ) ^ Fintype.card α := by
      exact_mod_cast card_disjointWeightPairs_le_three_pow (α := α) p q
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlog_le : Real.log (disjointWeightPairs α p q).card ≤ 2 * Fintype.card α := by
      calc Real.log (disjointWeightPairs α p q).card
          ≤ Real.log ((3 : ℝ) ^ Fintype.card α) :=
              Real.log_le_log (by exact_mod_cast hpos) hle3
        _ = Fintype.card α * Real.log 3 := Real.log_pow 3 (Fintype.card α)
        _ ≤ Fintype.card α * 2 :=
              mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
        _ = 2 * Fintype.card α := by ring
    linarith

private theorem two_pow_half_le_three_div_two_pow (n : ℕ) :
    ((2 ^ (n / 2) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ n :=
  calc ((2 ^ (n / 2) : ℕ) : ℝ) = (2 : ℝ) ^ (n / 2) := by norm_num
    _ ≤ ((3 / 2 : ℝ) ^ 2) ^ (n / 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3 / 2 : ℝ) ^ (2 * (n / 2)) := (pow_mul _ _ _).symm
    _ ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 2)

/-- Converts a natural-number bound `W * S ≤ 2 (n + 1) ^ 2 * 2 ^ ⌊n / 2⌋ * M` into the real
`8 (n + 1) ^ 5 (3 / 2) ^ n` covering bound. -/
theorem two_mul_div_le_eight_mul_pow_five {n W S M : ℕ} (hM0 : 0 < M)
    (hW_le : W * S ≤ 2 * (n + 1) ^ 2 * 2 ^ (n / 2) * M) :
    2 * (n + 1 : ℝ) * W * S / M ≤ 8 * (n + 1 : ℝ) ^ 5 * (3 / 2 : ℝ) ^ n := by
  have h2 := two_pow_half_le_three_div_two_pow n
  have hW_real : (W : ℝ) * S ≤ 2 * (n + 1 : ℝ) ^ 2 * ((2 ^ (n / 2) : ℕ) : ℝ) * M := by
    exact_mod_cast hW_le
  have h1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_le_iff₀ (by exact_mod_cast hM0)]
  calc 2 * (n + 1 : ℝ) * W * S = 2 * (n + 1) * (W * S) := by ring
    _ ≤ 2 * (n + 1) * (2 * (n + 1 : ℝ) ^ 2 * ((2 ^ (n / 2) : ℕ) : ℝ) * M) := by gcongr
    _ = 4 * (n + 1) ^ 3 * ((2 ^ (n / 2) : ℕ) : ℝ) * M := by ring
    _ ≤ 8 * (n + 1) ^ 5 * (3 / 2 : ℝ) ^ n * M := by gcongr <;> norm_num

private theorem mul_le_sum_card_filter_of_card_filter_eq {S β γ : Type*} [Fintype S]
    (W : Finset β) (D : Finset γ) (hitS : S → β → Prop) (hitD : γ → β → Prop)
    [DecidableRel hitS] [DecidableRel hitD] {Cprod : ℕ}
    (hhit : ∀ w ∈ W, (univ.filter (hitS · w)).card = (D.filter (hitD · w)).card)
    (hper : ∀ d ∈ D, Cprod ≤ (W.filter (hitD d ·)).card) :
    D.card * Cprod ≤ ∑ s : S, (W.filter (hitS s ·)).card := by
  have hswap : ∑ s : S, (W.filter (hitS s ·)).card = ∑ d ∈ D, (W.filter (hitD d ·)).card := by
    calc ∑ s : S, (W.filter (hitS s ·)).card
        = ∑ w ∈ W, (univ.filter (hitS · w)).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hitS
      _ = ∑ w ∈ W, (D.filter (hitD · w)).card := sum_congr rfl fun w hw => hhit w hw
      _ = ∑ d ∈ D, (W.filter (hitD d ·)).card :=
          (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow hitD).symm
  rw [hswap]
  simpa only [Nat.nsmul_eq_mul] using D.card_nsmul_le_sum _ Cprod hper

/-- Shared bridge from Lovász–Stein on `disjointWeightPairs α p q` to `coverNumber` on
`(weightSlice α p, weightSlice α q)`. -/
private theorem exists_coverNumber_weightSlice_le_of_const_hit {α S : Type*} [Fintype α]
    [DecidableEq α] [Fintype S] [Nonempty S] {p q : ℕ} (hpq : p + q ≤ Fintype.card α)
    (row col : S → Finset (Finset α))
    (hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1)
    (hconst : ∀ w₁ ∈ disjointWeightPairs α p q, ∀ w₂ ∈ disjointWeightPairs α p q,
      (univ.filter fun s : S => w₁.1 ∈ row s ∧ w₁.2 ∈ col s).card =
        (univ.filter fun s : S => w₂.1 ∈ row s ∧ w₂.2 ∈ col s).card)
    {M : ℕ} (hM0 : 0 < M)
    (hM : M ≤ ∑ s : S, ((disjointWeightPairs α p q).filter
      fun w => w.1 ∈ row s ∧ w.2 ∈ col s).card) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤
          2 * (Fintype.card α + 1 : ℝ) * (disjointWeightPairs α p q).card * Fintype.card S / M := by
  let W := disjointWeightPairs α p q
  have hWpos : 0 < W.card := by
    rw [card_disjointWeightPairs p q]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hWne : W.Nonempty := card_pos.1 hWpos
  let hit : S → Finset α × Finset α → Prop := fun s w => w.1 ∈ row s ∧ w.2 ∈ col s
  have hMreal : (M : ℝ) ≤ ∑ s : S, ((W.filter (hit s ·)).card : ℝ) := by exact_mod_cast hM
  obtain ⟨G, hGcov, hGcard⟩ := Cslib.exists_cover_card_le_of_const_hit hWne hit hconst
    (by exact_mod_cast hM0) hMreal
  have hisCov : IsCover true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q)
      (fun s : G => ((row s.val : Set (Finset α)), (col s.val : Set (Finset α)))) := by
    refine ⟨fun s a _ ha b _ hb => ?_, fun a ha b hb hnd => ?_⟩
    · simp only [uniqueDisjointnessRel, ↓reduceIte]
      exact hmono s.val a ha b hb
    · simp only [Bool.not_true, uniqueDisjointnessRel, Bool.false_eq_true, ↓reduceIte,
        not_not] at hnd
      obtain ⟨s, hsG, hhit⟩ := hGcov (a, b) (mem_disjointWeightPairs.2 ⟨ha, hb, hnd⟩)
      exact ⟨⟨s, hsG⟩, hhit.1, hhit.2⟩
  refine ⟨G.card, hisCov.coverNumber_le.trans_eq (by rw [Fintype.card_coe]), ?_⟩
  refine hGcard.trans ?_
  have hlog := one_add_log_card_disjointWeightPairs_le (α := α) p q
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))
    (Nat.cast_nonneg M)

/-- A union `s ∪ t` with `s ⊆ u` and `t` disjoint from `u` meets `u` exactly in `s`. -/
theorem union_inter_eq_left_of_disjoint {α : Type*} [DecidableEq α] {s t u : Finset α}
    (hs : s ⊆ u) (ht : Disjoint t u) : (s ∪ t) ∩ u = s := by
  rw [union_inter_distrib_right, inter_eq_left.2 hs, disjoint_iff_inter_eq_empty.1 ht, union_empty]

/-- If `s ⊆ u` and `t` is disjoint from `u`, then `u \ ((u \ s) ∪ t) = s`. -/
theorem sdiff_sdiff_union_of_disjoint {α : Type*} [DecidableEq α] {u s t : Finset α}
    (hs : s ⊆ u) (ht : Disjoint u t) : u \ ((u \ s) ∪ t) = s := by
  rw [sdiff_union_distrib, sdiff_sdiff_right_self, inter_eq_right.2 hs,
    sdiff_eq_self_of_disjoint ht, inter_eq_left.2 hs]

/-- The rectangle families of [Sergeev2026UniqueDisjointness, §3] are indexed by `(t, y) ∈ D × Y`:
a configuration `t` of disjoint blocks and a label `y` (a code syndrome, or nothing). If a disjoint
weight pair `(a, b)` hits `(t, y)` exactly when `good t a b` holds and `y = synOf t a b`, the
configurations and `good` are invariant under relabelling `α`, and every configuration is good for
at least `C > 0` pairs, then every pair is hit equally often and Lovász–Stein covers
`U_n^{p, q}` by at most `2 (n + 1) |W| |Y| / C` rectangles. -/
theorem exists_coverNumber_weightSlice_le_of_perm_invariant {α ι Y : Type*} [Fintype α]
    [DecidableEq α] [Fintype Y] [Nonempty Y] {p q : ℕ} (hpq : p + q ≤ Fintype.card α)
    (D : Finset ι) (hD0 : D.Nonempty) (act : Equiv.Perm α → ι → ι)
    (hD : ∀ σ, ∀ t ∈ D, act σ t ∈ D) (hact : ∀ σ t, act σ.symm (act σ t) = t)
    (good : ι → Finset α → Finset α → Prop) [∀ t a b, Decidable (good t a b)]
    (hgood : ∀ σ t a b, good (act σ t) (a.map σ.toEmbedding) (b.map σ.toEmbedding) ↔ good t a b)
    (row col : D × Y → Finset (Finset α))
    (hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1)
    (synOf : ι → Finset α → Finset α → Y)
    (hhit : ∀ (t : D) (y : Y) (a b : Finset α), (a, b) ∈ disjointWeightPairs α p q →
      (a ∈ row (t, y) ∧ b ∈ col (t, y) ↔ good t a b ∧ y = synOf t a b))
    {C : ℕ} (hC : 0 < C)
    (hper : ∀ t ∈ D, C ≤ ((disjointWeightPairs α p q).filter fun w => good t w.1 w.2).card) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤
          2 * (Fintype.card α + 1 : ℝ) * (disjointWeightPairs α p q).card * Fintype.card Y / C := by
  have := hD0.coe_sort
  have hhit_card : ∀ w ∈ disjointWeightPairs α p q,
      (univ.filter fun s : D × Y => w.1 ∈ row s ∧ w.2 ∈ col s).card =
        (D.filter fun t => good t w.1 w.2).card := fun w hw =>
    card_filter_prod_unique_syn _ _ (fun t => synOf t w.1 w.2) fun t y => hhit t y w.1 w.2 hw
  obtain ⟨r, hcov, hr⟩ := exists_coverNumber_weightSlice_le_of_const_hit hpq row col hmono
    (fun w₁ hw₁ w₂ hw₂ => by
      rw [hhit_card w₁ hw₁, hhit_card w₂ hw₂]
      exact card_filter_eq_of_perm_invariant D act hD hact good hgood hw₁ hw₂)
    (Nat.mul_pos hD0.card_pos hC)
    (mul_le_sum_card_filter_of_card_filter_eq (disjointWeightPairs α p q) D
      (fun s w => w.1 ∈ row s ∧ w.2 ∈ col s) (fun t w => good t w.1 w.2) hhit_card hper)
  refine ⟨r, hcov, hr.trans_eq ?_⟩
  have hD0' : (D.card : ℝ) ≠ 0 := by exact_mod_cast hD0.card_pos.ne'
  rw [Fintype.card_prod, Fintype.card_coe]
  push_cast
  field_simp

/-- Specialization of `exists_coverNumber_weightSlice_le_of_perm_invariant` to configurations
`D = (univ : Finset α).powersetCard m₁` acted upon by `Finset.map`. -/
theorem exists_coverNumber_weightSlice_le_of_powersetCard {α Y : Type*} [Fintype α]
    [DecidableEq α] [Fintype Y] [Nonempty Y] {p q m₁ : ℕ} (hpq : p + q ≤ Fintype.card α)
    (hm₁n : m₁ ≤ Fintype.card α)
    (good : Finset α → Finset α → Finset α → Prop) [∀ t a b, Decidable (good t a b)]
    (hgood : ∀ (σ : Equiv.Perm α) X a b,
      good (X.map σ.toEmbedding) (a.map σ.toEmbedding) (b.map σ.toEmbedding) ↔ good X a b)
    (row col : ((univ : Finset α).powersetCard m₁) × Y → Finset (Finset α))
    (hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1)
    (synOf : Finset α → Finset α → Finset α → Y)
    (hhit : ∀ (X : (univ : Finset α).powersetCard m₁) (y : Y) (a b : Finset α),
      (a, b) ∈ disjointWeightPairs α p q →
        (a ∈ row (X, y) ∧ b ∈ col (X, y) ↔ good X a b ∧ y = synOf X a b))
    {C : ℕ} (hC : 0 < C)
    (hper : ∀ X ∈ (univ : Finset α).powersetCard m₁,
      C ≤ ((disjointWeightPairs α p q).filter fun w => good X w.1 w.2).card) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤
          2 * (Fintype.card α + 1 : ℝ) * (disjointWeightPairs α p q).card * Fintype.card Y / C :=
  exists_coverNumber_weightSlice_le_of_perm_invariant hpq ((univ : Finset α).powersetCard m₁)
    (powersetCard_nonempty.2 (by rwa [card_univ]))
    (fun σ X => X.map σ.toEmbedding)
    (fun _ _ hX => by simpa only [mem_powersetCard, subset_univ, true_and, card_map] using hX)
    (fun _ _ => by simp [map_map])
    good hgood row col hmono synOf hhit hC hper

/-- Specialization of `exists_coverNumber_weightSlice_le_of_perm_invariant` to pairwise disjoint
subset triples `disjointWeightTriples α k₀ k₁ k₂` acted upon componentwise by `Finset.map`. -/
theorem exists_coverNumber_weightSlice_le_of_disjointTriples {α Y : Type*} [Fintype α]
    [DecidableEq α] [Fintype Y] [Nonempty Y] {p q k₀ k₁ k₂ : ℕ}
    (hpq : p + q ≤ Fintype.card α) (hsum : k₀ + k₁ + k₂ ≤ Fintype.card α)
    (good : Finset α × Finset α × Finset α → Finset α → Finset α → Prop)
    [∀ t a b, Decidable (good t a b)]
    (hgood : ∀ (σ : Equiv.Perm α) (X₀ X₁ X₂ a b : Finset α),
      good (X₀.map σ.toEmbedding, X₁.map σ.toEmbedding, X₂.map σ.toEmbedding)
        (a.map σ.toEmbedding) (b.map σ.toEmbedding) ↔ good (X₀, X₁, X₂) a b)
    (row col : (disjointWeightTriples α k₀ k₁ k₂) × Y → Finset (Finset α))
    (hmono : ∀ s, ∀ a ∈ row s, ∀ b ∈ col s, (a ∩ b).card ≠ 1)
    (synOf : Finset α × Finset α × Finset α → Finset α → Finset α → Y)
    (hhit : ∀ (t : disjointWeightTriples α k₀ k₁ k₂) (y : Y) (a b : Finset α),
      (a, b) ∈ disjointWeightPairs α p q →
        (a ∈ row (t, y) ∧ b ∈ col (t, y) ↔ good t a b ∧ y = synOf t a b))
    {C : ℕ} (hC : 0 < C)
    (hper : ∀ t ∈ disjointWeightTriples α k₀ k₁ k₂,
      C ≤ ((disjointWeightPairs α p q).filter fun w => good t w.1 w.2).card) :
    ∃ r : ℕ,
      coverNumber true (uniqueDisjointnessRel α) (weightSlice α p) (weightSlice α q) ≤ r ∧
        (r : ℝ) ≤
          2 * (Fintype.card α + 1 : ℝ) * (disjointWeightPairs α p q).card * Fintype.card Y / C :=
  exists_coverNumber_weightSlice_le_of_perm_invariant hpq (disjointWeightTriples α k₀ k₁ k₂)
    (disjointWeightTriples_nonempty hsum)
    (fun σ ⟨X₀, X₁, X₂⟩ => (X₀.map σ.toEmbedding, X₁.map σ.toEmbedding, X₂.map σ.toEmbedding))
    (fun _ ⟨_, _, _⟩ ht => by
      simpa only [disjointWeightTriples, mem_filter, mem_product, mem_powersetCard, subset_univ,
        true_and, card_map, disjoint_map] using ht)
    (fun _ ⟨_, _, _⟩ => by simp [map_map])
    good (fun σ ⟨X₀, X₁, X₂⟩ a b => hgood σ X₀ X₁ X₂ a b) row col hmono synOf hhit hC hper

end CoverBridge

end Nondeterministic

end Cslib.Communication
