/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity

/-!
# Indexed Core-and-Disjoint-Petals Sunflower Decomposition

Given a finite index set `I₀ : Finset ι`, an indexed family of finite sets `A : ι → Finset α`
with `∀ i ∈ I₀, (A i).card ≤ c`, and a threshold schedule `m : Fin (c + 1) → ℕ` with
`m 0 ≤ I₀.card`, we extract a core `S : Finset α` of size `ℓ ≤ c` and a subset `I ⊆ I₀` whose
members all contain `S`, yielding a dichotomy:

* **Full-core branch (`ℓ = c`):** `I.card = m (Fin.last c)` and `A i = S` for every `i ∈ I`.
* **Disjoint-petals branch (`ℓ < c`):** the petals `A i \ S` for `i ∈ I` are pairwise disjoint,
  there is an enclosing witness `J ⊆ I₀` with `I ⊆ J`, `J.card = m ⟨ℓ, _⟩`, and
  `∀ i ∈ J, S ⊆ A i`, and `I` satisfies the sharp greedy lower bound
  `m ⟨ℓ, _⟩ ≤ ((c - ℓ) * (m ⟨ℓ + 1, _⟩ - 1) + 1) * I.card`.

This generalizes Claim 6 (p. 16) and Lemma 2 (p. 17) of Alon, Dinur, and Venkitasubramaniam
[AlonDinurVenkitasubramaniam2026], where `I₀` indexes fixed inputs to a `c`-call non-adaptive
construction and `A i` is the set of oracle queries generated on input `i`.

Two minor presentation typos in the preprint statement of Lemma 2 (p. 17) are faithfully corrected
here:
1. The preprint writes `(c - ℓ(k) + 1) * m_{ℓ(k)+1}` in the statement of Lemma 2 and
   `(c - t) * m_t` (with `t = ℓ(k) + 1`) in its proof; Claim 6 (p. 16) actually yields the sharp
   denominator `(c - ℓ(k)) * (m_{ℓ(k)+1} - 1) + 1 ≤ (c - ℓ(k)) * m_{ℓ(k)+1} ≤
   (c - ℓ(k) + 1) * m_{ℓ(k)+1}` (and even `(c - ℓ(k)) * (m_{ℓ(k)+1} - 2) + 1` because an index
   accounts for one of the `< p` occurrences of its own outside elements). Both the sharp bound
   and the relaxed `(c - ℓ) * m_{ℓ+1}` and `(c - ℓ + 1) * m_{ℓ+1}` corollaries are provided.
2. The disjointness display in Lemma 2 item 2 omits `\ S` (the common core), which is explicit
   in Claim 6 (p. 16); here pairwise disjointness is stated accurately for the petals `A i \ S`.

## Main definitions

* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.IndexedSunflowerDecomposition`: packaged
  core `core`, core size `coreSize ≤ c`, index subset `indices ⊆ I₀`, and full-core /
  disjoint-petals dichotomy.

## Main results

* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_independent_of_card_filter_le`:
  bounded-degree greedy independent set bound `I₀.card ≤ (d + 1) * I'.card`.
* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_disjointPetals_of_freq_lt_sharp`,
  `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_disjointPetals_of_freq_lt`:
  generalized Claim 6 extracting a large subset with pairwise disjoint petals outside a common
  core `S`.
* `Cslib.Combinatorics.Sunflower.IndexedDecomposition.exists_indexedSunflowerDecomposition`:
  generalized Lemma 2 constructing an `IndexedSunflowerDecomposition` for any schedule `m`.
* `exists_indexedSunflowerDecomposition_exactCard`,
  `exists_indexedSunflowerDecomposition_exactCard_add_one`:
  exact-cardinality subset selections matching the floor formulas.
* `IndexedSunflowerDecomposition.le_card_indices_of_schedule`,
  `min_card_ge_of_schedule`:
  uniform lower bound `ν ≤ D.indices.card` (and `ν ≤ min_k |(D k).indices|`) from a schedule
  ratio condition.

## References

* [B. Alon, I. Dinur, M. Venkitasubramaniam, *Lower Bounds on Black-Box Constructions of
  Pseudorandom Functions*, Section 4, Claim 6 (p. 16) and Lemma 2
  (p. 17)][AlonDinurVenkitasubramaniam2026]
-/

@[expose] public section

namespace Cslib.Combinatorics.Sunflower.IndexedDecomposition

open Finset

section GreedyIndependentSet

variable {ι : Type*}

/-- **Bounded-degree greedy independent set.** Given an irreflexive, symmetric relation `adj` on
`I₀ : Finset ι` such that every `i ∈ I₀` has at most `d` neighbors in `I₀`, there exists a
pairwise non-adjacent subset `I' ⊆ I₀` with `I₀.card ≤ (d + 1) * I'.card`. -/
theorem exists_independent_of_card_filter_le {adj : ι → ι → Prop} [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    {I₀ : Finset ι} {d : ℕ} (hdeg : ∀ i ∈ I₀, (I₀.filter (adj i)).card ≤ d) :
    ∃ I' ⊆ I₀, I₀.card ≤ (d + 1) * I'.card ∧ ∀ i ∈ I', ∀ j ∈ I', ¬ adj i j := by
  classical
  induction hcard : I₀.card using Nat.strong_induction_on generalizing I₀ with
  | ind n ih =>
    rcases I₀.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, subset_refl _, by simp [← hcard], by simp⟩
    · set N := I₀.filter (adj v)
      set I₁ := (I₀.erase v) \ N
      have hI₁_sub : I₁ ⊆ I₀ := sdiff_subset.trans (erase_subset v I₀)
      have hv_not_mem : v ∉ I₁ := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
      have hI₁_lt : I₁.card < n := by
        rw [← hcard]
        exact card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨hI₁_sub, fun heq => hv_not_mem (heq ▸ hv)⟩)
      have hdeg₁ : ∀ i ∈ I₁, (I₁.filter (adj i)).card ≤ d := fun i hi =>
        (card_le_card (filter_subset_filter _ hI₁_sub)).trans (hdeg i (hI₁_sub hi))
      obtain ⟨I₁', hI₁'_sub, hI₁'_card, hI₁'_indep⟩ := ih I₁.card hI₁_lt hdeg₁ rfl
      have hv_not_mem' : v ∉ I₁' := fun h => hv_not_mem (hI₁'_sub h)
      refine ⟨insert v I₁', insert_subset hv (hI₁'_sub.trans hI₁_sub), ?_, ?_⟩
      · have hcover : I₀ ⊆ I₁ ∪ insert v N := by
          intro x hx
          by_cases hxv : x = v
          · exact mem_union_right _ (hxv ▸ mem_insert_self v N)
          · by_cases hxN : x ∈ N
            · exact mem_union_right _ (mem_insert_of_mem hxN)
            · exact mem_union_left _ (mem_sdiff.2 ⟨mem_erase.2 ⟨hxv, hx⟩, hxN⟩)
        have hI₀_le : I₀.card ≤ I₁.card + (d + 1) :=
          calc I₀.card ≤ (I₁ ∪ insert v N).card := card_le_card hcover
            _ ≤ I₁.card + (insert v N).card := card_union_le I₁ (insert v N)
            _ ≤ I₁.card + (N.card + 1) := Nat.add_le_add_left (card_insert_le v N) _
            _ ≤ I₁.card + (d + 1) := Nat.add_le_add_left (Nat.add_le_add_right (hdeg v hv) 1) _
        rw [← hcard]
        calc I₀.card ≤ I₁.card + (d + 1) := hI₀_le
          _ ≤ (d + 1) * I₁'.card + (d + 1) := Nat.add_le_add_right hI₁'_card (d + 1)
          _ = (d + 1) * (insert v I₁').card := by
            rw [card_insert_of_notMem hv_not_mem', mul_add, mul_one]
      · intro x hx y hy
        rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
        · exact hirr _
        · have hyN : y ∉ N := (mem_sdiff.1 (hI₁'_sub hy')).2
          exact fun hadj => hyN (mem_filter.2 ⟨hI₁_sub (hI₁'_sub hy'), hadj⟩)
        · have hxN : x ∉ N := (mem_sdiff.1 (hI₁'_sub hx')).2
          exact fun hadj => hxN (mem_filter.2 ⟨hI₁_sub (hI₁'_sub hx'), hsym x y hadj⟩)
        · exact hI₁'_indep x hx' y hy'

/-- Real-valued division form of `exists_independent_of_card_filter_le`:
`(I₀.card : ℝ) / (d + 1) ≤ I'.card`. -/
theorem exists_independent_of_card_filter_le_real {adj : ι → ι → Prop} [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    {I₀ : Finset ι} {d : ℕ} (hdeg : ∀ i ∈ I₀, (I₀.filter (adj i)).card ≤ d) :
    ∃ I' ⊆ I₀, (I₀.card : ℝ) / ((d : ℝ) + 1) ≤ (I'.card : ℝ) ∧
      ∀ i ∈ I', ∀ j ∈ I', ¬ adj i j := by
  obtain ⟨I', hsub, hcard, hindep⟩ := exists_independent_of_card_filter_le hirr hsym hdeg
  refine ⟨I', hsub, ?_, hindep⟩
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have hcast : (I₀.card : ℝ) ≤ (((d + 1) * I'.card : ℕ) : ℝ) := by exact_mod_cast hcard
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using hcast

end GreedyIndependentSet

section DisjointPetals

variable {ι α : Type*} [DecidableEq α]

/-- An element `a` occurs in strictly fewer than `p` sets `A i` (`i ∈ I₀`) if and only if no
size-`p` subset `I ⊆ I₀` has `a ∈ A i` for all `i ∈ I`. -/
theorem card_filter_lt_iff_not_exists_subset (I₀ : Finset ι) (A : ι → Finset α) (a : α) (p : ℕ) :
    (I₀.filter (fun i => a ∈ A i)).card < p ↔
      ¬ ∃ I ⊆ I₀, I.card = p ∧ ∀ i ∈ I, a ∈ A i := by
  constructor
  · rintro hlt ⟨I, hIsub, hIcard, hIa⟩
    have hsub : I ⊆ I₀.filter (fun i => a ∈ A i) := fun i hi =>
      mem_filter.2 ⟨hIsub hi, hIa i hi⟩
    have hle := card_le_card hsub
    omega
  · intro hno
    by_contra hge
    have hp : p ≤ (I₀.filter (fun i => a ∈ A i)).card := Nat.le_of_not_lt hge
    obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hp
    exact hno ⟨I, hIsub.trans (filter_subset _ _), hIcard, fun i hi => (mem_filter.1 (hIsub hi)).2⟩

/-- **Sharp Claim 6 generalization.** If every `i ∈ I₀` satisfies `S ⊆ A i` and `(A i).card ≤ c`
where `S.card = t`, and every `a ∉ S` appears in strictly fewer than `p` sets `A i`, then
there exists `I' ⊆ I₀` with pairwise disjoint petals `A i \ S` and
`I₀.card ≤ ((c - t) * (p - 2) + 1) * I'.card`.

Because each `i ∈ I₀` accounts for one of the `< p` occurrences of any `a ∈ A i \ S`, each vertex
of the petal-overlap graph has degree at most `(c - t) * (p - 2)`. -/
theorem exists_disjointPetals_of_freq_lt_sharp {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      I₀.card ≤ ((c - t) * (p - 2) + 1) * I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  classical
  let adj : ι → ι → Prop := fun i j => i ≠ j ∧ ¬ Disjoint (A i \ S) (A j \ S)
  have hirr : ∀ i, ¬ adj i i := fun _ h => h.1 rfl
  have hsym : ∀ i j, adj i j → adj j i := fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩
  have hdeg : ∀ i ∈ I₀, (I₀.filter (adj i)).card ≤ (c - t) * (p - 2) := by
    intro i hi
    have hsub : I₀.filter (adj i) ⊆
        (A i \ S).biUnion (fun a => (I₀.erase i).filter (fun j => a ∈ A j)) := by
      intro j hj
      obtain ⟨hjI₀, hij, hndisj⟩ := mem_filter.1 hj
      rw [not_disjoint_iff] at hndisj
      obtain ⟨a, ha₁, ha₂⟩ := hndisj
      exact mem_biUnion.2 ⟨a, ha₁, mem_filter.2 ⟨mem_erase.2 ⟨hij.symm, hjI₀⟩, (mem_sdiff.1 ha₂).1⟩⟩
    have hfiber : ∀ a ∈ A i \ S, ((I₀.erase i).filter (fun j => a ∈ A j)).card ≤ p - 2 := by
      intro a ha
      have haAi : a ∈ A i := (mem_sdiff.1 ha).1
      have haS : a ∉ S := (mem_sdiff.1 ha).2
      have hmem : i ∈ I₀.filter (fun j => a ∈ A j) := mem_filter.2 ⟨hi, haAi⟩
      have herase : (I₀.erase i).filter (fun j => a ∈ A j) =
          (I₀.filter (fun j => a ∈ A j)).erase i := by
        ext j
        simp only [mem_filter, mem_erase]
        tauto
      have hcard_lt := hfreq a haS
      rw [herase, card_erase_of_mem hmem]
      have hpos : 0 < (I₀.filter (fun j => a ∈ A j)).card := card_pos.2 ⟨i, hmem⟩
      omega
    have hpetal : (A i \ S).card ≤ c - t := by
      rw [card_sdiff_of_subset (hS_sub i hi), hS_card]
      exact Nat.sub_le_sub_right (hA_card i hi) t
    calc (I₀.filter (adj i)).card
        ≤ ((A i \ S).biUnion (fun a => (I₀.erase i).filter (fun j => a ∈ A j))).card :=
          card_le_card hsub
      _ ≤ ∑ a ∈ A i \ S, ((I₀.erase i).filter (fun j => a ∈ A j)).card := card_biUnion_le
      _ ≤ ∑ _a ∈ A i \ S, (p - 2) := sum_le_sum hfiber
      _ = (A i \ S).card * (p - 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ (c - t) * (p - 2) := Nat.mul_le_mul_right _ hpetal
  obtain ⟨I', hI'_sub, hI'_card, hI'_indep⟩ := exists_independent_of_card_filter_le hirr hsym hdeg
  refine ⟨I', hI'_sub, hI'_card, fun i hi j hj hij => ?_⟩
  by_contra hndisj
  exact hI'_indep i hi j hj ⟨hij, hndisj⟩

/-- **Generalized Claim 6 (`arXiv:2608.14501v1`, p. 16).** Under the same hypotheses as
`exists_disjointPetals_of_freq_lt_sharp`, there exists `I' ⊆ I₀` with pairwise disjoint petals
`A i \ S` and `I₀.card ≤ ((c - t) * (p - 1) + 1) * I'.card`. -/
theorem exists_disjointPetals_of_freq_lt {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      I₀.card ≤ ((c - t) * (p - 1) + 1) * I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  obtain ⟨I', hsub, hcard, hdisj⟩ :=
    exists_disjointPetals_of_freq_lt_sharp hS_card hS_sub hA_card hfreq
  refine ⟨I', hsub, hcard.trans ?_, hdisj⟩
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)

/-- Multiplicative corollary of Claim 6 for `t < c` and `1 ≤ p`:
`I₀.card ≤ (c - t) * p * I'.card`. -/
theorem exists_disjointPetals_of_freq_lt_mul {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t) (htc : t < c) (hp : 1 ≤ p)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      I₀.card ≤ (c - t) * p * I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  obtain ⟨I', hsub, hcard, hdisj⟩ :=
    exists_disjointPetals_of_freq_lt hS_card hS_sub hA_card hfreq
  have hfactor : (c - t) * (p - 1) + 1 ≤ (c - t) * p := by
    have hmul : (c - t) * (p - 1) + (c - t) = (c - t) * p := by
      rw [← mul_add_one, Nat.sub_add_cancel hp]
    omega
  exact ⟨I', hsub, hcard.trans (Nat.mul_le_mul_right _ hfactor), hdisj⟩

/-- Relaxed multiplicative corollary of Claim 6 matching the `(c - t + 1) * p` denominator:
`I₀.card ≤ (c - t + 1) * p * I'.card`. -/
theorem exists_disjointPetals_of_freq_lt_add_one_mul {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t) (hp : 1 ≤ p)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      I₀.card ≤ (c - t + 1) * p * I'.card ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  obtain ⟨I', hsub, hcard, hdisj⟩ :=
    exists_disjointPetals_of_freq_lt hS_card hS_sub hA_card hfreq
  have hfactor : (c - t) * (p - 1) + 1 ≤ (c - t + 1) * p := by
    calc (c - t) * (p - 1) + 1
        ≤ (c - t) * p + p := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le p 1)) hp
      _ = (c - t + 1) * p := by rw [add_mul, one_mul]
  exact ⟨I', hsub, hcard.trans (Nat.mul_le_mul_right _ hfactor), hdisj⟩

/-- Real-valued division form of Claim 6 with denominator `(c - t) * (p - 1) + 1`. -/
theorem exists_disjointPetals_of_freq_lt_real {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      (I₀.card : ℝ) / (((c - t) * (p - 1) + 1 : ℕ) : ℝ) ≤ (I'.card : ℝ) ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  obtain ⟨I', hsub, hcard, hdisj⟩ :=
    exists_disjointPetals_of_freq_lt hS_card hS_sub hA_card hfreq
  refine ⟨I', hsub, ?_, hdisj⟩
  have hpos : (0 : ℝ) < (((c - t) * (p - 1) + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hcast : (I₀.card : ℝ) ≤ ((((c - t) * (p - 1) + 1) * I'.card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  simpa only [Nat.cast_mul, mul_comm] using hcast

/-- Real-valued division form of Claim 6 with denominator `(c - t) * p`. -/
theorem exists_disjointPetals_of_freq_lt_mul_real {I₀ : Finset ι} {A : ι → Finset α}
    {S : Finset α} {c t p : ℕ}
    (hS_card : S.card = t) (htc : t < c) (hp : 1 ≤ p)
    (hS_sub : ∀ i ∈ I₀, S ⊆ A i) (hA_card : ∀ i ∈ I₀, (A i).card ≤ c)
    (hfreq : ∀ a, a ∉ S → (I₀.filter (fun i => a ∈ A i)).card < p) :
    ∃ I' ⊆ I₀,
      (I₀.card : ℝ) / (((c - t) * p : ℕ) : ℝ) ≤ (I'.card : ℝ) ∧
      ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (A i \ S) (A j \ S) := by
  obtain ⟨I', hsub, hcard, hdisj⟩ :=
    exists_disjointPetals_of_freq_lt_mul hS_card htc hp hS_sub hA_card hfreq
  refine ⟨I', hsub, ?_, hdisj⟩
  have hpos_nat : 0 < (c - t) * p := Nat.mul_pos (Nat.sub_pos_of_lt htc) hp
  have hpos : (0 : ℝ) < (((c - t) * p : ℕ) : ℝ) := by exact_mod_cast hpos_nat
  rw [div_le_iff₀ hpos]
  have hcast : (I₀.card : ℝ) ≤ (((c - t) * p * I'.card : ℕ) : ℝ) := by exact_mod_cast hcard
  simpa only [Nat.cast_mul, mul_comm] using hcast

end DisjointPetals

section Decomposition

variable {ι α : Type*} [DecidableEq α]

/-- An indexed core-and-disjoint-petals decomposition of `A : ι → Finset α` on `I₀` relative to
a cardinality bound `c` and threshold schedule `m : Fin (c + 1) → ℕ`.

This packages the output of Lemma 2 of Alon–Dinur–Venkitasubramaniam
(`arXiv:2608.14501v1`, p. 17) with the sharp Claim 6 denominator
`(c - coreSize) * (m ⟨coreSize + 1, _⟩ - 1) + 1` and explicit petal disjointness `A i \ core`. -/
structure IndexedSunflowerDecomposition (c : ℕ) (I₀ : Finset ι) (A : ι → Finset α)
    (m : Fin (c + 1) → ℕ) where
  /-- Number of common core elements `ℓ ≤ c`. -/
  coreSize : ℕ
  /-- The core size is at most `c`. -/
  coreSize_le : coreSize ≤ c
  /-- Common core `S` contained in every `A i` for `i ∈ indices`. -/
  core : Finset α
  /-- The core has exact cardinality `coreSize`. -/
  core_card : core.card = coreSize
  /-- Selected index subset `I ⊆ I₀`. -/
  indices : Finset ι
  /-- Selected indices lie inside `I₀`. -/
  indices_subset : indices ⊆ I₀
  /-- Every selected index contains the entire core. -/
  core_subset : ∀ i ∈ indices, core ⊆ A i
  /-- Full-core (`coreSize = c`) vs. disjoint-petals (`coreSize < c`) dichotomy. -/
  dichotomy :
    (coreSize = c ∧ indices.card = m (Fin.last c) ∧ ∀ i ∈ indices, A i = core) ∨
    (∃ hlt : coreSize < c,
      (∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → Disjoint (A i \ core) (A j \ core)) ∧
      (∃ J ⊆ I₀, indices ⊆ J ∧ J.card = m ⟨coreSize, by omega⟩ ∧ ∀ i ∈ J, core ⊆ A i) ∧
      m ⟨coreSize, by omega⟩ ≤
        ((c - coreSize) * (m ⟨coreSize + 1, by omega⟩ - 1) + 1) * indices.card)

/-- The cardinality of the core equals `coreSize`. -/
@[simp]
theorem IndexedSunflowerDecomposition.card_core {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α}
    {m : Fin (c + 1) → ℕ} (D : IndexedSunflowerDecomposition c I₀ A m) :
    D.core.card = D.coreSize :=
  D.core_card

attribute [scoped grind =] IndexedSunflowerDecomposition.card_core

/-- Upper bound `D.coreSize ≤ c` exposed to `grind`. -/
theorem IndexedSunflowerDecomposition.coreSize_le_bound {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α}
    {m : Fin (c + 1) → ℕ} (D : IndexedSunflowerDecomposition c I₀ A m) : D.coreSize ≤ c :=
  D.coreSize_le

scoped grind_pattern IndexedSunflowerDecomposition.coreSize_le_bound => D.coreSize

namespace IndexedSunflowerDecomposition

variable {c : ℕ} {I₀ : Finset ι} {A : ι → Finset α} {m : Fin (c + 1) → ℕ}

/-- In the full-core branch (`D.coreSize = c`), `D.indices.card = m (Fin.last c)`. -/
theorem card_indices_eq_of_coreSize_eq (D : IndexedSunflowerDecomposition c I₀ A m)
    (heq : D.coreSize = c) : D.indices.card = m (Fin.last c) := by
  rcases D.dichotomy with ⟨_, hcard, _⟩ | ⟨hlt, _⟩
  · exact hcard
  · omega

/-- In the full-core branch (`D.coreSize = c`), every selected set equals the core. -/
theorem apply_eq_core_of_coreSize_eq (D : IndexedSunflowerDecomposition c I₀ A m)
    (heq : D.coreSize = c) {i : ι} (hi : i ∈ D.indices) : A i = D.core := by
  rcases D.dichotomy with ⟨_, _, hall⟩ | ⟨hlt, _⟩
  · exact hall i hi
  · omega

/-- In the disjoint-petals branch (`D.coreSize < c`), distinct selected indices have disjoint
petals `A i \ D.core`. -/
theorem disjoint_petals_of_coreSize_lt (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) {i j : ι} (hi : i ∈ D.indices) (hj : j ∈ D.indices) (hij : i ≠ j) :
    Disjoint (A i \ D.core) (A j \ D.core) := by
  rcases D.dichotomy with ⟨heq, _⟩ | ⟨_, hdisj, _⟩
  · omega
  · exact hdisj i hi j hj hij

/-- In the disjoint-petals branch (`D.coreSize < c`), there exists an enclosing common-core subset
`J ⊆ I₀` of exact size `m ⟨D.coreSize, _⟩`. -/
theorem exists_enclosing_of_coreSize_lt (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) :
    ∃ J ⊆ I₀, D.indices ⊆ J ∧ J.card = m ⟨D.coreSize, by omega⟩ ∧ ∀ i ∈ J, D.core ⊆ A i := by
  rcases D.dichotomy with ⟨heq, _⟩ | ⟨_, _, hJ, _⟩
  · omega
  · exact hJ

/-- In the disjoint-petals branch (`D.coreSize < c`), the schedule obeys the sharp greedy bound
`m ⟨D.coreSize, _⟩ ≤ ((c - D.coreSize) * (m ⟨D.coreSize + 1, _⟩ - 1) + 1) * D.indices.card`. -/
theorem schedule_le_sharp_mul_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) :
    m ⟨D.coreSize, by omega⟩ ≤
      ((c - D.coreSize) * (m ⟨D.coreSize + 1, by omega⟩ - 1) + 1) * D.indices.card := by
  rcases D.dichotomy with ⟨heq, _⟩ | ⟨_, _, _, hle⟩
  · omega
  · exact hle

/-- In the disjoint-petals branch (`D.coreSize < c`) with `1 ≤ m ⟨D.coreSize + 1, _⟩`,
`m ⟨D.coreSize, _⟩ ≤ (c - D.coreSize) * m ⟨D.coreSize + 1, _⟩ * D.indices.card`. -/
theorem schedule_le_mul_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) (hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩) :
    m ⟨D.coreSize, by omega⟩ ≤
      (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ * D.indices.card := by
  have hsharp := D.schedule_le_sharp_mul_card_indices hlt
  have hfactor :
      (c - D.coreSize) * (m ⟨D.coreSize + 1, by omega⟩ - 1) + 1 ≤
        (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ := by
    have hmul :
        (c - D.coreSize) * (m ⟨D.coreSize + 1, by omega⟩ - 1) + (c - D.coreSize) =
          (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ := by
      rw [← mul_add_one, Nat.sub_add_cancel hp]
    omega
  exact hsharp.trans (Nat.mul_le_mul_right _ hfactor)

/-- Relaxed `(c - D.coreSize + 1) * m ⟨D.coreSize + 1, _⟩` multiplicative bound in the
disjoint-petals branch. -/
theorem schedule_le_add_one_mul_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) (hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩) :
    m ⟨D.coreSize, by omega⟩ ≤
      (c - D.coreSize + 1) * m ⟨D.coreSize + 1, by omega⟩ * D.indices.card := by
  have hmul := D.schedule_le_mul_card_indices hlt hp
  exact hmul.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ (c - D.coreSize))))

/-- Natural-number floor lower bound in the disjoint-petals branch:
`m ⟨D.coreSize, _⟩ / ((c - D.coreSize) * m ⟨D.coreSize + 1, _⟩) ≤ D.indices.card`. -/
theorem div_le_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) (hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩) :
    m ⟨D.coreSize, by omega⟩ / ((c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩) ≤
      D.indices.card :=
  Nat.div_le_of_le_mul (D.schedule_le_mul_card_indices hlt hp)

/-- Relaxed natural-number floor lower bound matching the `(c - ℓ + 1) * m_{ℓ+1}` denominator. -/
theorem div_add_one_le_card_indices (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) (hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩) :
    m ⟨D.coreSize, by omega⟩ / ((c - D.coreSize + 1) * m ⟨D.coreSize + 1, by omega⟩) ≤
      D.indices.card :=
  Nat.div_le_of_le_mul (D.schedule_le_add_one_mul_card_indices hlt hp)

/-- Real-valued division lower bound in the disjoint-petals branch:
`(m ⟨D.coreSize, _⟩ : ℝ) / ((c - D.coreSize) * m ⟨D.coreSize + 1, _⟩) ≤ D.indices.card`. -/
theorem div_le_card_indices_real (D : IndexedSunflowerDecomposition c I₀ A m)
    (hlt : D.coreSize < c) (hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩) :
    (m ⟨D.coreSize, by omega⟩ : ℝ) /
        (((c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ : ℕ) : ℝ) ≤
      (D.indices.card : ℝ) := by
  have hpos_nat : 0 < (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ :=
    Nat.mul_pos (Nat.sub_pos_of_lt hlt) hp
  have hpos : (0 : ℝ) < (((c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ : ℕ) : ℝ) := by
    exact_mod_cast hpos_nat
  rw [div_le_iff₀ hpos]
  have hcast :
      (m ⟨D.coreSize, by omega⟩ : ℝ) ≤
        (((c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ * D.indices.card : ℕ) : ℝ) := by
    exact_mod_cast D.schedule_le_mul_card_indices hlt hp
  simpa only [Nat.cast_mul, mul_comm] using hcast

/-- **Uniform floor corollary.** If the threshold schedule satisfies `ν ≤ m (Fin.last c)` and
`(c - t) * m (t + 1) * ν ≤ m t` (with `1 ≤ m (t + 1)`) for every `t : Fin c`, then
`ν ≤ D.indices.card` unconditionally across both branches of the dichotomy. -/
theorem le_card_indices_of_schedule (D : IndexedSunflowerDecomposition c I₀ A m) {ν : ℕ}
    (hm_pos : ∀ t : Fin c, 1 ≤ m t.succ)
    (hlast : ν ≤ m (Fin.last c))
    (hstep : ∀ t : Fin c, (c - t.val) * m t.succ * ν ≤ m t.castSucc) :
    ν ≤ D.indices.card := by
  by_cases heq : D.coreSize = c
  · rw [D.card_indices_eq_of_coreSize_eq heq]
    exact hlast
  · have hlt : D.coreSize < c := lt_of_le_of_ne D.coreSize_le heq
    let t : Fin c := ⟨D.coreSize, hlt⟩
    have hp : 1 ≤ m ⟨D.coreSize + 1, by omega⟩ := hm_pos t
    have hmul := D.schedule_le_mul_card_indices hlt hp
    have hpos : 0 < (c - D.coreSize) * m ⟨D.coreSize + 1, by omega⟩ :=
      Nat.mul_pos (Nat.sub_pos_of_lt hlt) hp
    exact Nat.le_of_mul_le_mul_left ((hstep t).trans hmul) hpos

end IndexedSunflowerDecomposition

/-- Recursive core-growing step for `exists_indexedSunflowerDecomposition`: given a current core
`S` of size `t ≤ c` and an index subset `J ⊆ I₀` of exact size `m ⟨t, _⟩` containing `S`, either
extend `S` by a frequent outside element or terminate via Claim 6. -/
private theorem exists_indexedSunflowerDecomposition_step {c : ℕ} {I₀ : Finset ι}
    {A : ι → Finset α} {m : Fin (c + 1) → ℕ} (hA : ∀ i ∈ I₀, (A i).card ≤ c) :
    ∀ (r t : ℕ), c - t = r → ∀ (ht : t ≤ c) (S : Finset α) (J : Finset ι),
      S.card = t → J ⊆ I₀ → J.card = m ⟨t, by omega⟩ → (∀ i ∈ J, S ⊆ A i) →
      Nonempty (IndexedSunflowerDecomposition c I₀ A m)
  | 0, t, hr, ht, S, J, hScard, hJsub, hJcard, hJS => by
    have htc : t = c := by omega
    subst htc
    refine ⟨⟨t, le_rfl, S, hScard, J, hJsub, hJS, Or.inl ⟨rfl, hJcard, fun i hi => ?_⟩⟩⟩
    exact (eq_of_subset_of_card_le (hJS i hi) (by rw [hScard]; exact hA i (hJsub hi))).symm
  | r + 1, t, hr, ht, S, J, hScard, hJsub, hJcard, hJS => by
    have hlt : t < c := by omega
    by_cases hex : ∃ a, a ∉ S ∧ m ⟨t + 1, by omega⟩ ≤ (J.filter (fun i => a ∈ A i)).card
    · obtain ⟨a, haS, hfreq⟩ := hex
      obtain ⟨J', hJ'sub, hJ'card⟩ := exists_subset_card_eq hfreq
      refine exists_indexedSunflowerDecomposition_step hA r (t + 1) (by omega) (by omega)
        (insert a S) J' (by rw [card_insert_of_notMem haS, hScard])
        (hJ'sub.trans ((filter_subset _ _).trans hJsub)) hJ'card (fun i hi => ?_)
      have hmem := mem_filter.1 (hJ'sub hi)
      exact insert_subset hmem.2 (hJS i hmem.1)
    · have hfreq : ∀ a, a ∉ S → (J.filter (fun i => a ∈ A i)).card < m ⟨t + 1, by omega⟩ := by
        intro a haS
        exact lt_of_not_ge fun hge => hex ⟨a, haS, hge⟩
      obtain ⟨I', hI'sub, hI'card, hI'disj⟩ :=
        exists_disjointPetals_of_freq_lt hScard hJS (fun i hi => hA i (hJsub hi)) hfreq
      rw [hJcard] at hI'card
      exact ⟨⟨t, ht, S, hScard, I', hI'sub.trans hJsub, fun i hi => hJS i (hI'sub hi),
        Or.inr ⟨hlt, hI'disj, ⟨J, hJsub, hI'sub, hJcard, hJS⟩, hI'card⟩⟩⟩

/-- **Generalized Lemma 2 (`arXiv:2608.14501v1`, p. 17).** Given a finite family `A : ι → Finset α`
on `I₀` with `∀ i ∈ I₀, (A i).card ≤ c` and any threshold schedule `m : Fin (c + 1) → ℕ` with
`m 0 ≤ I₀.card`, there exists an `IndexedSunflowerDecomposition c I₀ A m`. -/
theorem exists_indexedSunflowerDecomposition {c : ℕ} {I₀ : Finset ι}
    {A : ι → Finset α} {m : Fin (c + 1) → ℕ}
    (hA : ∀ i ∈ I₀, (A i).card ≤ c) (hm0 : m 0 ≤ I₀.card) :
    Nonempty (IndexedSunflowerDecomposition c I₀ A m) := by
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := exists_subset_card_eq hm0
  exact exists_indexedSunflowerDecomposition_step hA c 0 (Nat.sub_zero c) (Nat.zero_le c)
    ∅ J₀ card_empty hJ₀sub hJ₀card (fun _ _ => empty_subset _)

/-- Helper extracting an exact-cardinality subset of size `f ℓ hlt` in the disjoint-petals branch
whenever `f ℓ hlt ≤ D.indices.card`. -/
private theorem exists_indexedSunflowerDecomposition_exactCard_of_le {c : ℕ} {I₀ : Finset ι}
    {A : ι → Finset α} {m : Fin (c + 1) → ℕ}
    (hA : ∀ i ∈ I₀, (A i).card ≤ c) (hm0 : m 0 ≤ I₀.card)
    (f : (ℓ : ℕ) → ℓ < c → ℕ)
    (hf : ∀ (D : IndexedSunflowerDecomposition c I₀ A m) (hlt : D.coreSize < c),
      f D.coreSize hlt ≤ D.indices.card) :
    ∃ ℓ ≤ c, ∃ (S : Finset α) (I : Finset ι),
      S.card = ℓ ∧ I ⊆ I₀ ∧ (∀ i ∈ I, S ⊆ A i) ∧
      ((ℓ = c ∧ I.card = m (Fin.last c) ∧ ∀ i ∈ I, A i = S) ∨
        (∃ hlt : ℓ < c,
          I.card = f ℓ hlt ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i \ S) (A j \ S)) ∧
          ∃ J ⊆ I₀, I ⊆ J ∧ J.card = m ⟨ℓ, by omega⟩ ∧ ∀ i ∈ J, S ⊆ A i)) := by
  obtain ⟨D⟩ := exists_indexedSunflowerDecomposition hA hm0
  by_cases heq : D.coreSize = c
  · exact ⟨D.coreSize, D.coreSize_le, D.core, D.indices, D.core_card, D.indices_subset,
      D.core_subset, Or.inl ⟨heq, D.card_indices_eq_of_coreSize_eq heq,
        fun i hi => D.apply_eq_core_of_coreSize_eq heq hi⟩⟩
  · have hlt : D.coreSize < c := lt_of_le_of_ne D.coreSize_le heq
    obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq (hf D hlt)
    obtain ⟨J, hJsub, hDJ, hJcard, hJS⟩ := D.exists_enclosing_of_coreSize_lt hlt
    exact ⟨D.coreSize, D.coreSize_le, D.core, I', D.core_card, hI'sub.trans D.indices_subset,
      fun i hi => D.core_subset i (hI'sub hi),
      Or.inr ⟨hlt, hI'card,
        fun i hi j hj hij => D.disjoint_petals_of_coreSize_lt hlt (hI'sub hi) (hI'sub hj) hij,
        ⟨J, hJsub, hI'sub.trans hDJ, hJcard, hJS⟩⟩⟩

/-- **Exact-cardinality corollary of Lemma 2 (sharp denominator).** Selects a subset `I ⊆ I₀` of
exact cardinality `m (Fin.last c)` when `ℓ = c`, and exact cardinality
`m ⟨ℓ, _⟩ / ((c - ℓ) * m ⟨ℓ + 1, _⟩)` when `ℓ < c`. -/
theorem exists_indexedSunflowerDecomposition_exactCard {c : ℕ} {I₀ : Finset ι}
    {A : ι → Finset α} {m : Fin (c + 1) → ℕ}
    (hA : ∀ i ∈ I₀, (A i).card ≤ c) (hm0 : m 0 ≤ I₀.card)
    (hm_pos : ∀ t : Fin c, 1 ≤ m t.succ) :
    ∃ ℓ ≤ c, ∃ (S : Finset α) (I : Finset ι),
      S.card = ℓ ∧ I ⊆ I₀ ∧ (∀ i ∈ I, S ⊆ A i) ∧
      ((ℓ = c ∧ I.card = m (Fin.last c) ∧ ∀ i ∈ I, A i = S) ∨
        (∃ hlt : ℓ < c,
          I.card = m ⟨ℓ, by omega⟩ / ((c - ℓ) * m ⟨ℓ + 1, by omega⟩) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i \ S) (A j \ S)) ∧
          ∃ J ⊆ I₀, I ⊆ J ∧ J.card = m ⟨ℓ, by omega⟩ ∧ ∀ i ∈ J, S ⊆ A i)) :=
  exists_indexedSunflowerDecomposition_exactCard_of_le hA hm0
    (fun ℓ hlt => m ⟨ℓ, by omega⟩ / ((c - ℓ) * m ⟨ℓ + 1, by omega⟩))
    (fun D hlt => D.div_le_card_indices hlt (hm_pos ⟨D.coreSize, hlt⟩))

/-- **Exact-cardinality corollary of Lemma 2 (relaxed `(c - ℓ + 1) * m_{ℓ+1}` denominator).**
Matches the `(c - ℓ(k) + 1) * m_{ℓ(k)+1}` cardinality formula printed in Lemma 2 of
`arXiv:2608.14501v1` (p. 17). -/
theorem exists_indexedSunflowerDecomposition_exactCard_add_one {c : ℕ}
    {I₀ : Finset ι} {A : ι → Finset α} {m : Fin (c + 1) → ℕ}
    (hA : ∀ i ∈ I₀, (A i).card ≤ c) (hm0 : m 0 ≤ I₀.card)
    (hm_pos : ∀ t : Fin c, 1 ≤ m t.succ) :
    ∃ ℓ ≤ c, ∃ (S : Finset α) (I : Finset ι),
      S.card = ℓ ∧ I ⊆ I₀ ∧ (∀ i ∈ I, S ⊆ A i) ∧
      ((ℓ = c ∧ I.card = m (Fin.last c) ∧ ∀ i ∈ I, A i = S) ∨
        (∃ hlt : ℓ < c,
          I.card = m ⟨ℓ, by omega⟩ / ((c - ℓ + 1) * m ⟨ℓ + 1, by omega⟩) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i \ S) (A j \ S)) ∧
          ∃ J ⊆ I₀, I ⊆ J ∧ J.card = m ⟨ℓ, by omega⟩ ∧ ∀ i ∈ J, S ⊆ A i)) :=
  exists_indexedSunflowerDecomposition_exactCard_of_le hA hm0
    (fun ℓ hlt => m ⟨ℓ, by omega⟩ / ((c - ℓ + 1) * m ⟨ℓ + 1, by omega⟩))
    (fun D hlt => D.div_add_one_le_card_indices hlt (hm_pos ⟨D.coreSize, hlt⟩))

/-- **Family-wide uniform floor bound.** For a nonempty family `K : Finset κ` of keys and
associated decompositions `D k` sharing schedule `m`, if `ν ≤ m (Fin.last c)` and
`(c - t) * m (t + 1) * ν ≤ m t` (with `1 ≤ m (t + 1)`) for every `t : Fin c`, then the minimum
selected-set cardinality `min_{k ∈ K} |(D k).indices|` is at least `ν`. -/
theorem min_card_ge_of_schedule {κ : Type*} {c : ℕ} {I₀ : Finset ι}
    {A : κ → ι → Finset α} {m : Fin (c + 1) → ℕ}
    (D : ∀ k, IndexedSunflowerDecomposition c I₀ (A k) m)
    {K : Finset κ} (hK : K.Nonempty) {ν : ℕ}
    (hm_pos : ∀ t : Fin c, 1 ≤ m t.succ)
    (hlast : ν ≤ m (Fin.last c))
    (hstep : ∀ t : Fin c, (c - t.val) * m t.succ * ν ≤ m t.castSucc) :
    ν ≤ K.inf' hK (fun k => (D k).indices.card) := by
  refine (le_inf'_iff hK _).2 fun k _ => ?_
  exact (D k).le_card_indices_of_schedule hm_pos hlast hstep

end Decomposition

end Cslib.Combinatorics.Sunflower.IndexedDecomposition
