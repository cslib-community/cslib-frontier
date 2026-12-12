/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Squared lengths on a flat grid are quadratic in the transitions

This is the block identity step in [OpenAI2026HamiltonianPermanent, proof of Lemma 6.2,
Equation (6.3)]. On a flat grid a squared
distance depends only on the transitions of the coordinates that change. Write a change as a family
`c : ι → Option T` (`none` for an unchanged coordinate, `some u` for a transition `u`), with a
reversal `rev` of transitions. Flatness of the square spanned by a block `S` of the change and its
complement is the *parallelogram identity*
`f(c) + f(c with S reversed) = 2 (f(c on S) + f(c off S))`
(`Cslib.CAT0.FlatGram.Parallelogram`). Then the squared length is the sum of the one-coordinate
squares plus twice the cross terms of pairs,
`f(c) = ∑ᵢ f(cᵢ) + ∑_{i<j} (f(cᵢ, cⱼ) - f(cᵢ) - f(cⱼ))` (`Cslib.CAT0.FlatGram.eq_gram`).

The proof is the paper's: the error `E = f - gram` also satisfies the parallelogram identity and
vanishes on changes of at most two coordinates. For three or more coordinates, reversing any proper
block changes the sign of `E`. Reversing two coordinates together changes it, while reversing them
one at a time preserves it, so `E = 0`.

## Main definitions

* `Cslib.CAT0.FlatGram.Parallelogram`, `Cslib.CAT0.FlatGram.gram`.

## Main results

* `Cslib.CAT0.FlatGram.eq_gram`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.CAT0.FlatGram

variable {ι T : Type*} [Fintype ι] [DecidableEq ι]

/-- The change restricted to the coordinates in `S`. -/
@[expose] def restr (S : Finset ι) (c : ι → Option T) : ι → Option T :=
  fun i => if i ∈ S then c i else none

/-- The change with the transitions in `S` reversed. -/
@[expose] def revOn (rev : T → T) (S : Finset ι) (c : ι → Option T) : ι → Option T :=
  fun i => if i ∈ S then (c i).map rev else c i

/-- The coordinates that change. -/
private def supp (c : ι → Option T) : Finset ι := univ.filter fun i => (c i).isSome

variable (rev : T → T)

/-- The *parallelogram identity on block splits*: the square spanned by the block `S` of a change
and the rest is a parallelogram. -/
@[expose] def Parallelogram (f : (ι → Option T) → ℝ) : Prop :=
  ∀ c S, f c + f (revOn rev S c) = 2 * (f (restr S c) + f (restr Sᶜ c))

/-- The cross term of the coordinates `i` and `j`. -/
@[expose] def cross (f : (ι → Option T) → ℝ) (c : ι → Option T) (i j : ι) : ℝ :=
  f (restr {i, j} c) - f (restr {i} c) - f (restr {j} c)

/-- The quadratic form of the one- and two-coordinate values:
`∑ᵢ f(cᵢ) + ½ ∑_{i ≠ j} (f(cᵢ, cⱼ) - f(cᵢ) - f(cⱼ))`. -/
@[expose] noncomputable def gram (f : (ι → Option T) → ℝ) (c : ι → Option T) : ℝ :=
  ∑ i, f (restr {i} c) + (∑ i, ∑ j ∈ univ.erase i, cross f c i j) / 2

/-! ### Restriction and reversal -/

omit [Fintype ι] in
private theorem restr_restr (S S' : Finset ι) (c : ι → Option T) :
    restr S (restr S' c) = restr (S ∩ S') c := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [restr, h, h']

omit [Fintype ι] in
private theorem restr_revOn (S S' : Finset ι) (c : ι → Option T) :
    restr S (revOn rev S' c) = revOn rev S' (restr S c) := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp [restr, revOn, h, h']

omit [Fintype ι] in
private theorem revOn_revOn (S S' : Finset ι) (c : ι → Option T) (hd : Disjoint S S') :
    revOn rev S (revOn rev S' c) = revOn rev (S ∪ S') c := by
  funext i
  by_cases h : i ∈ S <;> by_cases h' : i ∈ S'
  · exact absurd h' (Finset.disjoint_left.1 hd h)
  all_goals simp [revOn, h, h']

omit [Fintype ι] in
/-- Reversing coordinates outside the change does nothing. -/
private theorem revOn_restr_of_subset {S S' : Finset ι} (c : ι → Option T) (h : S ⊆ S') :
    revOn rev S' (restr S c) = revOn rev S (restr S c) := by
  funext i
  by_cases h1 : i ∈ S
  · simp [revOn, restr, h1, h h1]
  · by_cases h2 : i ∈ S' <;> simp [revOn, restr, h1, h2]

omit [Fintype ι] in
private theorem revOn_restr_of_disjoint {S S' : Finset ι} (c : ι → Option T) (h : Disjoint S S') :
    revOn rev S' (restr S c) = restr S c := by
  funext i
  by_cases h1 : i ∈ S
  · simp [revOn, restr, h1, Finset.disjoint_left.1 h h1]
  · by_cases h2 : i ∈ S' <;> simp [revOn, restr, h1, h2]

private theorem restr_univ (c : ι → Option T) : restr univ c = c := by
  funext i; simp [restr]

omit [Fintype ι] in
private theorem restr_empty (c c' : ι → Option T) : restr ∅ c = restr ∅ c' := by
  funext i; simp [restr]

/-! ### Consequences of the parallelogram identity -/

variable {rev} {f : (ι → Option T) → ℝ}

private theorem Parallelogram.empty (hf : Parallelogram rev f)
    (c : ι → Option T) : f (restr ∅ c) = 0 := by
  have h := hf (restr ∅ c) ∅
  have e1 : revOn rev ∅ (restr ∅ c) = restr ∅ c := by funext i; simp [revOn]
  rw [e1, restr_restr, restr_restr, Finset.empty_inter, Finset.inter_empty] at h
  linarith

private theorem Parallelogram.rev_univ (hf : Parallelogram rev f) (c : ι → Option T) :
    f (revOn rev univ c) = f c := by
  have h := hf c univ
  rw [restr_univ, Finset.compl_univ, hf.empty] at h
  linarith

/-- Reversing the whole of a change supported in `S` keeps its value. -/
private theorem Parallelogram.revOn_restr (hf : Parallelogram rev f)
    (S S' : Finset ι) (c : ι → Option T) :
    f (revOn rev S' (restr S c)) = f (restr S c) ∨ ¬S ⊆ S' := by
  by_cases h : S ⊆ S'
  · left
    rw [revOn_restr_of_subset rev c h, ← revOn_restr_of_subset rev c (subset_univ S),
      hf.rev_univ]
  · exact Or.inr h

private theorem Parallelogram.single (hf : Parallelogram rev f) (S : Finset ι)
    (c : ι → Option T) (i : ι) :
    f (restr {i} (revOn rev S c)) = f (restr {i} c) := by
  rw [restr_revOn]
  by_cases h : i ∈ S
  · rw [revOn_restr_of_subset rev c (singleton_subset_iff.2 h),
      ← revOn_restr_of_subset rev c (subset_univ _), hf.rev_univ]
  · rw [revOn_restr_of_disjoint rev c (disjoint_singleton_left.2 h)]

private theorem Parallelogram.cross_revOn (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T)
    {i j : ι} (hij : i ≠ j) :
    cross f (revOn rev S c) i j = if (i ∈ S ↔ j ∈ S) then cross f c i j else -cross f c i j := by
  have hs := hf.single S c
  unfold cross
  rw [hs i, hs j, restr_revOn]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [revOn_restr_of_subset rev c (by simp [insert_subset_iff, hi, hj]),
      ← revOn_restr_of_subset rev c (subset_univ _), hf.rev_univ]
    simp [hi, hj]
  · -- reverse `i` only
    have e : revOn rev S (restr {i, j} c) = revOn rev {i} (restr {i, j} c) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [revOn, restr, hi]
      · by_cases hk' : k = j
        · subst hk'; simp [revOn, restr, hj, hk]
        · simp [revOn, restr, hk, hk']
    have h := hf (restr {i, j} c) {i}
    rw [restr_restr, restr_restr] at h
    have e1 : ({i} : Finset ι) ∩ {i, j} = {i} := by
      ext k; simp only [mem_inter, mem_singleton, mem_insert]; tauto
    have e2 : ({i} : Finset ι)ᶜ ∩ {i, j} = {j} := by
      ext k; simp only [mem_inter, mem_compl, mem_singleton, mem_insert]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · rintro rfl; exact ⟨fun h => hij h.symm, Or.inr rfl⟩
    rw [e1, e2] at h
    rw [e]
    simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte]
    linarith
  · -- reverse `j` only
    have e : revOn rev S (restr {i, j} c) = revOn rev {j} (restr {i, j} c) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [revOn, restr, hi, hij]
      · by_cases hk' : k = j
        · subst hk'; simp [revOn, restr, hj, hk]
        · simp [revOn, restr, hk, hk']
    have h := hf (restr {i, j} c) {j}
    rw [restr_restr, restr_restr] at h
    have e1 : ({j} : Finset ι) ∩ {i, j} = {j} := by
      ext k; simp only [mem_inter, mem_singleton, mem_insert]; tauto
    have e2 : ({j} : Finset ι)ᶜ ∩ {i, j} = {i} := by
      ext k; simp only [mem_inter, mem_compl, mem_singleton, mem_insert]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact h2
        · exact absurd h2 h1
      · rintro rfl; exact ⟨hij, Or.inl rfl⟩
    rw [e1, e2] at h
    rw [e]
    simp only [hi, hj, false_iff, not_true_eq_false, ↓reduceIte]
    linarith
  · rw [revOn_restr_of_disjoint rev c (by simp [disjoint_insert_left, hi, hj])]
    simp [hi, hj]

private theorem Parallelogram.single_restr (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T)
    (i : ι) : f (restr {i} (restr S c)) = if i ∈ S then f (restr {i} c) else 0 := by
  rw [restr_restr]
  by_cases h : i ∈ S
  · simp only [h, ↓reduceIte]; rw [show ({i} : Finset ι) ∩ S = {i} by simp [h]]
  · simp only [h, ↓reduceIte]; rw [show ({i} : Finset ι) ∩ S = ∅ by simp [h], hf.empty]

private theorem Parallelogram.cross_restr (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T)
    {i j : ι} (hij : i ≠ j) :
    cross f (restr S c) i j = if i ∈ S ∧ j ∈ S then cross f c i j else 0 := by
  unfold cross
  rw [hf.single_restr, hf.single_restr, restr_restr]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [show ({i, j} : Finset ι) ∩ S = {i, j} by
      ext k; simp only [mem_inter, mem_insert, mem_singleton]; aesop]
    simp [hi, hj]
  · rw [show ({i, j} : Finset ι) ∩ S = {i} by
      ext k; simp only [mem_inter, mem_insert, mem_singleton]; aesop]
    simp [hi, hj]
  · rw [show ({i, j} : Finset ι) ∩ S = {j} by
      ext k; simp only [mem_inter, mem_insert, mem_singleton]; aesop]
    simp [hi, hj]
  · rw [show ({i, j} : Finset ι) ∩ S = ∅ by
      ext k; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; aesop,
      hf.empty]
    simp [hi, hj]

/-- **The quadratic form satisfies the parallelogram identity.** -/
private theorem Parallelogram.gram (hf : Parallelogram rev f) :
    Parallelogram rev (gram f) := by
  intro c S
  unfold FlatGram.gram
  simp only [hf.single S c, hf.single_restr]
  have hc : ∀ i, ∀ j ∈ univ.erase i, cross f (revOn rev S c) i j + cross f c i j =
      cross f (restr S c) i j * 2 + cross f (restr Sᶜ c) i j * 2 := fun i j hj => by
    have hij : i ≠ j := fun h => (Finset.mem_erase.1 hj).1 h.symm
    rw [hf.cross_revOn S c hij, hf.cross_restr S c hij, hf.cross_restr Sᶜ c hij]
    by_cases hi : i ∈ S <;> by_cases hj' : j ∈ S <;> simp [hi, hj'] <;> ring
  have hsum : ∑ i, ∑ j ∈ univ.erase i, cross f c i j +
      ∑ i, ∑ j ∈ univ.erase i, cross f (revOn rev S c) i j =
      2 * (∑ i, ∑ j ∈ univ.erase i, cross f (restr S c) i j +
        ∑ i, ∑ j ∈ univ.erase i, cross f (restr Sᶜ c) i j) := by
    rw [← sum_add_distrib, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    linarith [hc i j hj]
  have hs : ∑ i, f (restr {i} c) =
      ∑ i, (if i ∈ S then f (restr {i} c) else 0) +
        ∑ i, (if i ∈ Sᶜ then f (restr {i} c) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  linarith

omit [DecidableEq ι] in
private theorem mem_supp (c : ι → Option T) (i : ι) : i ∈ supp c ↔ (c i).isSome :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- The number of coordinates that change. -/
private theorem card_supp_restr (S : Finset ι) (c : ι → Option T) :
    (supp (restr S c)).card = (supp c ∩ S).card := by
  congr 1
  ext i
  rw [mem_supp, mem_inter, mem_supp]
  by_cases h : i ∈ S <;> simp [restr, h]

private theorem supp_revOn (S : Finset ι) (c : ι → Option T) : supp (revOn rev S c) = supp c := by
  ext i
  rw [mem_supp, mem_supp]
  by_cases h : i ∈ S <;> simp [revOn, h]

private theorem restr_supp (c : ι → Option T) : restr (supp c) c = c := by
  funext i
  by_cases h : (c i).isSome
  · simp [restr, supp, h]
  · simp only [Option.not_isSome_iff_eq_none] at h
    simp [restr, supp, h]

private theorem Parallelogram.gram_restr (hf : Parallelogram rev f)
    (S : Finset ι) (c : ι → Option T) :
    FlatGram.gram f (restr S c) =
      ∑ i ∈ S, f (restr {i} c) + (∑ i ∈ S, ∑ j ∈ S.erase i, cross f c i j) / 2 := by
  unfold FlatGram.gram
  simp only [hf.single_restr]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  congr 2
  have hin : ∀ i, ∑ j ∈ univ.erase i, cross f (restr S c) i j =
      if i ∈ S then ∑ j ∈ S.erase i, cross f c i j else 0 := fun i => by
    rw [sum_congr rfl fun j hj => hf.cross_restr S c (fun h => (mem_erase.1 hj).1 h.symm)]
    by_cases hi : i ∈ S
    · simp only [hi, true_and, ↓reduceIte]
      rw [← sum_filter]
      congr 1
      ext j; simp [and_comm]
    · simp [hi]
  simp only [hin]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- A change of at most two coordinates is given by its one- and two-coordinate values. -/
private theorem eq_gram_of_card_le_two (hf : Parallelogram rev f) (c : ι → Option T)
    (hc : (supp c).card ≤ 2) : f c = FlatGram.gram f c := by
  conv_lhs => rw [← restr_supp c]
  conv_rhs => rw [← restr_supp c]
  rw [hf.gram_restr]
  interval_cases h : (supp c).card
  · rw [card_eq_zero.1 h]
    simp [hf.empty]
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    rw [ha]
    simp
  · obtain ⟨x, y, hxy, hs⟩ := card_eq_two.1 h
    rw [hs, sum_pair hxy, sum_pair hxy, erase_insert (by simpa using hxy),
      Finset.pair_comm, erase_insert (by simpa using hxy.symm)]
    simp only [sum_singleton, cross]
    rw [Finset.pair_comm y x]
    ring

/-- **Squared lengths on a flat grid are quadratic** [OpenAI2026HamiltonianPermanent,
Equation (6.3)]: under the parallelogram identity on block splits, `f(c)` is the sum of the
one-coordinate values plus the cross terms of the pairs. -/
theorem eq_gram (hf : Parallelogram rev f) (c : ι → Option T) : f c = FlatGram.gram f c := by
  set E : (ι → Option T) → ℝ := fun c => f c - FlatGram.gram f c with hE
  have hEpar : Parallelogram rev E := fun c S => by
    have h1 := hf c S
    have h2 := hf.gram c S
    simp only [hE]
    linarith
  suffices ∀ k, ∀ c : ι → Option T, (supp c).card ≤ k → E c = 0 from
    sub_eq_zero.1 (this _ c le_rfl)
  intro k
  induction k with
  | zero => exact fun c hc => sub_eq_zero.2 (eq_gram_of_card_le_two hf c (by omega))
  | succ k ih =>
    intro c hc
    by_cases h2 : (supp c).card ≤ 2
    · exact sub_eq_zero.2 (eq_gram_of_card_le_two hf c h2)
    rcases Nat.lt_or_ge (supp c).card (k + 1) with hlt | hge
    · exact ih c (by omega)
    -- two coordinates that change
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (show 1 < (supp c).card by omega)
    have hcompl : ∀ S : Finset ι, (S ∩ supp c).Nonempty → (supp c ∩ Sᶜ).card < (supp c).card :=
      fun S ⟨x, hx⟩ => by
        refine card_lt_card ⟨inter_subset_left, fun h => ?_⟩
        have := h (mem_inter.1 hx).2
        exact (mem_compl.1 (mem_inter.1 this).2) (mem_inter.1 hx).1
    have hpart : ∀ S : Finset ι, (S ∩ supp c).Nonempty → (supp c ∩ S).card < (supp c).card →
        ∀ c' : ι → Option T, supp c' = supp c → E (revOn rev S c') = -E c' := by
      intro S hS1 hS2 c' hc'
      have h := hEpar c' S
      have hA : E (restr S c') = 0 := ih _ (by rw [card_supp_restr, hc']; omega)
      have hB : E (restr Sᶜ c') = 0 :=
        ih _ (by rw [card_supp_restr, hc']; have := hcompl S hS1; omega)
      rw [hA, hB] at h
      linarith
    -- the blocks `{i, j}`, `{j}` and `{i}` are proper
    have hne : ∀ x ∈ supp c, ({x} ∩ supp c : Finset ι).Nonempty := fun x hx =>
      ⟨x, by simp [hx]⟩
    have hk3 : 2 < (supp c).card := by omega
    have hcard1 : ∀ x, (supp c ∩ {x}).card < (supp c).card := fun x => by
      have := card_le_card (show supp c ∩ {x} ⊆ {x} from inter_subset_right)
      rw [card_singleton] at this
      omega
    have hcard2 : (supp c ∩ {i, j}).card < (supp c).card := by
      have := card_le_card (show supp c ∩ {i, j} ⊆ {i, j} from inter_subset_right)
      have h2 := card_insert_le i ({j} : Finset ι)
      rw [card_singleton] at h2
      omega
    have e1 := hpart {i, j} ⟨i, by simp [hi]⟩ hcard2 c rfl
    have e2 := hpart {j} (hne j hj) (hcard1 j) c rfl
    have e3 := hpart {i} (hne i hi) (hcard1 i) (revOn rev {j} c) (supp_revOn _ c)
    rw [revOn_revOn rev _ _ _ (disjoint_singleton.2 hij), e2] at e3
    rw [show ({i} ∪ {j} : Finset ι) = {i, j} by rfl] at e3
    linarith

end Cslib.CAT0.FlatGram
