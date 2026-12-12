/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality.DirectProduct
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.KLocality.Energy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Exact pairwise localization cost of products of ternary relations

For each block count one hidden bit if the forbidden words form a nonempty subset
of a single parity class, zero otherwise. This rule covers every choice of a nonempty
relation on each triple. It charges both three-literal clauses and parity checks.
The lower bound allows arbitrary positive masses and interactions across blocks.

## Main definitions

* `HasParityHole` says that some word is missing and every word of opposite parity is present.

## Main results

* `triple_product_lower` charges each such block using two pairs of words.
* `localizationComplexity_uniform_triples` attains this count for the uniform law.

For the free blocks, pair each forbidden word with a forbidden word of the opposite
parity. Their point indicators add to a quadratic by Fourier cancellation. For the
other blocks, a bit recording the AND of the first two inputs makes the only cubic
monomial quadratic. The witness is unique on every accepted input.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

/-- The relation omits a word and contains every word of opposite parity. -/
@[expose] def HasParityHole (S : Set (BitString 3)) : Prop :=
  ∃ t ∉ S, ∀ x ∉ S, parity 3 x = parity 3 t

private theorem triple_pairs (S : Set (BitString 3)) (hS : S.Nonempty)
    (n : ℕ) (hn : n = 1 ∨ n = 2 ∧ HasParityHole S) :
    ∃ a b : Fin n → BitString 3, (∀ u, a u ∈ S) ∧ (∀ u, b u ∈ S) ∧
      (∀ u v i, (a u i ^^ b u i) = (a v i ^^ b v i)) ∧
      ∀ u v, pairExchange (a u) (b u) (a v) ∈ S →
        pairExchange (a v) (b v) (a u) ∈ S → u = v := by
  rcases hn with rfl | ⟨rfl, t, ht, hall⟩
  · obtain ⟨x, hx⟩ := hS
    exact ⟨fun _ => x, fun _ => x, fun _ => hx, fun _ => hx, fun _ _ _ => rfl,
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  let f (u : Fin 2) := decide (u = 1)
  let a (u : Fin 2) : BitString 3 := ![f u, false, !f u]
  let b (u : Fin 2) : BitString 3 := ![f u, true, f u]
  have mem (x : BitString 3) (h : parity 3 x = true) : t + x ∈ S := by
    by_contra hmiss
    have he := hall _ hmiss
    unfold parity at he h
    rw [parityOn_add, h] at he
    simp at he
  refine ⟨fun u => t + a u, fun u => t + b u, fun u => mem _ ?_, fun u => mem _ ?_, ?_, ?_⟩
  · fin_cases u <;> decide
  · fin_cases u <;> decide
  · intro u v i
    have hx (s u v : Bool) : ((s ^^ u) ^^ (s ^^ v)) = (u ^^ v) := by decide +revert
    simp only [Pi.add_apply, Bool.add_eq_xor, hx]
    fin_cases i <;> simp [a, b]
  have he : pairExchange (t + a 1) (t + b 1) (t + a 0) = t := by
    funext i
    fin_cases i <;> simp [pairExchange, a, b, f, Bool.add_eq_xor]
  intro u v huv hvu
  fin_cases u <;> fin_cases v
  · rfl
  · exact (ht (he ▸ hvu)).elim
  · exact (ht (he ▸ huv)).elim
  · rfl

variable {J : Type*} [Finite J]

/-- Every block with a parity hole costs at least one bit, for arbitrary weights
on the product support and arbitrary dependencies in a pairwise local lift. -/
theorem triple_product_lower {p : PMF (J × Fin 3 → Bool)}
    (S : J → Set (BitString 3)) (hs : ∀ x, x ∈ p.support ↔ ∀ j, (fun i => x (j, i)) ∈ S j)
    (H : Finset J) (hh : ∀ j ∈ H, HasParityHole (S j)) :
    (H.card : ℕ∞) ≤ localizationComplexity 2 p := by
  classical
  let := Fintype.ofFinite J
  by_cases ht : localizationComplexity 2 p = ⊤
  · rw [ht]
    exact le_top
  let n (j : J) := if j ∈ H then 2 else 1
  obtain ⟨x, hx⟩ := p.support_nonempty
  have hn (j) : n j = 1 ∨ n j = 2 ∧ HasParityHole (S j) := by
    by_cases hj : j ∈ H <;> simp [n, hj, hh]
  choose a b ha hb hd he using fun j =>
    triple_pairs (S j) ⟨_, (hs x).mp hx j⟩ (n j) (hn j)
  have h := prod_card_le_two_pow_of_exchange (U := fun j => Fin (n j)) S a b
    (fun u => (hs _).mpr fun j => ha j (u j)) (fun u => (hs _).mpr fun j => hb j (u j))
    (fun y => (hs y).mp) hd he (ENat.le_natCast_toNat_self_iff.mpr ht)
  simp only [Fintype.card_fin, n, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const] at h
  exact (Nat.cast_le.mpr ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h)).trans
    (ENat.natCast_toNat_le_self _)

variable {κ : Type*}

private noncomputable def point (t x : BitString 3) : ℝ := if x = t then 1 else 0

private theorem point_pair (f : Fin 3 → κ) (t u : BitString 3)
    (h : parity 3 u ≠ parity 3 t) :
    (fun x : κ → Bool => point t (x ∘ f) + point u (x ∘ f)) ∈ lowDegree ℝ κ 2 := by
  apply comp_mem_lowDegree (φ := fun x => x ∘ f) (f := fun x => point t x + point u x)
    (fun i => bitVal_mem_lowDegree (f i))
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro s hs
  have he : s = Finset.univ := Finset.eq_univ_of_card s (by
    have hle := Finset.card_le_univ s
    rw [Fintype.card_fin] at hle ⊢
    omega)
  unfold parity at h
  unfold point
  rw [he, fourierCoeff_add, fourierCoeff_ite_eq, fourierCoeff_ite_eq,
    chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, Bool.eq_not_of_ne h,
    signVal_not, neg_div, add_neg_cancel]

private noncomputable def andPenalty (a b z : Bool) : ℝ :=
  (bitVal ℝ a + bitVal ℝ b - 2 * bitVal ℝ z) *
    (bitVal ℝ a + bitVal ℝ b - 2 * bitVal ℝ z - 1)

private theorem andPenalty_spec (a b z : Bool) :
    (z = (a && b) → andPenalty a b z = 0) ∧
    (z ≠ (a && b) → 2 ≤ andPenalty a b z) := by
  cases a <;> cases b <;> cases z <;> norm_num [andPenalty]

private theorem andPenalty_degree (f : Fin 3 → κ) (z : (κ → Bool) → Bool)
    (hz : (fun x => bitVal ℝ (z x)) ∈ lowDegree ℝ κ 1) :
    (fun x => andPenalty (x (f 0)) (x (f 1)) (z x)) ∈ lowDegree ℝ κ 2 := by
  have hd := Submodule.sub_mem _ (Submodule.add_mem _
    (bitVal_mem_lowDegree (R := ℝ) (f 0)) (bitVal_mem_lowDegree (f 1)))
    (Submodule.smul_mem _ (2 : ℝ) hz)
  convert mul_mem_lowDegree hd (Submodule.sub_mem _ hd (const_mem_lowDegree 1 1)) using 1
  funext x
  simp [andPenalty]

private theorem anchor_eq (b : Bool) (x : BitString 3) :
    point ![true, true, b] x =
      bitVal ℝ (x 0 && x 1) * bitVal ℝ (decide (x 2 = b)) := by
  have h : x = ![true, true, b] ↔ x 0 = true ∧ x 1 = true ∧ x 2 = b := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    rintro ⟨h₀, h₁, h₂⟩
    funext i
    fin_cases i <;> assumption
  simp only [point, h, bitVal, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all

private theorem lifted_point (f : Fin 3 → κ) (z : (κ → Bool) → Bool)
    (hz : (fun x => bitVal ℝ (z x)) ∈ lowDegree ℝ κ 1) (t : BitString 3) :
    ∃ E ∈ lowDegree ℝ κ 2, (∀ x, 0 ≤ E x) ∧
      ∀ x, E x = 0 ↔ x ∘ f ≠ t ∧ z x = (x (f 0) && x (f 1)) := by
  let b := !(parity 3 t)
  let u : BitString 3 := ![true, true, b]
  have hu : parity 3 u ≠ parity 3 t := by
    have hu' (c : Bool) : parity 3 ![true, true, c] = c := by cases c <;> decide
    rw [show parity 3 u = b from hu' b]
    simp [b]
  let r (x : κ → Bool) := bitVal ℝ (decide (x (f 2) = b))
  have hr : r ∈ lowDegree ℝ κ 1 := by
    unfold r
    cases b
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (f 2)) using 1
      funext x
      simp [bitVal_not]
    simpa using bitVal_mem_lowDegree (R := ℝ) (f 2)
  have hm := mul_mem_lowDegree hz hr
  rw [show 1 + 1 = (2 : ℕ) by rfl] at hm
  have hd := Submodule.sub_mem _ (point_pair f t u hu) hm
  refine ⟨_, Submodule.add_mem _ hd (andPenalty_degree f z hz), ?_⟩
  rw [← forall_and]
  intro x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  obtain ⟨he, hne⟩ := andPenalty_spec (x (f 0)) (x (f 1)) (z x)
  by_cases h : z x = (x (f 0) && x (f 1))
  · rw [he h, h, show u = ![true, true, b] by rfl, anchor_eq b]
    simp only [Function.comp_apply, r, add_sub_cancel_right, add_zero]
    by_cases ht : x ∘ f = t <;> simp [point, ht]
  have h₁ : bitVal ℝ (z x) * r x ≤ 1 := by
    unfold r bitVal
    split_ifs <;> norm_num
  have h₂ (v) : 0 ≤ point v (x ∘ f) := by
    unfold point
    split <;> simp
  have hpos : 0 < point t (x ∘ f) + point u (x ∘ f) - bitVal ℝ (z x) * r x +
      andPenalty (x (f 0)) (x (f 1)) (z x) := by
    linarith only [h₁, h₂ t, h₂ u, hne h]
  exact ⟨hpos.le, by simp [hpos.ne', h]⟩

private theorem triple_energy (S : Set (BitString 3)) (f : Fin 3 → κ)
    (z : (κ → Bool) → Bool) (hz : (fun x => bitVal ℝ (z x)) ∈ lowDegree ℝ κ 1) :
    ∃ E ∈ lowDegree ℝ κ 2, (∀ x, 0 ≤ E x) ∧ ∀ x, E x = 0 ↔
      x ∘ f ∈ S ∧ (HasParityHole S → z x = (x (f 0) && x (f 1))) := by
  classical
  let T := {t : BitString 3 // t ∉ S}
  have each (t : T) : ∃ E ∈ lowDegree ℝ κ 2, (∀ x, 0 ≤ E x) ∧
      (∀ x, E x = 0 → x ∘ f ≠ t.val ∧ (HasParityHole S → z x = (x (f 0) && x (f 1)))) ∧
      (∀ x, x ∘ f ∈ S → (HasParityHole S → z x = (x (f 0) && x (f 1))) → E x = 0) := by
    by_cases h : HasParityHole S
    · obtain ⟨E, hd, hn, he⟩ := lifted_point f z hz t.val
      refine ⟨E, hd, hn, fun x hx => ?_, fun x hx hw => ?_⟩
      · exact ⟨((he x).mp hx).1, fun _ => ((he x).mp hx).2⟩
      exact (he x).mpr ⟨fun e => t.property (e ▸ hx), hw h⟩
    obtain ⟨u, hu, hne⟩ : ∃ u ∉ S, parity 3 u ≠ parity 3 t.val := by
      by_contra! he
      exact h ⟨t.val, t.property, he⟩
    refine ⟨_, point_pair f t.val u hne, ?_, ?_, ?_⟩
    · intro x
      unfold point
      split_ifs <;> norm_num
    · intro x hx
      refine ⟨?_, fun hc => (h hc).elim⟩
      intro he
      simp only [point, he, ite_true] at hx
      split at hx <;> norm_num at hx
    · intro x hx _
      simp [point, show x ∘ f ≠ t.val from fun e => t.property (e ▸ hx),
        show x ∘ f ≠ u from fun e => hu (e ▸ hx)]
  choose E hd hn he hw using each
  refine ⟨∑ t, E t, sum_mem_lowDegree _ (fun t _ => hd t), fun x => ?_, fun x => ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun t _ => hn t x
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hn t x)]
  constructor
  · intro h
    have good (t : T) := he t x (h t (Finset.mem_univ t))
    refine ⟨Classical.byContradiction fun hx => (good ⟨_, hx⟩).1 rfl, fun hh => ?_⟩
    obtain ⟨t, ht, hall⟩ := hh
    exact (good ⟨t, ht⟩).2 ⟨t, ht, hall⟩
  exact fun h t _ => hw t x h.1 h.2

/-- A system of ternary constraints uses at most one bit for each constraint with a
parity hole. The coordinates of different constraints may overlap. -/
theorem localizationComplexity_uniform_ternary_le {ι : Type*} [Finite ι]
    (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : J → Fin 3 → ι) (S : J → Set (BitString 3))
    (hs : ∀ x, x ∈ A ↔ ∀ j, x ∘ f j ∈ S j)
    (H : Finset J) (hh : ∀ j, j ∈ H ↔ HasParityHole (S j)) :
    localizationComplexity 2 (uniformOfFinset A hA) ≤ H.card := by
  classical
  let := Fintype.ofFinite J
  let e : H ≃ Fin H.card := H.equivFin
  let w (x : ι → Bool) (i : Fin H.card) := x (f (e.symm i) 0) && x (f (e.symm i) 1)
  let g (j : J) := Sum.inl (β := Fin H.card) ∘ f j
  let z (j : J) (x : ι ⊕ Fin H.card → Bool) :=
    if h : j ∈ H then x (.inr (e ⟨j, h⟩)) else false
  have hz (j) : (fun x => bitVal ℝ (z j x)) ∈ lowDegree ℝ (ι ⊕ Fin H.card) 1 := by
    by_cases h : j ∈ H
    · simp only [z, dite_eq_left h]
      exact bitVal_mem_lowDegree _
    simp only [z, dite_eq_right h]
    exact const_mem_lowDegree _ _
  choose E hd hn he using fun j => triple_energy (S j) (g j) (z j) (hz j)
  apply localizationComplexity_uniform_le_of_graph A hA w
    (sum_mem_lowDegree Finset.univ (fun j _ => hd j))
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hn j x
  intro x y
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j _), hs]
  simp only [Finset.mem_univ, forall_const, he, ← hh, forall_and]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h
    funext i
    have hi := h (e.symm i) (e.symm i).property
    simpa only [g, z, w, dite_eq_left (e.symm i).property, e.apply_symm_apply,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr] using hi.symm
  rintro rfl j hj
  simp [g, z, w, hj]

/-- **Exact direct product on triples.** In a uniform product of arbitrary ternary
relations, the minimum number of hidden bits is precisely the number of factors whose
missing words are nonempty and all have the same parity. -/
theorem localizationComplexity_uniform_triples (A : Finset (J × Fin 3 → Bool)) (hA : A.Nonempty)
    (S : J → Set (BitString 3)) (hs : ∀ x, x ∈ A ↔ ∀ j, (fun i => x (j, i)) ∈ S j)
    (H : Finset J) (hh : ∀ j, j ∈ H ↔ HasParityHole (S j)) :
    localizationComplexity 2 (uniformOfFinset A hA) = H.card := by
  refine le_antisymm (localizationComplexity_uniform_ternary_le A hA Prod.mk S hs H hh)
    (triple_product_lower S ?_ H (fun j => (hh j).mp))
  exact fun x => (mem_support_uniformOfFinset_iff hA x).trans (hs x)

end Cslib.BitString
