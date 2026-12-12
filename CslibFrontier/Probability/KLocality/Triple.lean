/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.KLocality.DirectProduct
import CslibFrontier.Probability.KLocality.Energy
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
* `localizationComplexity_uniform_ternary_le` upper-bounds any system of possibly overlapping
  ternary constraints by the number of constraints with a parity hole.
* `localizationComplexity_uniform_triples` attains this count for the uniform law.

For a constraint missing words of both parities, weighting the two forbidden parity classes by
each other's counts cancels the cubic Fourier coefficient directly. For a constraint with a
parity hole, a hidden bit recording the AND of the first two inputs cancels an opposite-parity
anchor point, with a quadratic penalty enforcing the witness on all inputs.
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

variable {J : Type*}

/-- Every block with a parity hole costs at least one bit, for arbitrary weights
on the product support and arbitrary dependencies in a pairwise local lift. -/
theorem triple_product_lower [Finite J] {p : PMF (J × Fin 3 → Bool)}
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

private theorem mem_lowDegree_two_of_sum_parity {g : BitString 3 → ℝ}
    (hg : ∑ x : BitString 3, g x * signVal (parity 3 x) = 0) :
    g ∈ lowDegree ℝ (Fin 3) 2 := by
  rw [mem_lowDegree_iff_fourierCoeff_eq_zero]
  intro s hs
  have he : s = Finset.univ := Finset.eq_univ_of_card s
    (le_antisymm (Finset.card_le_univ s) (by simp only [Fintype.card_fin]; omega))
  rw [he, fourierCoeff_eq_sum]
  unfold parity at hg
  simp only [chi_eq_signVal_parityOn, hg, zero_div]

private noncomputable def liftedPenalty (p : Bool) (x : BitString 3) (z : Bool) : ℝ :=
  (bitVal ℝ (x 0) + bitVal ℝ (x 1) - 2 * bitVal ℝ z) *
    (bitVal ℝ (x 0) + bitVal ℝ (x 1) - 2 * bitVal ℝ z - 1) -
  bitVal ℝ z * bitVal ℝ (decide (x 2 = p))

private theorem liftedPenalty_spec (p : Bool) (x : BitString 3) (z : Bool) :
    (z = (x 0 && x 1) → liftedPenalty p x z = -(if x = ![true, true, p] then 1 else 0)) ∧
    (z ≠ (x 0 && x 1) → 1 ≤ liftedPenalty p x z) := by
  have h : x = ![true, true, p] ↔ x 0 = true ∧ x 1 = true ∧ x 2 = p :=
    ⟨fun e => e ▸ ⟨rfl, rfl, rfl⟩,
      fun ⟨h₀, h₁, h₂⟩ => funext fun i => by fin_cases i <;> assumption⟩
  simp only [h, liftedPenalty]
  cases p <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> cases z <;> norm_num

private theorem liftedPenalty_degree (p : Bool) (f : Fin 3 → κ) (z : (κ → Bool) → Bool)
    (hz : (fun x => bitVal ℝ (z x)) ∈ lowDegree ℝ κ 1) :
    (fun x => liftedPenalty p (x ∘ f) (z x)) ∈ lowDegree ℝ κ 2 := by
  have hd := Submodule.sub_mem _ (Submodule.add_mem _
    (bitVal_mem_lowDegree (R := ℝ) (f 0)) (bitVal_mem_lowDegree (f 1)))
    (Submodule.smul_mem _ (2 : ℝ) hz)
  have hr : (fun x : κ → Bool => bitVal ℝ (decide (x (f 2) = p))) ∈ lowDegree ℝ κ 1 := by
    cases p
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (f 2)) using 1
      funext x
      simp [bitVal_not]
    · simpa using bitVal_mem_lowDegree (R := ℝ) (f 2)
  convert Submodule.sub_mem _
    (mul_mem_lowDegree hd (Submodule.sub_mem _ hd (const_mem_lowDegree 1 1)))
    (mul_mem_lowDegree hz hr) using 1
  funext x
  simp [liftedPenalty]

private theorem triple_energy (S : Set (BitString 3)) (f : Fin 3 → κ)
    (z : (κ → Bool) → Bool) (hz : (fun x => bitVal ℝ (z x)) ∈ lowDegree ℝ κ 1) :
    ∃ E ∈ lowDegree ℝ κ 2, (∀ x, 0 ≤ E x) ∧ ∀ x, E x = 0 ↔
      x ∘ f ∈ S ∧ (HasParityHole S → z x = (x (f 0) && x (f 1))) := by
  classical
  by_cases h : HasParityHole S
  · obtain ⟨t, ht, hall⟩ := h
    let c := parity 3 t
    let u : BitString 3 := ![true, true, !c]
    let k : ℕ := (Finset.univ.filter fun x : BitString 3 => x ∉ S).card
    have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, by simp [ht]⟩)
    let g (x : BitString 3) : ℝ := (if x ∈ S then 0 else 1) + k * if x = u then 1 else 0
    have hg : g ∈ lowDegree ℝ (Fin 3) 2 := by
      apply mem_lowDegree_two_of_sum_parity
      have hu (b : Bool) : parity 3 ![true, true, b] = b := by cases b <;> decide
      have h1 : ∑ x : BitString 3, (if x ∈ S then (0 : ℝ) else signVal (parity 3 x)) =
          k * signVal c := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_congr rfl fun x hx => by rw [hall x (Finset.mem_filter.mp hx).2],
          Finset.sum_const, nsmul_eq_mul]
      simp only [g, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, h1, mul_assoc,
        ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, u, hu, signVal_not,
        mul_neg, add_neg_cancel]
    refine ⟨_, Submodule.add_mem _
      (comp_mem_lowDegree (φ := fun x => x ∘ f) (fun i => bitVal_mem_lowDegree (f i)) hg)
      (Submodule.smul_mem _ (k : ℝ) (liftedPenalty_degree (!c) f z hz)), ?_⟩
    rw [← forall_and]
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨he, hne⟩ := liftedPenalty_spec (!c) (x ∘ f) (z x)
    by_cases hzw : z x = (x (f 0) && x (f 1))
    · rw [he hzw]
      simp only [g, u, mul_neg, add_neg_cancel_right]
      split_ifs with hx <;> simp [hx, hzw]
    · have hpos : 0 < g (x ∘ f) + k * liftedPenalty (!c) (x ∘ f) (z x) :=
        add_pos_of_nonneg_of_pos (by dsimp only [g]; split_ifs <;> linarith)
          (mul_pos hk (by linarith [hne hzw]))
      exact ⟨hpos.le, by simp [hpos.ne', hzw, show HasParityHole S from ⟨t, ht, hall⟩]⟩
  · let cnt (p : Bool) : ℕ :=
      (Finset.univ.filter fun y : BitString 3 => y ∉ S ∧ parity 3 y = p).card
    let g (x : BitString 3) : ℝ := if x ∈ S then 0 else cnt (!parity 3 x)
    have hg : g ∈ lowDegree ℝ (Fin 3) 2 := by
      apply mem_lowDegree_two_of_sum_parity
      have hterm (x : BitString 3) : g x * signVal (parity 3 x) =
          (if x ∉ S ∧ parity 3 x = false then (cnt true : ℝ) else 0) -
          (if x ∉ S ∧ parity 3 x = true then (cnt false : ℝ) else 0) := by
        by_cases hx : x ∈ S <;> cases hp : parity 3 x <;> simp [g, hx, hp]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      exact sub_eq_zero.mpr (mul_comm _ _)
    refine ⟨fun x => g (x ∘ f), comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (f i)) hg,
      fun x => by dsimp only [g]; split_ifs <;> simp, fun x => ?_⟩
    simp only [h, false_implies, and_true, g, ite_eq_left_iff, Nat.cast_eq_zero]
    refine ⟨fun hx => Classical.byContradiction fun hS => ?_, fun hx hS => (hS hx).elim⟩
    obtain ⟨y, hy, hne⟩ : ∃ y ∉ S, parity 3 y ≠ parity 3 (x ∘ f) := by
      by_contra! hall
      exact h ⟨x ∘ f, hS, hall⟩
    exact (Finset.card_pos.mpr ⟨y, by simp [hy, Bool.eq_not_of_ne hne]⟩).ne' (hx hS)

/-- A system of ternary constraints uses at most one bit for each constraint with a
parity hole. The coordinates of different constraints may overlap. -/
theorem localizationComplexity_uniform_ternary_le {ι : Type*} [Finite ι]
    (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (f : J → Fin 3 → ι) (S : J → Set (BitString 3))
    (hs : ∀ x, x ∈ A ↔ ∀ j, x ∘ f j ∈ S j)
    (H : Finset J) (hh : ∀ j, HasParityHole (S j) → j ∈ H) :
    localizationComplexity 2 (uniformOfFinset A hA) ≤ H.card := by
  classical
  let := Fintype.ofFinite ι
  let H₀ : Finset J := H.filter fun j => HasParityHole (S j)
  have hh₀ (j : J) : j ∈ H₀ ↔ HasParityHole (S j) :=
    Finset.mem_filter.trans (and_iff_right_iff_imp.mpr (hh j))
  choose wit hwit using fun x : {x : ι → Bool // x ∉ A} =>
    not_forall.mp ((hs x.val).not.mp x.property)
  let K : Finset J := H₀ ∪ Finset.univ.image wit
  have hsK (x : ι → Bool) : x ∈ A ↔ ∀ j ∈ K, x ∘ f j ∈ S j :=
    ⟨fun hx j _ => (hs x).mp hx j, fun h => Classical.byContradiction fun hx =>
      hwit ⟨x, hx⟩ (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))⟩
  let e : H₀ ≃ Fin H₀.card := H₀.equivFin
  let w (x : ι → Bool) (i : Fin H₀.card) := x (f (e.symm i) 0) && x (f (e.symm i) 1)
  let g (j : J) := Sum.inl (β := Fin H₀.card) ∘ f j
  let z (j : J) (x : ι ⊕ Fin H₀.card → Bool) :=
    if h : j ∈ H₀ then x (.inr (e ⟨j, h⟩)) else false
  have hz (j) : (fun x => bitVal ℝ (z j x)) ∈ lowDegree ℝ (ι ⊕ Fin H₀.card) 1 := by
    by_cases h : j ∈ H₀ <;> simp only [z, h, ↓reduceDIte]
    · exact bitVal_mem_lowDegree _
    · exact const_mem_lowDegree _ _
  choose E hd hn he using fun j => triple_energy (S j) (g j) (z j) (hz j)
  refine (localizationComplexity_uniform_le_of_graph A hA w
    (sum_mem_lowDegree K fun j _ => hd j)
    (fun x => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun j _ => hn j x)
    fun x y => ?_).trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j _), hsK]
  simp only [he, ← hh₀, forall_and]
  refine and_congr Iff.rfl ⟨fun h => funext fun i => ?_, ?_⟩
  · have hi := h (e.symm i) (Finset.mem_union_left _ (e.symm i).property) (e.symm i).property
    simpa only [g, z, w, dite_eq_left (e.symm i).property, e.apply_symm_apply,
      Function.comp_apply, Sum.elim_inl, Sum.elim_inr] using hi.symm
  · rintro rfl j _ hj
    simp [g, z, w, hj]

/-- **Exact direct product on triples.** In a uniform product of arbitrary ternary
relations, the minimum number of hidden bits is precisely the number of factors whose
missing words are nonempty and all have the same parity. -/
theorem localizationComplexity_uniform_triples [Finite J]
    (A : Finset (J × Fin 3 → Bool)) (hA : A.Nonempty)
    (S : J → Set (BitString 3)) (hs : ∀ x, x ∈ A ↔ ∀ j, (fun i => x (j, i)) ∈ S j)
    (H : Finset J) (hh : ∀ j, j ∈ H ↔ HasParityHole (S j)) :
    localizationComplexity 2 (uniformOfFinset A hA) = H.card := by
  refine le_antisymm
    (localizationComplexity_uniform_ternary_le A hA Prod.mk S hs H fun j => (hh j).mpr)
    (triple_product_lower S ?_ H fun j => (hh j).mp)
  exact fun x => (mem_support_uniformOfFinset_iff hA x).trans (hs x)

end Cslib.BitString
