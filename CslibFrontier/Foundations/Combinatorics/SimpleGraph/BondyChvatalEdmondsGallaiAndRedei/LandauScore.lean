/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BergeRedei
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring.RingNF

/-!
# Landau's Score-Sequence Characterization for Finite Tournaments

Zero-`Real` formalization of Landau's (1953) complete majorization characterization of tournament
out-degree sequences, together with the computable-to-`Set.ncard` out-score bridge
`tourOutScore_eq_ncard`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore`: computable `Finset`-card out-degree
  score of a vertex in a finite directed relation.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.tourOutScore_eq_ncard`: equality between
  `tourOutScore T v` and `Set.ncard {w : V | T v w}`.
* `Cslib.Combinatorics.HamiltonianAndGallai.landau_score_sequence_iff`: Landau's theorem that a
  nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament iff its prefix
  sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at `k = n`.

## Implementation notes

The proof of Landau's theorem operates on Boolean-valued tournaments `Fin n → Fin n → Bool`
(`IsBoolTournament`, `boolTourOutScore`) to avoid repeated `DecidableRel` transport during arc
reversals. Sufficiency proceeds by double strong induction on `(n, s 0)`: if some proper prefix
`1 ≤ k < n` is tight, the sequence splits into two smaller Landau sequences glued with all cross
arcs oriented from `≥ k` to `< k`; otherwise all proper prefixes have positive slack, so we adjust
`(s 0, s (n - 1)) ↦ (s 0 - 1, s (n - 1) + 1)`, apply the inner induction hypothesis, and restore
scores by reversing either the single arc `v_{n-1} → v_0` or a length-2 directed path
`v_{n-1} → w → v_0` via `flipBoolArc_spec`.

## References

* H. G. Landau, *On dominance relations and the structure of animal societies: III. The condition
  for a score structure*, Bull. Math. Biophys. **15** (1953), 143–148.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Computable out-degree score and `Set.ncard` bridge -/

/-- Out-degree score of vertex `v` in a finite directed relation `T`. -/
@[expose] def tourOutScore {V : Type u} [Fintype V]
    (T : V → V → Prop) [DecidableRel T] (v : V) : ℕ :=
  (Finset.univ.filter fun w : V => T v w).card

/-- `tourOutScore T v` equals `Set.ncard {w : V | T v w}`. -/
theorem tourOutScore_eq_ncard {V : Type u} [Fintype V]
    (T : V → V → Prop) [DecidableRel T] (v : V) :
    tourOutScore T v = Set.ncard {w : V | T v w} := by
  have hcoe : ((Finset.univ.filter fun w : V => T v w : Finset V) : Set V) = {w : V | T v w} := by
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [← hcoe, Set.ncard_coe_finset]
  rfl

/-! ### Boolean tournaments, arc flips, and Landau's theorem -/

section LandauScore

private def IsBoolTournament {n : ℕ} (T : Fin n → Fin n → Bool) : Prop :=
  (∀ v : Fin n, T v v = false) ∧ ∀ u v : Fin n, u ≠ v → T u v = !T v u

private def boolTourOutScore {n : ℕ} (T : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => T i j = true)).card

private def flipBoolArc {n : ℕ} (T : Fin n → Fin n → Bool) (a b u v : Fin n) : Bool :=
  if u = a ∧ v = b then false else if u = b ∧ v = a then true else T u v

private lemma flipBoolArc_spec {n : ℕ} (T0 : Fin n → Fin n → Bool) (hT0 : IsBoolTournament T0)
    (a b : Fin n) (hab : T0 a b = true) :
    IsBoolTournament (flipBoolArc T0 a b) ∧
      ∀ i : Fin n, boolTourOutScore (flipBoolArc T0 a b) i =
        if i = a then boolTourOutScore T0 a - 1
        else if i = b then boolTourOutScore T0 b + 1
        else boolTourOutScore T0 i := by
  have hab_ne : a ≠ b := fun h => by
    rw [h, hT0.left] at hab
    cases hab
  have hba_false : T0 b a = false := by
    rw [hT0.right b a hab_ne.symm, hab]
    rfl
  refine ⟨⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
  · unfold flipBoolArc
    split_ifs with h1 h2
    · exact False.elim (hab_ne (h1.left.symm.trans h1.right))
    · exact False.elim (hab_ne (h2.right.symm.trans h2.left))
    · exact hT0.left v
  · unfold flipBoolArc
    split_ifs with h1 h2 h3 h4 h5 h6
    all_goals first
      | rfl
      | exact hT0.right u v huv
      | exact False.elim (hab_ne (by grind))
  · unfold boolTourOutScore
    by_cases hia : i = a
    · subst hia
      have hEq : (Finset.univ.filter fun j : Fin n => flipBoolArc T0 i b i j = true) =
          (Finset.univ.filter fun j : Fin n => T0 i j = true).erase b := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipBoolArc]
        by_cases hjb : j = b <;> simp [hjb, hab_ne]
      have hmem_b : b ∈ Finset.univ.filter fun j : Fin n => T0 i j = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
      simp only [ite_true]
      rw [hEq, Finset.card_erase_of_mem hmem_b]
    · by_cases hib : i = b
      · subst hib
        have hEq : (Finset.univ.filter fun j : Fin n => flipBoolArc T0 a i i j = true) =
            insert a (Finset.univ.filter fun j : Fin n => T0 i j = true) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBoolArc]
          by_cases hja : j = a <;> simp [hja, hia]
        have ha_not : a ∉ Finset.univ.filter fun j : Fin n => T0 i j = true := by
          simp [hba_false]
        simp only [hia, ite_false, ite_true]
        rw [hEq, Finset.card_insert_of_notMem ha_not]
      · simp only [hia, hib, ite_false]
        congr 1
        ext j
        simp [flipBoolArc, hia, hib]

private lemma bool_tour_subsum {n : ℕ} {T : Fin n → Fin n → Bool} (hT : IsBoolTournament T)
    (k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = k * (k - 1) / 2 := by
  have h2 : 2 * ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
      T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card = k * (k - 1) := by
    let P : Finset (Fin k × Fin k) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.fst ≠ p.snd
    let A : Finset (Fin k × Fin k) := P.filter fun p =>
      T ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩ = true
    let B : Finset (Fin k × Fin k) := P.filter fun p =>
      T ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩ = false
    have hA_eq : A.card = ∑ i : Fin k, (Finset.univ.filter fun j : Fin k =>
        T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).card := by
      have hbiU : A = Finset.univ.biUnion fun i : Fin k =>
          (Finset.univ.filter fun j : Fin k =>
            T ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = true).image fun j => (i, j) := by
        ext ⟨i, j⟩
        simp only [A, P, Finset.mem_biUnion, Finset.mem_image]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
        constructor
        · rintro ⟨_, hTij⟩
          exact ⟨i, j, hTij, rfl⟩
        · rintro ⟨i', j', hTij, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          refine ⟨fun heq' => ?_, hTij⟩
          rw [heq', hT.left] at hTij
          cases hTij
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (fun _ _ h =>
          (Prod.mk.inj h).right)
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨j₁, _, rfl⟩ := hx1
        obtain ⟨j₂, _, heq⟩ := hx2
        exact hne (Prod.mk.inj heq).left.symm
    have hAB_card : A.card = B.card := by
      refine Finset.card_bij (fun p _ => (p.snd, p.fst)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp ⊢
        have hij : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨j.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact hp.left.right (Fin.ext hv)
        refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Ne.symm hp.left.right⟩, ?_⟩
        have hcomp := hT.right ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hij.symm
        rw [hp.right] at hcomp
        exact hcomp
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        have h1 := Prod.mk.inj h
        exact Prod.ext h1.right h1.left
      · intro ⟨i, j⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        have hij : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          exact hp.left.right (Fin.ext hv.symm)
        refine ⟨(j, i), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Ne.symm hp.left.right⟩, ?_⟩
        have hcomp := hT.right ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hij
        rw [hp.right] at hcomp
        exact hcomp
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.right] at h2
      cases h2.right
    have hunion : A ∪ B = P := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      cases T ⟨p.fst.val, by omega⟩ ⟨p.snd.val, by omega⟩ <;> tauto
    have hPcard : P.card = k * (k - 1) := by
      have hbiU : P = Finset.univ.biUnion fun i : Fin k =>
          (Finset.univ.erase i).image fun j => (i, j) := by
        ext ⟨i, j⟩
        simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
        constructor
        · intro hne
          exact ⟨i, j, ⟨hne.symm, trivial⟩, rfl⟩
        · rintro ⟨i', j', ⟨hne, _⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact hne.symm
      rw [hbiU, Finset.card_biUnion]
      · trans ∑ _i : Fin k, (k - 1)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).right),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1
        obtain ⟨_, _, heq⟩ := hx2
        exact hne (Prod.mk.inj heq).left.symm
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, hPcard, ← hAB_card, hA_eq] at htot
    omega
  omega

private lemma landau_score_sequence_iff_bool {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  constructor
  · -- Forward direction: every subtournament on `k` vertices accounts for `k(k-1)/2` internal arcs.
    rintro ⟨T, hT, hscore⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [← bool_tour_subsum hT k hk]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hscore ⟨i.val, by omega⟩]
      unfold boolTourOutScore
      refine Finset.card_le_card_of_injOn (fun j : Fin k => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro a _ b _ h
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext hv
    · have hsub := bool_tour_subsum hT n le_rfl
      rw [← hsub]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hscore i]
      rfl
  · -- Backward direction: double strong induction on `(n, s 0)`.
    suffices h : ∀ n : ℕ, ∀ s : Fin n → ℕ, Monotone s →
        (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) →
        (∑ i : Fin n, s i = n * (n - 1) / 2) →
        ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧ ∀ i : Fin n, boolTourOutScore T i = s i by
      rintro ⟨hpre, htot⟩
      exact h n s hmono hpre htot
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hn0 : n = 0
      · subst hn0
        intro s _ _ _
        exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
      by_cases hn1 : n = 1
      · subst hn1
        intro s _ _ htot
        refine ⟨fun _ _ => false, ⟨fun _ => rfl, fun u v huv => ?_⟩, fun i => ?_⟩
        · exact False.elim (huv (Subsingleton.elim u v))
        · have hs0 : s 0 = 0 := by
            simpa only [Fin.sum_univ_one] using htot
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, hs0]
          rfl
      have hn2 : 2 ≤ n := by omega
      suffices hinner : ∀ m : ℕ, ∀ s : Fin n → ℕ, s ⟨0, by omega⟩ = m → Monotone s →
          (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) →
          (∑ i : Fin n, s i = n * (n - 1) / 2) →
          ∃ T : Fin n → Fin n → Bool, IsBoolTournament T ∧
            ∀ i : Fin n, boolTourOutScore T i = s i by
        intro s hmono hpre htot
        exact hinner (s ⟨0, by omega⟩) s rfl hmono hpre htot
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro s hs0 hmono hpre htot
        by_cases htight : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            ∃ hk : k ≤ n, ∑ i : Fin k, s ⟨i.val, by omega⟩ = k * (k - 1) / 2
        · -- Case 1: tight prefix `k` splits `s` into `s1` (size `k`) and `s2` (size `n - k`).
          obtain ⟨k, hk1, hkn, _, heq⟩ := htight
          have hsk_ge : k ≤ s ⟨k, hkn⟩ := by
            have hkp1 := hpre (k + 1) (by omega)
            have hsplit : ∑ i : Fin (k + 1), s ⟨i.val, by omega⟩ =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) + s ⟨k, hkn⟩ := by
              rw [Fin.sum_univ_castSucc]
              rfl
            rw [hsplit, heq] at hkp1
            simp only [Nat.add_sub_cancel] at hkp1
            have hdiff : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
              have h2k : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
              obtain ⟨q, hq⟩ := h2k
              have h1 : (k + 1) * k = 2 * (q + k) := by
                have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
                  cases k with
                  | zero => omega
                  | succ k' =>
                    simp only [Nat.add_sub_cancel]
                    ring
                omega
              rw [h1, hq]
              omega
            omega
          let s1 : Fin k → ℕ := fun i => s ⟨i.val, by omega⟩
          let s2 : Fin (n - k) → ℕ := fun j => s ⟨k + j.val, by omega⟩ - k
          have hs1_mono : Monotone s1 := fun a b hab => hmono hab
          have hs2_mono : Monotone s2 := fun a b hab => by
            dsimp only [s2]
            have hle : s ⟨k + a.val, by omega⟩ ≤ s ⟨k + b.val, by omega⟩ := by
              refine hmono ?_
              change k + a.val ≤ k + b.val
              exact Nat.add_le_add_left hab k
            omega
          have hs1_pre : ∀ r : ℕ, (hr : r ≤ k) →
              r * (r - 1) / 2 ≤ ∑ i : Fin r, s1 ⟨i.val, by omega⟩ := fun r hr =>
            hpre r (by omega)
          have hsum_shift : ∀ r : ℕ, (hr : r ≤ n - k) →
              (∑ i : Fin (k + r), s ⟨i.val, by omega⟩) =
                (∑ i : Fin k, s ⟨i.val, by omega⟩) +
                  (∑ j : Fin r, s ⟨k + j.val, by omega⟩) := by
            intro r
            induction r with
            | zero =>
              intro _
              simp only [Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty]
            | succ r ihr =>
              intro hr
              have h1 : ∑ i : Fin (k + (r + 1)), s ⟨i.val, by omega⟩ =
                  (∑ i : Fin (k + r), s ⟨i.val, by omega⟩) + s ⟨k + r, by omega⟩ := by
                have hcs := Fin.sum_univ_castSucc (fun i : Fin (k + r + 1) => s ⟨i.val, by omega⟩)
                have heq' : ∑ i : Fin (k + (r + 1)), s ⟨i.val, by omega⟩ =
                    ∑ i : Fin (k + r + 1), s ⟨i.val, by omega⟩ :=
                  Fintype.sum_equiv (finCongr (Nat.add_assoc k r 1).symm) _ _ fun _ => rfl
                rw [heq', hcs]
                rfl
              have h2 : ∑ j : Fin (r + 1), s ⟨k + j.val, by omega⟩ =
                  (∑ j : Fin r, s ⟨k + j.val, by omega⟩) + s ⟨k + r, by omega⟩ := by
                rw [Fin.sum_univ_castSucc]
                rfl
              rw [h1, h2, ihr (by omega), Nat.add_assoc]
          have hs2_ge_k : ∀ j : Fin (n - k), k ≤ s ⟨k + j.val, by omega⟩ := by
            intro j
            refine le_trans hsk_ge (hmono ?_)
            change k ≤ k + j.val
            omega
          have hs2_sum : ∀ r : ℕ, (hr : r ≤ n - k) →
              (∑ j : Fin r, s2 ⟨j.val, by omega⟩) + r * k =
                ∑ j : Fin r, s ⟨k + j.val, by omega⟩ := by
            intro r hr
            have h1 : ∑ j : Fin r, (s2 ⟨j.val, by omega⟩ + k) =
                ∑ j : Fin r, s ⟨k + j.val, by omega⟩ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hge : k ≤ s ⟨k + j.val, by omega⟩ := hs2_ge_k ⟨j.val, by omega⟩
              dsimp only [s2]
              omega
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul] at h1
            exact h1
          have htri_ident : ∀ a b : ℕ,
              (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
            intro a b
            obtain ⟨qa, hqa⟩ := (Nat.even_mul_pred_self a).two_dvd
            obtain ⟨qb, hqb⟩ := (Nat.even_mul_pred_self b).two_dvd
            have hsum2 : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
              cases a with
              | zero => simp
              | succ a' =>
                cases b with
                | zero => simp
                | succ b' =>
                  simp only [Nat.add_succ_sub_one, Nat.add_zero]
                  ring
            rw [hsum2, hqa, hqb]
            omega
          have hs2_pre : ∀ r : ℕ, (hr : r ≤ n - k) →
              r * (r - 1) / 2 ≤ ∑ j : Fin r, s2 ⟨j.val, by omega⟩ := by
            intro r hr
            have h1 := hpre (k + r) (by omega)
            rw [hsum_shift r hr, heq, ← hs2_sum r hr, htri_ident k r] at h1
            have hcomm : r * k = k * r := Nat.mul_comm r k
            omega
          have hs2_tot : ∑ j : Fin (n - k), s2 j = (n - k) * (n - k - 1) / 2 := by
            have h1 := hsum_shift (n - k) le_rfl
            have hkn_eq : k + (n - k) = n := by omega
            have htot' : ∑ i : Fin (k + (n - k)), s ⟨i.val, by omega⟩ = n * (n - 1) / 2 := by
              rw [← htot]
              refine Fintype.sum_equiv (finCongr hkn_eq) _ _ fun i => rfl
            rw [htot', heq, ← hs2_sum (n - k) le_rfl] at h1
            have htri := htri_ident k (n - k)
            rw [hkn_eq] at htri
            have hcomm : (n - k) * k = k * (n - k) := Nat.mul_comm _ _
            have hs2_eq : ∑ j : Fin (n - k), s2 ⟨j.val, by omega⟩ = ∑ j : Fin (n - k), s2 j := rfl
            rw [hs2_eq] at h1
            omega
          obtain ⟨T1, hT1, hsc1⟩ := ihn k hkn s1 hs1_mono hs1_pre heq
          obtain ⟨T2, hT2, hsc2⟩ := ihn (n - k) (by omega) s2 hs2_mono hs2_pre hs2_tot
          -- Glue `T1` on `< k` and `T2` on `≥ k` with all cross arcs oriented from `≥ k` to `< k`.
          let T : Fin n → Fin n → Bool := fun u v =>
            if hu : u.val < k then
              if hv : v.val < k then T1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
            else
              if hv : v.val < k then true else T2 ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩
          refine ⟨T, ⟨fun v => ?_, fun u v huv => ?_⟩, fun i => ?_⟩
          · dsimp only [T]
            by_cases hv : v.val < k
            · simp only [hv, ↓reduceDIte]
              exact hT1.left _
            · simp only [hv, ↓reduceDIte]
              exact hT2.left _
          · dsimp only [T]
            by_cases hu : u.val < k <;> by_cases hv : v.val < k
            · simp only [hu, hv, ↓reduceDIte]
              refine hT1.right _ _ fun h => huv (Fin.ext ?_)
              have hval := congrArg Fin.val h
              dsimp only at hval
              exact hval
            · simp only [hu, hv, ↓reduceDIte]
              rfl
            · simp only [hu, hv, ↓reduceDIte]
              rfl
            · simp only [hu, hv, ↓reduceDIte]
              refine hT2.right _ _ fun h => huv (Fin.ext ?_)
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
          · unfold boolTourOutScore
            dsimp only [T]
            by_cases hi : i.val < k
            · simp only [hi, ↓reduceDIte]
              have hcard_eq : (Finset.univ.filter fun j : Fin n =>
                  (if hv : j.val < k then T1 ⟨i.val, hi⟩ ⟨j.val, hv⟩ else false) = true).card =
                  boolTourOutScore T1 ⟨i.val, hi⟩ := by
                unfold boolTourOutScore
                refine Finset.card_bij (fun j hj => ⟨j.val, by
                    rw [Finset.mem_filter] at hj
                    by_contra hge
                    simp only [hge, ↓reduceDIte] at hj
                    cases hj.right⟩) ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_filter] at hj ⊢
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hjlt : j.val < k := by
                    by_contra hge
                    simp only [hge, ↓reduceDIte] at hj
                    cases hj.right
                  simpa only [hjlt, ↓reduceDIte] using hj.right
                · intro a _ b _ h
                  have hval := congrArg Fin.val h
                  dsimp only at hval
                  exact Fin.ext hval
                · intro j hj
                  rw [Finset.mem_filter] at hj
                  refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  simp only [j.isLt, ↓reduceDIte]
                  exact hj.right
              rw [hcard_eq, hsc1 ⟨i.val, hi⟩]
            · simp only [hi, ↓reduceDIte]
              let A1 : Finset (Fin n) := Finset.univ.filter fun j => j.val < k
              let A2 : Finset (Fin n) := Finset.univ.filter fun j =>
                ¬ (j.val < k) ∧ T2 ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ = true
              have hunion : (Finset.univ.filter fun j : Fin n =>
                  (if hv : j.val < k then true else
                    T2 ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩) = true) = A1 ∪ A2 := by
                ext j
                simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hj : j.val < k
                · simp [hj]
                · simp [hj]
              have hdisj : Disjoint A1 A2 := by
                rw [Finset.disjoint_left]
                intro j h1 h2
                rw [Finset.mem_filter] at h1 h2
                exact h2.right.left h1.right
              have hA1 : A1.card = k := by
                refine (Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).right⟩ :
                    Fin k)) (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (Fintype.card_fin k)
                · intro a _ b _ h
                  have hval := congrArg Fin.val h
                  dsimp only at hval
                  exact Fin.ext hval
                · intro j _
                  exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
                    Fin.ext rfl⟩
              have hA2 : A2.card = boolTourOutScore T2 ⟨i.val - k, by omega⟩ := by
                unfold boolTourOutScore
                refine Finset.card_bij (fun j _ => ⟨j.val - k, by omega⟩) ?_ ?_ ?_
                · intro j hj
                  rw [Finset.mem_filter] at hj ⊢
                  exact ⟨Finset.mem_univ _, hj.right.right⟩
                · intro a ha b hb h
                  rw [Finset.mem_filter] at ha hb
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  exact Fin.ext (by omega)
                · intro j hj
                  rw [Finset.mem_filter] at hj
                  refine ⟨⟨k + j.val, by omega⟩, ?_, ?_⟩
                  · rw [Finset.mem_filter]
                    refine ⟨Finset.mem_univ _, ?_, ?_⟩
                    · dsimp only
                      omega
                    · have hjk : (⟨k + j.val - k, by omega⟩ : Fin (n - k)) = j := by
                        apply Fin.ext
                        dsimp only
                        omega
                      rw [hjk]
                      exact hj.right
                  · apply Fin.ext
                    dsimp only
                    omega
              rw [hunion, Finset.card_union_of_disjoint hdisj, hA1, hA2, hsc2]
              have hge := hs2_ge_k ⟨i.val - k, by omega⟩
              dsimp only [s2]
              have heq_i : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := by
                apply Fin.ext
                dsimp only
                omega
              rw [heq_i] at hge ⊢
              omega
        · -- Case 2: every proper prefix has positive slack; lower `s 0`, raise `s (n - 1)`,
          -- realize the adjusted sequence by inner IH, and reverse 1 or 2 arcs to recover `s`.
          push Not at htight
          have hslack : ∀ k : ℕ, 1 ≤ k → (hkn : k < n) →
              k * (k - 1) / 2 + 1 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩ := by
            intro k hk1 hkn
            have hle := hpre k (by omega)
            have hne := htight k hk1 hkn (by omega)
            omega
          have hs0_pos : 1 ≤ s ⟨0, by omega⟩ := by
            have h1 := hslack 1 le_rfl (by omega)
            rw [Fin.sum_univ_one] at h1
            exact h1
          let s' : Fin n → ℕ := fun i =>
            if i.val = 0 then s i - 1
            else if i.val = n - 1 then s i + 1
            else s i
          have hs'_mono : Monotone s' := by
            intro a b hab
            have hle : s a ≤ s b := hmono hab
            have halt := a.isLt
            have hblt := b.isLt
            dsimp only [s']
            split_ifs <;> omega
          have hs'_tot : ∑ i : Fin n, s' i = n * (n - 1) / 2 := by
            have h0_in : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
            have hlast_in : (⟨n - 1, by omega⟩ : Fin n) ∈
                (Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩ := by
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro h
              have hv := congrArg Fin.val h
              dsimp only at hv
              omega
            rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ hlast_in]
            rw [← htot, ← Finset.add_sum_erase _ s h0_in, ← Finset.add_sum_erase _ s hlast_in]
            have hrest : ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
                ⟨n - 1, by omega⟩, s' i =
                ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase
                  ⟨n - 1, by omega⟩, s i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              have hne1 : i.val ≠ n - 1 := fun h => hi.left (Fin.ext h)
              have hne0 : i.val ≠ 0 := fun h => hi.right.left (Fin.ext h)
              simp only [s', hne0, hne1, ite_false]
            rw [hrest]
            have hs'0 : s' ⟨0, by omega⟩ = s ⟨0, by omega⟩ - 1 := by simp only [s', ite_true]
            have hs'last : s' ⟨n - 1, by omega⟩ = s ⟨n - 1, by omega⟩ + 1 := by
              have hne0 : n - 1 ≠ 0 := by omega
              simp only [s', hne0, ite_false, ite_true]
            rw [hs'0, hs'last]
            omega
          have hs'_pre : ∀ k : ℕ, (hk : k ≤ n) →
              k * (k - 1) / 2 ≤ ∑ i : Fin k, s' ⟨i.val, by omega⟩ := by
            intro k hk
            by_cases hk0 : k = 0
            · subst hk0
              simp
            by_cases hkn : k = n
            · have heq' : ∑ i : Fin k, s' ⟨i.val, by omega⟩ = ∑ i : Fin n, s' i :=
                Fintype.sum_equiv (finCongr hkn) _ _ fun _ => rfl
              rw [heq', hs'_tot, hkn]
            · have hk1 : 1 ≤ k := by omega
              have hkltn : k < n := by omega
              have h0_in : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
              have hsum_s' : ∑ i : Fin k, s' ⟨i.val, by omega⟩ + 1 =
                  ∑ i : Fin k, s ⟨i.val, by omega⟩ := by
                rw [← Finset.add_sum_erase _ _ h0_in, ← Finset.add_sum_erase _ _ h0_in]
                have hrest : ∑ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
                    s' ⟨i.val, by omega⟩ =
                    ∑ i ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, by omega⟩,
                      s ⟨i.val, by omega⟩ := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  rw [Finset.mem_erase] at hi
                  have hne0 : i.val ≠ 0 := fun h => hi.left (Fin.ext h)
                  have hilt := i.isLt
                  have hnelast : i.val ≠ n - 1 := by omega
                  simp only [s', hne0, hnelast, ite_false]
                rw [hrest]
                have hs'0 : s' ⟨0, by omega⟩ = s ⟨0, by omega⟩ - 1 := by simp only [s', ite_true]
                have h0_eq :
                    (⟨(⟨0, by omega⟩ : Fin k).val, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
                rw [h0_eq, hs'0]
                omega
              have h1 := hslack k hk1 hkltn
              omega
          have hs'0_eq : s' ⟨0, by omega⟩ = m - 1 := by
            simp only [s', ite_true]
            omega
          obtain ⟨T', hT', hsc'⟩ := ihm (m - 1) (by omega) s' hs'0_eq hs'_mono hs'_pre hs'_tot
          let v0 : Fin n := ⟨0, by omega⟩
          let vn : Fin n := ⟨n - 1, by omega⟩
          have hv0n : v0 ≠ vn := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only [v0, vn] at hv
            omega
          have hsc'_vn : boolTourOutScore T' vn = s vn + 1 := by
            have h := hsc' vn
            have hne0 : n - 1 ≠ 0 := by omega
            have heql : vn.val = n - 1 := rfl
            simp only [s', heql, hne0, ite_false, ite_true] at h
            exact h
          have hsc'_v0 : boolTourOutScore T' v0 = s v0 - 1 := by
            have h := hsc' v0
            have heq0 : v0.val = 0 := rfl
            simp only [s', heq0, ite_true] at h
            exact h
          by_cases hdir : T' vn v0 = true
          · obtain ⟨hT1, hsc1⟩ := flipBoolArc_spec T' hT' vn v0 hdir
            refine ⟨_, hT1, fun i => ?_⟩
            rw [hsc1 i]
            by_cases hin : i = vn
            · subst hin
              simp only [ite_true, hsc'_vn]
              omega
            · by_cases hi0 : i = v0
              · subst hi0
                have hpos0 : 1 ≤ s v0 := hs0_pos
                simp only [hin, ite_false, ite_true, hsc'_v0]
                omega
              · simp only [hin, hi0, ite_false, hsc' i]
                have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                have hnelast : i.val ≠ n - 1 := fun h => hin (Fin.ext h)
                simp only [s', hne0, hnelast, ite_false]
          · let W1 := Finset.univ.filter fun w : Fin n => T' vn w = true
            let W2 := Finset.univ.filter fun w : Fin n => T' v0 w = true
            have hW1 : W1.card = s vn + 1 := hsc'_vn
            have hW2 : W2.card = s v0 - 1 := hsc'_v0
            have hle_s : s v0 ≤ s vn := by
              refine hmono (Fin.le_def.mpr ?_)
              change 0 ≤ n - 1
              omega
            have hdiff_ne : (W1 \ W2).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
              have := Finset.card_le_card hempty
              omega
            obtain ⟨w, hw⟩ := hdiff_ne
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hw
            have hvnw : T' vn w = true := hw.left.right
            have hv0w_false : T' v0 w = false := by
              cases h : T' v0 w
              · rfl
              · exact False.elim (hw.right ⟨Finset.mem_univ _, h⟩)
            have hw_ne_v0 : w ≠ v0 := by
              intro h
              rw [h] at hvnw
              exact hdir hvnw
            have hw_ne_vn : w ≠ vn := by
              intro h
              rw [h, hT'.left] at hvnw
              cases hvnw
            have hwv0 : T' w v0 = true := by
              have hcomp := hT'.right w v0 hw_ne_v0
              rw [hv0w_false] at hcomp
              exact hcomp
            obtain ⟨hT1, hsc1⟩ := flipBoolArc_spec T' hT' vn w hvnw
            have hT1_wv0 : flipBoolArc T' vn w w v0 = true := by
              have h1 : ¬ (w = vn ∧ v0 = w) := fun h => hw_ne_vn h.left
              dsimp only [flipBoolArc]
              simp only [h1, hv0n, and_false, ↓reduceIte]
              exact hwv0
            obtain ⟨hT2, hsc2⟩ := flipBoolArc_spec (flipBoolArc T' vn w) hT1 w v0 hT1_wv0
            refine ⟨_, hT2, fun i => ?_⟩
            rw [hsc2 i]
            by_cases hiw : i = w
            · subst hiw
              simp only [ite_true, hsc1 i, hw_ne_vn, ite_false, hsc' i]
              have hne0 : i.val ≠ 0 := fun h => hw_ne_v0 (Fin.ext h)
              have hnelast : i.val ≠ n - 1 := fun h => hw_ne_vn (Fin.ext h)
              simp only [s', hne0, hnelast, ite_false]
              omega
            · by_cases hi0 : i = v0
              · subst hi0
                simp only [hiw, ite_false, ite_true, hsc1 v0, hv0n, hsc'_v0]
                have hpos0 : 1 ≤ s v0 := hs0_pos
                omega
              · simp only [hiw, hi0, ite_false, hsc1 i]
                by_cases hin : i = vn
                · subst hin
                  simp only [ite_true, hsc'_vn]
                  omega
                · simp only [hin, ite_false, hsc' i]
                  have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                  have hnelast : i.val ≠ n - 1 := fun h => hin (Fin.ext h)
                  simp only [s', hne0, hnelast, ite_false]

/-- **Landau's score-sequence theorem** (Landau 1953; exact locators not verified offline): a
nondecreasing sequence `s : Fin n → ℕ` is the out-degree sequence of a tournament (`IsTournament`)
iff its prefix sums satisfy `k * (k - 1) / 2 ≤ ∑ i : Fin k, s i` for all `k ≤ n` with equality at
`k = n`. -/
theorem landau_score_sequence_iff {n : ℕ} {s : Fin n → ℕ} (hmono : Monotone s) :
    (∃ T : Fin n → Fin n → Prop, IsTournament T ∧
        ∀ i : Fin n, Set.ncard {j : Fin n | T i j} = s i) ↔
      (∀ k : ℕ, (hk : k ≤ n) → k * (k - 1) / 2 ≤ ∑ i : Fin k, s ⟨i.val, by omega⟩) ∧
      (∑ i : Fin n, s i = n * (n - 1) / 2) := by
  classical
  rw [← landau_score_sequence_iff_bool hmono]
  constructor
  · rintro ⟨T, hT, hscore⟩
    refine ⟨fun u v => decide (T u v), ⟨fun v => decide_eq_false (hT.irrefl v),
      fun u v huv => ?_⟩, fun i => ?_⟩
    · by_cases h : T u v
      · have hnv : ¬ T v u := (hT.complete u v huv).mp h
        simp only [decide_eq_true_eq.mpr h, decide_eq_false hnv, Bool.not_false]
      · have hv : T v u := (hT.complete v u huv.symm).mpr h
        simp only [decide_eq_false h, decide_eq_true_eq.mpr hv, Bool.not_true]
    · rw [← hscore i, ← tourOutScore_eq_ncard T i]
      unfold boolTourOutScore tourOutScore
      congr 1
  · rintro ⟨Tb, hTb, hscore⟩
    let T : Fin n → Fin n → Prop := fun u v => Tb u v = true
    have hT : IsTournament T := by
      refine ⟨fun v h => ?_, fun u v huv => ?_⟩
      · dsimp only [T] at h
        rw [hTb.left v] at h
        cases h
      · have hcomp := hTb.right u v huv
        dsimp only [T]
        cases hvu : Tb v u
        · simp only [hvu, Bool.not_false] at hcomp
          simp only [hcomp, Bool.false_eq_true, not_false_eq_true]
        · simp only [hvu, Bool.not_true] at hcomp
          simp only [hcomp, Bool.false_eq_true, not_true_eq_false]
    refine ⟨T, hT, fun i => ?_⟩
    rw [← tourOutScore_eq_ncard T i]
    exact hscore i

end LandauScore

end Cslib.Combinatorics.HamiltonianAndGallai
