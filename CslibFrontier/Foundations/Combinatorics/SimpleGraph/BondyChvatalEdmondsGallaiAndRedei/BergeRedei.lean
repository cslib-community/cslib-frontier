/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Perm

import CslibFrontier.Foundations.Data.Finset.Involution
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Berge's Digraph-Complement Parity Theorem and Rédei's Odd-Path Theorem

Zero-`Real` formalization of tournament relations (`IsTournament`), directed Hamiltonian paths
(`IsDigraphHamPath`), Berge's universal digraph-complement Hamiltonian-path parity theorem, and
Rédei's (1934) odd-Hamiltonian-path theorem for finite tournaments.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsTournament`: irreflexive complete oriented relation.
* `Cslib.Combinatorics.HamiltonianAndGallai.IsDigraphHamPath`: directed Hamiltonian path encoded
  as a permutation `Equiv.Perm (Fin n)`.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.digraph_hamPath_card_mod_two_eq_compl`: Berge's
  universal parity identity between the Hamiltonian path counts of a digraph and its complement.
* `Cslib.Combinatorics.HamiltonianAndGallai.redei_odd_tournament_hamPaths_fin`,
  `Cslib.Combinatorics.HamiltonianAndGallai.redei_exists_and_odd_tournament_hamPaths`: Rédei's
  theorem that every nonempty finite tournament has an odd number of directed Hamiltonian paths.

## Implementation notes

Berge's parity identity is proved over `ZMod 2` by expanding the indicator product
`∏ i, (1 + 1_E(p i, p (i + 1)))` over proper subsets `S ⊂ Fin (n - 1)` and pairing the
resulting configurations `(S, p)` via the fixed-point-free block-swap involution `bergePhi`, which
swaps the first two maximal contiguous runs of `S`. Rédei's theorem then follows by arc-flip
invariance (`tour_flip_parity`) and induction on the number of backward arcs relative to a fixed
linear order on `Fin n`, whose base case is the transitive tournament with unique Hamiltonian path
`1 : Equiv.Perm (Fin n)`.

## References

* L. Rédei, *Ein kombinatorischer Satz*, Acta Litt. Sci. Szeged **7** (1934), 39–43.
* C. Berge, *Graphs and Hypergraphs*, North-Holland, Amsterdam, 1973, Ch. 10, §2.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

/-! ### Tournaments and directed Hamiltonian paths -/

/-- A tournament relation: irreflexive and oriented uniquely on every unordered pair of distinct
vertices. -/
structure IsTournament {V : Type u} (T : V → V → Prop) : Prop where
  /-- No vertex beats itself. -/
  irrefl : ∀ v : V, ¬ T v v
  /-- Between every pair of distinct vertices, exactly one directed arc is present. -/
  complete : ∀ u v : V, u ≠ v → (T u v ↔ ¬ T v u)

/-- A permutation `p : Equiv.Perm (Fin n)` is a directed Hamiltonian path of `D`. -/
@[expose] def IsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin (n - 1), D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)

instance instDecidablePredIsDigraphHamPath {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D] :
    DecidablePred (IsDigraphHamPath D) :=
  fun _ => by
    unfold IsDigraphHamPath
    infer_instance

/-! ### Berge's block-swap involution and complement parity theorem -/

private def bergeBlockSwapFun (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) : Fin n :=
  if h1 : j.val < b then ⟨j.val + a, by omega⟩
  else if h2 : j.val < a + b then ⟨j.val - b, by omega⟩
  else j

private lemma bergeBlockSwapFun_invol (n a b : ℕ) (hab : a + b ≤ n) (j : Fin n) :
    bergeBlockSwapFun n b a (by omega) (bergeBlockSwapFun n a b hab j) = j := by
  dsimp only [bergeBlockSwapFun]
  by_cases h1 : j.val < b
  · have ha1 : ¬ (j.val + a < a) := by omega
    have ha2 : j.val + a < b + a := by omega
    simp only [h1, ha1, ha2, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    omega
  · by_cases h2 : j.val < a + b
    · have ha1 : j.val - b < a := by omega
      simp only [h1, h2, ha1, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · have ha1 : ¬ (j.val < a) := by omega
      have ha2 : ¬ (j.val < b + a) := by omega
      simp only [h1, h2, ha1, ha2, ↓reduceDIte]

private def bergeBlockSwap (n a b : ℕ) (hab : a + b ≤ n) : Equiv.Perm (Fin n) where
  toFun := bergeBlockSwapFun n a b hab
  invFun := bergeBlockSwapFun n b a (by omega)
  left_inv := bergeBlockSwapFun_invol n a b hab
  right_inv := bergeBlockSwapFun_invol n b a (by omega)

private def bergeFirstBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h : (Finset.univ \ S).Nonempty then ((Finset.univ \ S).min' h).val else n - 1

private def bergeSecondBreak (n : ℕ) (S : Finset (Fin (n - 1))) : ℕ :=
  if h1 : (Finset.univ \ S).Nonempty then
    let r := (Finset.univ \ S).min' h1
    if h2 : ((Finset.univ \ S).erase r).Nonempty then
      (((Finset.univ \ S).erase r).min' h2).val
    else n - 1
  else n - 1

private def bergePhi (n : ℕ) (x : Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :
    Finset (Fin (n - 1)) × Equiv.Perm (Fin n) :=
  if hlt : bergeFirstBreak n x.fst < bergeSecondBreak n x.fst ∧
      bergeSecondBreak n x.fst ≤ n - 1 then
    let r := bergeFirstBreak n x.fst
    let s := bergeSecondBreak n x.fst
    let a := r + 1
    let b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ x.fst)
    (S', (bergeBlockSwap n a b (by omega)).trans x.snd)
  else x

/-- **Berge's digraph-complement parity theorem** (Berge 1973; exact locators not verified
offline): the number of directed Hamiltonian paths of `D` has the same parity as that of its
complement `fun u v => u ≠ v ∧ ¬ D u v`. -/
theorem digraph_hamPath_card_mod_two_eq_compl {n : ℕ}
    (D : Fin n → Fin n → Prop) [DecidableRel D] :
    (Finset.univ.filter (IsDigraphHamPath D)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (fun u v => u ≠ v ∧ ¬ D u v))).card % 2 := by
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  suffices hZ : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) by
    have hv := congrArg ZMod.val hZ
    simpa only [ZMod.val_natCast] using hv
  -- Phase 1: expand `1_Ham(D)` over `ZMod 2` into `1_Ham(E)` plus proper-subset pairs `Ω`.
  have hD_ind : ∀ p : Equiv.Perm (Fin n),
      (if IsDigraphHamPath D p then (1 : ZMod 2) else 0) =
        ∏ i : Fin (n - 1),
          (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) := by
    intro p
    have hstep : ∀ i : Fin (n - 1),
        (1 + if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
          if D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
      intro i
      have hne : p ⟨i.val, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val (p.injective h)
        dsimp only at hv
        omega
      by_cases hD : D (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
      · have hnotE : ¬ E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := fun h => h.right hD
        simp only [hD, hnotE, ite_true, ite_false, add_zero]
      · have hE : E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := ⟨hne, hD⟩
        simp only [hD, hE, ite_true, ite_false]
        decide
    simp only [hstep]
    by_cases hP : IsDigraphHamPath D p
    · simp only [hP, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [hP i, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      unfold IsDigraphHamPath at hP
      push Not at hP
      obtain ⟨i, hi⟩ := hP
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])
  have hprod_S : ∀ (p : Equiv.Perm (Fin n)) (S : Finset (Fin (n - 1))),
      (∏ i ∈ S, if E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0) =
        if ∀ i ∈ S, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) then (1 : ZMod 2) else 0 := by
    intro p S
    split_ifs with hS
    · exact Finset.prod_eq_one fun i hi => by simp only [hS i hi, ↓reduceIte]
    · push Not at hS
      obtain ⟨i, hiS, hiE⟩ := hS
      exact Finset.prod_eq_zero hiS (by simp only [hiE, ↓reduceIte])
  let Ω : Finset (Finset (Fin (n - 1)) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun x =>
      x.fst ≠ Finset.univ ∧
        ∀ i ∈ x.fst, E (x.snd ⟨i.val, by omega⟩) (x.snd ⟨i.val + 1, by omega⟩)
  have hsum_eq : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
      ((Finset.univ.filter (IsDigraphHamPath E)).card : ZMod 2) + (Ω.card : ZMod 2) := by
    have h1 : ((Finset.univ.filter (IsDigraphHamPath D)).card : ZMod 2) =
        ∑ p : Equiv.Perm (Fin n), if IsDigraphHamPath D p then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_boole]
    rw [h1]
    simp_rw [hD_ind, Finset.prod_one_add, hprod_S]
    rw [Finset.sum_comm]
    have hpow : (Finset.univ : Finset (Fin (n - 1))).powerset = Finset.univ := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ]
    rw [hpow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (n - 1))))]
    congr 1
    · rw [Finset.sum_boole]
      have hEq : (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
          ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
            E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)) =
          Finset.univ.filter (IsDigraphHamPath E) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_imp_iff, IsDigraphHamPath]
      rw [hEq]
    · have hcardΩ : (Ω.card : ZMod 2) = ∑ x ∈ Ω, (1 : ZMod 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcardΩ]
      have hΩ_eq : Ω = ((Finset.univ.erase (Finset.univ : Finset (Fin (n - 1)))).biUnion fun S =>
          (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
            ∀ i ∈ S, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)).image fun p => (S, p)) := by
        ext ⟨S, p⟩
        simp [Ω]
      rw [hΩ_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_image, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
        intro p₁ _ p₂ _ h
        exact (Prod.mk.inj h).right
      · intro S₁ _ S₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨p₁, _, rfl⟩ := hx1
        obtain ⟨p₂, _, heq⟩ := hx2
        exact hne (Prod.mk.inj heq).left.symm
  rw [hsum_eq]
  suffices hΩeven : Even Ω.card by
    obtain ⟨k, hk⟩ := hΩeven
    have hk2 : (Ω.card : ZMod 2) = 0 := by
      rw [hk, Nat.cast_add]
      have hdouble : ∀ x : ZMod 2, x + x = 0 := by decide
      exact hdouble _
    rw [hk2, add_zero]
  by_cases hn2 : n < 2
  · have hΩempty : Ω = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ⟨S, p⟩ hx
      rw [Finset.mem_filter] at hx
      apply hx.right.left
      ext i
      have := i.isLt
      omega
    rw [hΩempty, Finset.card_empty]
    exact ⟨0, rfl⟩
  -- Phase 2: analyze the first two breaks `r < s` of a proper subset `S` and verify `bergePhi`.
  have hbreaks : ∀ S : Finset (Fin (n - 1)), S ≠ Finset.univ →
      (Finset.univ \ S).Nonempty ∧
      bergeFirstBreak n S < bergeSecondBreak n S ∧ bergeSecondBreak n S ≤ n - 1 ∧
      (∀ i : Fin (n - 1), i.val < bergeFirstBreak n S → i ∈ S) ∧
      (∀ h : bergeFirstBreak n S < n - 1, (⟨bergeFirstBreak n S, h⟩ : Fin (n - 1)) ∉ S) ∧
      (∀ i : Fin (n - 1), bergeFirstBreak n S < i.val → i.val < bergeSecondBreak n S → i ∈ S) ∧
      (∀ h : bergeSecondBreak n S < n - 1, (⟨bergeSecondBreak n S, h⟩ : Fin (n - 1)) ∉ S) := by
    intro S hSne
    have hne : (Finset.univ \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hSne (Finset.eq_univ_iff_forall.mpr fun i => hempty (Finset.mem_univ i))
    set r0 := (Finset.univ \ S).min' hne with hr0_def
    have hr_eq : bergeFirstBreak n S = r0.val := by
      simp only [bergeFirstBreak, hne, ↓reduceDIte, hr0_def]
    have hr0_notS : r0 ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).right
    have hr0_min : ∀ i : Fin (n - 1), i.val < r0.val → i ∈ S := by
      intro i hi
      by_contra hiS
      have hle := Finset.min'_le _ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩)
      have hval : r0.val ≤ i.val := hle
      omega
    refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [bergeSecondBreak, hne, ↓reduceDIte, hr_eq]
      split_ifs with h2
      · have hmem := Finset.min'_mem _ h2
        rw [Finset.mem_erase] at hmem
        have hle : r0 ≤ ((Finset.univ \ S).erase r0).min' h2 :=
          Finset.min'_le _ _ hmem.right
        have hne' : ((Finset.univ \ S).erase r0).min' h2 ≠ r0 := hmem.left
        have hval_le : r0.val ≤ (((Finset.univ \ S).erase r0).min' h2).val := hle
        have hval_ne : (((Finset.univ \ S).erase r0).min' h2).val ≠ r0.val :=
          fun heq => hne' (Fin.ext heq)
        change r0.val < (((Finset.univ \ S).erase r0).min' h2).val
        omega
      · exact r0.isLt
    · simp only [bergeSecondBreak, hne, ↓reduceDIte]
      split_ifs with h2
      · exact le_of_lt (((Finset.univ \ S).erase r0).min' h2).isLt
      · exact le_rfl
    · intro i hi
      rw [hr_eq] at hi
      exact hr0_min i hi
    · intro h
      have hreq : (⟨bergeFirstBreak n S, h⟩ : Fin (n - 1)) = r0 := Fin.ext hr_eq
      rw [hreq]
      exact hr0_notS
    · intro i hi1 hi2
      rw [hr_eq] at hi1
      simp only [bergeSecondBreak, hne, ↓reduceDIte] at hi2
      by_contra hiS
      have hne_ir : i ≠ r0 := by
        intro h
        rw [h] at hi1
        omega
      have hi_er : i ∈ (Finset.univ \ S).erase r0 :=
        Finset.mem_erase.mpr ⟨hne_ir, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
      have h2 : ((Finset.univ \ S).erase r0).Nonempty := ⟨i, hi_er⟩
      have hi2' : i.val < (((Finset.univ \ S).erase r0).min' h2).val := by
        simpa only [← hr0_def, h2, ↓reduceDIte] using hi2
      have hle : (((Finset.univ \ S).erase r0).min' h2).val ≤ i.val := Finset.min'_le _ i hi_er
      omega
    · intro h
      simp only [bergeSecondBreak, hne, ↓reduceDIte] at h ⊢
      split_ifs at h with h2
      · have hmem := Finset.mem_erase.mp (Finset.min'_mem _ h2)
        have hnotS := (Finset.mem_sdiff.mp hmem.right).right
        have heq : (⟨if h2 : ((Finset.univ \ S).erase r0).Nonempty then
            (((Finset.univ \ S).erase r0).min' h2).val else n - 1, by
            split_ifs with h2'
            · exact (((Finset.univ \ S).erase r0).min' h2').isLt
            · omega⟩ : Fin (n - 1)) =
            ((Finset.univ \ S).erase r0).min' h2 := by
          apply Fin.ext
          dsimp only
          split_ifs with h2'
          · rfl
          · exact False.elim (h2' h2)
        rw [heq]
        exact hnotS
      · omega
  have hS'_breaks : ∀ S : Finset (Fin (n - 1)), S ≠ Finset.univ →
      let r := bergeFirstBreak n S
      let s := bergeSecondBreak n S
      let b := s - r
      let S' : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
      S' ≠ Finset.univ ∧ bergeFirstBreak n S' = b - 1 ∧ bergeSecondBreak n S' = s := by
    intro S hSne
    obtain ⟨hne, hrs, hsn, hlt_r, hr_not, hbtwn, hs_not⟩ := hbreaks S hSne
    dsimp only
    set r := bergeFirstBreak n S
    set s := bergeSecondBreak n S
    set b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
    have hb1_lt : b - 1 < n - 1 := by omega
    have hb1_notS' : (⟨b - 1, hb1_lt⟩ : Fin (n - 1)) ∉ S' := by
      intro hmem
      rw [Finset.mem_filter] at hmem
      exact hmem.right.left rfl
    have hS'ne : S' ≠ Finset.univ := fun heq => hb1_notS' (heq ▸ Finset.mem_univ _)
    have hne' : (Finset.univ \ S').Nonempty :=
      ⟨⟨b - 1, hb1_lt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb1_notS'⟩⟩
    have hr' : bergeFirstBreak n S' = b - 1 := by
      simp only [bergeFirstBreak, hne', ↓reduceDIte]
      have hle : ((Finset.univ \ S').min' hne').val ≤ b - 1 :=
        Finset.min'_le (Finset.univ \ S') ⟨b - 1, hb1_lt⟩
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb1_notS'⟩)
      have hge : b - 1 ≤ ((Finset.univ \ S').min' hne').val := by
        by_contra hlt
        have hmem := Finset.min'_mem _ hne'
        rw [Finset.mem_sdiff] at hmem
        exact hmem.right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, Or.inl (by omega)⟩)
      omega
    have hs' : bergeSecondBreak n S' = s := by
      simp only [bergeSecondBreak, hne', ↓reduceDIte]
      have hmin_eq : (Finset.univ \ S').min' hne' = ⟨b - 1, hb1_lt⟩ := by
        apply Fin.ext
        dsimp only
        rw [← hr']
        simp only [bergeFirstBreak, hne', ↓reduceDIte]
      by_cases hslt : s < n - 1
      · have hs_notS' : (⟨s, hslt⟩ : Fin (n - 1)) ∉ S' := by
          intro hmem
          rw [Finset.mem_filter] at hmem
          rcases hmem.right.right with hlt' | hS'
          · dsimp only at hlt'
            omega
          · exact hs_not hslt hS'
        have hs_in : (⟨s, hslt⟩ : Fin (n - 1)) ∈ (Finset.univ \ S').erase
            ((Finset.univ \ S').min' hne') := by
          rw [Finset.mem_erase, hmin_eq]
          refine ⟨?_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_notS'⟩⟩
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        have h2 : ((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).Nonempty :=
          ⟨⟨s, hslt⟩, hs_in⟩
        simp only [h2, ↓reduceDIte]
        have hle : (((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).min' h2).val ≤ s :=
          Finset.min'_le ((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')) ⟨s, hslt⟩ hs_in
        have hge : s ≤ (((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).min' h2).val := by
          by_contra hlt
          have hmem := Finset.min'_mem _ h2
          rw [Finset.mem_erase, Finset.mem_sdiff] at hmem
          have hne_b : (((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).min' h2).val ≠
              b - 1 := fun heq =>
            hmem.left (Fin.ext (heq.trans (congrArg Fin.val hmin_eq).symm))
          exact hmem.right.right (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hne_b, Or.inl (by omega)⟩)
        omega
      · have hs_eq : s = n - 1 := by omega
        have hnot2 : ¬ ((Finset.univ \ S').erase ((Finset.univ \ S').min' hne')).Nonempty := by
          rintro ⟨i, hi⟩
          rw [Finset.mem_erase, hmin_eq, Finset.mem_sdiff] at hi
          have hne_b : i.val ≠ b - 1 := fun heq => hi.left (Fin.ext heq)
          have hilt := i.isLt
          exact hi.right.right (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hne_b, Or.inl (by omega)⟩)
        simp only [hnot2, ↓reduceDIte]
        exact hs_eq.symm
    exact ⟨hS'ne, hr', hs'⟩
  have hphi_eq : ∀ S : Finset (Fin (n - 1)), ∀ p : Equiv.Perm (Fin n), S ≠ Finset.univ →
      let r := bergeFirstBreak n S
      let s := bergeSecondBreak n S
      let a := r + 1
      let b := s - r
      let S' : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
      ∀ hab : a + b ≤ n, bergePhi n (S, p) = (S', (bergeBlockSwap n a b hab).trans p) := by
    intro S p hSne
    obtain ⟨_, hrs, hsn, _, _, _, _⟩ := hbreaks S hSne
    dsimp only
    intro hab
    unfold bergePhi
    dsimp only
    split_ifs with hcond'
    · rfl
    · exact False.elim (hcond' ⟨hrs, hsn⟩)
  -- Phase 3: show `bergePhi n` is a fixed-point-free involution on `Ω`.
  refine Finset.even_card_of_involution (bergePhi n) ?_ ?_ ?_
  · intro ⟨S, p⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hSne, hpE⟩ := hx.right
    obtain ⟨_, hrs, hsn, hlt_r, _, hbtwn, hs_not⟩ := hbreaks S hSne
    set r := bergeFirstBreak n S with hr_def
    set s := bergeSecondBreak n S with hs_def
    set a := r + 1 with ha_def
    set b := s - r with hb_def
    rw [hphi_eq S p hSne (by omega)]
    rw [Finset.mem_filter]
    have ⟨hS'ne, _, _⟩ := hS'_breaks S hSne
    refine ⟨Finset.mem_univ _, hS'ne, fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi
    obtain ⟨hne_b, hior⟩ := hi.right
    have hilt := i.isLt
    simp only [Equiv.trans_apply, bergeBlockSwap, bergeBlockSwapFun, Equiv.coe_fn_mk,
      ← hr_def, ← hs_def, ← ha_def, ← hb_def]
    by_cases h1 : i.val < b - 1
    · have h1a : i.val < b := by omega
      have h1b : i.val + 1 < b := by omega
      simp only [h1a, h1b, ↓reduceDIte]
      have hia_in : (⟨i.val + a, by omega⟩ : Fin (n - 1)) ∈ S := by
        refine hbtwn ⟨i.val + a, by omega⟩ ?_ ?_
        · dsimp only
          omega
        · dsimp only
          omega
      have hE := hpE ⟨i.val + a, by omega⟩ hia_in
      convert hE using 2
      apply Fin.ext
      dsimp only
      omega
    · by_cases h2 : i.val < s
      · have h2a : ¬ (i.val < b) := by omega
        have h2b : i.val < a + b := by omega
        have h2c : ¬ (i.val + 1 < b) := by omega
        have h2d : i.val + 1 < a + b := by omega
        simp only [h2a, h2b, h2c, h2d, ↓reduceDIte]
        have hib_in : (⟨i.val - b, by omega⟩ : Fin (n - 1)) ∈ S := by
          refine hlt_r ⟨i.val - b, by omega⟩ ?_
          dsimp only
          omega
        have hE := hpE ⟨i.val - b, by omega⟩ hib_in
        convert hE using 2
        apply Fin.ext
        dsimp only
        omega
      · have hiS : i ∈ S := hior.resolve_left h2
        have hne_s : i.val ≠ s := by
          intro heq
          refine hs_not (by omega) ?_
          have his : (⟨s, by omega⟩ : Fin (n - 1)) = i := Fin.ext heq.symm
          rw [his]
          exact hiS
        have h3a : ¬ (i.val < b) := by omega
        have h3b : ¬ (i.val < a + b) := by omega
        have h3c : ¬ (i.val + 1 < b) := by omega
        have h3d : ¬ (i.val + 1 < a + b) := by omega
        simp only [h3a, h3b, h3c, h3d, ↓reduceDIte]
        exact hpE i hiS
  · intro ⟨S, p⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hSne, _⟩ := hx.right
    obtain ⟨_, hrs, hsn, hlt_r, hr_not, hbtwn, _⟩ := hbreaks S hSne
    set r := bergeFirstBreak n S
    set s := bergeSecondBreak n S
    set a := r + 1
    set b := s - r
    let S' : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) => i.val ≠ b - 1 ∧ (i.val < s ∨ i ∈ S)
    have ⟨hS'ne, hr', hs'⟩ := hS'_breaks S hSne
    have ha' : bergeFirstBreak n S' + 1 = b := by
      rw [hr']
      omega
    have hb' : bergeSecondBreak n S' - bergeFirstBreak n S' = a := by
      rw [hr', hs']
      omega
    rw [hphi_eq S p hSne (by omega)]
    rw [hphi_eq S' ((bergeBlockSwap n a b (by omega)).trans p) hS'ne (by omega)]
    ext1
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hs'' : bergeSecondBreak n S' = s := hs'
      have hb'' : bergeSecondBreak n S' - bergeFirstBreak n S' - 1 = r := by omega
      rw [hb'', hs'']
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hner, hlt | ⟨_, hlt' | hiS⟩⟩
        · by_cases hi_r : i.val < r
          · exact hlt_r i hi_r
          · exact hbtwn i (by omega) hlt
        · by_cases hi_r : i.val < r
          · exact hlt_r i hi_r
          · exact hbtwn i (by omega) hlt'
        · exact hiS
      · intro hiS
        have hner : i.val ≠ r := by
          intro heq
          refine hr_not (by omega) ?_
          have hir : (⟨r, by omega⟩ : Fin (n - 1)) = i := Fin.ext heq.symm
          rw [hir]
          exact hiS
        by_cases hilt : i.val < s
        · exact ⟨hner, Or.inl hilt⟩
        · exact ⟨hner, Or.inr ⟨by omega, Or.inr hiS⟩⟩
    · ext j
      simp only [Equiv.trans_apply]
      congr 1
      have hswap : bergeBlockSwap n (bergeFirstBreak n S' + 1)
          (bergeSecondBreak n S' - bergeFirstBreak n S') (by omega) j =
          (bergeBlockSwap n a b (by omega)).symm j := by
        simp only [bergeBlockSwap, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ha', hb']
      rw [hswap, Equiv.apply_symm_apply]
  · intro ⟨S, p⟩ hx heq
    rw [Finset.mem_filter] at hx
    obtain ⟨hSne, _⟩ := hx.right
    obtain ⟨_, hrs, hsn, _, _, _, _⟩ := hbreaks S hSne
    rw [hphi_eq S p hSne (by omega)] at heq
    have hpEq := (Prod.mk.inj heq).right
    have h0 := Equiv.congr_fun hpEq ⟨0, by omega⟩
    simp only [Equiv.trans_apply, bergeBlockSwap, bergeBlockSwapFun, Equiv.coe_fn_mk] at h0
    have hbpos : 0 < bergeSecondBreak n S - bergeFirstBreak n S := by omega
    simp only [hbpos, ↓reduceDIte] at h0
    have hinj := congrArg Fin.val (p.injective h0)
    dsimp only at hinj
    omega

/-! ### Arc-flip parity invariance and Rédei's odd-path theorem -/

section Redei

/-- Tournament relation obtained from `T` by reversing the single arc `a → b` to `b → a`. -/
private def flipArc {n : ℕ} (T : Fin n → Fin n → Prop) (a b u v : Fin n) : Prop :=
  if u = a ∧ v = b then False else if u = b ∧ v = a then True else T u v

private instance instDecidableRelFlipArc {n : ℕ} (T : Fin n → Fin n → Prop) [DecidableRel T]
    (a b : Fin n) : DecidableRel (flipArc T a b) :=
  fun _ _ => by
    unfold flipArc
    infer_instance

private lemma tour_flip_parity {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T)
    {a b : Fin n} (hab : T a b) :
    (Finset.univ.filter (IsDigraphHamPath T)).card % 2 =
      (Finset.univ.filter (IsDigraphHamPath (flipArc T a b))).card % 2 := by
  have hne : a ≠ b := fun h => hT.irrefl a (h ▸ hab)
  have hnotba : ¬ T b a := (hT.complete a b hne).mp hab
  let D : Fin n → Fin n → Prop := fun u v => T u v ∧ ¬ (u = a ∧ v = b)
  let E : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ ¬ D u v
  let revP : Equiv.Perm (Fin n) := Fin.revPerm
  have hrev_invol : ∀ p : Equiv.Perm (Fin n), revP.trans (revP.trans p) = p := fun p => by
    ext i
    simp only [Equiv.trans_apply, revP, Fin.revPerm_apply, Fin.rev_rev]
  have hrev_inj : Function.Injective (fun p : Equiv.Perm (Fin n) => revP.trans p) :=
    fun p₁ p₂ h => by
      have h' := congrArg (fun q => revP.trans q) h
      rwa [hrev_invol, hrev_invol] at h'
  -- Partition `HamPath(E)` into paths avoiding `{a→b, b→a}`, using `a→b`, and using `b→a`.
  let usesArc (x y : Fin n) (p : Equiv.Perm (Fin n)) : Prop :=
    ∃ i : Fin (n - 1), p ⟨i.val, by omega⟩ = x ∧ p ⟨i.val + 1, by omega⟩ = y
  have : DecidablePred (usesArc a b) := fun _ => inferInstanceAs (Decidable (∃ _, _))
  have : DecidablePred (usesArc b a) := fun _ => inferInstanceAs (Decidable (∃ _, _))
  let HE := Finset.univ.filter (IsDigraphHamPath E)
  let HE0 := HE.filter fun p => ¬ usesArc a b p ∧ ¬ usesArc b a p
  let HEab := HE.filter (usesArc a b)
  let HEba := HE.filter (usesArc b a)
  have hnot_both : ∀ p : Equiv.Perm (Fin n), ¬ (usesArc a b p ∧ usesArc b a p) := by
    rintro p ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩⟩
    have h1 := congrArg Fin.val (p.injective (hi1.trans hj2.symm))
    have h2 := congrArg Fin.val (p.injective (hi2.trans hj1.symm))
    dsimp only at h1 h2
    omega
  have hHE_eq : HE = HE0 ∪ HEab ∪ HEba := by
    ext p
    simp only [Finset.mem_union, HE0, HEab, HEba, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hab' : usesArc a b p
      · exact Or.inl (Or.inr ⟨hp, hab'⟩)
      · by_cases hba' : usesArc b a p
        · exact Or.inr ⟨hp, hba'⟩
        · exact Or.inl (Or.inl ⟨hp, hab', hba'⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hdisj1 : Disjoint HE0 HEab := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h1.right.left h2.right
  have hdisj2 : Disjoint (HE0 ∪ HEab) HEba := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h2
    rw [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · rw [Finset.mem_filter] at h1
      exact h1.right.right h2.right
    · rw [Finset.mem_filter] at h1
      exact hnot_both p ⟨h1.right, h2.right⟩
  have hHE_card : HE.card = HE0.card + HEab.card + HEba.card := by
    rw [hHE_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hE_iff : ∀ u v : Fin n, u ≠ v →
      (E u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ D v u) := by
    intro u v huv
    dsimp only [E, D]
    by_cases h1 : u = a ∧ v = b
    · constructor
      · intro _
        exact Or.inl h1
      · intro _
        exact ⟨huv, fun h => h.right h1⟩
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨hu, hv⟩
        subst hu
        subst hv
        constructor
        · intro _
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · intro _
          exact ⟨huv, fun h => hnotba h.left⟩
      · have h3 : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have hcomp := hT.complete u v huv
        constructor
        · intro ⟨_, hnotD⟩
          have hnotT : ¬ T u v := fun hTuv => hnotD ⟨hTuv, h1⟩
          refine Or.inr (Or.inr ⟨?_, h3⟩)
          by_contra hnotTvu
          exact hnotT (hcomp.mpr hnotTvu)
        · rintro (h | h | ⟨hTvu, _⟩)
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · refine ⟨huv, fun ⟨hTuv, _⟩ => (hcomp.mp hTuv) hTvu⟩
  -- Path reversal `revP.trans` maps `i ↔ n - 2 - i`.
  have hrev_step : ∀ (p : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      (revP.trans p) ⟨i.val, by omega⟩ = p ⟨(n - 2 - i.val) + 1, by omega⟩ ∧
      (revP.trans p) ⟨i.val + 1, by omega⟩ = p ⟨n - 2 - i.val, by omega⟩ := by
    intro p i
    have hi := i.isLt
    simp only [Equiv.trans_apply, revP, Fin.revPerm_apply]
    constructor
    · congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp only
      omega
    · congr 1
      apply Fin.ext
      rw [Fin.val_rev]
      dsimp only
      omega
  have hrev_E : ∀ (p : Equiv.Perm (Fin n)), IsDigraphHamPath E p → ∀ i : Fin (n - 1),
      let j : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩
      (p ⟨j.val, by omega⟩ = a ∧ p ⟨j.val + 1, by omega⟩ = b) ∨
      (p ⟨j.val, by omega⟩ = b ∧ p ⟨j.val + 1, by omega⟩ = a) ∨
      D ((revP.trans p) ⟨i.val, by omega⟩) ((revP.trans p) ⟨i.val + 1, by omega⟩) := by
    intro p hp i j
    have hEj := hp j
    have hne_p : p ⟨j.val, by omega⟩ ≠ p ⟨j.val + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val (p.injective h)
      dsimp only at hv
      omega
    rw [hE_iff _ _ hne_p] at hEj
    have hpair := hrev_step p i
    rwa [hpair.left, hpair.right]
  have hrev_uses : ∀ (p : Equiv.Perm (Fin n)) (x y : Fin n),
      usesArc x y p → usesArc y x (revP.trans p) := by
    rintro p x y ⟨j, hj1, hj2⟩
    have hjlt := j.isLt
    have hpair := hrev_step p ⟨n - 2 - j.val, by omega⟩
    refine ⟨⟨n - 2 - j.val, by omega⟩, ?_, ?_⟩
    · rw [hpair.left]
      convert hj2 using 2
      apply Fin.ext
      dsimp only
      omega
    · rw [hpair.right]
      convert hj1 using 2
      apply Fin.ext
      dsimp only
      omega
  have hT_iff : ∀ u v : Fin n, T u v ↔ (u = a ∧ v = b) ∨ D u v := by
    intro u v
    dsimp only [D]
    by_cases h : u = a ∧ v = b
    · rcases h with ⟨rfl, rfl⟩
      simp [hab]
    · simp [h]
  have hT'_iff : ∀ u v : Fin n, flipArc T a b u v ↔ (u = b ∧ v = a) ∨ D u v := by
    intro u v
    dsimp only [flipArc, D]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hne]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hne.symm]
      · simp [h1, h2]
  have hE_rev : ∀ (q : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      E ((revP.trans q) ⟨i.val, by omega⟩) ((revP.trans q) ⟨i.val + 1, by omega⟩) ↔
      let j := n - 2 - i.val
      (q ⟨j + 1, by omega⟩ = a ∧ q ⟨j, by omega⟩ = b) ∨
      (q ⟨j + 1, by omega⟩ = b ∧ q ⟨j, by omega⟩ = a) ∨
      D (q ⟨j, by omega⟩) (q ⟨j + 1, by omega⟩) := by
    intro q i
    have hpair := hrev_step q i
    rw [hpair.left, hpair.right]
    have hne_q : q ⟨(n - 2 - i.val) + 1, by omega⟩ ≠ q ⟨n - 2 - i.val, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val (q.injective h)
      dsimp only at hv
      omega
    exact hE_iff _ _ hne_q
  -- Bijection 1: `HE0 ↔ HamPath(D)` via path reversal.
  have hcard0 : HE0.card = (Finset.univ.filter (IsDigraphHamPath D)).card := by
    refine Finset.card_bij (fun p _ => revP.trans p) ?_ (fun _ _ _ _ h => hrev_inj h) ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rcases hrev_E p hp.left.right i with ⟨ha, hb⟩ | ⟨hb, ha⟩ | hD
      · exact False.elim (hp.right.left ⟨⟨n - 2 - i.val, by omega⟩, ha, hb⟩)
      · exact False.elim (hp.right.right ⟨⟨n - 2 - i.val, by omega⟩, hb, ha⟩)
      · exact hD
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨revP.trans q, ?_, hrev_invol q⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i => (hE_rev q i).mpr (Or.inr (Or.inr
        (hq.right ⟨n - 2 - i.val, by omega⟩)))⟩, ?_, ?_⟩
      · intro huse
        obtain ⟨j, hj1, hj2⟩ := hrev_uses _ a b huse
        rw [hrev_invol] at hj1 hj2
        have hDj := hq.right j
        rw [hj1, hj2] at hDj
        exact hnotba hDj.left
      · intro huse
        obtain ⟨j, hj1, hj2⟩ := hrev_uses _ b a huse
        rw [hrev_invol] at hj1 hj2
        have hDj := hq.right j
        rw [hj1, hj2] at hDj
        exact hDj.right ⟨rfl, rfl⟩
  -- Bijections 2 & 3: `HE.filter (usesArc y x) ↔ HamPath(R) \ HamPath(D)` via path reversal.
  have hcard_added : ∀ (R : Fin n → Fin n → Prop) [DecidableRel R] (x y : Fin n)
      [DecidablePred (usesArc y x)],
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (∀ u v : Fin n, R u v ↔ (u = x ∧ v = y) ∨ D u v) →
      ¬ D x y →
      (HE.filter (usesArc y x)).card =
        ((Finset.univ.filter (IsDigraphHamPath R)) \
          (Finset.univ.filter (IsDigraphHamPath D))).card := by
    intro R _ x y _ hxy hR_iff hnotD_xy
    refine Finset.card_bij (fun p _ => revP.trans p) ?_ (fun _ _ _ _ h => hrev_inj h) ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · have hpair := hrev_step p i
        rcases hrev_E p hp.left.right i with ⟨ha, hb⟩ | ⟨hb, ha⟩ | hD
        · rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · exact False.elim
              (hnot_both p ⟨⟨⟨n - 2 - i.val, by omega⟩, ha, hb⟩, hxa ▸ hyb ▸ hp.right⟩)
          · exact (hR_iff _ _).mpr
              (Or.inl ⟨(hpair.left.trans hb).trans hxb.symm, (hpair.right.trans ha).trans hya.symm⟩)
        · rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · exact (hR_iff _ _).mpr
              (Or.inl ⟨(hpair.left.trans ha).trans hxa.symm, (hpair.right.trans hb).trans hyb.symm⟩)
          · exact False.elim
              (hnot_both p ⟨hxb ▸ hya ▸ hp.right, ⟨⟨n - 2 - i.val, by omega⟩, hb, ha⟩⟩)
        · exact (hR_iff _ _).mpr (Or.inr hD)
      · rintro ⟨_, hD⟩
        obtain ⟨j, hj1, hj2⟩ := hrev_uses p y x hp.right
        have hDj := hD j
        rw [hj1, hj2] at hDj
        exact hnotD_xy hDj
    · intro q hq
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hq
      have hqR := hq.left.right
      have hqnotD : ¬ IsDigraphHamPath D q := fun h => hq.right ⟨Finset.mem_univ _, h⟩
      unfold IsDigraphHamPath at hqnotD
      push Not at hqnotD
      obtain ⟨j0, hj0⟩ := hqnotD
      have hj0_xy : q ⟨j0.val, by omega⟩ = x ∧ q ⟨j0.val + 1, by omega⟩ = y :=
        ((hR_iff _ _).mp (hqR j0)).resolve_right hj0
      refine ⟨revP.trans q, ?_, hrev_invol q⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i => (hE_rev q i).mpr ?_⟩, hrev_uses q x y ⟨j0, hj0_xy⟩⟩
      rcases (hR_iff _ _).mp (hqR ⟨n - 2 - i.val, by omega⟩) with ⟨hx, hy⟩ | hD
      · rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · exact Or.inr (Or.inl ⟨hy.trans hyb, hx.trans hxa⟩)
        · exact Or.inl ⟨hy.trans hya, hx.trans hxb⟩
      · exact Or.inr (Or.inr hD)
  have hcard_ba : HEba.card =
      ((Finset.univ.filter (IsDigraphHamPath T)) \
        (Finset.univ.filter (IsDigraphHamPath D))).card :=
    hcard_added T a b (Or.inl ⟨rfl, rfl⟩) hT_iff (fun h => h.right ⟨rfl, rfl⟩)
  have hcard_ab : HEab.card =
      ((Finset.univ.filter (IsDigraphHamPath (flipArc T a b))) \
        (Finset.univ.filter (IsDigraphHamPath D))).card :=
    hcard_added (flipArc T a b) b a (Or.inr ⟨rfl, rfl⟩) hT'_iff (fun h => hnotba h.left)
  have hsubT :
      Finset.univ.filter (IsDigraphHamPath D) ⊆ Finset.univ.filter (IsDigraphHamPath T) :=
    fun _ hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i => (hT_iff _ _).mpr (Or.inr ((Finset.mem_filter.mp hp).right i))⟩
  have hsubT' : Finset.univ.filter (IsDigraphHamPath D) ⊆
      Finset.univ.filter (IsDigraphHamPath (flipArc T a b)) :=
    fun _ hp => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i => (hT'_iff _ _).mpr (Or.inr ((Finset.mem_filter.mp hp).right i))⟩
  have hsT : ((Finset.univ.filter (IsDigraphHamPath T)) \
      (Finset.univ.filter (IsDigraphHamPath D))).card +
      (Finset.univ.filter (IsDigraphHamPath D)).card =
      (Finset.univ.filter (IsDigraphHamPath T)).card := by
    finset_card [Finset.univ.filter (IsDigraphHamPath T), Finset.univ.filter (IsDigraphHamPath D)]
  have hsT' : ((Finset.univ.filter (IsDigraphHamPath (flipArc T a b))) \
      (Finset.univ.filter (IsDigraphHamPath D))).card +
      (Finset.univ.filter (IsDigraphHamPath D)).card =
      (Finset.univ.filter (IsDigraphHamPath (flipArc T a b))).card := by
    finset_card [Finset.univ.filter (IsDigraphHamPath (flipArc T a b)),
      Finset.univ.filter (IsDigraphHamPath D)]
  have hberge := digraph_hamPath_card_mod_two_eq_compl D
  change (Finset.univ.filter (IsDigraphHamPath D)).card % 2 = HE.card % 2 at hberge
  rw [hHE_card, hcard0, hcard_ab, hcard_ba] at hberge
  omega

/-- **Rédei's odd-Hamiltonian-path theorem on `Fin n`** (Rédei 1934; exact locators not verified
offline): every tournament on `Fin n` (`1 ≤ n`) has an odd number of directed Hamiltonian paths. -/
theorem redei_odd_tournament_hamPaths_fin {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Prop) [DecidableRel T] (hT : IsTournament T) :
    Odd (Finset.univ.filter (IsDigraphHamPath T)).card := by
  -- Induct on the number of backward arcs `(i < j with T j i)`.
  suffices h : ∀ m : ℕ, ∀ (T : Fin n → Fin n → Prop) [DecidableRel T], IsTournament T →
      ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).card = m →
      Odd (Finset.univ.filter (IsDigraphHamPath T)).card from
    h _ T hT rfl
  intro m
  induction m with
  | zero =>
    intro T _ hT hzero
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
    have htrans : ∀ i j : Fin n, i < j → T i j := by
      intro i j hij
      have hnot : ¬ (i < j ∧ T j i) := fun hpair =>
        hzero (i, j) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hpair⟩)
      have hnotji : ¬ T j i := fun h => hnot ⟨hij, h⟩
      exact (hT.complete i j (ne_of_lt hij)).mpr hnotji
    have hlt_of_T : ∀ u v : Fin n, T u v → u < v := by
      intro u v huv
      by_contra hge
      have hle : v ≤ u := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hT.irrefl v huv
      · exact ((hT.complete v u (ne_of_lt hlt)).mp (htrans v u hlt)) huv
    have hfilter_eq : Finset.univ.filter (IsDigraphHamPath T) = {1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        have hstep : ∀ i : Fin (n - 1), (p ⟨i.val, by omega⟩).val < (p ⟨i.val + 1, by omega⟩).val :=
          fun i => hlt_of_T _ _ (hp i)
        have hge : ∀ k (hk : k < n), k ≤ (p ⟨k, hk⟩).val := by
          intro k
          induction k with
          | zero =>
            intro _
            exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hstep ⟨k, by omega⟩
            dsimp only at h2
            omega
        have hle : ∀ d (hd : d < n), (p ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
          intro d
          induction d with
          | zero =>
            intro _
            have hlt := (p ⟨n - 1 - 0, by omega⟩).isLt
            omega
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := hstep ⟨n - 1 - (d + 1), by omega⟩
            dsimp only at h2
            have hidx : (⟨n - 1 - (d + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ := by
              apply Fin.ext
              dsimp only
              omega
            rw [hidx] at h2
            omega
        ext i
        simp only [Equiv.Perm.one_apply]
        have h1 := hge i.val i.isLt
        have h2 := hle (n - 1 - i.val) (by omega)
        have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
          apply Fin.ext
          dsimp only
          omega
        rw [hidx] at h2
        have h1' : i.val ≤ (p i).val := h1
        omega
      · rintro rfl i
        refine htrans ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ?_
        change i.val < i.val + 1
        omega
    rw [hfilter_eq, Finset.card_singleton]
    exact odd_one
  | succ m ih =>
    intro T _ hT hcard
    have hne : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T x.snd x.fst).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨i0, j0⟩, hij0⟩ := hne
    rw [Finset.mem_filter] at hij0
    obtain ⟨hij_lt, hTji⟩ := hij0.right
    let T' := flipArc T j0 i0
    have hT' : IsTournament T' := by
      refine ⟨fun v => ?_, fun u v huv => ?_⟩
      · dsimp only [T', flipArc]
        have h1 : ¬ (v = j0 ∧ v = i0) := fun h => ne_of_lt hij_lt (h.right.symm.trans h.left)
        have h2 : ¬ (v = i0 ∧ v = j0) := fun h => ne_of_lt hij_lt (h.left.symm.trans h.right)
        simp only [h1, h2, ite_false]
        exact hT.irrefl v
      · dsimp only [T', flipArc]
        by_cases h1 : u = j0 ∧ v = i0
        · rcases h1 with ⟨hu, hv⟩
          rw [hu, hv]
          have h2 : ¬ (i0 = j0 ∧ j0 = i0) := fun h => ne_of_lt hij_lt h.left
          simp only [h2, and_self, ite_true, ite_false, not_true_eq_false]
        · by_cases h2 : u = i0 ∧ v = j0
          · rcases h2 with ⟨hu, hv⟩
            rw [hu, hv]
            have h3 : ¬ (i0 = j0 ∧ j0 = i0) := fun h => ne_of_lt hij_lt h.left
            simp only [h3, and_self, ite_true, ite_false, not_false_eq_true]
          · have h3 : ¬ (v = j0 ∧ u = i0) := fun h => h2 ⟨h.right, h.left⟩
            have h4 : ¬ (v = i0 ∧ u = j0) := fun h => h1 ⟨h.right, h.left⟩
            simp only [h1, h2, h3, h4, ite_false]
            exact hT.complete u v huv
    have hinv_eq : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst) =
        ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst).erase (i0, j0) := by
      ext ⟨u, v⟩
      rw [Finset.mem_erase, ne_eq, Prod.mk.injEq]
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      dsimp only [T', flipArc]
      by_cases huv : u = i0 ∧ v = j0
      · rcases huv with ⟨hu, hv⟩
        rw [hu, hv]
        simp only [and_self, not_true_eq_false, false_and, ite_true, and_false]
      · have hnot1 : ¬ (v = j0 ∧ u = i0) := fun h => huv ⟨h.right, h.left⟩
        constructor
        · rintro ⟨hlt, hT'vu⟩
          have hnot2' : ¬ (v = i0 ∧ u = j0) := by
            rintro ⟨hv, hu⟩
            rw [hv, hu] at hlt
            exact lt_asymm hij_lt hlt
          simp only [hnot1, hnot2', ite_false] at hT'vu
          exact ⟨huv, hlt, hT'vu⟩
        · rintro ⟨_, hlt, hTvu⟩
          have hnot2' : ¬ (v = i0 ∧ u = j0) := by
            rintro ⟨hv, hu⟩
            rw [hv, hu] at hlt
            exact lt_asymm hij_lt hlt
          simp only [hnot1, hnot2', ite_false]
          exact ⟨hlt, hTvu⟩
    have hcard' : ((Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
        x.fst < x.snd ∧ T' x.snd x.fst).card = m := by
      rw [hinv_eq]
      have hmem0 : (i0, j0) ∈ (Finset.univ ×ˢ Finset.univ).filter fun x : Fin n × Fin n =>
          x.fst < x.snd ∧ T x.snd x.fst :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij_lt, hTji⟩
      have h1 := Finset.card_erase_add_one hmem0
      omega
    have hodd' := ih T' hT' hcard'
    have hpar := tour_flip_parity hn T hT hTji
    have hodd_T' : (Finset.univ.filter (IsDigraphHamPath T')).card % 2 = 1 :=
      Nat.odd_iff.mp hodd'
    rw [Nat.odd_iff]
    exact hpar.trans hodd_T'

/-- **Rédei's odd-Hamiltonian-path theorem on arbitrary finite types** (Rédei 1934; exact locators
not verified offline): every tournament on a nonempty finite type has a directed Hamiltonian path,
and under every enumeration `e : Fin (Fintype.card V) ≃ V` the number of directed Hamiltonian
paths is odd. -/
theorem redei_exists_and_odd_tournament_hamPaths {V : Type u} [Fintype V]
    [Nonempty V] (T : V → V → Prop) [DecidableRel T] (hT : IsTournament T) :
    (∃ l : List V, l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain T) ∧
      ∀ e : Fin (Fintype.card V) ≃ V,
        Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ‹Nonempty V›
  have hodd : ∀ e : Fin (Fintype.card V) ≃ V,
      Odd (Finset.univ.filter (IsDigraphHamPath fun i j => T (e i) (e j))).card := by
    intro e
    have hTe : IsTournament (fun i j => T (e i) (e j)) :=
      ⟨fun i => hT.irrefl (e i),
        fun i j hij => hT.complete (e i) (e j) (fun h => hij (e.injective h))⟩
    exact redei_odd_tournament_hamPaths_fin hn (fun i j => T (e i) (e j)) hTe
  refine ⟨?_, hodd⟩
  let e' : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have ho := hodd e'
  have hpos : 0 < (Finset.univ.filter (IsDigraphHamPath fun i j => T (e' i) (e' j))).card := by
    obtain ⟨k, hk⟩ := ho
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  let l : List V := (List.finRange (Fintype.card V)).map fun i => e' (p i)
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    simp only [l, List.length_map, List.length_finRange] at ha hb
    dsimp only at hab
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hab
    have heq := congrArg Fin.val (p.injective (e'.injective hab))
    dsimp only at heq
    exact Fin.ext heq
  · simp only [l, List.length_map, List.length_finRange]
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [l, List.length_map, List.length_finRange] at hi
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact hp.right ⟨i, by omega⟩

end Redei

end Cslib.Combinatorics.HamiltonianAndGallai
