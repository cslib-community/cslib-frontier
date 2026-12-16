/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GramIsometry
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Tactic.FinCases

/-!
# The Shrikhande graph, `2-WL` equivalence of `SRG(16, 6, 2, 2)`, and `3-WL` separation

This file defines the `4 × 4` rook graph `SimpleGraph.rookGraph` (`L₂(4)`) and the Shrikhande
graph `SimpleGraph.shrikhandeGraph` ([Shrikhande1959]), proves that both are strongly regular
graphs with parameters `SRG(16, 6, 2, 2)`, and formalizes their Weisfeiler–Leman (`k-WL`)
equivalence/separation profile ([CaiFurerImmerman1992]) together with the induced lattice
non-isometry of their `13 I + A` Gram matrices:

* **General `2-WL` indistinguishability of strongly regular graphs:** Any two strongly regular
  graphs `G`, `H` sharing the same `(v, k, λ, μ)` parameters agree identically on `2-WL` tuple
  colors (`SimpleGraph.isStronglyRegular_wlColoring_two_eq`) and histograms
  (`SimpleGraph.isStronglyRegular_wlHistogram_two_eq`) in every round `n : ℕ`. Specializing to
  `SRG(16, 6, 2, 2)` yields `rookGraph.wlHistogram 2 n = shrikhandeGraph.wlHistogram 2 n` for
  all `n`.
* **`K_4` / `3-WL` separation and non-isomorphism:** `rookGraph` contains exactly `8` copies of
  `K_4` (the `4` rows and `4` columns, `(rookGraph.cliqueFinset 4).card = 8`), whereas
  `shrikhandeGraph` is `K_4`-free (`shrikhandeGraph.CliqueFree 4`) because the neighborhood of
  `0` is a triangle-free `6`-cycle. Consequently, `3-WL` separates them at round `1`
  (`rookGraph.wlHistogram 3 1 ≠ shrikhandeGraph.wlHistogram 3 1`), yielding non-isomorphism and
  non-equivalence of their `13 I + A` positive-definite integer Gram lattices.

## References

* S. S. Shrikhande, *The uniqueness of the `L₂` association scheme*, Ann. Math. Statist. 30
  (1959), no. 3, 781–798 (`Shrikhande1959`).
* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for
  graph identification*, Combinatorica 12 (1992), no. 4, 389–410 (`CaiFurerImmerman1992`).
-/

public section

open Cslib.Combinatorics.MooreAndFriendship Matrix

namespace SimpleGraph

section Definitions

/-- The `4 × 4` rook graph on `Fin 4 × Fin 4`: distinct vertices are adjacent iff they share a
row or column. -/
@[expose] def rookGraph : SimpleGraph (Fin 4 × Fin 4) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel rookGraph.Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2)) Iff.rfl

/-- Symmetric generating set of the Shrikhande Cayley graph on `ZMod 4 × ZMod 4`. -/
@[expose] def shrikhandeDiffs : Finset (ZMod 4 × ZMod 4) :=
  {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

private theorem shrikhandeDiffs_symm {d : ZMod 4 × ZMod 4} (hd : d ∈ shrikhandeDiffs) :
    -d ∈ shrikhandeDiffs := by
  revert d hd
  decide

private theorem zero_notMem_shrikhandeDiffs : (0, 0) ∉ shrikhandeDiffs := by decide

/-- The Shrikhande graph (`[Shrikhande1959]`): the Cayley graph on `ZMod 4 × ZMod 4` with
difference set `{±(1, 0), ±(0, 1), ±(1, 1)}`. -/
@[expose] def shrikhandeGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := v - u ∈ shrikhandeDiffs
  symm := ⟨fun u v h => by
    have hneg : -(v - u) ∈ shrikhandeDiffs := shrikhandeDiffs_symm h
    rwa [neg_sub] at hneg⟩
  loopless := ⟨fun u h => by
    rw [sub_self] at h
    exact zero_notMem_shrikhandeDiffs h⟩

instance : DecidableRel shrikhandeGraph.Adj := fun u v =>
  decidable_of_iff (v - u ∈ shrikhandeDiffs) Iff.rfl

end Definitions

section StronglyRegular

private theorem degree_eq_card_filter_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = (Finset.univ.filter (G.Adj x)).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem shrikhandeGraph_adj_sub (u v x : ZMod 4 × ZMod 4) :
    shrikhandeGraph.Adj (u - x) (v - x) ↔ shrikhandeGraph.Adj u v := by
  change (v - x) - (u - x) ∈ shrikhandeDiffs ↔ v - u ∈ shrikhandeDiffs
  rw [sub_sub_sub_cancel_right]

private theorem shrikhandeGraph_filter_card_eq_zero (u : ZMod 4 × ZMod 4) :
    (Finset.univ.filter (shrikhandeGraph.Adj u)).card =
      (Finset.univ.filter (shrikhandeGraph.Adj 0)).card := by
  refine Finset.card_bij (fun y _ => y - u) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa only [sub_self] using (shrikhandeGraph_adj_sub u y u).2 hy
  · intro a _ b _ h
    exact sub_left_inj.1 h
  · intro z hz
    refine ⟨z + u, ?_, add_sub_cancel_right z u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have h1 := (shrikhandeGraph_adj_sub u (z + u) u).1
    rw [sub_self, add_sub_cancel_right] at h1
    exact h1 hz

private theorem shrikhandeGraph_commonNeighborCard_eq_zero (u w : ZMod 4 × ZMod 4) :
    commonNeighborCard shrikhandeGraph u w =
      commonNeighborCard shrikhandeGraph 0 (w - u) := by
  refine Finset.card_bij (fun y _ => y - u) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨by simpa only [sub_self] using (shrikhandeGraph_adj_sub u y u).2 hy.1,
      (shrikhandeGraph_adj_sub w y u).2 hy.2⟩
  · intro a _ b _ h
    exact sub_left_inj.1 h
  · intro z hz
    refine ⟨z + u, ?_, add_sub_cancel_right z u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have h1 := (shrikhandeGraph_adj_sub u (z + u) u).1
    rw [sub_self, add_sub_cancel_right] at h1
    have h2 := (shrikhandeGraph_adj_sub w (z + u) u).1
    rw [add_sub_cancel_right] at h2
    exact ⟨h1 hz.1, h2 hz.2⟩

/-- `rookGraph` is strongly regular with parameters `SRG(16, 6, 2, 2)`. -/
theorem isStronglyRegular_rookGraph : IsStronglyRegular rookGraph 16 6 2 2 where
  card_eq := by decide
  regular u := by
    rw [degree_eq_card_filter_univ]
    revert u
    decide
  adj_common := by decide
  nonadj_common := by decide

/-- `shrikhandeGraph` is strongly regular with parameters `SRG(16, 6, 2, 2)`. -/
theorem isStronglyRegular_shrikhandeGraph : IsStronglyRegular shrikhandeGraph 16 6 2 2 where
  card_eq := by decide
  regular u := by
    rw [degree_eq_card_filter_univ, shrikhandeGraph_filter_card_eq_zero]
    decide
  adj_common u w h := by
    rw [shrikhandeGraph_commonNeighborCard_eq_zero]
    have h0 : shrikhandeGraph.Adj 0 (w - u) := by
      simpa only [sub_self] using (shrikhandeGraph_adj_sub u w u).2 h
    generalize w - u = z at h0 ⊢
    revert z h0
    decide
  nonadj_common u w hne h := by
    rw [shrikhandeGraph_commonNeighborCard_eq_zero]
    have hne0 : (0 : ZMod 4 × ZMod 4) ≠ w - u := fun heq => hne (eq_of_sub_eq_zero heq.symm).symm
    have h0 : ¬ shrikhandeGraph.Adj 0 (w - u) := fun hadj =>
      h ((shrikhandeGraph_adj_sub u w u).1 (by simpa only [sub_self] using hadj))
    generalize w - u = z at hne0 h0 ⊢
    revert z hne0 h0
    decide

end StronglyRegular

section WL2Equivalence

private def pairRel {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : Fin 2 → V) (x : V) : Bool × Bool × Bool × Bool :=
  (decide (x = u 0), decide (x = u 1), decide (G.Adj (u 0) x), decide (G.Adj (u 1) x))

private def srgRelCount (v k lam mu : ℕ) (same adj : Bool) (b : Bool × Bool × Bool × Bool) : ℕ :=
  match b with
  | (true, b1, b2, b3) => if !b2 && (b1 == same) && (b3 == adj) then 1 else 0
  | (false, true, b2, b3) => if !same && !b3 && (b2 == adj) then 1 else 0
  | (false, false, true, true) => if same then k else if adj then lam else mu
  | (false, false, true, false) => if same then 0 else if adj then k - lam - 1 else k - mu
  | (false, false, false, true) => if same then 0 else if adj then k - lam - 1 else k - mu
  | (false, false, false, false) =>
      if same then v - (k + 1) else if adj then v - (2 * k - lam) else v - (2 + (2 * k - mu))

private theorem srg_inter_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) :
    (Finset.univ.filter (fun x => G.Adj (u 0) x ∧ G.Adj (u 1) x)).card =
      if decide (u 0 = u 1) then k else if decide (G.Adj (u 0) (u 1)) then lam else mu := by
  by_cases h01 : u 0 = u 1
  · simp only [h01, decide_true, ↓reduceIte, and_self]
    simpa only [← degree_eq_card_filter_univ] using hG.regular (u 1)
  · by_cases hadj : G.Adj (u 0) (u 1)
    · simp only [h01, decide_false, Bool.false_eq_true, ↓reduceIte, hadj, decide_true]
      exact hG.adj_common (u 0) (u 1) hadj
    · simp only [h01, decide_false, Bool.false_eq_true, ↓reduceIte, hadj]
      exact hG.nonadj_common (u 0) (u 1) h01 hadj

private theorem srg_onlyLeft_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (a b : V) :
    (Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x)).card =
      if decide (a = b) then 0 else if decide (G.Adj a b) then k - lam - 1 else k - mu := by
  let A := Finset.univ.filter (G.Adj a)
  let B := Finset.univ.filter (G.Adj b)
  have hA : A.card = k := by rw [← degree_eq_card_filter_univ]; exact hG.regular a
  have hAB : (A ∩ B).card =
      if decide (a = b) then k else if decide (G.Adj a b) then lam else mu := by
    have heq : A ∩ B =
        Finset.univ.filter (fun x => G.Adj (![a, b] 0) x ∧ G.Adj (![a, b] 1) x) := by
      ext x
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [heq]
    exact srg_inter_card hG ![a, b]
  by_cases hab : a = b
  · subst hab
    simp only [decide_true, ↓reduceIte, Finset.card_eq_zero]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨_, h1, h2⟩
    exact h2 h1
  · have hdisj : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_left.2 fun _ hx hy =>
      (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hy).2
    have hunion : (A \ B) ∪ (A ∩ B) = A := Finset.sdiff_union_inter A B
    have hcard_sdiff : (A \ B).card = A.card - (A ∩ B).card := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h
      omega
    by_cases hadj : G.Adj a b
    · have hbmem : b ∈ A \ B := by
        simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hadj, G.loopless.irrefl b⟩
      have heq : Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x) =
          (A \ B).erase b := by
        ext x
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_sdiff]
      rw [heq, Finset.card_erase_of_mem hbmem, hcard_sdiff, hA, hAB]
      simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, hadj, decide_true]
    · have heq : Finset.univ.filter (fun x => x ≠ b ∧ G.Adj a x ∧ ¬ G.Adj b x) = A \ B := by
        ext x
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ => ⟨fun he => hadj (he ▸ h1), h1, h2⟩⟩
      rw [heq, hcard_sdiff, hA, hAB]
      simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, hadj, Bool.false_eq_true]

private theorem srg_none_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) :
    (Finset.univ.filter
        (fun x => x ≠ u 0 ∧ x ≠ u 1 ∧ ¬ G.Adj (u 0) x ∧ ¬ G.Adj (u 1) x)).card =
      if decide (u 0 = u 1) then v - (k + 1)
      else if decide (G.Adj (u 0) (u 1)) then v - (2 * k - lam)
      else v - (2 + (2 * k - mu)) := by
  let A := Finset.univ.filter (G.Adj (u 0))
  let B := Finset.univ.filter (G.Adj (u 1))
  let S : Finset V := {u 0, u 1} ∪ (A ∪ B)
  have hcomp : Finset.univ.filter
      (fun x => x ≠ u 0 ∧ x ≠ u 1 ∧ ¬ G.Adj (u 0) x ∧ ¬ G.Adj (u 1) x) = Finset.univ \ S := by
    ext x
    simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hG.card_eq]
  have hA : A.card = k := (G.degree_eq_card_filter_univ (u 0)).symm.trans (hG.regular (u 0))
  have hB : B.card = k := (G.degree_eq_card_filter_univ (u 1)).symm.trans (hG.regular (u 1))
  have hAB : (A ∩ B).card =
      if decide (u 0 = u 1) then k else if decide (G.Adj (u 0) (u 1)) then lam else mu := by
    have heq : A ∩ B = Finset.univ.filter (fun x => G.Adj (u 0) x ∧ G.Adj (u 1) x) := by
      ext x
      simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]
    exact srg_inter_card hG u
  have hAuB : (A ∪ B).card = A.card + B.card - (A ∩ B).card := by
    have h := Finset.card_union_add_card_inter A B
    omega
  by_cases h01 : u 0 = u 1
  · have hS : S = insert (u 0) A := by
      ext x
      simp only [S, A, B, h01, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, or_self]
    have hnot : u 0 ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, G.loopless.irrefl,
        not_false_eq_true]
    rw [hS, Finset.card_insert_of_notMem hnot, hA, h01]
    simp only [decide_true, ↓reduceIte]
  · by_cases hadj : G.Adj (u 0) (u 1)
    · have hS : S = A ∪ B := by
        ext x
        simp only [S, A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim (fun h' => h'.elim (fun h0 => by subst h0; exact Or.inr hadj.symm)
          (fun h1 => by subst h1; exact Or.inl hadj)) id, Or.inr⟩
      rw [hS, hAuB, hA, hB, hAB]
      simp only [h01, decide_false, Bool.false_eq_true, ↓reduceIte, hadj, decide_true, two_mul]
    · have hdisj : Disjoint ({u 0, u 1} : Finset V) (A ∪ B) := by
        rw [Finset.disjoint_left]
        intro x hx hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hx with rfl | rfl <;> rcases hmem with h | h <;>
          first | exact G.loopless.irrefl _ h | exact hadj h | exact hadj h.symm
      simp only [S, Finset.card_union_of_disjoint hdisj, Finset.card_pair h01, hAuB, hA, hB, hAB,
        h01, decide_false, Bool.false_eq_true, ↓reduceIte, hadj, two_mul]

private theorem card_filter_pairRel_first_true {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ)
    (u : Fin 2 → V) (b1 b2 b3 : Bool) :
    (Finset.univ.filter (fun x => pairRel G u x = (true, b1, b2, b3))).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1)))
        (true, b1, b2, b3) := by
  have hcond : ∀ x : V, (pairRel G u x = (true, b1, b2, b3)) ↔
      (x = u 0 ∧
        (!b2 && (b1 == decide (u 0 = u 1)) && (b3 == decide (G.Adj (u 0) (u 1)))) = true) := by
    intro x
    simp only [pairRel, Prod.mk.injEq, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq]
    have hl : decide (G.Adj (u 0) (u 0)) = false := decide_eq_false (G.loopless.irrefl (u 0))
    have hc : decide (G.Adj (u 1) (u 0)) = decide (G.Adj (u 0) (u 1)) :=
      decide_eq_decide.2 (G.adj_comm (u 1) (u 0))
    constructor
    · rintro ⟨rfl, hb1, hb2, hb3⟩
      rw [hl] at hb2
      rw [hc] at hb3
      exact ⟨rfl, ⟨hb2.symm, hb1.symm⟩, hb3.symm⟩
    · rintro ⟨rfl, ⟨hb2, hb1⟩, hb3⟩
      rw [hl, hc]
      exact ⟨rfl, hb1.symm, hb2.symm, hb3.symm⟩
  simp_rw [hcond]
  by_cases hc : (!b2 && (b1 == decide (u 0 = u 1)) && (b3 == decide (G.Adj (u 0) (u 1)))) = true
  · simp only [hc, and_true, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
      srgRelCount]
  · have hcf : (!b2 && (b1 == decide (u 0 = u 1)) && (b3 == decide (G.Adj (u 0) (u 1)))) = false :=
      Bool.eq_false_iff.2 hc
    simp only [hcf, Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty,
      srgRelCount, ↓reduceIte]

private theorem card_filter_pairRel_second_true {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ)
    (u : Fin 2 → V) (b2 b3 : Bool) :
    (Finset.univ.filter (fun x => pairRel G u x = (false, true, b2, b3))).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1)))
        (false, true, b2, b3) := by
  have hcond : ∀ x : V, (pairRel G u x = (false, true, b2, b3)) ↔
      (x = u 1 ∧ (!decide (u 0 = u 1) && !b3 && (b2 == decide (G.Adj (u 0) (u 1)))) = true) := by
    intro x
    simp only [pairRel, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    have hl : decide (G.Adj (u 1) (u 1)) = false := decide_eq_false (G.loopless.irrefl (u 1))
    constructor
    · rintro ⟨hx0, rfl, hb2, hb3⟩
      rw [hl] at hb3
      exact ⟨rfl, ⟨Ne.symm hx0, hb3.symm⟩, hb2.symm⟩
    · rintro ⟨rfl, ⟨h01, hb3⟩, hb2⟩
      rw [hl]
      exact ⟨Ne.symm h01, rfl, hb2.symm, hb3.symm⟩
  simp_rw [hcond]
  by_cases hc : (!decide (u 0 = u 1) && !b3 && (b2 == decide (G.Adj (u 0) (u 1)))) = true
  · simp only [hc, and_true, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
      srgRelCount]
  · have hcf : (!decide (u 0 = u 1) && !b3 && (b2 == decide (G.Adj (u 0) (u 1)))) = false :=
      Bool.eq_false_iff.2 hc
    simp only [hcf, Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty,
      srgRelCount, ↓reduceIte]

private theorem card_filter_pairRel_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (u : Fin 2 → V) (b : Bool × Bool × Bool × Bool) :
    (Finset.univ.filter (fun x => pairRel G u x = b)).card =
      srgRelCount v k lam mu (decide (u 0 = u 1)) (decide (G.Adj (u 0) (u 1))) b := by
  rcases b with ⟨b0, b1, b2, b3⟩
  cases b0
  · cases b1
    · cases b2 <;> cases b3
      · simp only [pairRel, srgRelCount, Prod.mk.injEq, decide_eq_false_iff_not]
        exact srg_none_card hG u
      · simp only [pairRel, srgRelCount, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq]
        have heq : Finset.univ.filter
            (fun x => x ≠ u 0 ∧ x ≠ u 1 ∧ ¬ G.Adj (u 0) x ∧ G.Adj (u 1) x) =
            Finset.univ.filter (fun x => x ≠ u 0 ∧ G.Adj (u 1) x ∧ ¬ G.Adj (u 0) x) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h3, h2⟩,
            fun ⟨h0, h3, h2⟩ => ⟨h0, fun he => G.loopless.irrefl _ (he ▸ h3), h2, h3⟩⟩
        rw [heq, srg_onlyLeft_card hG (u 1) (u 0)]
        have hc : decide (u 1 = u 0) = decide (u 0 = u 1) := decide_eq_decide.2 eq_comm
        have ha : decide (G.Adj (u 1) (u 0)) = decide (G.Adj (u 0) (u 1)) :=
          decide_eq_decide.2 (G.adj_comm (u 1) (u 0))
        simp only [hc, ha, decide_eq_true_eq]
      · simp only [pairRel, srgRelCount, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq]
        have heq : Finset.univ.filter
            (fun x => x ≠ u 0 ∧ x ≠ u 1 ∧ G.Adj (u 0) x ∧ ¬ G.Adj (u 1) x) =
            Finset.univ.filter (fun x => x ≠ u 1 ∧ G.Adj (u 0) x ∧ ¬ G.Adj (u 1) x) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h1, h2, h3⟩,
            fun ⟨h1, h2, h3⟩ => ⟨fun he => G.loopless.irrefl _ (he ▸ h2), h1, h2, h3⟩⟩
        rw [heq, srg_onlyLeft_card hG (u 0) (u 1)]
        simp only [decide_eq_true_eq]
      · simp only [pairRel, srgRelCount, Prod.mk.injEq, decide_eq_false_iff_not, decide_eq_true_eq]
        have heq : Finset.univ.filter
            (fun x => x ≠ u 0 ∧ x ≠ u 1 ∧ G.Adj (u 0) x ∧ G.Adj (u 1) x) =
            Finset.univ.filter (fun x => G.Adj (u 0) x ∧ G.Adj (u 1) x) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, _, h2, h3⟩ => ⟨h2, h3⟩,
            fun ⟨h2, h3⟩ => ⟨fun he => G.loopless.irrefl _ (he ▸ h2),
              fun he => G.loopless.irrefl _ (he ▸ h3), h2, h3⟩⟩
        rw [heq, srg_inter_card hG u]
        simp only [decide_eq_true_eq]
    · exact card_filter_pairRel_second_true G v k lam mu u b2 b3
  · exact card_filter_pairRel_first_true G v k lam mu u b1 b2 b3

private theorem wlStepProfile_eq_of_pairRel_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u : Fin 2 → V} {w : Fin 2 → W} {x : V} {y : W}
    (h0 : G.tupleAtom u = H.tupleAtom w) (hrel : pairRel G u x = pairRel H w y) :
    G.wlStepProfile G.tupleAtom u x = H.wlStepProfile H.tupleAtom w y := by
  have hatom := tupleAtom_eq_iff.1 h0
  have h01 : (u 0 = u 1 ↔ w 0 = w 1) ∧ (G.Adj (u 0) (u 1) ↔ H.Adj (w 0) (w 1)) := hatom 0 1
  have hr : (x = u 0 ↔ y = w 0) ∧ (x = u 1 ↔ y = w 1) ∧
      (G.Adj (u 0) x ↔ H.Adj (w 0) y) ∧ (G.Adj (u 1) x ↔ H.Adj (w 1) y) := by
    have h1 := congrArg Prod.fst hrel
    have h2 := congrArg (fun p => p.2.1) hrel
    have h3 := congrArg (fun p => p.2.2.1) hrel
    have h4 := congrArg (fun p => p.2.2.2) hrel
    simp only [pairRel, decide_eq_decide] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have h0_comm : (u 1 = u 0 ↔ w 1 = w 0) ∧ (G.Adj (u 1) (u 0) ↔ H.Adj (w 1) (w 0)) :=
    ⟨by rw [eq_comm (a := u 1), eq_comm (a := w 1)]; exact h01.1,
     by rw [G.adj_comm, H.adj_comm]; exact h01.2⟩
  have hx0_sym : (u 0 = x ↔ w 0 = y) ∧ (G.Adj (u 0) x ↔ H.Adj (w 0) y) :=
    ⟨by rw [eq_comm (a := u 0), eq_comm (a := w 0)]; exact hr.1, hr.2.2.1⟩
  have hx0_rev : (x = u 0 ↔ y = w 0) ∧ (G.Adj x (u 0) ↔ H.Adj y (w 0)) :=
    ⟨hr.1, by rw [G.adj_comm, H.adj_comm]; exact hr.2.2.1⟩
  have hx1_sym : (u 1 = x ↔ w 1 = y) ∧ (G.Adj (u 1) x ↔ H.Adj (w 1) y) :=
    ⟨by rw [eq_comm (a := u 1), eq_comm (a := w 1)]; exact hr.2.1, hr.2.2.2⟩
  have hx1_rev : (x = u 1 ↔ y = w 1) ∧ (G.Adj x (u 1) ↔ H.Adj y (w 1)) :=
    ⟨hr.2.1, by rw [G.adj_comm, H.adj_comm]; exact hr.2.2.2⟩
  have hsnoc : G.tupleAtom (Fin.snoc u x) = H.tupleAtom (Fin.snoc w y) := by
    refine tupleAtom_eq_iff.2 fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact hatom 0 0
    · exact h01
    · exact hx0_sym
    · exact h0_comm
    · exact hatom 1 1
    · exact hx1_sym
    · exact hx0_rev
    · exact hx1_rev
    · exact ⟨iff_of_true rfl rfl, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩
  refine wlStepProfile_eq_iff.2 ⟨hsnoc, fun i => ?_⟩
  refine tupleAtom_eq_iff.2 fun j₁ j₂ => ?_
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Function.update_apply, Fin.mk.injEq, Nat.one_ne_zero, Nat.zero_ne_one, ↓reduceIte]
  · exact ⟨trivial, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩
  · exact hx1_rev
  · exact hx1_sym
  · exact ⟨trivial, (hatom 1 1).2⟩
  · exact ⟨trivial, (hatom 0 0).2⟩
  · exact hx0_sym
  · exact hx0_rev
  · exact ⟨trivial, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩

private theorem card_subtype_eq_card_filter {U β : Type*} [Fintype U] [DecidableEq β]
    (f : U → β) (b : β) :
    Nat.card { x : U // f x = b } = (Finset.univ.filter (fun x : U => f x = b)).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (Finset.univ.filter (fun x : U => f x = b))]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.1 hx).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem wlRefine_tupleAtom_eq_of_isStronglyRegular
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hH : IsStronglyRegular H v k lam mu)
    {u : Fin 2 → V} {w : Fin 2 → W} (h0 : G.tupleAtom u = H.tupleAtom w) :
    G.wlRefine G.tupleAtom u = H.wlRefine H.tupleAtom w := by
  classical
  refine wlRefine_eq_wlRefine_iff.2 ⟨h0, ?_⟩
  have hatom := tupleAtom_eq_iff.1 h0 0 1
  have hm : (Finset.univ : Finset V).val.map (pairRel G u) =
      (Finset.univ : Finset W).val.map (pairRel H w) := by
    rw [Multiset.ext]
    intro b
    rw [Multiset.count_map_univ, Multiset.count_map_univ, card_subtype_eq_card_filter,
      card_subtype_eq_card_filter, card_filter_pairRel_eq hG u b, card_filter_pairRel_eq hH w b]
    have hs : decide (u 0 = u 1) = decide (w 0 = w 1) := decide_eq_decide.2 hatom.1
    have ha : decide (G.Adj (u 0) (u 1)) = decide (H.Adj (w 0) (w 1)) :=
      decide_eq_decide.2 hatom.2
    rw [hs, ha]
  obtain ⟨f, hf⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hm
  refine Equiv.exists_apply_eq_iff_map_univ_eq.1 ⟨f, fun x => ?_⟩
  exact (wlStepProfile_eq_of_pairRel_eq h0 (hf x).symm).symm

/-- **Folklore `2-WL` equivalence of strongly regular graphs.** Any two strongly regular graphs
sharing parameters `(v, k, λ, μ)` assign identical `2-WL` tuple colors in every round `n`
whenever two pairs have the same atomic type. -/
theorem isStronglyRegular_wlColoring_two_eq
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hH : IsStronglyRegular H v k lam mu) :
    ∀ (n : ℕ) {u : Fin 2 → V} {w : Fin 2 → W},
      G.tupleAtom u = H.tupleAtom w → G.wlColoring n u = H.wlColoring n w
  | 0, u, w, h0 => wlColoring_zero_eq_iff.2 (tupleAtom_eq_iff.1 h0)
  | n + 1, u, w, h0 => by
    rw [wlColoring_succ, wlColoring_succ]
    exact wlRefine_eq_of_imp (fun u' w' => isStronglyRegular_wlColoring_two_eq hG hH n)
      (wlRefine_tupleAtom_eq_of_isStronglyRegular hG hH h0)

private def pairKind {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u : Fin 2 → V) : Bool × Bool :=
  (decide (u 0 = u 1), decide (G.Adj (u 0) (u 1)))

private theorem card_filter_pairKind_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) :
    (Finset.univ.filter (fun q : V × V => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2)).card =
      v * (v - (k + 1)) := by
  have hp : Finset.univ.filter (fun q : V × V => q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2) =
      (Finset.univ.sigma (fun x : V => Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ G.Adj x y))).map
        ⟨fun s => (s.1, s.2), fun a b h => Sigma.ext (Prod.mk.inj h).1
          (heq_of_eq (Prod.mk.inj h).2)⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Sigma.exists]
    exact ⟨fun ⟨hne, hadj⟩ => ⟨x, y, ⟨hne.symm, hadj⟩, rfl⟩,
      fun ⟨a, b, ⟨hne, hadj⟩, h⟩ => by cases h; exact ⟨hne.symm, hadj⟩⟩
  have hrow : ∀ x : V, (Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ G.Adj x y)).card =
      v - (k + 1) := by
    intro x
    have hcomp : Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ G.Adj x y) =
        Finset.univ \ (insert x (Finset.univ.filter (G.Adj x))) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert]
      tauto
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hG.card_eq,
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.loopless.irrefl,
          not_false_eq_true]),
      ← degree_eq_card_filter_univ, hG.regular x]
  rw [hp, Finset.card_map, Finset.card_sigma,
    Finset.sum_congr rfl (fun x _ => hrow x), Finset.sum_const, Finset.card_univ, hG.card_eq,
    smul_eq_mul]

private theorem card_filter_pairKind_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (p : Bool × Bool) :
    (Finset.univ.filter (fun u : Fin 2 → V => pairKind G u = p)).card =
      match p with
      | (true, true) => 0
      | (true, false) => v
      | (false, true) => v * k
      | (false, false) => v * (v - (k + 1)) := by
  let e2 : (Fin 2 → V) ≃ V × V :=
    ⟨fun u => (u 0, u 1), fun q => ![q.1, q.2],
      fun u => by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
  have hbij : (Finset.univ.filter (fun u : Fin 2 → V => pairKind G u = p)).card =
      (Finset.univ.filter (fun q : V × V =>
        (decide (q.1 = q.2), decide (G.Adj q.1 q.2)) = p)).card := by
    refine Finset.card_bij (fun u _ => e2 u) ?_ (fun _ _ _ _ h => e2.injective h) ?_
    · intro u hu
      exact (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩)
    · intro q hq
      exact ⟨e2.symm q, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩,
        e2.apply_symm_apply q⟩
  rw [hbij]
  rcases p with ⟨⟨⟩, ⟨⟩⟩
  · simpa only [Prod.mk.injEq, decide_eq_false_iff_not] using card_filter_pairKind_nonadj hG
  · have hp : Finset.univ.filter (fun q : V × V => (decide (q.1 = q.2), decide (G.Adj q.1 q.2)) =
        (false, true)) = (Finset.univ.sigma (fun x : V => Finset.univ.filter (G.Adj x))).map
          ⟨fun s => (s.1, s.2), fun a b h => Sigma.ext (Prod.mk.inj h).1
            (heq_of_eq (Prod.mk.inj h).2)⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        decide_eq_false_iff_not, decide_eq_true_eq, Finset.mem_map, Finset.mem_sigma,
        Sigma.exists]
      exact ⟨fun ⟨_, hadj⟩ => ⟨x, y, hadj, rfl⟩,
        fun ⟨a, b, hadj, h⟩ => by cases h; exact ⟨G.ne_of_adj hadj, hadj⟩⟩
    rw [hp, Finset.card_map, Finset.card_sigma]
    have hrow : ∀ x : V, (Finset.univ.filter (G.Adj x)).card = k := fun x => by
      rw [← degree_eq_card_filter_univ]; exact hG.regular x
    simp only [Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_const, Finset.card_univ,
      hG.card_eq, smul_eq_mul]
  · refine Eq.trans (Finset.card_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _) ?_ ?_)
      hG.card_eq
    · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        decide_eq_true_eq, decide_eq_false_iff_not] at ha hb
      ext <;> [exact h; exact ha.1.symm.trans (h.trans hb.1)]
    · intro x _
      refine ⟨(x, x), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, Prod.mk.injEq, decide_true,
        decide_eq_false_iff_not, G.loopless.irrefl, not_false_eq_true, and_self]
  · rw [Finset.card_eq_zero]
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, decide_eq_true_eq,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hadj⟩
    exact G.loopless.irrefl x hadj

/-- **Folklore `2-WL` histogram equivalence of strongly regular graphs.** Any two strongly
regular graphs with the same parameters `(v, k, λ, μ)` have identical `2-WL` histograms in
every round `n : ℕ`. -/
theorem isStronglyRegular_wlHistogram_two_eq
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hH : IsStronglyRegular H v k lam mu) (n : ℕ) :
    G.wlHistogram 2 n = H.wlHistogram 2 n := by
  classical
  have hm : (Finset.univ : Finset (Fin 2 → V)).val.map (pairKind G) =
      (Finset.univ : Finset (Fin 2 → W)).val.map (pairKind H) := by
    rw [Multiset.ext]
    intro p
    rw [Multiset.count_map_univ, Multiset.count_map_univ, card_subtype_eq_card_filter,
      card_subtype_eq_card_filter, card_filter_pairKind_eq hG p, card_filter_pairKind_eq hH p]
  obtain ⟨e, he⟩ := Equiv.exists_apply_eq_iff_map_univ_eq.2 hm
  rw [wlHistogram_eq, wlHistogram_eq]
  refine Equiv.exists_apply_eq_iff_map_univ_eq.1 ⟨e, fun u => ?_⟩
  have hkind : pairKind H (e u) = pairKind G u := he u
  have hatom : G.tupleAtom u = H.tupleAtom (e u) := by
    refine tupleAtom_eq_iff.2 fun i j => ?_
    have hk : (H.Adj (e u 0) (e u 1) ↔ G.Adj (u 0) (u 1)) ∧ (e u 0 = e u 1 ↔ u 0 = u 1) := by
      have h1 := congrArg Prod.fst hkind
      have h2 := congrArg Prod.snd hkind
      simp only [pairKind, decide_eq_decide] at h1 h2
      exact ⟨h2, h1⟩
    fin_cases i <;> fin_cases j
    · exact ⟨iff_of_true rfl rfl, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩
    · exact ⟨hk.2.symm, hk.1.symm⟩
    · change (u 1 = u 0 ↔ e u 1 = e u 0) ∧ (G.Adj (u 1) (u 0) ↔ H.Adj (e u 1) (e u 0))
      exact ⟨⟨fun h => (hk.2.symm.1 h.symm).symm, fun h => (hk.2.1 h.symm).symm⟩, by
        rw [G.adj_comm (u 1) (u 0), H.adj_comm (e u 1) (e u 0)]; exact hk.1.symm⟩
    · exact ⟨iff_of_true rfl rfl, by simp only [G.loopless.irrefl, H.loopless.irrefl]⟩
  exact (isStronglyRegular_wlColoring_two_eq hG hH n hatom).symm

/-- `rookGraph` and `shrikhandeGraph` have the same `2-WL` histogram in every round `n : ℕ`. -/
theorem rookGraph_wlHistogram_two_eq_shrikhandeGraph (n : ℕ) :
    rookGraph.wlHistogram 2 n = shrikhandeGraph.wlHistogram 2 n :=
  isStronglyRegular_wlHistogram_two_eq isStronglyRegular_rookGraph
    isStronglyRegular_shrikhandeGraph n

end WL2Equivalence

section SeparationAndLattice

private theorem shrikhandeDiffs_triangleFree :
    ∀ b ∈ shrikhandeDiffs, ∀ c ∈ shrikhandeDiffs, ∀ d ∈ shrikhandeDiffs,
      b ≠ c → b ≠ d → c ≠ d →
        ¬ (shrikhandeGraph.Adj b c ∧ shrikhandeGraph.Adj b d ∧ shrikhandeGraph.Adj c d) := by
  decide

private theorem card_four_pick_two {α : Type*} [DecidableEq α] {s : Finset α} (hcard : s.card = 4) :
    ∃ a ∈ s, ∃ b ∈ s, b ≠ a ∧ ((s.erase a).erase b).card = 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
  have hcard1 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (s.erase a).card)
  exact ⟨a, ha, b, (Finset.mem_erase.1 hb).2, (Finset.mem_erase.1 hb).1,
    by rw [Finset.card_erase_of_mem hb, hcard1]⟩

/-- The Shrikhande graph is `K_4`-free. -/
theorem shrikhandeGraph_cliqueFree_four : shrikhandeGraph.CliqueFree 4 := by
  intro s hs
  obtain ⟨a, ha, x, hxs, hxa, hcard2⟩ := card_four_pick_two hs.card_eq
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < ((s.erase a).erase x).card)
  have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
  have hya : y ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
  have hys : y ∈ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2
  have hcard1 : (((s.erase a).erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy, hcard2]
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (((s.erase a).erase x).erase y).card)
  have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
  have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
  have hza : z ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2).1
  have hzs : z ∈ s := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2).2
  have hmem : ∀ {w : ZMod 4 × ZMod 4}, w ∈ s → w ≠ a → w - a ∈ shrikhandeDiffs := fun {w} hw hwa =>
    show w - a ∈ shrikhandeDiffs from hs.isClique ha hw hwa.symm
  exact shrikhandeDiffs_triangleFree (x - a) (hmem hxs hxa) (y - a) (hmem hys hya)
    (z - a) (hmem hzs hza) (fun he => hyx (sub_left_inj.1 he).symm)
    (fun he => hzx (sub_left_inj.1 he).symm) (fun he => hzy (sub_left_inj.1 he).symm)
    ⟨(shrikhandeGraph_adj_sub x y a).2 (hs.isClique hxs hys hyx.symm),
      (shrikhandeGraph_adj_sub x z a).2 (hs.isClique hxs hzs hzx.symm),
      (shrikhandeGraph_adj_sub y z a).2 (hs.isClique hys hzs hzy.symm)⟩

/-- Row `r` of `Fin 4 × Fin 4` as a `4`-element vertex set. -/
@[expose] def rookRowSet (r : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image (Prod.mk r)

/-- Column `c` of `Fin 4 × Fin 4` as a `4`-element vertex set. -/
@[expose] def rookColSet (c : Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image (fun r => (r, c))

private theorem rookRowSet_isNClique (r : Fin 4) : rookGraph.IsNClique 4 (rookRowSet r) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [rookRowSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨c₁, rfl⟩
    rcases hy with ⟨c₂, rfl⟩
    change (r, c₁) ≠ (r, c₂) ∧ (r = r ∨ c₁ = c₂)
    exact ⟨hxy, Or.inl rfl⟩
  · rw [rookRowSet, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      Finset.card_fin]

private theorem rookColSet_isNClique (c : Fin 4) : rookGraph.IsNClique 4 (rookColSet c) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [rookColSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨r₁, rfl⟩
    rcases hy with ⟨r₂, rfl⟩
    change (r₁, c) ≠ (r₂, c) ∧ (r₁ = r₂ ∨ c = c)
    exact ⟨hxy, Or.inr rfl⟩
  · rw [rookColSet, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_fin]

private theorem coord_eq_of_isNClique_pair {s : Finset (Fin 4 × Fin 4)}
    (hs : rookGraph.IsNClique 4 s) {f g : Fin 4 × Fin 4 → Fin 4}
    (hfg_adj : ∀ u v : Fin 4 × Fin 4, rookGraph.Adj u v → f u = f v ∨ g u = g v)
    (hfg_inj : ∀ u v : Fin 4 × Fin 4, f u = f v → g u = g v → u = v)
    {a b : Fin 4 × Fin 4} (ha : a ∈ s) (hb : b ∈ s) (hba : b ≠ a) (hfa : f a = f b) :
    ∀ x ∈ s, f x = f a := by
  intro x hx
  by_cases hxa : x = a
  · rw [hxa]
  · by_cases hxb : x = b
    · rw [hxb, hfa]
    · rcases hfg_adj a x (hs.isClique ha hx (Ne.symm hxa)) with h1 | h1
      · exact h1.symm
      · rcases hfg_adj b x (hs.isClique hb hx (Ne.symm hxb)) with h2 | h2
        · exact h2.symm.trans hfa.symm
        · exfalso; exact hba (hfg_inj b a hfa.symm (h2.trans h1.symm))

private theorem rookGraph_isNClique_four_iff (s : Finset (Fin 4 × Fin 4)) :
    rookGraph.IsNClique 4 s ↔ (∃ r, s = rookRowSet r) ∨ (∃ c, s = rookColSet c) := by
  constructor
  · intro hs
    obtain ⟨a, ha, b, hbs, hba, _⟩ := card_four_pick_two hs.card_eq
    have hadj : a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2) := hs.isClique ha hbs hba.symm
    rcases hadj.2 with h1 | h2
    · have hall : ∀ x ∈ s, x.1 = a.1 := coord_eq_of_isNClique_pair hs
        (fun _ _ h => h.2) (fun _ _ h1 h2 => Prod.ext h1 h2) ha hbs hba h1
      refine Or.inl ⟨a.1, Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, by rw [← hall x hx]⟩)
        (by rw [(rookRowSet_isNClique a.1).card_eq, hs.card_eq])⟩
    · have hall : ∀ x ∈ s, x.2 = a.2 := coord_eq_of_isNClique_pair hs
        (fun _ _ h => h.2.symm) (fun _ _ h1 h2 => Prod.ext h2 h1) ha hbs hba h2
      refine Or.inr ⟨a.2, Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, by rw [← hall x hx]⟩)
        (by rw [(rookColSet_isNClique a.2).card_eq, hs.card_eq])⟩
  · rintro (⟨r, rfl⟩ | ⟨c, rfl⟩)
    · exact rookRowSet_isNClique r
    · exact rookColSet_isNClique c

/-- `rookGraph` contains exactly `8` `K_4` cliques (its `4` rows and `4` columns). -/
theorem card_cliqueFinset_rookGraph_four : (rookGraph.cliqueFinset 4).card = 8 := by
  have hcf : rookGraph.cliqueFinset 4 =
      Finset.univ.image rookRowSet ∪ Finset.univ.image rookColSet := by
    ext s
    simp only [SimpleGraph.mem_cliqueFinset_iff, rookGraph_isNClique_four_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  have hrow_inj : Function.Injective rookRowSet := fun r₁ r₂ h => by
    have hmem : (r₁, (0 : Fin 4)) ∈ rookRowSet r₂ := by
      rw [← h]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.1 hmem with ⟨_, _, heq⟩
    exact (Prod.mk.inj heq).1.symm
  have hcol_inj : Function.Injective rookColSet := fun c₁ c₂ h => by
    have hmem : ((0 : Fin 4), c₁) ∈ rookColSet c₂ := by
      rw [← h]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.1 hmem with ⟨_, _, heq⟩
    exact (Prod.mk.inj heq).2.symm
  have hdisj : Disjoint (Finset.univ.image rookRowSet) (Finset.univ.image rookColSet) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.1 hs1 with ⟨r, _, rfl⟩
    rcases Finset.mem_image.1 hs2 with ⟨c, _, heq⟩
    have hm0 : (r, (0 : Fin 4)) ∈ rookColSet c := by
      rw [heq]; exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    have hm1 : (r, (1 : Fin 4)) ∈ rookColSet c := by
      rw [heq]; exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.1 hm0 with ⟨_, _, h0⟩
    rcases Finset.mem_image.1 hm1 with ⟨_, _, h1⟩
    have hc0 : (0 : Fin 4) = 1 := (Prod.mk.inj h0).2.symm.trans (Prod.mk.inj h1).2
    exact absurd hc0 (by decide)
  rw [hcf, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hrow_inj,
    Finset.card_image_of_injective _ hcol_inj, Finset.card_fin]

private def rookTriangleWitness : Fin 3 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2)]

/-- `3-WL` distinguishes `rookGraph` and `shrikhandeGraph` after a single round. -/
theorem rookGraph_wlHistogram_three_one_ne_shrikhandeGraph :
    rookGraph.wlHistogram 3 1 ≠ shrikhandeGraph.wlHistogram 3 1 := by
  intro heq
  have hmem : rookGraph.wlColoring 1 rookTriangleWitness ∈ shrikhandeGraph.wlHistogram 3 1 := by
    rw [← heq]
    exact mem_wlHistogram.2 ⟨rookTriangleWitness, rfl⟩
  obtain ⟨w, hw⟩ := mem_wlHistogram.1 hmem
  have hstep := (wlColoring_succ_eq_iff.1 hw).2
  simp_rw [wlColoring_zero] at hstep
  let p : Fin 4 → Fin 4 × Fin 4 := Fin.snoc rookTriangleWitness ((0 : Fin 4), (3 : Fin 4))
  have hin : rookGraph.wlStepProfile rookGraph.tupleAtom rookTriangleWitness
      ((0 : Fin 4), (3 : Fin 4)) ∈
      (Finset.univ : Finset (ZMod 4 × ZMod 4)).val.map
        (shrikhandeGraph.wlStepProfile shrikhandeGraph.tupleAtom w) :=
    hstep ▸ Multiset.mem_map_of_mem
      (rookGraph.wlStepProfile rookGraph.tupleAtom rookTriangleWitness)
      (Finset.mem_univ ((0 : Fin 4), (3 : Fin 4)))
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.1 hin
  let q : Fin 4 → ZMod 4 × ZMod 4 := Fin.snoc w y
  have hsnoc : shrikhandeGraph.tupleAtom q = rookGraph.tupleAtom p :=
    (wlStepProfile_eq_iff.1 hy).1
  have hclique_rook : ∀ i j : Fin 4, i ≠ j → p i ≠ p j ∧ rookGraph.Adj (p i) (p j) := by
    decide
  have hhatom := tupleAtom_eq_iff.1 hsnoc
  have hq_inj : Function.Injective q := fun i j hij => by
    by_contra hne
    exact (hclique_rook i j hne).1 ((hhatom i j).1.1 hij)
  have hclique_shrik : shrikhandeGraph.IsNClique 4 (Finset.univ.image q) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hb with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hab (by rw [h])
      exact (hhatom i j).2.2 (hclique_rook i j hij).2
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  exact shrikhandeGraph_cliqueFree_four _ hclique_shrik

/-- `rookGraph` and `shrikhandeGraph` are not isomorphic. -/
theorem isEmpty_iso_rookGraph_shrikhandeGraph : IsEmpty (rookGraph ≃g shrikhandeGraph) :=
  isEmpty_iso_of_wlHistogram_ne rookGraph_wlHistogram_three_one_ne_shrikhandeGraph

/-- Their `13 I + A` Gram matrices are real positive definite. -/
theorem posDef_latticeGram_thirteen_rook_and_shrikhande :
    ((latticeGram rookGraph 13).map Int.cast :
        Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ).PosDef ∧
      ((latticeGram shrikhandeGraph 13).map Int.cast :
        Matrix (ZMod 4 × ZMod 4) (ZMod 4 × ZMod 4) ℝ).PosDef :=
  ⟨posDef_latticeGram (fun v => (isStronglyRegular_rookGraph.regular v).le) (by decide),
   posDef_latticeGram (fun w => (isStronglyRegular_shrikhandeGraph.regular w).le) (by decide)⟩

/-- Although `rookGraph` and `shrikhandeGraph` agree in every `2-WL` round, their `13 I + A`
integer Gram lattices are not isometric. -/
theorem not_exists_gramIsometry_thirteen_rookGraph_shrikhandeGraph :
    ¬ ∃ T : ((ZMod 4 × ZMod 4) → ℤ) ≃ₗ[ℤ] ((Fin 4 × Fin 4) → ℤ),
      ∀ y : (ZMod 4 × ZMod 4) → ℤ,
        dotProduct (T y) (latticeGram rookGraph 13 *ᵥ T y) =
          dotProduct y (latticeGram shrikhandeGraph 13 *ᵥ y) := by
  rw [← nonempty_iso_iff_exists_gramIsometry
    (fun v => (isStronglyRegular_rookGraph.regular v).le)
    (fun w => (isStronglyRegular_shrikhandeGraph.regular w).le) (by omega)]
  exact not_nonempty_iff.2 isEmpty_iso_rookGraph_shrikhandeGraph

end SeparationAndLattice

end SimpleGraph


