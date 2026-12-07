/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GreedyClean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual branching tree over greedy paired-DNF cleanup (`cleanDiff`)

This module extends `GreedyClean` with the canonical depth-`s` residual branching tree
`cleanDiffAux` / `cleanDiff` over `greedyClean` for Rossman's constant-depth circuit approximation
[Rossman2008]: it approximates `D₀ ∧ ¬listPairEval items` into a raw `PairDNF` whose negative
guards are `(cleanAt ... x).blocked`, with deterministic soundness, completeness up to
exponentially small truncation leaves, polynomial-in-`M` spreadness, and prefix `Small k`
potential witnesses.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.ItemsValid`, `posItems`, `cleanAt`, `cleanDiffNeg`.
* `Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux`, `cleanDiff`, `cleanDiffToPairDNF`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_sound`, `cleanDiffAux_complete`,
  `cleanDiffAux_trunc_weight_le`, `cleanDiffAux_nodes_weight_le`, `cleanDiffAux_sum_sdiff_le`,
  `cleanDiffAux_exists_high_potential`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph

variable {n : ℕ}

/-! ### Residual branching tree over `greedyClean` (`cleanDiffAux` / `cleanDiff`) -/

/-- Valid item-list precondition for `cleanDiffAux`. -/
@[expose] def ItemsValid (V : Finset (Edge n)) (p γ : ℝ) (rPos rNeg : ℕ)
    (items : List (PairTerm n)) : Prop :=
  ∀ item ∈ items,
    item.pos.Nonempty ∧ item.pos.card ≤ rPos ∧ item.pos ⊆ V ∧
    item.neg.BoundedIn V rNeg ∧ IsSpread p γ item.neg ∧ ∀ B₀ ∈ item.neg, Disjoint B₀ item.pos

/-- Disjunctive evaluation of a list of `PairTerm`s on a graph `G`. -/
@[expose] def listPairEval (items : List (PairTerm n)) (G : Finset (Edge n)) : Prop :=
  ∃ item ∈ items, item.pos ⊆ G ∧ ¬item.neg.eval G

/-- Negative guards of items whose positive conjunction is already contained in `E` and whose
negative guard is not yet triggered by `E`, reduced modulo `E`. -/
def zeroNegs (E : Finset (Edge n)) (items : List (PairTerm n)) :
    List (PosDNF n) :=
  (items.filter fun it => decide (it.pos ⊆ E ∧ ¬it.neg.eval E)).map fun it => reduceDNF E it.neg

/-- Membership characterization for `zeroNegs`. -/
theorem mem_zeroNegs {E : Finset (Edge n)} {items : List (PairTerm n)} {D : PosDNF n} :
    D ∈ zeroNegs E items ↔
      ∃ it ∈ items, it.pos ⊆ E ∧ ¬it.neg.eval E ∧ reduceDNF E it.neg = D := by
  simp only [zeroNegs, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨it, ⟨hit, hsub, hneg⟩, rfl⟩; exact ⟨it, hit, hsub, hneg, rfl⟩
  · rintro ⟨it, hit, hsub, hneg, rfl⟩; exact ⟨it, ⟨hit, hsub, hneg⟩, rfl⟩

/-- Surviving items not yet satisfied positively by `E` and not killed negatively by `E`, reduced
modulo `E`. -/
def posItems (E : Finset (Edge n)) (items : List (PairTerm n)) :
    List (PairTerm n) :=
  (items.filter fun it => decide (¬it.pos ⊆ E ∧ ¬it.neg.eval E)).map fun it =>
    ⟨it.pos \ E, reduceDNF E it.neg⟩

/-- Membership characterization for `posItems`. -/
theorem mem_posItems {E : Finset (Edge n)} {items : List (PairTerm n)} {it' : PairTerm n} :
    it' ∈ posItems E items ↔
      ∃ it ∈ items, ¬it.pos ⊆ E ∧ ¬it.neg.eval E ∧
        (⟨it.pos \ E, reduceDNF E it.neg⟩ : PairTerm n) = it' := by
  simp only [posItems, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨it, ⟨hit, hns, hneg⟩, rfl⟩; exact ⟨it, hit, hns, hneg, rfl⟩
  · rintro ⟨it, hit, hns, hneg, rfl⟩; exact ⟨it, ⟨hit, hns, hneg⟩, rfl⟩

/-- Deterministic `greedyClean` state on `posItems E items` inside `V \ E`. -/
noncomputable def cleanAt (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (E : Finset (Edge n)) : CleanState n :=
  greedyClean (V \ E) p τ rPos thresh (posItems E items)

/-- Negative guard attached to an accepted set `E` of `cleanDiffAux`. -/
@[expose] noncomputable def cleanDiffNeg (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (E : Finset (Edge n)) : PosDNF n :=
  (cleanAt V p τ rPos thresh items E).blocked

private theorem posItems_valid {V : Finset (Edge n)} {p γ : ℝ} {rPos rNeg : ℕ}
    {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hitems : ItemsValid V p γ rPos rNeg items)
    (E : Finset (Edge n)) :
    ItemsValid (V \ E) p ((2 : ℝ) ^ E.card * γ) rPos rNeg (posItems E items) := by
  intro it' hit'
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit'
  rw [List.mem_filter] at hit
  have hcond : ¬it.pos ⊆ E ∧ ¬it.neg.eval E := of_decide_eq_true hit.2
  have hv := hitems it hit.1
  refine ⟨sdiff_nonempty.mpr hcond.1, (card_le_card sdiff_subset).trans hv.2.1,
    sdiff_subset_sdiff hv.2.2.1 Subset.rfl, ?_, isSpread_reduceDNF hp0 hγ0 hv.2.2.2.2.1 E, ?_⟩
  · intro B' hB'
    obtain ⟨hne, hdisj, B, hBD, _, rfl⟩ := mem_reduceDNF_props hB'
    have hBv := hv.2.2.2.1 B hBD
    exact ⟨hne, (card_le_card sdiff_subset).trans hBv.2.1, sdiff_subset_sdiff hBv.2.2 Subset.rfl⟩
  · intro B' hB'
    obtain ⟨_, _, B, hBD, _, rfl⟩ := mem_reduceDNF_props hB'
    exact (hv.2.2.2.2.2 B hBD).mono sdiff_subset sdiff_subset

/-- Structural `CleanInv` invariant for `cleanAt ... E` inside `V \ E`. -/
theorem cleanAt_inv {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    (E : Finset (Edge n)) :
    CleanInv (V \ E) p ((2 : ℝ) ^ E.card * γ) τ rPos rNeg thresh (posItems E items) 0
      (cleanAt V p τ rPos thresh items E) :=
  greedyClean_inv hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one hth_nn
    (posItems_valid hp0 hγ0 hitems E)

private theorem listPairEval_posItems_imp {E G : Finset (Edge n)}
    {items : List (PairTerm n)}
    (hEG : E ⊆ G) (h : listPairEval (posItems E items) G) : listPairEval items G := by
  obtain ⟨it', hit', h1, h2⟩ := h
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit'
  rw [List.mem_filter] at hit
  have hcond : ¬it.pos ⊆ E ∧ ¬it.neg.eval E := of_decide_eq_true hit.2
  have hno : ∀ B ∈ it.neg, ¬B ⊆ E := fun B hB hBE => hcond.2 ⟨B, hB, hBE⟩
  refine ⟨it, hit.1, fun e he => ?_, fun hev => h2 ((reduceDNF_eval_iff hEG hno).mpr hev)⟩
  by_cases heE : e ∈ E
  · exact hEG heE
  · exact h1 (mem_sdiff.mpr ⟨he, heE⟩)

/-- Recursive depth-`s` residual branching tree over `greedyClean` approximating
`E ⊆ G ∧ ¬listPairEval items G`. Every `greedyClean` call happens at some `x ∈ nodes`, so batch
goodness can be quantified directly over `x ∈ nodes` without duplicating batch lists. -/
noncomputable def cleanDiffAux (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) : ℕ → Finset (Edge n) → PosBranchOut n
  | 0, E => ⟨∅, {E}, {E}⟩
  | s + 1, E =>
    match zeroNegs E items with
    | D₀ :: _ =>
      let sub := fun B => cleanDiffAux V p τ rPos thresh items s (E ∪ B)
      ⟨D₀.biUnion (fun B => (sub B).accept),
       D₀.biUnion (fun B => (sub B).trunc),
       insert E (D₀.biUnion (fun B => (sub B).nodes))⟩
    | [] =>
      let st := cleanAt V p τ rPos thresh items E
      if st.halted then
        let D₀ := st.neg ∅
        let sub := fun B => cleanDiffAux V p τ rPos thresh items s (E ∪ B)
        ⟨D₀.biUnion (fun B => (sub B).accept),
         D₀.biUnion (fun B => (sub B).trunc),
         insert E (D₀.biUnion (fun B => (sub B).nodes))⟩
      else
        let D_br := st.blocked.biUnion fun T => (st.neg T).image (T ∪ ·)
        let sub := fun C => cleanDiffAux V p τ rPos thresh items s (E ∪ C)
        ⟨insert E (D_br.biUnion (fun C => (sub C).accept)),
         D_br.biUnion (fun C => (sub C).trunc),
         insert E (st.blocked.image (E ∪ ·) ∪ D_br.biUnion (fun C => (sub C).nodes))⟩

/-- Base case `s = 0` of `cleanDiffAux`. -/
@[simp] theorem cleanDiffAux_zero (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (E : Finset (Edge n)) :
    cleanDiffAux V p τ rPos thresh items 0 E = ⟨∅, {E}, {E}⟩ := by
  unfold cleanDiffAux; rfl

/-- Top-level `cleanDiff` starting from every `B ∈ D₀`. -/
@[expose] noncomputable def cleanDiff (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ) (thresh : ℕ → ℝ)
    (items : List (PairTerm n)) (s : ℕ) (D₀ : PosDNF n) : PosBranchOut n :=
  ⟨D₀.biUnion (fun B => (cleanDiffAux V p τ rPos thresh items s B).accept),
   D₀.biUnion (fun B => (cleanDiffAux V p τ rPos thresh items s B).trunc),
   D₀.biUnion (fun B => (cleanDiffAux V p τ rPos thresh items s B).nodes)⟩

/-- Convert `(cleanDiff ...).accept` into a `PairDNF` guarded by `cleanDiffNeg`. -/
@[expose] noncomputable def cleanDiffToPairDNF (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (D₀ : PosDNF n) :
    PairDNF n :=
  ⟨(cleanDiff V p τ rPos thresh items s D₀).accept, cleanDiffNeg V p τ rPos thresh items⟩

private theorem cleanDiffAux_self_mem_nodes (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    E ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes := by
  cases s with
  | zero => simp [cleanDiffAux]
  | succ s =>
    unfold cleanDiffAux
    cases zeroNegs E items with
    | cons _ _ => exact mem_insert_self _ _
    | nil =>
      dsimp only
      split_ifs <;> exact mem_insert_self _ _

private theorem cleanDiffAux_accept_and_trunc_subset_nodes (V : Finset (Edge n)) (p τ : ℝ)
    (rPos : ℕ) (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    (cleanDiffAux V p τ rPos thresh items s E).accept ⊆
        (cleanDiffAux V p τ rPos thresh items s E).nodes ∧
      (cleanDiffAux V p τ rPos thresh items s E).trunc ⊆
        (cleanDiffAux V p τ rPos thresh items s E).nodes := by
  induction s generalizing E with
  | zero => simp [cleanDiffAux]
  | succ s ih =>
    unfold cleanDiffAux
    cases zeroNegs E items with
    | cons D₀ _ =>
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, (ih (E ∪ B)).1 hxB⟩)
      · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, (ih (E ∪ B)).2 hxB⟩)
    | nil =>
      dsimp only
      split_ifs
      · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, (ih (E ∪ B)).1 hxB⟩)
        · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, (ih (E ∪ B)).2 hxB⟩)
      · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases mem_insert.mp hx with rfl | hx'
          · exact mem_insert_self _ _
          · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx'
            exact mem_insert_of_mem
              (mem_union_right _ (mem_biUnion.mpr ⟨C, hC, (ih (E ∪ C)).1 hxC⟩))
        · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx
          exact mem_insert_of_mem
            (mem_union_right _ (mem_biUnion.mpr ⟨C, hC, (ih (E ∪ C)).2 hxC⟩))

/-- Every accepted leaf of `cleanDiffAux` is recorded in its `nodes` family. -/
theorem cleanDiffAux_accept_subset_nodes (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    (cleanDiffAux V p τ rPos thresh items s E).accept ⊆
      (cleanDiffAux V p τ rPos thresh items s E).nodes :=
  (cleanDiffAux_accept_and_trunc_subset_nodes V p τ rPos thresh items s E).1

/-- Every truncated leaf of `cleanDiffAux` is recorded in its `nodes` family. -/
theorem cleanDiffAux_trunc_subset_nodes (V : Finset (Edge n)) (p τ : ℝ) (rPos : ℕ)
    (thresh : ℕ → ℝ) (items : List (PairTerm n)) (s : ℕ) (E : Finset (Edge n)) :
    (cleanDiffAux V p τ rPos thresh items s E).trunc ⊆
      (cleanDiffAux V p τ rPos thresh items s E).nodes :=
  (cleanDiffAux_accept_and_trunc_subset_nodes V p τ rPos thresh items s E).2

/-- Every accepted set `x` of `cleanDiffAux` has `zeroNegs x items = []` and
`(cleanAt ... x).halted = false`. -/
theorem cleanDiffAux_accept_spec {V : Finset (Edge n)} {p τ : ℝ} {rPos : ℕ} {thresh : ℕ → ℝ}
    {items : List (PairTerm n)} {s : ℕ} {E x : Finset (Edge n)}
    (hx : x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept) :
    zeroNegs x items = [] ∧ (cleanAt V p τ rPos thresh items x).halted = false := by
  induction s generalizing E with
  | zero => simp [cleanDiffAux] at hx
  | succ s ih =>
    unfold cleanDiffAux at hx
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      rw [hzn] at hx
      obtain ⟨B, _, hxB⟩ := mem_biUnion.mp hx
      exact ih hxB
    | nil =>
      rw [hzn] at hx
      dsimp only at hx
      split_ifs at hx with hh
      · obtain ⟨B, _, hxB⟩ := mem_biUnion.mp hx
        exact ih hxB
      · rcases mem_insert.mp hx with rfl | hx'
        · exact ⟨hzn, Bool.eq_false_iff.mpr hh⟩
        · obtain ⟨C, _, hxC⟩ := mem_biUnion.mp hx'
          exact ih hxC

/-- Deterministic soundness of `cleanDiffAux`: any accepted set `x` holding in `G` with its
negative guard `(cleanAt ... x).blocked` false on `G` implies `¬listPairEval items G`. -/
theorem cleanDiffAux_sound {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E G x : Finset (Edge n)}
    (hx : x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept)
    (hxG : x ⊆ G) (hno : ¬(cleanDiffNeg V p τ rPos thresh items x).eval G) :
    ¬listPairEval items G := by
  obtain ⟨hzn, hhf⟩ := cleanDiffAux_accept_spec hx
  have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems x
  rintro ⟨it, hit, hitG, hnotD⟩
  have hnotDx : ¬it.neg.eval x := fun h => hnotD (PosDNF.eval_mono hxG h)
  by_cases hsub : it.pos ⊆ x
  · have hmem : reduceDNF x it.neg ∈ zeroNegs x items :=
      List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit, decide_eq_true ⟨hsub, hnotDx⟩⟩, rfl⟩
    rw [hzn] at hmem
    cases hmem
  · have hmem : ⟨it.pos \ x, reduceDNF x it.neg⟩ ∈ posItems x items :=
      List.mem_map.mpr ⟨it, List.mem_filter.mpr ⟨hit, decide_eq_true ⟨hsub, hnotDx⟩⟩, rfl⟩
    obtain ⟨T, hT, hTsub⟩ := hinv.covered hhf _ hmem
    exact hno ⟨T, hT, hTsub.trans (sdiff_subset.trans hitG)⟩

/-- Completeness of `cleanDiffAux` up to `trunc`, assuming all batches of `cleanAt ... x` for
`x ∈ nodes` are `GoodOn G E_X`. -/
theorem cleanDiffAux_complete {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E G E_X : Finset (Edge n)}
    (hEG : E ⊆ G ∪ E_X) (hnot : ¬listPairEval items (G ∪ E_X))
    (hgood : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X) :
    (∃ x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept,
      x ⊆ G ∪ E_X ∧ ¬(cleanDiffNeg V p τ rPos thresh items x).eval (G ∪ E_X)) ∨
      (cleanDiffAux V p τ rPos thresh items s E).trunc.eval (G ∪ E_X) := by
  induction s generalizing E with
  | zero => exact Or.inr ⟨E, by simp [cleanDiffAux], hEG⟩
  | succ s ih =>
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      have hD₀_mem : D₀ ∈ zeroNegs E items := hzn ▸ List.mem_cons_self
      obtain ⟨it, hit, hD₀_eq⟩ := List.mem_map.mp hD₀_mem
      rw [List.mem_filter] at hit
      have hcond : it.pos ⊆ E ∧ ¬it.neg.eval E := of_decide_eq_true hit.2
      have hno : ∀ B ∈ it.neg, ¬B ⊆ E := fun B hB hBE => hcond.2 ⟨B, hB, hBE⟩
      have hD_ev : it.neg.eval (G ∪ E_X) := by
        by_contra hc
        exact hnot ⟨it, hit.1, hcond.1.trans hEG, hc⟩
      have hD₀_ev : D₀.eval (G ∪ E_X) := by
        rw [← hD₀_eq, reduceDNF_eval_iff hEG hno]
        exact hD_ev
      obtain ⟨B, hB, hBG⟩ := hD₀_ev
      have hgood' : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ B)).nodes,
          ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X := fun x hx =>
        hgood x (by
          unfold cleanDiffAux; rw [hzn]
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hx⟩))
      rcases ih (union_subset hEG hBG) hgood' with ⟨x, hx, hxG, hno'⟩ | ⟨x, hx, hxG⟩
      · left; refine ⟨x, ?_, hxG, hno'⟩
        unfold cleanDiffAux; rw [hzn]; exact mem_biUnion.mpr ⟨B, hB, hx⟩
      · right; refine ⟨x, ?_, hxG⟩
        unfold cleanDiffAux; rw [hzn]; exact mem_biUnion.mpr ⟨B, hB, hx⟩
    | nil =>
      set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      have hgoodE : ∀ b ∈ st.batches, b.GoodOn G E_X :=
        hgood E (cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _)
      by_cases hh : st.halted = true
      · have h0_blk : (∅ : Finset (Edge n)) ∈ st.blocked := hinv.halted_iff.mp hh
        have hneg_ev : (st.neg ∅).eval (G ∪ E_X) := by
          by_contra hc
          obtain ⟨t, ht, htev⟩ := greedyClean_eval_sound hinv hgoodE ⟨∅, h0_blk, empty_subset _, hc⟩
          exact hnot (listPairEval_posItems_imp hEG ⟨t, ht, (PairDNF.eval_singleton _ _ _).mp htev⟩)
        obtain ⟨B, hB, hBG⟩ := hneg_ev
        have hgood' : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ B)).nodes,
            ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X := fun x hx =>
          hgood x (by
            unfold cleanDiffAux; rw [hzn]; simp only [st, hh, ↓reduceIte]
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hx⟩))
        rcases ih (union_subset hEG hBG) hgood' with ⟨x, hx, hxG, hno'⟩ | ⟨x, hx, hxG⟩
        · left; refine ⟨x, ?_, hxG, hno'⟩
          unfold cleanDiffAux; rw [hzn]; simp only [st, hh, ↓reduceIte]
          exact mem_biUnion.mpr ⟨B, hB, hx⟩
        · right; refine ⟨x, ?_, hxG⟩
          unfold cleanDiffAux; rw [hzn]; simp only [st, hh, ↓reduceIte]
          exact mem_biUnion.mpr ⟨B, hB, hx⟩
      · have hhf : st.halted = false := Bool.eq_false_iff.mpr hh
        by_cases hblk : st.blocked.eval (G ∪ E_X)
        · obtain ⟨T, hT, hTG⟩ := hblk
          have hneg_ev : (st.neg T).eval (G ∪ E_X) := by
            by_contra hc
            obtain ⟨t, ht, htev⟩ := greedyClean_eval_sound hinv hgoodE ⟨T, hT, hTG, hc⟩
            exact hnot
              (listPairEval_posItems_imp hEG ⟨t, ht, (PairDNF.eval_singleton _ _ _).mp htev⟩)
          obtain ⟨B₀, hB₀, hB₀G⟩ := hneg_ev
          set D_br := st.blocked.biUnion fun T' => (st.neg T').image (T' ∪ ·)
          have hC_mem : T ∪ B₀ ∈ D_br :=
            mem_biUnion.mpr ⟨T, hT, mem_image.mpr ⟨B₀, hB₀, rfl⟩⟩
          have hgood' : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ (T ∪ B₀))).nodes,
              ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X := fun x hx =>
            hgood x (by
              unfold cleanDiffAux; rw [hzn]
              simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
              exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨T ∪ B₀, hC_mem, hx⟩)))
          rcases ih (union_subset hEG (union_subset hTG hB₀G)) hgood' with
            ⟨x, hx, hxG, hno'⟩ | ⟨x, hx, hxG⟩
          · left; refine ⟨x, ?_, hxG, hno'⟩
            unfold cleanDiffAux; rw [hzn]
            simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨T ∪ B₀, hC_mem, hx⟩)
          · right; refine ⟨x, ?_, hxG⟩
            unfold cleanDiffAux; rw [hzn]
            simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
            exact mem_biUnion.mpr ⟨T ∪ B₀, hC_mem, hx⟩
        · left
          refine ⟨E, ?_, hEG, hblk⟩
          unfold cleanDiffAux; rw [hzn]
          simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
          exact mem_insert_self _ _

/-- Width and containment of every node in `cleanDiffAux`. -/
theorem cleanDiffAux_nodes_props {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      E ⊆ x ∧ x.card ≤ E.card + s * (rPos + rNeg) ∧ x ⊆ V := by
  induction s generalizing E with
  | zero =>
    intro x hx
    simp only [cleanDiffAux, mem_singleton] at hx
    subst hx
    exact ⟨Subset.rfl, by simp, hEV⟩
  | succ s ih =>
    intro x hx
    unfold cleanDiffAux at hx
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      rw [hzn] at hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact ⟨Subset.rfl, by omega, hEV⟩
      · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx'
        have hD₀_mem : D₀ ∈ zeroNegs E items := hzn ▸ List.mem_cons_self
        obtain ⟨it, hit, hD₀_eq⟩ := List.mem_map.mp hD₀_mem
        rw [List.mem_filter] at hit
        rw [← hD₀_eq] at hB
        obtain ⟨_, _, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB
        have hBv := (hitems it hit.1).2.2.2.1 B_orig hBo
        have hBsub : B_orig \ E ⊆ V := sdiff_subset.trans hBv.2.2
        have hBcard : (B_orig \ E).card ≤ rNeg := (card_le_card sdiff_subset).trans hBv.2.1
        obtain ⟨h1, h2, h3⟩ := ih (union_subset hEV hBsub) x hxB
        have hcu := card_union_le E (B_orig \ E)
        have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
        exact ⟨subset_union_left.trans h1, by omega, h3⟩
    | nil =>
      rw [hzn] at hx
      dsimp only at hx
      set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      split_ifs at hx with hh
      · rcases mem_insert.mp hx with rfl | hx'
        · exact ⟨Subset.rfl, by omega, hEV⟩
        · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx'
          have h0 : (∅ : Finset (Edge n)) ∈ st.blocked := hinv.halted_iff.mp hh
          have hBv := (hinv.neg_props ∅ h0).1 B hB
          obtain ⟨h1, h2, h3⟩ := ih (union_subset hEV (hBv.2.2.trans sdiff_subset)) x hxB
          have hcu := card_union_le E B
          have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
          exact ⟨subset_union_left.trans h1, by omega, h3⟩
      · rcases mem_insert.mp hx with rfl | hx'
        · exact ⟨Subset.rfl, by omega, hEV⟩
        · rcases mem_union.mp hx' with hxT | hxC
          · obtain ⟨T, hT, rfl⟩ := mem_image.mp hxT
            have hTv := hinv.blocked_sub T hT
            have hcu := card_union_le E T
            have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
            exact ⟨subset_union_left, by omega, union_subset hEV (hTv.2.trans sdiff_subset)⟩
          · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hxC
            obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
            obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hCT
            have hTv := hinv.blocked_sub T hT
            have hBv := (hinv.neg_props T hT).1 B₀ hB₀
            have hCV : T ∪ B₀ ⊆ V := union_subset (hTv.2.trans sdiff_subset)
              (hBv.2.2.trans sdiff_subset)
            obtain ⟨h1, h2, h3⟩ := ih (union_subset hEV hCV) x hxC
            have hcu1 := card_union_le E (T ∪ B₀)
            have hcu2 := card_union_le T B₀
            have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
            exact ⟨subset_union_left.trans h1, by omega, h3⟩

/-- Shared `biUnion` weight-accumulation step for `cleanDiffAux_trunc_weight_le` and
`cleanDiffAux_nodes_weight_le`: factors `p ^ #(x \ E) = p ^ #C * p ^ #(x \ (E ∪ C))` across each
branch `C ∈ D` disjoint from `E`. -/
private theorem cleanDiffAux_biUnion_weight_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V)
    {D : PosDNF n} {f : Finset (Edge n) → PosDNF n} {R : ℝ}
    (hD : ∀ C ∈ D, Disjoint C E ∧ C ⊆ V)
    (hf_sub : ∀ C ∈ D, f C ⊆ (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes)
    (hf_w : ∀ C ∈ D, ∑ x ∈ f C, p ^ (x \ (E ∪ C)).card ≤ R) :
    ∑ x ∈ D.biUnion f, p ^ (x \ E).card ≤ weightSum p D * R := by
  refine (sum_biUnion_le_sum fun _ => pow_nonneg hp0 _).trans ?_
  calc ∑ C ∈ D, ∑ x ∈ f C, p ^ (x \ E).card
      ≤ ∑ C ∈ D, p ^ C.card * R := by
          refine sum_le_sum fun C hC => ?_
          have hCD := hD C hC
          have hcongr : ∀ x ∈ f C, p ^ (x \ E).card = p ^ C.card * p ^ (x \ (E ∪ C)).card := by
            intro x hx
            have hECx : E ∪ C ⊆ x :=
              (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn
                hitems (union_subset hEV hCD.2) x (hf_sub C hC hx)).1
            have hsp : x \ E = C ∪ (x \ (E ∪ C)) := by
              ext e; simp only [mem_sdiff, mem_union]
              have h1 := fun (h : e ∈ C) => hECx (mem_union_right E h)
              have h2 := fun (h : e ∈ C) => disjoint_left.mp hCD.1 h
              tauto
            have hd : Disjoint C (x \ (E ∪ C)) := by
              rw [disjoint_left]; intro e he1 he2
              exact (mem_sdiff.mp he2).2 (mem_union_right E he1)
            rw [hsp, card_union_of_disjoint hd, pow_add]
          rw [sum_congr rfl hcongr, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (hf_w C hC) (pow_nonneg hp0 _)
    _ = weightSum p D * R := by rw [← sum_mul, weightSum]

private theorem cleanDiffAux_zeroNegs_branch {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {items : List (PairTerm n)} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hitems : ItemsValid V p γ rPos rNeg items) {s : ℕ} {E : Finset (Edge n)} {D₀ : PosDNF n}
    (hD₀ : D₀ ∈ zeroNegs E items) {M : ℝ} (hM0 : 0 ≤ M) :
    (∀ B ∈ D₀, Disjoint B E ∧ B.card ≤ rPos + rNeg ∧ B ⊆ V) ∧
      weightSum p D₀ ≤ (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by
  obtain ⟨it, hit, _, _, hD₀_eq⟩ := mem_zeroNegs.mp hD₀
  have hv := hitems it hit
  have hτinv1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  refine ⟨fun B hB => ?_, ?_⟩
  · rw [← hD₀_eq] at hB
    obtain ⟨_, hdisj, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB
    have hBv := hv.2.2.2.1 B_orig hBo
    exact ⟨hdisj, by
      have : (B_orig \ E).card ≤ rNeg := (card_le_card sdiff_subset).trans hBv.2.1
      omega, sdiff_subset.trans hBv.2.2⟩
  · have hsp := isSpread_reduceDNF hp0 hγ0 hv.2.2.2.2.1 E
    have hne : ∀ B ∈ D₀, B.Nonempty := fun B hB => by
      rw [← hD₀_eq] at hB; exact (mem_reduceDNF_props hB).1
    have hw : weightSum p D₀ ≤ (2 : ℝ) ^ E.card * γ := by
      rw [← hD₀_eq] at hne ⊢
      exact weightSum_le_of_isSpread hne hsp
    refine hw.trans ?_
    have h2p : (2 : ℝ) ^ E.card ≤ (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hτp : (1 : ℝ) ≤ τ⁻¹ ^ rPos := one_le_pow₀ hτinv1
    have h1M : (1 : ℝ) ≤ 1 + M := by linarith
    calc (2 : ℝ) ^ E.card * γ
        = 1 * (2 : ℝ) ^ E.card * γ * 1 := by ring
      _ ≤ (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by gcongr

private theorem cleanDiffAux_halted_branch {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} {M : ℝ} (hM0 : 0 ≤ M)
    (hh : (cleanAt V p τ rPos thresh items E).halted = true) :
    (∀ B ∈ (cleanAt V p τ rPos thresh items E).neg ∅,
      Disjoint B E ∧ B.card ≤ rPos + rNeg ∧ B ⊆ V) ∧
      weightSum p ((cleanAt V p τ rPos thresh items E).neg ∅) ≤
        (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by
  have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
  have h0 : (∅ : Finset (Edge n)) ∈ (cleanAt V p τ rPos thresh items E).blocked :=
    hinv.halted_iff.mp hh
  have hnp := hinv.neg_props ∅ h0
  refine ⟨fun B hB => ?_, ?_⟩
  · have hBv := hnp.1 B hB
    exact ⟨disjoint_of_subset_left hBv.2.2 disjoint_sdiff_self_left,
      by omega, hBv.2.2.trans sdiff_subset⟩
  · have hw : weightSum p ((cleanAt V p τ rPos thresh items E).neg ∅) ≤
        (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos := by
      have := weightSum_le_of_isSpread (fun B hB => (hnp.1 B hB).1) hnp.2.1
      simpa only [card_empty, Nat.sub_zero] using this
    refine hw.trans ?_
    have h2p : (2 : ℝ) ^ E.card ≤ (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1M : (1 : ℝ) ≤ 1 + M := by linarith
    calc (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos
        = 1 * (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos := by ring
      _ ≤ (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by gcongr

private theorem cleanDiffAux_open_branch {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)}
    (hh : ¬(cleanAt V p τ rPos thresh items E).halted = true) :
    let st := cleanAt V p τ rPos thresh items E
    let M := cleanSpreadBound rPos (thresh 0 + 1)
    let D_br := st.blocked.biUnion fun T => (st.neg T).image (T ∪ ·)
    weightSum p st.blocked ≤ M ∧
      (∀ C ∈ D_br, Disjoint C E ∧ C.card ≤ rPos + rNeg ∧ C ⊆ V) ∧
      weightSum p D_br ≤
        (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by
  intro st M D_br
  have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  have hτinv1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have h0not : (∅ : Finset (Edge n)) ∉ st.blocked := fun h0 => hh (hinv.halted_iff.mpr h0)
  have hblk_sp : IsSpread p M st.blocked := by
    have := greedyClean_isSpread hp0 hrPos hth_anti hth_one hinv
    rwa [erase_eq_of_notMem h0not] at this
  have hblk_w : weightSum p st.blocked ≤ M :=
    weightSum_le_of_isSpread (fun T hT => ne_empty_iff_nonempty.mp fun h => h0not (h ▸ hT)) hblk_sp
  refine ⟨hblk_w, fun C hC => ?_, ?_⟩
  · obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hCT
    have hTv := hinv.blocked_sub T hT
    have hBv := (hinv.neg_props T hT).1 B₀ hB₀
    have hcu := card_union_le T B₀
    exact ⟨disjoint_union_left.mpr
      ⟨disjoint_of_subset_left hTv.2 disjoint_sdiff_self_left,
       disjoint_of_subset_left hBv.2.2 disjoint_sdiff_self_left⟩,
      by omega, union_subset (hTv.2.trans sdiff_subset) (hBv.2.2.trans sdiff_subset)⟩
  · have hw : weightSum p D_br ≤ M * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) := by
      unfold weightSum
      refine (sum_biUnion_le_sum fun _ => pow_nonneg hp0 _).trans ?_
      calc ∑ T ∈ st.blocked, ∑ C ∈ (st.neg T).image (T ∪ ·), p ^ C.card
          ≤ ∑ T ∈ st.blocked, ∑ B₀ ∈ st.neg T, p ^ (T ∪ B₀).card :=
              sum_le_sum fun T _ => sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _
        _ = ∑ T ∈ st.blocked, p ^ T.card * weightSum p (st.neg T) := by
              refine sum_congr rfl fun T hT => ?_
              rw [weightSum, mul_sum]
              refine sum_congr rfl fun B₀ hB₀ => ?_
              rw [card_union_of_disjoint ((hinv.neg_props T hT).2.2 B₀ hB₀).symm, pow_add]
        _ ≤ ∑ T ∈ st.blocked, p ^ T.card * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) := by
              refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
              have hnp := hinv.neg_props T hT
              refine (weightSum_le_of_isSpread (fun B hB => (hnp.1 B hB).1) hnp.2.1).trans ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hτinv1 (Nat.sub_le rPos T.card)) (by positivity)
        _ = weightSum p st.blocked * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) := by
              rw [← sum_mul, weightSum]
        _ ≤ M * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos) :=
              mul_le_mul_of_nonneg_right hblk_w (by positivity)
    refine hw.trans ?_
    have h2p : (2 : ℝ) ^ E.card ≤ (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hMle : M ≤ 1 + M := by linarith
    calc M * ((2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos)
        = M * (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos := by ring
      _ ≤ (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by gcongr

private theorem cleanDiffAux_weightBase_mono {M γ τ : ℝ} {rPos rNeg s : ℕ}
    {E C : Finset (Edge n)} (hM0 : 0 ≤ M) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hCc : C.card ≤ rPos + rNeg) :
    (1 + M) * (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤
      (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos := by
  have hcu := card_union_le E C
  have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
  have h2p : (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) ≤
      (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  gcongr

/-- Truncation weight bound for `cleanDiffAux`. -/
theorem cleanDiffAux_trunc_weight_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).trunc, p ^ (x \ E).card ≤
      ((1 + cleanSpreadBound rPos (thresh 0 + 1)) *
        (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  induction s generalizing E with
  | zero => simp [cleanDiffAux]
  | succ s ih =>
    set W := (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos
    have hW0 : 0 ≤ W := by positivity
    have hstep : ∀ (D : PosDNF n),
        (∀ C ∈ D, Disjoint C E ∧ C.card ≤ rPos + rNeg ∧ C ⊆ V) →
        weightSum p D ≤ W →
        ∑ x ∈ D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).trunc),
          p ^ (x \ E).card ≤ W ^ (s + 1) := by
      intro D hD hDw
      refine (cleanDiffAux_biUnion_weight_le (R := W ^ s) hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti
        hth_one hth_nn hitems hEV (fun C hC => ⟨(hD C hC).1, (hD C hC).2.2⟩)
        (fun C _ => cleanDiffAux_trunc_subset_nodes _ _ _ _ _ _ _ _)
        (fun C hC => (ih (union_subset hEV (hD C hC).2.2)).trans
          (pow_le_pow_left₀ (by positivity)
            (cleanDiffAux_weightBase_mono hM0 hγ0 hτ0 (hD C hC).2.1) s))).trans ?_
      exact (mul_le_mul_of_nonneg_right hDw (pow_nonneg hW0 s)).trans_eq (pow_succ' W s).symm
    unfold cleanDiffAux
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      have hbr := cleanDiffAux_zeroNegs_branch (s := s) hp0 hγ0 hτ0 hτ1 hitems
        (hzn ▸ List.mem_cons_self) hM0
      exact hstep D₀ hbr.1 hbr.2
    | nil =>
      dsimp only
      split_ifs with hh
      · have hbr := cleanDiffAux_halted_branch (s := s) hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
          hth_nn hitems hM0 hh
        exact hstep _ hbr.1 hbr.2
      · have hbr := cleanDiffAux_open_branch (s := s) hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
          hth_nn hitems hh
        exact hstep _ hbr.2.1 hbr.2.2

/-- Total weight bound for all intermediate nodes of `cleanDiffAux`. -/
theorem cleanDiffAux_nodes_weight_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes, p ^ (x \ E).card ≤
      (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
        (1 + (1 + cleanSpreadBound rPos (thresh 0 + 1)) *
          (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos) ^ s := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  induction s generalizing E with
  | zero =>
    simp only [cleanDiffAux, sum_singleton, Finset.sdiff_self, card_empty, pow_zero, mul_one]
    linarith
  | succ s ih =>
    set W := (1 + M) * (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos
    have hW0 : 0 ≤ W := by positivity
    have hsub_le : ∀ (D : PosDNF n),
        (∀ C ∈ D, Disjoint C E ∧ C.card ≤ rPos + rNeg ∧ C ⊆ V) →
        weightSum p D ≤ W →
        ∑ x ∈ D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).nodes),
          p ^ (x \ E).card ≤ (1 + M) * (W * (1 + W) ^ s) := by
      intro D hD hDw
      refine (cleanDiffAux_biUnion_weight_le (R := (1 + M) * (1 + W) ^ s) hp0 hp1 hγ0 hτ0 hτ1 hrPos
        hth_anti hth_one hth_nn hitems hEV (fun C hC => ⟨(hD C hC).1, (hD C hC).2.2⟩)
        (fun _ _ => Subset.rfl)
        (fun C hC => (ih (union_subset hEV (hD C hC).2.2)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (add_le_add le_rfl (cleanDiffAux_weightBase_mono hM0 hγ0 hτ0 (hD C hC).2.1)) s)
            (by linarith)))).trans ?_
      exact (mul_le_mul_of_nonneg_right hDw (by positivity)).trans_eq (by ring)
    have h1W : (1 : ℝ) ≤ (1 + W) ^ s := one_le_pow₀ (by linarith)
    unfold cleanDiffAux
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      have hbr := cleanDiffAux_zeroNegs_branch (s := s) hp0 hγ0 hτ0 hτ1 hitems
        (hzn ▸ List.mem_cons_self) hM0
      have hrec := hsub_le D₀ hbr.1 hbr.2
      refine (sum_insert_le_add E _ (pow_nonneg hp0 _)).trans ?_
      simp only [Finset.sdiff_self, card_empty, pow_zero]
      rw [pow_succ']
      nlinarith
    | nil =>
      dsimp only
      split_ifs with hh
      · have hbr := cleanDiffAux_halted_branch (s := s) hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
          hth_nn hitems hM0 hh
        have hrec := hsub_le _ hbr.1 hbr.2
        refine (sum_insert_le_add E _ (pow_nonneg hp0 _)).trans ?_
        simp only [Finset.sdiff_self, card_empty, pow_zero]
        rw [pow_succ']
        nlinarith
      · set st := cleanAt V p τ rPos thresh items E
        have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
        have hbr := cleanDiffAux_open_branch (s := s) hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one
          hth_nn hitems hh
        have himg_le : ∑ x ∈ st.blocked.image (E ∪ ·), p ^ (x \ E).card ≤ M := by
          refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans ?_
          have hc : ∀ T ∈ st.blocked, p ^ ((E ∪ T) \ E).card = p ^ T.card := fun T hT => by
            have hd : Disjoint E T := disjoint_of_subset_right (hinv.blocked_sub T hT).2
              disjoint_sdiff_self_right
            rw [union_sdiff_cancel_left hd]
          rw [sum_congr rfl hc]
          exact hbr.1
        have hrec := hsub_le _ hbr.2.1 hbr.2.2
        refine (sum_insert_le_add E _ (pow_nonneg hp0 _)).trans ?_
        simp only [Finset.sdiff_self, card_empty, pow_zero]
        refine (add_le_add le_rfl (sum_union_le_add fun _ => pow_nonneg hp0 _)).trans ?_
        rw [pow_succ']
        nlinarith

/-- Extension-spread bound for `(cleanDiffAux ...).accept`: sums `p ^ #(x \ S)` over all accepted
sets `x` under the single-level spread budget `hγ_bound`, yielding a polynomial-in-`M` bound that
vertex subsampling subsequently shrinks back to `γ_{next}`. -/
theorem cleanDiffAux_sum_sdiff_le {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E : Finset (Edge n)} (hEV : E ⊆ V)
    (hγ_bound : (2 : ℝ) ^ (E.card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤ 1)
    (S : Finset (Edge n)) :
    ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept, p ^ (x \ S).card ≤
      ((2 : ℝ) ^ (2 * (E.card + s * (rPos + rNeg) + S.card) + 2) *
        (1 + cleanSpreadBound rPos (thresh 0 + 1))) ^ s * p ^ (E \ S).card := by
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  have hτinv1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  induction s generalizing E with
  | zero =>
    simp only [cleanDiffAux, sum_empty, pow_zero, one_mul]
    exact pow_nonneg hp0 _
  | succ s ih =>
    set K := (2 : ℝ) ^ (2 * (E.card + (s + 1) * (rPos + rNeg) + S.card) + 2) * (1 + M)
    have hK_ge2 : 2 ≤ K := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (E.card + (s + 1) * (rPos + rNeg) + S.card) + 2) :=
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1M : (1 : ℝ) ≤ 1 + M := by linarith
      nlinarith
    have hbranch : ∀ (D : PosDNF n),
        (∀ C ∈ D, C.card ≤ rPos + rNeg ∧ C ⊆ V) →
        ∑ C ∈ D, p ^ (C \ (E ∪ S)).card ≤ K / 2 →
        ∑ x ∈ D.biUnion (fun C => (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept),
          p ^ (x \ S).card ≤ (K / 2) * K ^ s * p ^ (E \ S).card := by
      intro D hD hDs
      refine (sum_biUnion_le_sum fun _ => pow_nonneg hp0 _).trans ?_
      calc ∑ C ∈ D, ∑ x ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ C)).accept, p ^ (x \ S).card
          ≤ ∑ C ∈ D, K ^ s * (p ^ (E \ S).card * p ^ (C \ (E ∪ S)).card) := by
              refine sum_le_sum fun C hC => ?_
              have hCD := hD C hC
              have hγ_sub :
                  (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) * γ * τ⁻¹ ^ rPos ≤ 1 := by
                refine le_trans ?_ hγ_bound
                have := card_union_le E C
                have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
                have h2p : (2 : ℝ) ^ ((E ∪ C).card + s * (rPos + rNeg)) ≤
                    (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                gcongr
              refine (ih (union_subset hEV hCD.2) hγ_sub).trans ?_
              have hcard : ((E ∪ C) \ S).card = (E \ S).card + (C \ (E ∪ S)).card := by
                have hsp : (E ∪ C) \ S = (E \ S) ∪ (C \ (E ∪ S)) := by
                  ext e; simp only [mem_sdiff, mem_union]; tauto
                have hd : Disjoint (E \ S) (C \ (E ∪ S)) := by
                  rw [disjoint_left]; intro e he1 he2
                  exact (mem_sdiff.mp he2).2 (mem_union_left S (mem_sdiff.mp he1).1)
                rw [hsp, card_union_of_disjoint hd]
              rw [hcard, pow_add p]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) ?_) (by linarith)) s
              have := card_union_le E C
              have : (s + 1) * (rPos + rNeg) = (rPos + rNeg) + s * (rPos + rNeg) := by ring
              omega
        _ = (∑ C ∈ D, p ^ (C \ (E ∪ S)).card) * K ^ s * p ^ (E \ S).card := by
              rw [sum_mul, sum_mul]
              exact sum_congr rfl fun _ _ => by ring
        _ ≤ (K / 2) * K ^ s * p ^ (E \ S).card := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hDs (by positivity)) (pow_nonneg hp0 _)
    have hγE1 : (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ rPos ≤ 1 := by
      refine le_trans ?_ hγ_bound
      have h2p : (2 : ℝ) ^ E.card ≤ (2 : ℝ) ^ (E.card + (s + 1) * (rPos + rNeg)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    have hKhalf : (2 : ℝ) ^ (2 * (E ∪ S).card + 1) * (1 + M) ≤ K / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have hcu := card_union_le E S
      have : (2 : ℝ) ^ (2 * (E ∪ S).card + 1) * (1 + M) * 2 =
          (2 : ℝ) ^ (2 * (E ∪ S).card + 2) * (1 + M) := by rw [pow_succ]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
    unfold cleanDiffAux
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      have hD₀_mem : D₀ ∈ zeroNegs E items := hzn ▸ List.mem_cons_self
      obtain ⟨it, hit, hD₀_eq⟩ := List.mem_map.mp hD₀_mem
      rw [List.mem_filter] at hit
      have hv := hitems it hit.1
      have hbr := hbranch D₀ (fun B hB => by
        rw [← hD₀_eq] at hB
        obtain ⟨_, _, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB
        have hBv := hv.2.2.2.1 B_orig hBo
        exact ⟨by
          have : (B_orig \ E).card ≤ rNeg := (card_le_card sdiff_subset).trans hBv.2.1
          omega,
          sdiff_subset.trans hBv.2.2⟩) (by
        have hsp := isSpread_reduceDNF hp0 hγ0 hv.2.2.2.2.1 E
        have h1 : ∑ B ∈ D₀, p ^ (B \ (E ∪ S)).card ≤ (2 : ℝ) ^ (E ∪ S).card *
            (1 + (2 : ℝ) ^ E.card * γ) := by
          rw [← hD₀_eq]; exact sum_sdiff_all_le hp0 hsp (E ∪ S)
        have h2γ : (2 : ℝ) ^ E.card * γ ≤ 1 := by
          have : (1 : ℝ) ≤ τ⁻¹ ^ rPos := one_le_pow₀ hτinv1
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ E.card * γ by positivity]
        refine h1.trans (le_trans ?_ hKhalf)
        have h1M : (1 : ℝ) ≤ 1 + M := by linarith
        have h2p : (2 : ℝ) ^ (E ∪ S).card * 2 ≤ (2 : ℝ) ^ (2 * (E ∪ S).card + 1) := by
          rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (E ∪ S).card by positivity])
      refine hbr.trans ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (pow_nonneg hp0 _)
    | nil =>
      dsimp only
      set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      split_ifs with hh
      · have h0 : (∅ : Finset (Edge n)) ∈ st.blocked := hinv.halted_iff.mp hh
        have hnp := hinv.neg_props ∅ h0
        have hbr := hbranch (st.neg ∅) (fun B hB => by
          have hBv := hnp.1 B hB
          exact ⟨by omega, hBv.2.2.trans sdiff_subset⟩) (by
          have h1 := sum_sdiff_all_le hp0 hnp.2.1 (E ∪ S)
          simp only [card_empty, Nat.sub_zero] at h1
          refine h1.trans (le_trans ?_ hKhalf)
          have h1M : (1 : ℝ) ≤ 1 + M := by linarith
          have h2p : (2 : ℝ) ^ (E ∪ S).card * 2 ≤ (2 : ℝ) ^ (2 * (E ∪ S).card + 1) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (E ∪ S).card by positivity])
        refine hbr.trans ?_
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (pow_nonneg hp0 _)
      · set D_br := st.blocked.biUnion fun T => (st.neg T).image (T ∪ ·)
        have h0not : (∅ : Finset (Edge n)) ∉ st.blocked := fun h0 => hh (hinv.halted_iff.mpr h0)
        have hblk_sp : IsSpread p M st.blocked := by
          have := greedyClean_isSpread hp0 hrPos hth_anti hth_one hinv
          rwa [erase_eq_of_notMem h0not] at this
        have hbr := hbranch D_br (fun C hC => by
          obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
          obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hCT
          have hTv := hinv.blocked_sub T hT
          have hBv := (hinv.neg_props T hT).1 B₀ hB₀
          have := card_union_le T B₀
          exact ⟨by omega, union_subset (hTv.2.trans sdiff_subset) (hBv.2.2.trans sdiff_subset)⟩)
          (by
            refine (sum_biUnion_le_sum fun _ => pow_nonneg hp0 _).trans ?_
            calc ∑ T ∈ st.blocked, ∑ C ∈ (st.neg T).image (T ∪ ·), p ^ (C \ (E ∪ S)).card
                ≤ ∑ T ∈ st.blocked, ∑ B₀ ∈ st.neg T, p ^ ((T ∪ B₀) \ (E ∪ S)).card :=
                    sum_le_sum fun T _ => sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _
              _ = ∑ T ∈ st.blocked, p ^ (T \ (E ∪ S)).card *
                    ∑ B₀ ∈ st.neg T, p ^ (B₀ \ (E ∪ S)).card := by
                    refine sum_congr rfl fun T hT => ?_
                    rw [mul_sum]
                    refine sum_congr rfl fun B₀ hB₀ => ?_
                    rw [union_sdiff_distrib,
                      card_union_of_disjoint
                        (((hinv.neg_props T hT).2.2 B₀ hB₀).symm.mono sdiff_subset sdiff_subset),
                      pow_add]
              _ ≤ ∑ T ∈ st.blocked, p ^ (T \ (E ∪ S)).card * ((2 : ℝ) ^ (E ∪ S).card * 2) := by
                    refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
                    have hnp := hinv.neg_props T hT
                    refine (sum_sdiff_all_le hp0 hnp.2.1 (E ∪ S)).trans ?_
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    have hle : (2 : ℝ) ^ E.card * γ * τ⁻¹ ^ (rPos - T.card) ≤ 1 :=
                      (mul_le_mul_of_nonneg_left
                        (pow_le_pow_right₀ hτinv1 (Nat.sub_le rPos T.card))
                        (by positivity)).trans hγE1
                    linarith
              _ = (∑ T ∈ st.blocked, p ^ (T \ (E ∪ S)).card) * ((2 : ℝ) ^ (E ∪ S).card * 2) := by
                    rw [← sum_mul]
              _ ≤ ((2 : ℝ) ^ (E ∪ S).card * (1 + M)) * ((2 : ℝ) ^ (E ∪ S).card * 2) :=
                    mul_le_mul_of_nonneg_right (sum_sdiff_all_le hp0 hblk_sp (E ∪ S))
                      (by positivity)
              _ = (2 : ℝ) ^ (2 * (E ∪ S).card + 1) * (1 + M) := by
                    rw [pow_succ, two_mul, pow_add]; ring
              _ ≤ K / 2 := hKhalf)
        refine (sum_insert_le_add E _ (pow_nonneg hp0 _)).trans ?_
        have h1K : (1 : ℝ) ≤ (K / 2) * K ^ s := by
          have : 1 ≤ K / 2 := by linarith
          have : 1 ≤ K ^ s := one_le_pow₀ (by linarith)
          nlinarith
        have hE1 : p ^ (E \ S).card ≤ (K / 2) * K ^ s * p ^ (E \ S).card := by
          calc p ^ (E \ S).card = 1 * p ^ (E \ S).card := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right h1K (pow_nonneg hp0 _)
        have hsum : (K / 2) * K ^ s * p ^ (E \ S).card + (K / 2) * K ^ s * p ^ (E \ S).card =
            K ^ (s + 1) * p ^ (E \ S).card := by
          rw [pow_succ']; ring
        linarith

/-- Prefix `Small k` witness lemma for `cleanDiffAux`: if any accepted set `x` or any negative
guard term `T ∈ cleanDiffNeg ... x` violates `Small k (· ∩ E_X)` on `G ∪ E_X`, then some node
`y ∈ nodes` satisfies `y ⊆ G ∪ E_X` and `potential k (y ∩ E_X) ≥ (k + 1) / 4`. -/
theorem cleanDiffAux_exists_high_potential {k : ℕ} (hk : 3 ≤ k)
    {V : Finset (Edge n)} {p γ τ : ℝ} {rPos rNeg : ℕ}
    {thresh : ℕ → ℝ} {items : List (PairTerm n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hrPos : 1 ≤ rPos)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < rPos → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hitems : ItemsValid V p γ rPos rNeg items)
    {s : ℕ} {E G E_X : Finset (Edge n)}
    (hEV : E ⊆ V) (hE : RossmanClique.Small k (E ∩ E_X))
    (hgood : ∀ x ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      ∀ b ∈ (cleanAt V p τ rPos thresh items x).batches, b.GoodOn G E_X)
    (hitems_sm : ∀ item ∈ items, item.pos ⊆ G ∪ E_X →
      (RossmanClique.Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → RossmanClique.Small k (B₀ ∩ E_X))
    {x : Finset (Edge n)} (hx : x ∈ (cleanDiffAux V p τ rPos thresh items s E).accept)
    (hxG : x ⊆ G ∪ E_X)
    (hfail : ¬RossmanClique.Small k (x ∩ E_X) ∨
      ∃ T ∈ cleanDiffNeg V p τ rPos thresh items x,
        T ⊆ G ∪ E_X ∧ ¬RossmanClique.Small k (T ∩ E_X)) :
    ∃ y ∈ (cleanDiffAux V p τ rPos thresh items s E).nodes,
      y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X) := by
  induction s generalizing E with
  | zero => simp [cleanDiffAux] at hx
  | succ s ih =>
    have hEx : E ⊆ x :=
      (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hEV x
        (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hx)).1
    have hEG : E ⊆ G ∪ E_X := hEx.trans hxG
    have hpos_sm : ∀ item ∈ posItems E items, item.pos ⊆ G ∪ E_X →
        (RossmanClique.Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
          ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → RossmanClique.Small k (B₀ ∩ E_X) := by
      intro it' hit' hit'G
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit'
      rw [List.mem_filter] at hit
      have hitG : it.pos ⊆ G ∪ E_X := fun e he => by
        by_cases heE : e ∈ E
        · exact hEG heE
        · exact hit'G (mem_sdiff.mpr ⟨he, heE⟩)
      have hres := hitems_sm it hit.1 hitG
      constructor
      · rcases hres.1 with hsm | ⟨e, heq⟩
        · exact Or.inl (hsm.mono (inter_subset_inter sdiff_subset Subset.rfl))
        · have hnot : ¬it.pos ⊆ E := (of_decide_eq_true hit.2).1
          rw [heq] at hnot ⊢
          have heE : e ∉ E := fun hm => hnot (singleton_subset_iff.mpr hm)
          exact Or.inr ⟨e, by
            ext u
            simp only [mem_sdiff, mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ heE⟩⟩⟩
      · intro B₀ hB₀ hB₀G
        obtain ⟨_, _, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB₀
        have hBoG : B_orig ⊆ G ∪ E_X := fun e he => by
          by_cases heE : e ∈ E
          · exact hEG heE
          · exact hB₀G (mem_sdiff.mpr ⟨he, heE⟩)
        exact (hres.2 B_orig hBo hBoG).mono (inter_subset_inter sdiff_subset Subset.rfl)
    cases hzn : zeroNegs E items with
    | cons D₀ rest =>
      unfold cleanDiffAux at hx; rw [hzn] at hx
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      have hD₀_mem : D₀ ∈ zeroNegs E items := hzn ▸ List.mem_cons_self
      obtain ⟨it, hit, hD₀_eq⟩ := List.mem_map.mp hD₀_mem
      rw [List.mem_filter] at hit
      have hcond : it.pos ⊆ E ∧ ¬it.neg.eval E := of_decide_eq_true hit.2
      rw [← hD₀_eq] at hB
      obtain ⟨_, _, B_orig, hBo, _, rfl⟩ := mem_reduceDNF_props hB
      have hBv := (hitems it hit.1).2.2.2.1 B_orig hBo
      have hEBV : E ∪ (B_orig \ E) ⊆ V := union_subset hEV (sdiff_subset.trans hBv.2.2)
      have hEBx : E ∪ (B_orig \ E) ⊆ x :=
        (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hEBV x
          (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxB)).1
      have hEBG : E ∪ (B_orig \ E) ⊆ G ∪ E_X := hEBx.trans hxG
      have hBoG : B_orig ⊆ G ∪ E_X := fun e he => by
        by_cases heE : e ∈ E
        · exact hEG heE
        · exact hEBG (mem_union_right E (mem_sdiff.mpr ⟨he, heE⟩))
      have hBsm : RossmanClique.Small k ((B_orig \ E) ∩ E_X) :=
        ((hitems_sm it hit.1 (hcond.1.trans hEG)).2 B_orig hBo hBoG).mono
          (inter_subset_inter sdiff_subset Subset.rfl)
      by_cases hEBsm : RossmanClique.Small k ((E ∪ (B_orig \ E)) ∩ E_X)
      · have hgood' : ∀ z ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ (B_orig \ E))).nodes,
            ∀ b ∈ (cleanAt V p τ rPos thresh items z).batches, b.GoodOn G E_X := fun z hz =>
          hgood z (by
            unfold cleanDiffAux; rw [hzn]
            exact mem_insert_of_mem (mem_biUnion.mpr ⟨B_orig \ E, hD₀_eq ▸ hB, hz⟩))
        obtain ⟨y, hy, hyG, hpot⟩ := ih hEBV hEBsm hgood' hxB
        refine ⟨y, ?_, hyG, hpot⟩
        unfold cleanDiffAux; rw [hzn]
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨B_orig \ E, hD₀_eq ▸ hB, hy⟩)
      · refine ⟨E ∪ (B_orig \ E), ?_, hEBG,
          potential_ge_of_small_union_or_singleton hk hE (Or.inl hBsm) hEBsm⟩
        unfold cleanDiffAux; rw [hzn]
        exact mem_insert_of_mem (mem_biUnion.mpr
          ⟨B_orig \ E, hD₀_eq ▸ hB, cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _⟩)
    | nil =>
      set st := cleanAt V p τ rPos thresh items E
      have hinv := cleanAt_inv hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems E
      have hgoodE : ∀ b ∈ st.batches, b.GoodOn G E_X :=
        hgood E (cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _)
      have hst_sm := greedyClean_smallOn_or_singleton (by omega : 1 ≤ k) hinv hgoodE hpos_sm
      unfold cleanDiffAux at hx; rw [hzn] at hx; dsimp only at hx
      split_ifs at hx with hh
      · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
        have h0 : (∅ : Finset (Edge n)) ∈ st.blocked := hinv.halted_iff.mp hh
        have hBv := (hinv.neg_props ∅ h0).1 B hB
        have hEBV : E ∪ B ⊆ V := union_subset hEV (hBv.2.2.trans sdiff_subset)
        have hEBx : E ∪ B ⊆ x :=
          (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hEBV x
            (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxB)).1
        have hEBG : E ∪ B ⊆ G ∪ E_X := hEBx.trans hxG
        have hBsm : RossmanClique.Small k (B ∩ E_X) :=
          (hst_sm ∅ h0 (empty_subset _)).2 B hB (subset_union_right.trans hEBG)
        by_cases hEBsm : RossmanClique.Small k ((E ∪ B) ∩ E_X)
        · have hgood' : ∀ z ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ B)).nodes,
              ∀ b ∈ (cleanAt V p τ rPos thresh items z).batches, b.GoodOn G E_X := fun z hz =>
            hgood z (by
              unfold cleanDiffAux; rw [hzn]; simp only [hh, ↓reduceIte]
              exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hz⟩))
          obtain ⟨y, hy, hyG, hpot⟩ := ih hEBV hEBsm hgood' hxB
          refine ⟨y, ?_, hyG, hpot⟩
          unfold cleanDiffAux; rw [hzn]; simp only [hh, ↓reduceIte]
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨B, hB, hy⟩)
        · refine ⟨E ∪ B, ?_, hEBG,
            potential_ge_of_small_union_or_singleton hk hE (Or.inl hBsm) hEBsm⟩
          unfold cleanDiffAux; rw [hzn]; simp only [hh, ↓reduceIte]
          exact mem_insert_of_mem (mem_biUnion.mpr
            ⟨B, hB, cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _⟩)
      · have hhf : st.halted = false := Bool.eq_false_iff.mpr hh
        rcases mem_insert.mp hx with rfl | hx'
        · rcases hfail with hnotE | ⟨T, hT, hTG, hnotT⟩
          · exact absurd hE hnotE
          · have hET_not : ¬RossmanClique.Small k ((x ∪ T) ∩ E_X) := fun hsm =>
              hnotT (hsm.mono (inter_subset_inter subset_union_right Subset.rfl))
            have hTsm := (hst_sm T hT hTG).1
            refine ⟨x ∪ T, ?_, union_subset hEG hTG,
              potential_ge_of_small_union_or_singleton hk hE hTsm hET_not⟩
            unfold cleanDiffAux; rw [hzn]
            simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
            exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩))
        · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx'
          obtain ⟨T, hT, hCT⟩ := mem_biUnion.mp hC
          obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hCT
          have hTv := hinv.blocked_sub T hT
          have hBv := (hinv.neg_props T hT).1 B₀ hB₀
          have hECV : E ∪ (T ∪ B₀) ⊆ V :=
            union_subset hEV (union_subset (hTv.2.trans sdiff_subset) (hBv.2.2.trans sdiff_subset))
          have hECx : E ∪ (T ∪ B₀) ⊆ x :=
            (cleanDiffAux_nodes_props hp0 hp1 hγ0 hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems
              hECV x (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxC)).1
          have hECG : E ∪ (T ∪ B₀) ⊆ G ∪ E_X := hECx.trans hxG
          have hTG : T ⊆ G ∪ E_X :=
            (subset_union_left.trans subset_union_right).trans hECG
          have hB₀G : B₀ ⊆ G ∪ E_X :=
            (subset_union_right.trans subset_union_right).trans hECG
          have hTpair := hst_sm T hT hTG
          by_cases hETsm : RossmanClique.Small k ((E ∪ T) ∩ E_X)
          · have hB₀sm : RossmanClique.Small k (B₀ ∩ E_X) := hTpair.2 B₀ hB₀ hB₀G
            by_cases hECsm : RossmanClique.Small k ((E ∪ (T ∪ B₀)) ∩ E_X)
            · have hgood' : ∀ z ∈ (cleanDiffAux V p τ rPos thresh items s (E ∪ (T ∪ B₀))).nodes,
                  ∀ b ∈ (cleanAt V p τ rPos thresh items z).batches, b.GoodOn G E_X := fun z hz =>
                hgood z (by
                  unfold cleanDiffAux; rw [hzn]
                  simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
                  exact mem_insert_of_mem (mem_union_right _
                    (mem_biUnion.mpr ⟨T ∪ B₀, hC, hz⟩)))
              obtain ⟨y, hy, hyG, hpot⟩ := ih hECV hECsm hgood' hxC
              refine ⟨y, ?_, hyG, hpot⟩
              unfold cleanDiffAux; rw [hzn]
              simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
              exact mem_insert_of_mem (mem_union_right _
                (mem_biUnion.mpr ⟨T ∪ B₀, hC, hy⟩))
            · have hrew : E ∪ (T ∪ B₀) = (E ∪ T) ∪ B₀ := (union_assoc E T B₀).symm
              refine ⟨E ∪ (T ∪ B₀), ?_, hECG, ?_⟩
              · unfold cleanDiffAux; rw [hzn]
                simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
                exact mem_insert_of_mem (mem_union_right _
                  (mem_biUnion.mpr ⟨T ∪ B₀, hC, cleanDiffAux_self_mem_nodes _ _ _ _ _ _ _ _⟩))
              · rw [hrew] at hECsm ⊢
                exact potential_ge_of_small_union_or_singleton hk hETsm (Or.inl hB₀sm) hECsm
          · refine ⟨E ∪ T, ?_, union_subset hEG hTG,
              potential_ge_of_small_union_or_singleton hk hE hTpair.1 hETsm⟩
            unfold cleanDiffAux; rw [hzn]
            simp only [st, hhf, Bool.false_eq_true, ↓reduceIte]
            exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩))

end Cslib.Circuits.Boolean.RossmanClique
