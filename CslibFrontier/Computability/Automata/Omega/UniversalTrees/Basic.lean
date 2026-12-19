/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy
public import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform-depth ordered rooted trees, embeddings, and universality

Core definitions and structural theory for uniform-height finite ordered rooted trees (`OrdTree`),
their reverse-lexicographic leaf tuples (`OrdTree.leaves`), ordered and unordered depth-preserving
embeddings (`OrdTree.Embeds`, `OrdTree.UnorderedEmbeds`), and `(n, h)`-universality predicates
(`IsUniversalTree`, `IsUnorderedUniversalTree`) under strict `0 ℝ / 0 ℂ`.

## Main definitions

* `Cslib.Automata.Omega.OrdTree`, `Cslib.Automata.Omega.OrdTree.leaf`,
  `Cslib.Automata.Omega.OrdTree.node`, `Cslib.Automata.Omega.OrdTree.leafCount`,
  `Cslib.Automata.Omega.OrdTree.WellTrimmed`, `Cslib.Automata.Omega.OrdTree.leaves`:
  uniform-depth finite ordered rooted trees and their reverse-lex leaf lists.
* `Cslib.Automata.Omega.OrdTree.Embeds`, `Cslib.Automata.Omega.OrdTree.UnorderedEmbeds`,
  `Cslib.Automata.Omega.IsUniversalTree`, `Cslib.Automata.Omega.IsUnorderedUniversalTree`:
  ordered and unordered tree embeddings and `(n, h)`-universality predicates.
* `Cslib.Automata.Omega.OrdTree.snocNat`: append a top coordinate to a `Fin h → ℕ` tuple.

## Main results

* `Cslib.Automata.Omega.OrdTree.leaves_length_and_sorted`: `T.leaves` has length `T.leafCount`
  and is strictly sorted in reverse-lexicographic order (`tupleLtAbove 0`).
* `Cslib.Automata.Omega.OrdTree.Embeds.toUnordered`,
  `Cslib.Automata.Omega.IsUniversalTree.toUnordered`: forgetting child order turns ordered
  embeddings and universality into their unordered counterparts.
* `Cslib.Automata.Omega.OrdTree.Embeds.exists_leaf_map`: every ordered tree embedding induces a
  `tupleEqAbove`/`tupleLtAbove`-preserving map on leaf indices.
* `Cslib.Automata.Omega.leafCount_le_of_unorderedEmbeds`: unordered embeddings cannot decrease
  leaf count.

## References

* [JurdzinskiLazic2017]
* [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset
open scoped BigOperators

/-- Finite ordered rooted tree of uniform height `h`. -/
@[expose] def OrdTree : ℕ → Type
  | 0 => Unit
  | h + 1 => List (OrdTree h)

namespace OrdTree

/-- Single leaf at height `0`. -/
@[match_pattern] abbrev leaf : OrdTree 0 := ()

/-- Internal node at height `h + 1` with ordered children of height `h`. -/
@[match_pattern] abbrev node {h : ℕ} (children : List (OrdTree h)) : OrdTree (h + 1) :=
  children

/-- Number of leaves of an ordered tree `T : OrdTree h`. -/
@[expose] def leafCount : {h : ℕ} → OrdTree h → ℕ
  | 0, .leaf => 1
  | _ + 1, .node cs => (cs.map leafCount).sum

/-- Every internal node strictly below the root has at least one leaf. -/
@[expose] def WellTrimmed : {h : ℕ} → OrdTree h → Prop
  | 0, .leaf => True
  | _ + 1, .node cs => ∀ c ∈ cs, 0 < c.leafCount ∧ c.WellTrimmed

/-- Ordered list of leaf coordinate tuples `Fin h → ℕ` (strictly sorted in reverse-lex order). -/
@[expose] def leaves : {h : ℕ} → OrdTree h → List (Fin h → ℕ)
  | 0, .leaf => [fun i => i.elim0]
  | h + 1, .node cs =>
    (List.finRange cs.length).flatMap fun idx =>
      (cs[idx].leaves).map fun sub i =>
        if hi : i.val < h then sub ⟨i.val, hi⟩ else idx.val

/-- Append a top coordinate `x` to a tuple `sub : Fin h → ℕ`. -/
@[expose] def snocNat {h : ℕ} (sub : Fin h → ℕ) (x : ℕ) : Fin (h + 1) → ℕ :=
  fun i => if hi : i.val < h then sub ⟨i.val, hi⟩ else x

/-- Reading a lower coordinate `< h` of `snocNat sub x` recovers `sub`. -/
@[simp, scoped grind =]
theorem snocNat_lt {h : ℕ} (sub : Fin h → ℕ) (x : ℕ) (i : Fin (h + 1)) (hi : i.val < h) :
    snocNat sub x i = sub ⟨i.val, hi⟩ :=
  dite_eq_left hi

/-- Reading the top coordinate `h` of `snocNat sub x` yields `x`. -/
@[simp, scoped grind =]
theorem snocNat_last {h : ℕ} (sub : Fin h → ℕ) (x : ℕ) (i : Fin (h + 1)) (hi : i.val = h) :
    snocNat sub x i = x :=
  dite_eq_right (by omega)

private theorem tupleEqAbove_snocNat_iff {h p : ℕ} (hp : p ≤ 2 * h + 1)
    (x y : Fin h → ℕ) (a b : ℕ) :
    tupleEqAbove p (snocNat x a) (snocNat y b) ↔ a = b ∧ tupleEqAbove p x y := by
  constructor
  · intro hEq
    refine ⟨by simpa using hEq ⟨h, Nat.lt_succ_self h⟩ hp, fun j hj => ?_⟩
    simpa [j.isLt] using hEq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj
  · rintro ⟨hab, hxy⟩ i hi
    by_cases hilt : i.val < h
    · simpa [hilt] using hxy ⟨i.val, hilt⟩ hi
    · have hieq : i.val = h := by omega
      simpa [hieq] using hab

private theorem tupleLtAbove_snocNat_iff {h p : ℕ} (hp : p ≤ 2 * h + 1)
    (x y : Fin h → ℕ) (a b : ℕ) :
    tupleLtAbove p (snocNat x a) (snocNat y b) ↔ a < b ∨ (a = b ∧ tupleLtAbove p x y) := by
  constructor
  · rintro ⟨i, hi, hlt, hhi⟩
    by_cases hilt : i.val < h
    · have hab : a = b := by simpa using hhi ⟨h, Nat.lt_succ_self h⟩ hilt
      refine Or.inr ⟨hab, ⟨i.val, hilt⟩, hi, by simpa [hilt] using hlt, fun j hj => ?_⟩
      simpa [j.isLt] using hhi ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj
    · have hieq : i.val = h := by omega
      exact Or.inl (by simpa [hieq] using hlt)
  · rintro (hab | ⟨hab, i, hi, hlt, hhi⟩)
    · refine ⟨⟨h, Nat.lt_succ_self h⟩, hp, by simpa using hab, fun j hj => ?_⟩
      exact absurd hj (not_lt.mpr (Nat.lt_succ_iff.mp j.isLt))
    · refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi, by simpa [i.isLt] using hlt, fun j hj => ?_⟩
      by_cases hjlt : j.val < h
      · simpa [hjlt] using hhi ⟨j.val, hjlt⟩ hj
      · have hjeq : j.val = h := by omega
        simpa [hjeq] using hab

/-- Preserving equality and strict order on the top coordinate and on equal-top prefixes preserves
`tupleEqAbove p` and `tupleLtAbove p` under `snocNat`. -/
theorem snocNat_tupleEq_and_lt {h : ℕ} (p : ℕ)
    {x y x' y' : Fin h → ℕ} {a b a' b' : ℕ}
    (ha_eq : a = b → a' = b') (ha_lt : a < b → a' < b')
    (hsub : a = b → (tupleEqAbove p x y → tupleEqAbove p x' y') ∧
      (tupleLtAbove p x y → tupleLtAbove p x' y')) :
    (tupleEqAbove p (snocNat x a) (snocNat y b) →
      tupleEqAbove p (snocNat x' a') (snocNat y' b')) ∧
    (tupleLtAbove p (snocNat x a) (snocNat y b) →
      tupleLtAbove p (snocNat x' a') (snocNat y' b')) := by
  by_cases hp : p ≤ 2 * h + 1
  · simp only [tupleEqAbove_snocNat_iff hp, tupleLtAbove_snocNat_iff hp]
    refine ⟨fun ⟨hab, hxy⟩ => ⟨ha_eq hab, (hsub hab).1 hxy⟩, ?_⟩
    rintro (hlt_ab | ⟨hab, hxy⟩)
    · exact Or.inl (ha_lt hlt_ab)
    · exact Or.inr ⟨ha_eq hab, (hsub hab).2 hxy⟩
  · exact ⟨fun _ i hi => by omega, fun ⟨i, hi, _, _⟩ => by omega⟩

/-- A tuple lies in `(OrdTree.node cs).leaves` iff it extends a leaf of some child `cs[k]`
by the child index `k.val`. -/
theorem mem_leaves_node_iff {h : ℕ} (cs : List (OrdTree h)) (x : Fin (h + 1) → ℕ) :
    x ∈ (OrdTree.node cs).leaves ↔
      ∃ (k : Fin cs.length) (s : Fin h → ℕ), s ∈ cs[k].leaves ∧ x = snocNat s k.val := by
  simp only [leaves, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨k, s, hs, rfl⟩
    exact ⟨k, s, hs, rfl⟩
  · rintro ⟨k, s, hs, rfl⟩
    exact ⟨k, s, hs, rfl⟩

/-- `T.leaves.length = T.leafCount` and `T.leaves` is strictly sorted under `tupleLtAbove 0`. -/
theorem leaves_length_and_sorted {h : ℕ} (T : OrdTree h) :
    T.leaves.length = T.leafCount ∧ T.leaves.Pairwise (tupleLtAbove 0) := by
  induction h with
  | zero =>
    cases T
    exact ⟨rfl, List.pairwise_singleton _ _⟩
  | succ h ih =>
    let cs : List (OrdTree h) := T
    change (OrdTree.node cs).leaves.length = (OrdTree.node cs).leafCount ∧
      (OrdTree.node cs).leaves.Pairwise (tupleLtAbove 0)
    constructor
    · simp only [leaves, leafCount, List.length_flatMap, List.length_map]
      rw [List.map_congr_left fun idx _ => (ih cs[idx]).1]
      simpa only [List.map_map, Function.comp_def, Fin.getElem_fin] using
        congrArg (fun l => (l.map leafCount).sum) (List.map_getElem_finRange cs)
    · simp only [leaves, List.pairwise_flatMap]
      refine ⟨fun idx _ => (ih cs[idx]).2.map _ fun x y hxy => ?_, ?_⟩
      · exact (tupleLtAbove_snocNat_iff (Nat.zero_le _) x y idx.val idx.val).mpr (Or.inr ⟨rfl, hxy⟩)
      · refine (List.pairwise_lt_finRange (n := cs.length)).imp
          fun {i₁ i₂} hlt x hx y hy => ?_
        obtain ⟨sx, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨sy, _, rfl⟩ := List.mem_map.mp hy
        exact (tupleLtAbove_snocNat_iff (Nat.zero_le _) sx sy i₁.val i₂.val).mpr (Or.inl hlt)

/-- A well-trimmed internal node with zero leaves has no children. -/
theorem eq_nil_of_wellTrimmed_leafCount_zero {h : ℕ} {S : OrdTree (h + 1)}
    (hwt : S.WellTrimmed) (hcnt : S.leafCount ≤ 0) : S = .node [] := by
  let cs : List (OrdTree h) := S
  change cs = []
  cases hcs : cs with
  | nil => rfl
  | cons c _ =>
    have hc : c ∈ cs := by
      rw [hcs]
      exact List.mem_cons_self
    have hpos := (hwt c hc).1
    change (cs.map leafCount).sum ≤ 0 at hcnt
    simp only [hcs, List.map_cons, List.sum_cons] at hcnt
    omega

/-- Order- and depth-preserving embedding of ordered rooted trees of height `h`. -/
inductive Embeds : {h : ℕ} → OrdTree h → OrdTree h → Prop where
  /-- Base embedding at height `0`. -/
  | leaf : Embeds .leaf .leaf
  /-- Root-preserving embedding via a strictly monotone child map `f`. -/
  | node {h : ℕ} {cs ds : List (OrdTree h)} (f : Fin cs.length → Fin ds.length)
      (hmono : StrictMono f) (hsub : ∀ i : Fin cs.length, Embeds cs[i] ds[f i]) :
      Embeds (.node cs) (.node ds)

/-- Unordered (injective, depth-preserving) embedding of rooted trees of height `h`. -/
inductive UnorderedEmbeds : {h : ℕ} → OrdTree h → OrdTree h → Prop where
  /-- Base embedding at height `0`. -/
  | leaf : UnorderedEmbeds .leaf .leaf
  /-- Root-preserving embedding via an injective child map `f`. -/
  | node {h : ℕ} {cs ds : List (OrdTree h)} (f : Fin cs.length → Fin ds.length)
      (hinj : Function.Injective f) (hsub : ∀ i : Fin cs.length, UnorderedEmbeds cs[i] ds[f i]) :
      UnorderedEmbeds (.node cs) (.node ds)

/-- Every ordered tree embedding forgets order to yield an unordered embedding. -/
theorem Embeds.toUnordered {h : ℕ} {S T : OrdTree h} (he : S.Embeds T) : S.UnorderedEmbeds T := by
  induction he with
  | leaf => exact .leaf
  | node f hmono _ ih => exact .node f hmono.injective ih

/-- Every ordered tree embedding induces a `ProgStep`-preserving map on leaf indices. -/
theorem Embeds.exists_leaf_map {h : ℕ} {S T : OrdTree h} (he : S.Embeds T) :
    ∃ g : Fin S.leaves.length → Fin T.leaves.length,
      ∀ (p : ℕ) (i j : Fin S.leaves.length),
        (tupleEqAbove p S.leaves[i] S.leaves[j] → tupleEqAbove p T.leaves[g i] T.leaves[g j]) ∧
        (tupleLtAbove p S.leaves[i] S.leaves[j] → tupleLtAbove p T.leaves[g i] T.leaves[g j]) := by
  classical
  induction he with
  | leaf =>
    exact ⟨id, fun _ _ _ => ⟨fun _ k => Fin.elim0 k, fun ⟨k, _⟩ => Fin.elim0 k⟩⟩
  | @node h cs ds f hmono _ ih =>
    choose gsub hgsub using ih
    have hex : ∀ i : Fin (OrdTree.node cs).leaves.length,
        ∃ (k : Fin cs.length) (r : Fin cs[k].leaves.length)
          (j : Fin (OrdTree.node ds).leaves.length),
          (OrdTree.node cs).leaves[i] = snocNat cs[k].leaves[r] k.val ∧
          (OrdTree.node ds).leaves[j] = snocNat ds[f k].leaves[gsub k r] (f k).val := by
      intro i
      obtain ⟨k, s, hs, hi⟩ := (mem_leaves_node_iff cs _).mp (List.getElem_mem i.isLt)
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp <| (mem_leaves_node_iff ds _).mpr
        ⟨f k, ds[f k].leaves[gsub k ⟨r, hr⟩], List.getElem_mem (gsub k ⟨r, hr⟩).isLt, rfl⟩
      exact ⟨k, ⟨r, hr⟩, ⟨j, hj⟩, hi, hjeq⟩
    choose kOf rOf g hS_eq hT_eq using hex
    have hsub : ∀ (p : ℕ) (k₁ k₂ : Fin cs.length) (r₁ : Fin cs[k₁].leaves.length)
        (r₂ : Fin cs[k₂].leaves.length), k₁ = k₂ →
        (tupleEqAbove p cs[k₁].leaves[r₁] cs[k₂].leaves[r₂] →
          tupleEqAbove p ds[f k₁].leaves[gsub k₁ r₁] ds[f k₂].leaves[gsub k₂ r₂]) ∧
        (tupleLtAbove p cs[k₁].leaves[r₁] cs[k₂].leaves[r₂] →
          tupleLtAbove p ds[f k₁].leaves[gsub k₁ r₁] ds[f k₂].leaves[gsub k₂ r₂]) := by
      rintro p k₁ _ r₁ r₂ rfl
      exact hgsub k₁ p r₁ r₂
    refine ⟨g, fun p i j => ?_⟩
    rw [hS_eq i, hS_eq j, hT_eq i, hT_eq j]
    exact snocNat_tupleEq_and_lt p
      (fun heq => congrArg (fun k => (f k).val) (Fin.ext heq)) (fun hlt => hmono hlt)
      (fun heq => hsub p (kOf i) (kOf j) (rOf i) (rOf j) (Fin.ext heq))

end OrdTree

/-- `T : OrdTree h` is ordered `(n, h)`-universal if every well-trimmed `S` with `≤ n` leaves
embeds order- and depth-preservingly into `T`
([JurdzinskiLazic2017], [CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def IsUniversalTree (n h : ℕ) (T : OrdTree h) : Prop :=
  ∀ S : OrdTree h, S.WellTrimmed → S.leafCount ≤ n → S.Embeds T

/-- `T : OrdTree h` is unordered `(n, h)`-universal if every well-trimmed `S` with `≤ n` leaves
embeds injectively and depth-preservingly into `T`
([CzerwinskiDaviaudFijalkowJurdzinskiLazicParys2019]). -/
@[expose] def IsUnorderedUniversalTree (n h : ℕ) (T : OrdTree h) : Prop :=
  ∀ S : OrdTree h, S.WellTrimmed → S.leafCount ≤ n → S.UnorderedEmbeds T

/-- Every ordered `(n, h)`-universal tree is also unordered `(n, h)`-universal. -/
theorem IsUniversalTree.toUnordered {n h : ℕ} {T : OrdTree h} (hT : IsUniversalTree n h T) :
    IsUnorderedUniversalTree n h T :=
  fun S hwt hcnt => (hT S hwt hcnt).toUnordered

/-- An unordered embedding cannot decrease leaf count. -/
theorem leafCount_le_of_unorderedEmbeds {h : ℕ} {S T : OrdTree h} (he : S.UnorderedEmbeds T) :
    S.leafCount ≤ T.leafCount := by
  induction he with
  | leaf => exact le_rfl
  | @node k cs ds f hinj _ ih =>
    have hsum : ∀ (L : List (OrdTree k)),
        (L.map OrdTree.leafCount).sum = ∑ i : Fin L.length, L[i].leafCount := fun L => by
      have h1 : (L.map OrdTree.leafCount).sum =
          ((List.finRange L.length).map fun i => L[i].leafCount).sum := by
        simpa only [List.map_map, Function.comp_def, Fin.getElem_fin] using
          congrArg (fun l => (l.map OrdTree.leafCount).sum) (List.map_getElem_finRange L).symm
      rw [h1, ← List.sum_toFinset _ (List.nodup_finRange _)]
      congr 1
      ext i
      simp
    change (cs.map OrdTree.leafCount).sum ≤ (ds.map OrdTree.leafCount).sum
    rw [hsum cs, hsum ds]
    calc ∑ i : Fin cs.length, cs[i].leafCount
        ≤ ∑ i : Fin cs.length, ds[f i].leafCount := sum_le_sum fun i _ => ih i
      _ = ∑ j ∈ univ.image f, ds[j].leafCount :=
          (sum_image (f := fun j : Fin ds.length => ds[j].leafCount) fun _ _ _ _ h => hinj h).symm
      _ ≤ ∑ j : Fin ds.length, ds[j].leafCount :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

end Cslib.Automata.Omega
