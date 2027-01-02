/-
Copyright (c) 2027 James W. E. Kavanagh, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James W. E. Kavanagh, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadOnceParity
public import CslibFrontier.Computability.Communication.MultiPartition.Collision
import CslibFrontier.Computability.BranchingProgram.NondeterministicSubstitution
import Mathlib.Data.Fintype.Pi

/-!
# Separated words accepted by sparse read-once nondeterministic branching programs

Let a syntactically read-once nondeterministic branching program `P` (`NBP.IsReadOnce`) with `n`
nodes on `D ≥ 3` Boolean variables accept a set `A` of at most `2 ^ ⌊D / 4⌋` words. If `P` accepts
every member of a separated family `X` (`MultiPartition.IsSeparated`: pairwise correlation at most
`1 / 64`), then `|X| ^ 2 ≤ 882 n |A|` (`NBP.sq_card_le_of_isReadOnce`)
[Kavanagh, Lemmas 2 and 3][Kavanagh2026Readers].

The *support* of a node is the set of variables tested on its paths to the target, and a node
*holds* on an input that passes all tests of one of these paths; this depends only on the input on
the support. The proof [Kavanagh, Lemma 3][Kavanagh2026Readers] assigns each member `x` of `X` a
node whose support `S` has between a quarter and three quarters of the variables, reached along
wires switched on by `x` from the source. The read-once condition makes the tests on the way to
the node avoid `S`, so every input that agrees with `x` outside `S` and on which the node holds is
accepted. For two members assigned the same node the word that copies the first on `S` and the
second elsewhere is then accepted, and the collision lemma
(`MultiPartition.sq_card_le_of_forall_piecewise_mem`) with the nodes as classes gives the bound.

To find the node, walk down from the source. Sparsity says that a restriction all of whose
completions are accepted fixes at least `3 D / 4` variables, since its completions are distinct
accepted words. While the current support has more than `3 D / 4` variables, follow a wire that
`x` switches on to a node holding on `x`. Fixing `x` outside the current support, on the tested
variable and on the support of the next node forces acceptance, so the next support has at least
`D / 2 - 1 ≥ D / 4` variables. The support of the source has at least `3 D / 4` variables for the
same reason, and supports shrink along wires, so the walk stops at a node of the required size. The
argument handles any number of wires at a node.

The proof uses the syntactic restriction: the read-once condition concerns every path from the
source to the target, also those that no input switches on
[Kavanagh, Section 1][Kavanagh2026Readers], and the source gives no bound for semantically
read-once programs [Kavanagh, Section 5][Kavanagh2026Readers]. The source states the lemma for
programs whose vertices are exits, binary guesses and binary queries, counting all vertices. Each
becomes a node of `NBP` (exits to the target or to a node without wires), so the number of nodes
here is at most one more than the source's size; this translation is not formalized here.

The descent adapts the module `Research.SupportDescent` of the source's Lean verification package
(commit `d91e755a9035025c6e59170a80fc57663a7dd5cd`, Apache License 2.0; see `NOTICE`) to the
routes of `NBP`.

## Main results

* `Cslib.BranchingPrograms.NBP.sq_card_le_of_isReadOnce`: the collision bound for read-once
  programs.

## References

* [J. W. E. Kavanagh, *Sharp Size Bounds for Exact MCSP in DNNF and Read-Once Nondeterministic
  Branching Programs*][Kavanagh2026Readers]
-/

public section

namespace Cslib.BranchingPrograms

namespace NBP

open Finset Fintype Cslib.Communication.MultiPartition

variable {ι : Type*}

/-! ### Paths from a node -/

/-- Every path from a node other than a node with only the empty path begins with one wire to an
earlier node, all of whose paths continue the wire to paths of the node. -/
private theorem exists_step : ∀ {n : ℕ} (P : NBP ι Bool n) (g : Fin n) {c : List (ι × Bool)},
    c ∈ P.tests g → P.tests g = [[]] ∨ ∃ u, u < g ∧ ∃ o : Option (ι × Bool), ∃ c' ∈ P.tests u,
      c = o.toList ++ c' ∧ ∀ c'' ∈ P.tests u, o.toList ++ c'' ∈ P.tests g
  | _, target, _, _, _ => .inl rfl
  | _, node P wires, g, c, h => by
    induction g using Fin.lastCases with
    | cast g =>
      rw [tests_node_castSucc] at h ⊢
      rcases exists_step P g h with h | ⟨u, hu, o, c', hc', rfl, hall⟩
      · exact .inl h
      · exact .inr ⟨u.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hu, o, c', by simpa using hc',
          rfl, fun c'' h'' => hall c'' (by simpa using h'')⟩
    | last =>
      rw [tests_node_last] at h
      obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 h
      refine .inr ⟨w.head.castSucc, Fin.castSucc_lt_last _, w.label, c', by simpa using hc', rfl,
        fun c'' h'' => ?_⟩
      rw [tests_node_last]
      exact List.mem_flatMap.2 ⟨w, hw, List.mem_map_of_mem (by simpa using h'')⟩

/-- The routes of a program are the paths from one of its nodes, the source. -/
private theorem exists_routes_eq_tests : ∀ {n : ℕ} (P : NBP ι Bool n),
    ∃ r, P.routes = P.tests r
  | _, target => ⟨0, rfl⟩
  | _, node P wires => ⟨Fin.last _, routes_node P wires⟩

variable [DecidableEq ι]

/-- The support of a node: the variables tested on its paths to the target. -/
private def supp {n : ℕ} (P : NBP ι Bool n) (g : Fin n) : Finset ι :=
  ((P.tests g).flatMap fun c => c.map Prod.fst).toFinset

private theorem mem_supp {n : ℕ} {P : NBP ι Bool n} {g : Fin n} {i : ι} :
    i ∈ supp P g ↔ ∃ c ∈ P.tests g, ∃ p ∈ c, p.1 = i := by
  simp [supp]

/-- The input `x` passes every test of the list `c`. -/
private def Passes (x : ι → Bool) (c : List (ι × Bool)) : Prop :=
  ∀ p ∈ c, x p.1 = p.2

/-- A node holds on `x` when `x` passes all tests of one of its paths to the target. -/
private def Holds {n : ℕ} (P : NBP ι Bool n) (g : Fin n) (x : ι → Bool) : Prop :=
  ∃ c ∈ P.tests g, Passes x c

/-- Whether a node holds depends only on the input on its support. -/
private theorem Holds.congr {n : ℕ} {P : NBP ι Bool n} {g : Fin n} {x y : ι → Bool}
    (h : Holds P g x) (hxy : ∀ i ∈ supp P g, y i = x i) : Holds P g y := by
  obtain ⟨c, hc, hx⟩ := h
  exact ⟨c, hc, fun p hp => (hxy p.1 (mem_supp.2 ⟨c, hc, p, hp, rfl⟩)).trans (hx p hp)⟩

/-- The node `g` holds on `x` and is reached from the source along tests that `x` passes. -/
private def Context {n : ℕ} (P : NBP ι Bool n) (x : ι → Bool) (g : Fin n) : Prop :=
  Holds P g x ∧ ∃ a, Passes x a ∧ ∀ c ∈ P.tests g, a ++ c ∈ P.routes

/-- In a read-once program, an input that agrees with `x` outside the support of a node in context
and on which the node holds is accepted. -/
private theorem Context.accepts {n : ℕ} {P : NBP ι Bool n} (hP : P.IsReadOnce) {x : ι → Bool}
    {g : Fin n} (h : Context P x g) {y : ι → Bool} (hout : ∀ i ∉ supp P g, y i = x i)
    (hy : Holds P g y) : P.Accepts y := by
  obtain ⟨-, a, ha, hroute⟩ := h
  obtain ⟨c, hc, hyc⟩ := hy
  refine (accepts_iff_exists_mem_routes P y).2 ⟨a ++ c, hroute c hc, fun p hp => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · refine (hout p.1 fun hi => ?_).trans (ha p hp)
    obtain ⟨c', hc', q, hq, hqp⟩ := mem_supp.1 hi
    have hnd := hP _ (hroute c' hc')
    rw [List.map_append] at hnd
    exact List.disjoint_of_nodup_append hnd (List.mem_map_of_mem hp)
      (hqp ▸ List.mem_map_of_mem hq)
  · exact hyc p hp

section Sparse

variable [Fintype ι]

/-- A restriction of `x` to `u` all of whose completions are accepted has at least `3 D / 4`
variables when at most `2 ^ ⌊D / 4⌋` words are accepted. -/
private theorem three_mul_card_le {n : ℕ} {P : NBP ι Bool n}
    (hsparse : (univ.filter P.Accepts).card ≤ 2 ^ (card ι / 4)) (x : ι → Bool) (u : Finset ι)
    (hu : ∀ y : ι → Bool, (∀ i ∈ u, y i = x i) → P.Accepts y) :
    3 * card ι ≤ 4 * u.card := by
  classical
  let fill (a : {i // i ∉ u} → Bool) (i : ι) : Bool := if h : i ∈ u then x i else a ⟨i, h⟩
  have inj : Function.Injective fun a => (⟨fill a, mem_filter.2 ⟨mem_univ _, hu _ fun i hi => by
      simp [fill, hi]⟩⟩ : ↥(univ.filter P.Accepts)) := by
    intro a b e
    funext i
    simpa [fill, i.property] using congrFun (congrArg Subtype.val e) i.val
  have le := (card_le_of_injective _ inj).trans_eq (card_coe _)
  rw [card_fun, card_bool, card_subtype_compl, card_coe] at le
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (le.trans hsparse)
  have := u.card_le_univ
  omega

/-- **The descent** [Kavanagh, Lemma 3][Kavanagh2026Readers]: from a node in context whose
support has at least a quarter of the variables, walking down reaches a node in context whose
support has between a quarter and three quarters of them. -/
private theorem exists_context_balanced {n : ℕ} {P : NBP ι Bool n} (hP : P.IsReadOnce)
    (hD : 3 ≤ card ι) (hsparse : (univ.filter P.Accepts).card ≤ 2 ^ (card ι / 4))
    {x : ι → Bool} (g : Fin n) (hg : Context P x g) (lo : card ι ≤ 4 * (supp P g).card) :
    ∃ g, Context P x g ∧ card ι ≤ 4 * (supp P g).card ∧ 4 * (supp P g).card ≤ 3 * card ι := by
  induction g using (measure Fin.val).wf.induction with
  | h g ih =>
    by_cases hi : 4 * (supp P g).card ≤ 3 * card ι
    · exact ⟨g, hg, lo, hi⟩
    obtain ⟨c, hc, hx⟩ := hg.1
    rcases exists_step P g hc with ht | ⟨u, hu, o, c', hc', rfl, hall⟩
    · have : supp P g = ∅ := by
        ext i
        simp [mem_supp, ht]
      simp only [this, Finset.card_empty] at hi
      omega
    have hxo : Passes x o.toList := fun p hp => hx p (List.mem_append_left _ hp)
    have hxu : Holds P u x := ⟨c', hc', fun p hp => hx p (List.mem_append_right _ hp)⟩
    have sub : supp P u ⊆ supp P g := fun i hi => by
      obtain ⟨c'', hc'', p, hp, rfl⟩ := mem_supp.1 hi
      exact mem_supp.2 ⟨_, hall c'' hc'', p, List.mem_append_right _ hp, rfl⟩
    have ctx : Context P x u := by
      obtain ⟨a, ha, hroute⟩ := hg.2
      refine ⟨hxu, a ++ o.toList, fun p hp => ?_, fun c'' hc'' => ?_⟩
      · rcases List.mem_append.1 hp with hp | hp
        · exact ha p hp
        · exact hxo p hp
      · simpa using hroute _ (hall c'' hc'')
    refine ih u hu ctx ?_
    let guard : Finset ι := (o.toList.map Prod.fst).toFinset
    have cert := three_mul_card_le hsparse x ((supp P g)ᶜ ∪ (guard ∪ supp P u)) fun y hy => by
      refine hg.accepts hP (fun i hi => hy i (mem_union_left _ (mem_compl.2 hi))) ?_
      obtain ⟨c'', hc'', hyc⟩ := hxu.congr fun i hi =>
        hy i (mem_union_right _ (mem_union_right _ hi))
      refine ⟨_, hall c'' hc'', fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact (hy p.1 (mem_union_right _ (mem_union_left _
          (List.mem_toFinset.2 (List.mem_map_of_mem hp))))).trans (hxo p hp)
      · exact hyc p hp
    have h₁ := card_union_le (supp P g)ᶜ (guard ∪ supp P u)
    have h₂ := card_union_le guard (supp P u)
    have h₃ : guard.card ≤ 1 := (List.toFinset_card_le _).trans (by cases o <;> simp)
    have h₄ := card_compl (supp P g)
    have := (supp P g).card_le_univ
    omega

end Sparse

/-! ### The collision bound -/

/-- **Separated words accepted by sparse read-once programs**
[Kavanagh, Lemmas 2 and 3][Kavanagh2026Readers]. Let a syntactically read-once
nondeterministic branching program with `n` nodes on at least three Boolean variables accept at
most `2 ^ ⌊D / 4⌋` of the `2 ^ D` words. If it accepts every member of a separated family `v`, then
`|X| ^ 2 ≤ 882 n |A|`, where `A` is the set of accepted words. The nodes count every node, the
target and nodes without wires included. -/
theorem sq_card_le_of_isReadOnce [Fintype ι] {n : ℕ} {P : NBP ι Bool n} (hP : P.IsReadOnce)
    (hD : 3 ≤ card ι) (hsparse : (univ.filter P.Accepts).card ≤ 2 ^ (card ι / 4))
    {X : Type*} [Fintype X] {v : X → ι → Bool} (hsep : IsSeparated v)
    (hv : ∀ x, P.Accepts (v x)) :
    card X ^ 2 ≤ 882 * n * (univ.filter P.Accepts).card := by
  have : Nonempty ι := card_pos_iff.1 (by omega)
  obtain ⟨r, hr⟩ := exists_routes_eq_tests P
  have start (x : X) : ∃ g, Context P (v x) g ∧ card ι ≤ 4 * (supp P g).card ∧
      4 * (supp P g).card ≤ 3 * card ι := by
    obtain ⟨c, hc, hxc⟩ := (accepts_iff_exists_mem_routes P (v x)).1 (hv x)
    have hold : Holds P r (v x) := ⟨c, hr ▸ hc, hxc⟩
    refine exists_context_balanced hP hD hsparse r ⟨hold, [], fun _ h => absurd h List.not_mem_nil,
      fun c hc => hr ▸ hc⟩ ?_
    have := three_mul_card_le hsparse (v x) (supp P r) fun y hy => by
      obtain ⟨c, hc, hyc⟩ := hold.congr hy
      exact (accepts_iff_exists_mem_routes P y).2 ⟨c, hr ▸ hc, hyc⟩
    omega
  choose g hctx hlo hhi using start
  let C := {g : Fin n // card ι ≤ 4 * (supp P g).card ∧ 4 * (supp P g).card ≤ 3 * card ι}
  have h := sq_card_le_of_forall_piecewise_mem (A := univ.filter P.Accepts) hsep
    (fun x => (⟨g x, hlo x, hhi x⟩ : C)) (fun c => supp P c.val)
    (fun c => ⟨c.property.1, by have := card_compl (supp P c.val); have := c.property.2; omega⟩)
    (fun x y e => by
      have e : g x = g y := congrArg Subtype.val e
      refine mem_filter.2 ⟨mem_univ _, (hctx y).accepts hP (fun i hi => ?_) ?_⟩
      · rw [← e] at hi
        exact Finset.piecewise_eq_of_notMem _ _ _ hi
      · rw [← e]
        exact (hctx x).1.congr fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi)
  have hC : card C ≤ n := (card_subtype_le _).trans_eq (Fintype.card_fin n)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC))

/-- Rows `0, …, 3` of the Hadamard code of length `8`: the parities of `a` and of the position. -/
private def hadamard (a : Fin 4) (i : Fin 8) : Bool :=
  (List.range 3).countP (fun k => a.val.testBit k && i.val.testBit k) % 2 == 1

/-- The hypotheses are satisfiable: a read-once program on `8` variables accepting exactly the four
separated rows of a Hadamard code is sparse. -/
private example : IsSeparated hadamard ∧ ∃ (n : ℕ) (P : NBP (Fin 8) Bool n), P.IsReadOnce ∧
    (univ.filter P.Accepts).card ≤ 2 ^ (card (Fin 8) / 4) ∧ ∀ x, P.Accepts (hadamard x) := by
  refine ⟨by unfold IsSeparated; decide, ?_⟩
  obtain ⟨n, P, hr, -, -, hacc⟩ := exists_isReadOnce_accepts_iff_mem (univ.image hadamard)
  refine ⟨n, P, hr, ?_, fun x => (hacc _).2 (by simp)⟩
  have : univ.filter P.Accepts = univ.image hadamard := by ext; simp [hacc]
  rw [this]
  exact card_image_le.trans (by simp)

end NBP

end Cslib.BranchingPrograms
