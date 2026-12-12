/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.BondyChvatal
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Lemma

/-!
# Chvátal–Erdős Hamiltonian Cycle and Path Theorems

Zero-`Real` formalization of the Chvátal–Erdős (1972) connectivity–independence criteria for
Hamiltonian cycles and Hamiltonian paths on `Cslib.ForMathlib.SimpleGraph.IsVertexConnected`,
together with the bridge between list-based `HasHamiltonianPath` and Mathlib's
`SimpleGraph.Walk.IsHamiltonian`.

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.HasHamiltonianPath`: existence of a nonempty spanning
  simple path in a finite simple graph.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.hasHamiltonianPath_iff_exists_walk_isHamiltonian`:
  equivalence between `HasHamiltonianPath G` and existence of a `SimpleGraph.Walk.IsHamiltonian`.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_isHamiltonian`: every
  `k`-vertex-connected finite simple graph on at least `3` vertices with independence number at
  most `k` is Hamiltonian.
* `Cslib.Combinatorics.HamiltonianAndGallai.chvatal_erdos_hasHamiltonianPath`: every
  `k`-vertex-connected finite simple graph with independence number at most `k + 1` has a
  Hamiltonian path.

## Implementation notes

For `chvatal_erdos_isHamiltonian`, cycles are represented as `Nodup` vertex lists `C` with
wrap-around adjacency, rotated cleanly via `List.finRange` so splicing a path `Q` through an
external component `H` reduces to list concatenation and reversal (`list_isChain_append_of_adj`,
`list_isChain_reverse_symm`). The Hamiltonian-path theorem follows by applying
`chvatal_erdos_isHamiltonian` to the apex-cone graph `coneGraph G` on `Option V` and deleting the
apex `none` from the resulting cyclic bijection.

## References

* V. Chvátal and P. Erdős, *A note on Hamiltonian circuits*, Discrete Math. **2** (1972), no. 2,
  111–113.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

universe u

/-! ### Hamiltonian paths and list-chain helpers -/

/-- Existence of a spanning simple path (Hamiltonian path) in a finite simple graph `G`
(requiring `l ≠ []` so empty graphs do not satisfy it vacuously). -/
@[expose] def HasHamiltonianPath {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.length = Fintype.card V ∧ l.IsChain G.Adj

private lemma exists_walk_of_isChain {V : Type u} {G : SimpleGraph V} :
    ∀ (l : List V) (_ : l ≠ []), l.IsChain G.Adj →
      ∃ (u v : V) (p : G.Walk u v), p.support = l
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, _ => ⟨a, a, SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: tl, _, hch => by
      rw [List.isChain_cons_cons] at hch
      obtain ⟨u, v, p, hsupp⟩ :=
        exists_walk_of_isChain (b :: tl) (List.cons_ne_nil _ _) hch.right
      have hu : u = b := by
        have h1 : p.support.head? = (b :: tl).head? := congrArg List.head? hsupp
        rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil p),
          SimpleGraph.Walk.head_support, List.head?_cons] at h1
        exact Option.some.inj h1
      subst hu
      exact ⟨a, v, SimpleGraph.Walk.cons hch.left p,
        by simp only [SimpleGraph.Walk.support_cons, hsupp]⟩

/-- Bridge between `HasHamiltonianPath G` and Mathlib's `SimpleGraph.Walk.IsHamiltonian`. -/
theorem hasHamiltonianPath_iff_exists_walk_isHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    HasHamiltonianPath G ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · rintro ⟨l, hne, hnd, hlen, hch⟩
    obtain ⟨u, v, p, hsupp⟩ := exists_walk_of_isChain l hne hch
    refine ⟨u, v, p, fun a => ?_⟩
    rw [hsupp]
    have htoF : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_card l.toFinset ((List.toFinset_card_of_nodup hnd).trans hlen)
    have ha : a ∈ l := List.mem_toFinset.mp (htoF ▸ Finset.mem_univ a)
    exact List.count_eq_one_of_mem hnd ha
  · rintro ⟨u, v, p, hp⟩
    have hnd : p.support.Nodup := List.nodup_iff_count_le_one.mpr fun a => (hp a).le
    have htoF : p.support.toFinset = Finset.univ := by
      ext a
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      refine List.count_pos_iff.mp ?_
      rw [hp a]
      exact Nat.zero_lt_one
    have hlen : p.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd, htoF, Finset.card_univ]
    exact ⟨p.support, SimpleGraph.Walk.support_ne_nil p, hnd, hlen, p.isChain_adj_support⟩

private lemma isVertexConnected_iff_finset {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    IsVertexConnected G k ↔
      k < Fintype.card V ∧
        ∀ S : Finset V, S.card < k →
          (G.induce ((Finset.univ \ S : Finset V) : Set V)).Connected := by
  constructor
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard,
      fun S hS => ?_⟩
    have hcoe : ((Finset.univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by
      ext x
      simp
    rw [hcoe]
    exact hsep (S : Set V) (by simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] using hS)
  · rintro ⟨hcard, hsep⟩
    refine ⟨by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hcard,
      fun X hX => ?_⟩
    let S : Finset V := (Set.toFinite X).toFinset
    have hSX : (S : Set V) = X := Set.Finite.coe_toFinset _
    have hScard : S.card < k := by
      have h1 : (S.card : ℕ∞) < k := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, hSX]
      exact Nat.cast_lt.mp h1
    have hcoe : Xᶜ = ((Finset.univ \ S : Finset V) : Set V) := by
      ext x
      simp [← hSX]
    rw [hcoe]
    exact hsep S hScard

private lemma list_isChain_of_getElem {V : Type u} {R : V → V → Prop} {l : List V}
    (h : ∀ (i : ℕ) (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi)) :
    l.IsChain R := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a tl ih =>
    cases tl with
    | nil => exact List.isChain_singleton a
    | cons b tl' =>
      refine List.IsChain.cons_cons (h 0 (by simp)) (ih fun i hi => ?_)
      exact h (i + 1) (by simpa using Nat.succ_lt_succ hi)

private lemma exists_simple_path_in_induce {V : Type u}
    (G : SimpleGraph V) (S : Finset V)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hreach : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ Q : List V, Q.Nodup ∧ 1 ≤ Q.length ∧ (∀ x ∈ Q, x ∈ S) ∧
      Q.IsChain G.Adj ∧
      (∀ hne : Q ≠ [], Q.head hne = u ∧ Q.getLast hne = v) := by
  classical
  obtain ⟨w⟩ := hreach
  set p := w.toPath
  set Q := p.val.support.map Subtype.val
  have hnodup : Q.Nodup := p.property.support_nodup.map Subtype.val_injective
  have hlen : 1 ≤ Q.length := by
    simp only [Q, List.length_map, SimpleGraph.Walk.length_support]
    omega
  have hmem : ∀ x ∈ Q, x ∈ S := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hchain : Q.IsChain G.Adj := by
    have h1 := p.val.isChain_adj_support
    refine list_isChain_of_getElem fun i hi => ?_
    rw [List.length_map] at hi
    have h2 : (G.induce (S : Set V)).Adj (p.val.support[i]'(by omega)) (p.val.support[i + 1]'hi) :=
      h1.getElem i hi
    simp only [Q, List.getElem_map]
    exact h2
  refine ⟨Q, hnodup, hlen, hmem, hchain, fun hne => ?_⟩
  refine ⟨?_, ?_⟩
  · simp only [Q, List.head_map, SimpleGraph.Walk.head_support]
  · simp only [Q, List.getLast_map, SimpleGraph.Walk.getLast_support]

private lemma exists_cycle_of_minDegree_ge_two {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ C : List V, C.Nodup ∧ 3 ≤ C.length ∧
      ∀ i : Fin C.length,
        G.Adj (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
  classical
  -- Take a maximum-length simple path `P` in `G`.
  have hexP : ∃ k : ℕ, (∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k) ∧
      ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ k := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
      ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k
    have hS : S.Nonempty := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        [v0], List.nodup_singleton v0, List.isChain_singleton v0, rfl⟩⟩
      have := Fintype.card_pos_iff.mpr ⟨v0⟩
      omega
    refine ⟨S.max' hS, ?_, fun l hnd hc => ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).right
    · have hlen : l.length ≤ Fintype.card V :=
        (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
      exact Finset.le_max' S l.length
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), l, hnd, hc, rfl⟩)
  obtain ⟨k, ⟨P, hPnd, hPch, hPlen⟩, hPmax⟩ := hexP
  have hPpos : 0 < P.length := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 := hPmax [v0] (List.nodup_singleton v0) (List.isChain_singleton v0)
    simp only [List.length_singleton] at h1
    omega
  -- Every neighbor of the endpoint `v0 = P[0]` must lie on `P`; a second neighbor closes a cycle.
  let v0 := P[0]'hPpos
  have hnb_mem : ∀ w : V, G.Adj v0 w → w ∈ P := by
    intro w hadj
    by_contra hw
    have hnd' : (w :: P).Nodup := List.nodup_cons.mpr ⟨hw, hPnd⟩
    have hch' : (w :: P).IsChain G.Adj := by
      cases hP : P with
      | nil => simp [hP] at hPpos
      | cons a tl =>
        have ha : a = v0 := by simp [v0, hP]
        rw [hP] at hPch
        exact List.IsChain.cons_cons (ha ▸ hadj.symm) hPch
    have h1 := hPmax (w :: P) hnd' hch'
    simp only [List.length_cons] at h1
    omega
  have hP2 : 2 ≤ P.length := by
    have hpos := hdeg v0
    have hne : (G.neighborFinset v0).Nonempty := by
      rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := hne
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwm := hnb_mem w hw
    have hwne : w ≠ v0 := (G.ne_of_adj hw).symm
    by_contra hlt
    have hlen1 : P.length = 1 := by omega
    cases hP : P with
    | nil => simp [hP] at hlen1
    | cons a tl =>
      cases tl with
      | nil =>
        rw [hP] at hwm
        have hwa : w = a := List.mem_singleton.mp hwm
        have hav : a = v0 := by simp [v0, hP]
        exact hwne (hwa.trans hav)
      | cons _ _ => simp [hP] at hlen1
  have hex_nb : ∃ w : V, G.Adj v0 w ∧ w ≠ P[1]'(by omega) := by
    have hpos : 0 < ((G.neighborFinset v0).erase (P[1]'(by omega))).card := by
      have h1 := Finset.pred_card_le_card_erase
        (s := G.neighborFinset v0) (a := P[1]'(by omega))
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      have := hdeg v0
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.right, hw.left⟩
  obtain ⟨w, hvw, hw1⟩ := hex_nb
  obtain ⟨j, hjlt, hjw⟩ := List.mem_iff_getElem.mp (hnb_mem w hvw)
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · have hwv0 : w = v0 := hjw.symm
      exact G.loopless.irrefl v0 (hwv0 ▸ hvw)
    · exact hw1 hjw.symm
  let C := P.take (j + 1)
  have hClen : C.length = j + 1 := List.length_take_of_le (by omega)
  refine ⟨C, hPnd.take, by omega, fun i => ?_⟩
  have hilt := i.isLt
  by_cases hlast : i.val = j
  · have hmod : (i.val + 1) % C.length = 0 := by
      have hsum : i.val + 1 = C.length := by omega
      rw [hsum, Nat.mod_self]
    have h1 : C[i.val]'hilt = w := by
      simp only [C, List.getElem_take]
      have hget : P[i.val]'(by omega) = P[j]'hjlt := by congr 1
      exact hget.trans hjw
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = v0 := by
      simp only [C, List.getElem_take, hmod, v0]
    rw [h1, h2]
    exact hvw.symm
  · have hmod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : C[i.val]'hilt = P[i.val]'(by omega) := List.getElem_take
    have h2 : C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
        P[i.val + 1]'(by omega) := by
      simp only [C, List.getElem_take, hmod]
    rw [h1, h2]
    exact hPch.getElem i.val (by omega)

private lemma list_isChain_append_of_adj {V : Type u} {R : V → V → Prop} {l₁ l₂ : List V}
    (h1 : l₁.IsChain R) (h2 : l₂.IsChain R) (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ [])
    (hadj : R (l₁.getLast hne1) (l₂.head hne2)) : (l₁ ++ l₂).IsChain R := by
  refine list_isChain_of_getElem fun i hi => ?_
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1.getElem i hlt
  · by_cases heq : i + 1 = l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - l₁.length = 0 := by omega
      simp only [hsub]
      rw [← List.head_eq_getElem_zero hne2]
      have hlast : l₁[i]'(by omega) = l₁.getLast hne1 := by
        rw [List.getLast_eq_getElem hne1]
        congr 1
        omega
      rw [hlast]
      exact hadj
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [hstep]
      exact h2.getElem (i - l₁.length) (by omega)

private lemma list_isChain_reverse_symm {V : Type u} {G : SimpleGraph V} {l : List V}
    (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  refine list_isChain_of_getElem fun i hi => ?_
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := h.getElem (l.length - 1 - (i + 1)) (by omega)
  have heq : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  simp only [heq] at hstep
  exact hstep.symm

private lemma cyc_of_isChain_and_wrap {V : Type u} {G : SimpleGraph V} {L : List V}
    (hpos : 0 < L.length) (hch : L.IsChain G.Adj)
    (hwrap : G.Adj (L.getLast (List.ne_nil_of_length_pos hpos))
      (L.head (List.ne_nil_of_length_pos hpos))) :
    ∀ j : Fin L.length,
      G.Adj (L[j.val]'j.isLt) (L[(j.val + 1) % L.length]'(Nat.mod_lt _ hpos)) := by
  intro j
  have hj := j.isLt
  by_cases hlast : j.val + 1 = L.length
  · have hmod : (j.val + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
    simp only [hmod]
    have hne := List.ne_nil_of_length_pos hpos
    rw [← List.head_eq_getElem_zero hne]
    have h1 : L[j.val]'hj = L.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      congr 1
      omega
    rw [h1]
    exact hwrap
  · have hmod : (j.val + 1) % L.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    exact hch.getElem j.val (by omega)

/-! ### Chvátal–Erdős Hamiltonian cycle and path theorems -/

section ChvatalErdos

variable {V : Type u} [Fintype V]

/-- **Chvátal–Erdős Hamiltonian cycle theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) on at
least `3` vertices and every independent set has size at most `k`, then `G` is Hamiltonian. -/
theorem chvatal_erdos_isHamiltonian [DecidableEq V]
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hconn : IsVertexConnected G k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k) :
    G.IsHamiltonian := by
  classical
  have hconn := (isVertexConnected_iff_finset G k).mp hconn
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- Handle `k = 0` (impossible on nonempty `V`) and `k = 1` (forces `G = ⊤`).
  by_cases hk0 : k = 0
  · exfalso
    obtain ⟨v0⟩ := hneV
    have h1 := hind {v0} (fun x hx y hy hxy => by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact False.elim (hxy (hx.trans hy.symm)))
    rw [Finset.card_singleton, hk0] at h1
    omega
  by_cases hk1 : k = 1
  · have htop : G = ⊤ := by
      ext u v
      simp only [SimpleGraph.top_adj]
      refine ⟨fun h => G.ne_of_adj h, fun huv => ?_⟩
      by_contra hnot
      have hI : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact hnot
        · exact fun h => hnot h.symm
        · exact False.elim (hxy rfl)
      have hle := hind {u, v} hI
      rw [Finset.card_pair huv, hk1] at hle
      omega
    rw [htop]
    exact SimpleGraph.isHamiltonian_top hcard
  have hk2 : 2 ≤ k := by omega
  -- Phase 1: `k`-vertex-connectivity implies minimum degree `≥ k ≥ 2`, giving a longest cycle `C`.
  have hdeg_ge : ∀ v : V, k ≤ G.degree v := by
    intro v
    by_contra hlt
    push Not at hlt
    let S := G.neighborFinset v
    have hScard : S.card < k := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    have hUconn := hconn.right S hScard
    have hvU : v ∈ Finset.univ \ S := by
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨Finset.mem_univ v, G.loopless.irrefl v⟩
    have hUcard : 2 ≤ (Finset.univ \ S).card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ] at hs
      have := hconn.left
      omega
    obtain ⟨w, hwU, hwne⟩ : ∃ w ∈ Finset.univ \ S, w ≠ v := by
      have hpos : 0 < ((Finset.univ \ S).erase v).card := by
        rw [Finset.card_erase_of_mem hvU]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase] at hw
      exact ⟨w, hw.right, hw.left⟩
    obtain ⟨walk⟩ := hUconn ⟨v, hvU⟩ ⟨w, hwU⟩
    cases walk with
    | nil => exact hwne rfl
    | @cons _ z _ hadj _ =>
      have hzU : z.val ∈ Finset.univ \ S := z.property
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hzU
      exact hzU.right hadj
  let isCyc : List V → Prop := fun C =>
    C.Nodup ∧ 3 ≤ C.length ∧
      ∀ i : Fin C.length,
        G.Adj (C[i.val]'i.isLt)
          (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
  have hexC : ∃ ℓ : ℕ, (∃ C : List V, isCyc C ∧ C.length = ℓ) ∧
      ∀ C : List V, isCyc C → C.length ≤ ℓ := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun ℓ =>
      ∃ C : List V, isCyc C ∧ C.length = ℓ
    have hS : S.Nonempty := by
      obtain ⟨C0, hnd, h3, hadj⟩ :=
        exists_cycle_of_minDegree_ge_two G (fun v => le_trans hk2 (hdeg_ge v))
      have hlen : C0.length ≤ Fintype.card V :=
        (List.toFinset_card_of_nodup hnd).symm.trans_le (Finset.card_le_univ _)
      exact ⟨C0.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        C0, ⟨hnd, h3, hadj⟩, rfl⟩⟩
    refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).right, fun C hC => ?_⟩
    have hlen : C.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup hC.left).symm.trans_le (Finset.card_le_univ _)
    exact Finset.le_max' S C.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), C, hC, rfl⟩)
  obtain ⟨ℓ, ⟨C, ⟨hCnd, hC3, hCadj⟩, hClen⟩, hCmax⟩ := hexC
  by_cases hfull : ℓ = Fintype.card V
  · rw [isHamiltonian_iff_exists_cycEquiv G hcard]
    have hlenV : C.length = Fintype.card V := hClen.trans hfull
    let fFun : Fin (Fintype.card V) → V := fun i => C[i.val]'(by omega)
    have hfinj : Function.Injective fFun := by
      intro a b hab
      have hinj := List.nodup_iff_injective_getElem.mp hCnd
      have heq : (⟨a.val, by omega⟩ : Fin C.length) = ⟨b.val, by omega⟩ := hinj hab
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext hv
    have hfbij : Function.Bijective fFun :=
      (Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hfinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective fFun hfbij, fun i => ?_⟩
    have h := hCadj ⟨i.val, by omega⟩
    dsimp only [Equiv.ofBijective_apply, fFun]
    convert h using 2
    simp only [hlenV]
  · -- Phase 2: assume `C` misses a vertex `h0`; pick the component `H` of `h0` in `V \ C`.
    exfalso
    have hltV : C.toFinset.card < Fintype.card V := by
      have hle : C.toFinset.card ≤ Fintype.card V := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hc : C.toFinset.card = ℓ := (List.toFinset_card_of_nodup hCnd).trans hClen
      omega
    let U : Finset V := Finset.univ \ C.toFinset
    have hUne : U.Nonempty := by
      rw [← Finset.card_pos]
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.toFinset)
      rw [Finset.card_univ] at hs
      change 0 < (Finset.univ \ C.toFinset).card
      omega
    obtain ⟨h0, hh0U⟩ := hUne
    let H : Finset V :=
      Finset.univ.filter fun v => ∃ hv : v ∈ U, (G.induce (U : Set V)).Reachable ⟨h0, hh0U⟩ ⟨v, hv⟩
    have hh0H : h0 ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0U, SimpleGraph.Reachable.refl _⟩
    have hHU : H ⊆ U := fun v hv => (Finset.mem_filter.mp hv).right.fst
    have hHclosed : ∀ u ∈ H, ∀ w ∈ U, G.Adj u w → w ∈ H := by
      intro u hu w hw hadj
      obtain ⟨huU, hr⟩ := (Finset.mem_filter.mp hu).right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw,
        hr.trans (SimpleGraph.Adj.reachable hadj)⟩
    have hHpath : ∀ h1 ∈ H, ∀ h2 ∈ H,
        ∃ Q : List V, Q.Nodup ∧ 1 ≤ Q.length ∧ (∀ x ∈ Q, x ∈ H) ∧ Q.IsChain G.Adj ∧
          (∀ hne : Q ≠ [], Q.head hne = h1 ∧ Q.getLast hne = h2) := by
      intro h1 hh1 h2 hh2
      obtain ⟨hh1U, hr1⟩ := (Finset.mem_filter.mp hh1).right
      obtain ⟨hh2U, hr2⟩ := (Finset.mem_filter.mp hh2).right
      obtain ⟨Q, hQnd, hQ1, hQU, hQch, hQend⟩ :=
        exists_simple_path_in_induce G U hh1U hh2U (hr1.symm.trans hr2)
      refine ⟨Q, hQnd, hQ1, fun x hx => ?_, hQch, hQend⟩
      have hne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨j, hjlt, hjx⟩ := List.mem_iff_getElem.mp hx
      have hreach_j : ∀ t (ht : t < Q.length), (Q[t]'ht) ∈ H := by
        intro t
        induction t with
        | zero =>
          intro ht
          have h0eq : Q[0]'ht = h1 := by
            rw [← List.head_eq_getElem_zero hne]
            exact (hQend hne).left
          rw [h0eq]
          exact hh1
        | succ t iht =>
          intro ht
          exact hHclosed _ (iht (by omega)) _ (hQU _ (List.getElem_mem ht))
            (hQch.getElem t ht)
      rw [← hjx]
      exact hreach_j j hjlt
    -- Phase 3: cycle rotations `rotC r` and attachment indices `X` of `H` on `C`.
    let rotC (r : ℕ) : List V :=
      (List.finRange C.length).map fun i => C[(i.val + r) % C.length]'(Nat.mod_lt _ (by omega))
    have hrotC_len : ∀ r, (rotC r).length = C.length := fun r => by
      simp only [rotC, List.length_map, List.length_finRange]
    have hrotC_get : ∀ r (i : ℕ) (hi : i < C.length),
        (rotC r)[i]'((hrotC_len r).symm ▸ hi) =
          C[(i + r) % C.length]'(Nat.mod_lt _ (by omega)) := by
      intro r i hi
      simp only [rotC, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hrotC_nd : ∀ r, (rotC r).Nodup := by
      intro r
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      have ha : a.val < C.length := by
        rw [← hrotC_len r]
        exact a.isLt
      have hb : b.val < C.length := by
        rw [← hrotC_len r]
        exact b.isLt
      have ha_eq : (rotC r)[a.val]'a.isLt = C[(a.val + r) % C.length]'(Nat.mod_lt _ (by omega)) :=
        hrotC_get r a.val ha
      have hb_eq : (rotC r)[b.val]'b.isLt = C[(b.val + r) % C.length]'(Nat.mod_lt _ (by omega)) :=
        hrotC_get r b.val hb
      rw [ha_eq, hb_eq] at hab
      have hinj := List.nodup_iff_injective_getElem.mp hCnd
      have heq := congrArg Fin.val (hinj (a₁ := ⟨(a.val + r) % C.length, Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(b.val + r) % C.length, Nat.mod_lt _ (by omega)⟩) hab)
      dsimp only at heq
      exact Fin.ext (eq_of_add_mod_eq ha hb heq)
    have hrotC_mem : ∀ r x, x ∈ rotC r ↔ x ∈ C := by
      intro r x
      simp only [rotC, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact List.getElem_mem _
      · intro hx
        obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hx
        refine ⟨⟨(j + C.length - r % C.length) % C.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
        congr 1
        have hrm := Nat.mod_lt r (by omega : 0 < C.length)
        calc
          ((j + C.length - r % C.length) % C.length + r) % C.length
              = ((j + C.length - r % C.length) % C.length + r % C.length) % C.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (j + C.length - r % C.length + r % C.length) % C.length := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (j + C.length) % C.length := by
                congr 1
                omega
          _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
    have hrotC_adj : ∀ r (i : ℕ) (hi : i < C.length),
        G.Adj ((rotC r)[i]'((hrotC_len r).symm ▸ hi))
          ((rotC r)[(i + 1) % C.length]'((hrotC_len r).symm ▸ Nat.mod_lt _ (by omega))) := by
      intro r i hi
      rw [hrotC_get r i hi, hrotC_get r ((i + 1) % C.length) (Nat.mod_lt _ (by omega))]
      have h := hCadj ⟨(i + r) % C.length, Nat.mod_lt _ (by omega)⟩
      convert h using 2
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((i + r) % C.length + 1) % C.length = (i + r + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2]
      congr 1
      omega
    have hrotC_chain : ∀ r, (rotC r).IsChain G.Adj := fun r =>
      list_isChain_of_getElem fun i hi => by
        rw [hrotC_len] at hi
        have h := hrotC_adj r i (by omega)
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
        simpa only [hmod] using h
    let X : Finset (Fin C.length) :=
      Finset.univ.filter fun i => ∃ h ∈ H, G.Adj (C[i.val]'i.isLt) h
    -- Maximality of `C` forbids consecutive attachments on `C` and forces `|X| ≥ k`.
    have hno_consec : ∀ i : Fin C.length,
        i ∈ X → ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ ∉ X := by
      intro i hi hi1
      rw [Finset.mem_filter] at hi hi1
      obtain ⟨h1, hh1, hadj1⟩ := hi.right
      obtain ⟨h2, hh2, hadj2⟩ := hi1.right
      obtain ⟨Q, hQnd, hQ1, hQH, hQch, hQend⟩ := hHpath h1 hh1 h2 hh2
      have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
      let R := rotC (i.val + 1)
      have hRlen : R.length = C.length := hrotC_len (i.val + 1)
      have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hRhead : R.head hRne = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
        rw [List.head_eq_getElem_zero hRne]
        dsimp only [R]
        have hget := hrotC_get (i.val + 1) 0 (by omega)
        convert hget using 1
        congr 1
        simp only [Nat.zero_add]
      have hRlast : R.getLast hRne = C[i.val]'i.isLt := by
        rw [List.getLast_eq_getElem hRne]
        dsimp only [R]
        have hlen' : R.length - 1 < C.length := by omega
        have hget := hrotC_get (i.val + 1) (R.length - 1) hlen'
        convert hget using 1
        congr 1
        have hilt := i.isLt
        have hsum : R.length - 1 + (i.val + 1) = i.val + C.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
      let C' := R ++ Q
      have hC'len : C'.length = C.length + Q.length := by
        simp only [C', List.length_append, hRlen]
      have hC'nd : C'.Nodup := List.nodup_append.mpr ⟨hrotC_nd _, hQnd, fun a ha b hb hab => by
        have haC : a ∈ C := (hrotC_mem (i.val + 1) a).mp ha
        have hbU : b ∈ U := hHU (hQH b hb)
        rw [Finset.mem_sdiff, List.mem_toFinset] at hbU
        exact hbU.right (hab ▸ haC)⟩
      have hC'ch : C'.IsChain G.Adj := by
        refine list_isChain_append_of_adj (hrotC_chain _) hQch hRne hQne ?_
        rw [hRlast, (hQend hQne).left]
        exact hadj1
      have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
        rw [List.getLast_append_of_ne_nil hC'ne hQne, List.head_append_of_ne_nil hRne,
          (hQend hQne).right, hRhead]
        exact hadj2.symm
      have hle := hCmax C' ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩
      omega
    have hX_le : k ≤ X.card := by
      let S : Finset V := X.image fun i => C[i.val]'i.isLt
      have hScard : S.card = X.card := by
        refine Finset.card_image_of_injective X fun a b hab => ?_
        exact List.nodup_iff_injective_getElem.mp hCnd hab
      have hXlt : X.card < C.length := by
        let nextC : Fin C.length → Fin C.length :=
          fun i => ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩
        have hnext_inj : Function.Injective nextC := mod_succ_injective
        have hsub : X.image nextC ⊆ Finset.univ \ X := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno_consec x hx⟩
        finset_card [X, X.image nextC]
      by_contra hlt
      push Not at hlt
      have hU'conn := hconn.right S (by omega)
      have hexC' : ∃ i : Fin C.length, i ∉ X := by
        by_contra hall
        push Not at hall
        have hXuniv : X = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [hXuniv, Finset.card_univ, Fintype.card_fin] at hXlt
        omega
      obtain ⟨ic, hic⟩ := hexC'
      have hcnotS : C[ic.val]'ic.isLt ∉ S := by
        intro hcS
        rw [Finset.mem_image] at hcS
        obtain ⟨j, hjX, hjEq⟩ := hcS
        have heq : j = ic := List.nodup_iff_injective_getElem.mp hCnd hjEq
        exact hic (heq ▸ hjX)
      have hh0notS : h0 ∉ S := by
        intro hh0S
        rw [Finset.mem_image] at hh0S
        obtain ⟨j, _, hjEq⟩ := hh0S
        have hh0C : h0 ∈ C := hjEq ▸ List.getElem_mem j.isLt
        rw [Finset.mem_sdiff, List.mem_toFinset] at hh0U
        exact hh0U.right hh0C
      have hreach := hU'conn ⟨h0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh0notS⟩⟩
        ⟨C[ic.val]'ic.isLt, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnotS⟩⟩
      obtain ⟨w⟩ := hreach
      have hExit : ∀ {a b : {v : V // v ∈ (Finset.univ \ S : Finset V)}}
          (p : (G.induce ((Finset.univ \ S : Finset V) : Set V)).Walk a b),
          a.val ∈ H → b.val ∉ H → ∃ u ∈ H, ∃ v ∈ Finset.univ \ S, v ∉ H ∧ G.Adj u v := by
        intro a b p
        induction p with
        | nil =>
          intro ha hb
          exact False.elim (hb ha)
        | @cons x y z hadj q ih =>
          intro hx hz
          by_cases hy : y.val ∈ H
          · exact ih hy hz
          · exact ⟨x.val, hx, y.val, y.property, hy, hadj⟩
      have hcnotH : C[ic.val]'ic.isLt ∉ H := by
        intro hcH
        have hcU := hHU hcH
        rw [Finset.mem_sdiff, List.mem_toFinset] at hcU
        exact hcU.right (List.getElem_mem ic.isLt)
      obtain ⟨u, huH, v, hvS, hvnotH, huv⟩ := hExit w hh0H hcnotH
      by_cases hvC : v ∈ C
      · obtain ⟨j, hjlt, hjEq⟩ := List.mem_iff_getElem.mp hvC
        have hjX : ⟨j, hjlt⟩ ∈ X :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huH, hjEq.symm ▸ huv.symm⟩
        have hvInS : v ∈ S := Finset.mem_image.mpr ⟨⟨j, hjlt⟩, hjX, hjEq⟩
        exact (Finset.mem_sdiff.mp hvS).right hvInS
      · have hvU : v ∈ U := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [List.mem_toFinset]
          exact hvC
        exact hvnotH (hHclosed u huH v hvU huv)
    -- Phase 4: `{h0} ∪ succC '' X` is an independent set of size `|X| + 1 > k`, contradiction.
    let succC : Fin C.length → V :=
      fun i => C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hsuccC_inj : Function.Injective succC := fun a b hab =>
      mod_succ_injective
        (List.nodup_iff_injective_getElem.mp hCnd
          (a₁ := ⟨(a.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩)
          (a₂ := ⟨(b.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩) hab)
    let I : Finset V := insert h0 (X.image succC)
    have hh0_not_img : h0 ∉ X.image succC := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨j, _, hjEq⟩ := hmem
      have hh0C : h0 ∈ C := hjEq ▸ List.getElem_mem _
      rw [Finset.mem_sdiff, List.mem_toFinset] at hh0U
      exact hh0U.right hh0C
    have hIcard : I.card = X.card + 1 := by
      rw [Finset.card_insert_of_notMem hh0_not_img, Finset.card_image_of_injective X hsuccC_inj]
    have hIindep : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy hadj
      simp only [I, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image]
        at hx hy
      rcases hx with hx0 | ⟨i, hiX, rfl⟩ <;> rcases hy with hy0 | ⟨j, hjX, rfl⟩
      · exact hxy (hx0.trans hy0.symm)
      · rw [hx0] at hadj
        exact hno_consec j hjX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0H, hadj.symm⟩)
      · rw [hy0] at hadj
        exact hno_consec i hiX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0H, hadj⟩)
      · -- An edge between `succC i` and `succC j` splices a path through `H` into a longer cycle.
        have hij : i ≠ j := fun h => hxy (h ▸ rfl)
        obtain ⟨h1, hh1, hadj1⟩ := (Finset.mem_filter.mp hiX).right
        obtain ⟨h2, hh2, hadj2⟩ := (Finset.mem_filter.mp hjX).right
        obtain ⟨Q, hQnd, hQ1, hQH, hQch, hQend⟩ := hHpath h1 hh1 h2 hh2
        have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
        set R := rotC i.val with hRdef
        have hRlen : R.length = C.length := hrotC_len i.val
        set d := (j.val + C.length - i.val) % C.length with hd_def
        have hdlt : d < C.length := Nat.mod_lt _ (by omega)
        have hilt := i.isLt
        have hjlt := j.isLt
        have hd_mod : (d + i.val) % C.length = j.val := by
          rw [hd_def, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : j.val + C.length - i.val + i.val = j.val + C.length := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        have hd_ne0 : d ≠ 0 := by
          intro h0'
          rw [h0', Nat.zero_add, Nat.mod_eq_of_lt hilt] at hd_mod
          exact hij (Fin.ext hd_mod)
        have hd_ne1 : d ≠ 1 := by
          intro h1'
          rw [h1'] at hd_mod
          have hjEq : j = ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            rw [← hd_mod]
            congr 1
            omega
          exact hno_consec i hiX (hjEq ▸ hjX)
        have hd_nelast : d ≠ C.length - 1 := by
          intro hlast
          have hiEq : i = ⟨(j.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            dsimp only
            have h1 : (j.val + 1) % C.length = ((d + i.val) % C.length + 1) % C.length := by
              rw [hd_mod]
            have h2 : ((d + i.val) % C.length + 1) % C.length = (d + i.val + 1) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h1, h2, hlast]
            have h3 : C.length - 1 + i.val + 1 = i.val + C.length := by omega
            rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hilt]
          exact hno_consec j hjX (hiEq ▸ hiX)
        have hd2 : 2 ≤ d := by omega
        have hd_ub : d + 2 ≤ C.length := by omega
        let r0 := R[0]'(by omega)
        let P1 := (R.take (d + 1)).drop 1
        let P2 := R.drop (d + 1)
        have hP1len : P1.length = d := by
          simp only [P1, List.length_drop, List.length_take, hRlen]
          omega
        have hP2len : P2.length = C.length - (d + 1) := by
          simp only [P2, List.length_drop, hRlen]
        have hRsplit : R = r0 :: (P1 ++ P2) := by
          have h1 : R = R.take (d + 1) ++ P2 := (List.take_append_drop (d + 1) R).symm
          have h2 : R.take (d + 1) = r0 :: P1 := by
            have hne' : R.take (d + 1) ≠ [] := by
              refine List.ne_nil_of_length_pos ?_
              simp only [List.length_take, hRlen]
              omega
            have hhead : (R.take (d + 1)).head hne' = r0 := by
              rw [List.head_eq_getElem_zero hne', List.getElem_take]
            have htail : (R.take (d + 1)).tail = P1 := by
              simp only [P1, List.drop_one]
            rw [← hhead, ← htail, List.cons_head_tail hne']
          rw [h1, h2, List.cons_append]
        have hP1ne : P1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hP2ne : P2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hP1rev_ne : P1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP1ne
        have hr0_eq : r0 = C[i.val]'i.isLt := by
          have hget : (rotC i.val)[0]'((hrotC_len i.val).symm ▸ (by omega : 0 < C.length)) =
              C[(0 + i.val) % C.length]'(Nat.mod_lt _ (by omega)) :=
            hrotC_get i.val 0 (by omega)
          have h1 : r0 = (rotC i.val)[0]'((hrotC_len i.val).symm ▸ (by omega : 0 < C.length)) :=
            rfl
          rw [h1, hget]
          congr 1
          simp only [Nat.zero_add, Nat.mod_eq_of_lt hilt]
        have hP1head : P1.head hP1ne = succC i := by
          rw [List.head_eq_getElem_zero hP1ne]
          dsimp only [P1, succC]
          rw [List.getElem_drop, List.getElem_take]
          have hget := hrotC_get i.val (1 + 0) (by omega)
          change (rotC i.val)[1 + 0]'((hrotC_len i.val).symm ▸ (by omega : 1 + 0 < C.length)) = _
          rw [hget]
          congr 1
          simp only [Nat.add_comm]
        have hP1last : P1.getLast hP1ne = C[j.val]'j.isLt := by
          rw [List.getLast_eq_getElem hP1ne]
          dsimp only [P1]
          rw [List.getElem_drop, List.getElem_take]
          have hidx : 1 + (P1.length - 1) = d := by omega
          have h1 : R[1 + (P1.length - 1)]'(by omega) =
              (rotC i.val)[d]'((hrotC_len i.val).symm ▸ hdlt) := by
            simp only [R, hidx]
          rw [h1, hrotC_get i.val d hdlt]
          congr 1
        have hP2head : P2.head hP2ne = succC j := by
          rw [List.head_eq_getElem_zero hP2ne]
          dsimp only [P2, succC]
          rw [List.getElem_drop]
          have hget := hrotC_get i.val (d + 1 + 0) (by omega)
          change (rotC i.val)[d + 1 + 0]'((hrotC_len i.val).symm ▸
            (by omega : d + 1 + 0 < C.length)) = _
          rw [hget]
          congr 1
          calc
            (d + 1 + 0 + i.val) % C.length
                = ((d + i.val) + 1) % C.length := by
                  congr 1
                  omega
            _ = ((d + i.val) % C.length + 1 % C.length) % C.length := Nat.add_mod _ _ _
            _ = (j.val + 1 % C.length) % C.length := by rw [hd_mod]
            _ = (j.val % C.length + 1 % C.length) % C.length := by
                  rw [Nat.mod_eq_of_lt hjlt]
            _ = (j.val + 1) % C.length := (Nat.add_mod j.val 1 C.length).symm
        have hP2last : P2.getLast hP2ne = R[C.length - 1]'(by omega) := by
          rw [List.getLast_eq_getElem hP2ne]
          dsimp only [P2]
          rw [List.getElem_drop]
          congr 1
          rw [hP2len]
          omega
        let C' := (r0 :: Q) ++ (P1.reverse ++ P2)
        have hC'len : C'.length = C.length + Q.length := by
          simp only [C', List.length_append, List.length_cons, List.length_reverse, hP1len, hP2len]
          omega
        have hRperm_nd : (r0 :: (P1.reverse ++ P2)).Nodup := by
          have hRnd : R.Nodup := hRdef ▸ hrotC_nd i.val
          rw [hRsplit] at hRnd
          rw [List.nodup_cons] at hRnd ⊢
          rcases hRnd with ⟨hr0_not, hP12_nd⟩
          rw [List.nodup_append] at hP12_nd ⊢
          rcases hP12_nd with ⟨hP1_nd, hP2_nd, hdisjP⟩
          refine ⟨?_, List.nodup_reverse.mpr hP1_nd, hP2_nd,
            fun a ha b hb => hdisjP a (List.mem_reverse.mp ha) b hb⟩
          intro hmem
          rw [List.mem_append, List.mem_reverse] at hmem
          exact hr0_not (List.mem_append.mpr hmem)
        have hC'nd : C'.Nodup := by
          have hdisjQ : ∀ x ∈ Q, x ∉ r0 :: (P1.reverse ++ P2) := by
            intro x hxQ hxR
            have hxC : x ∈ C := by
              rw [← hrotC_mem i.val, ← hRdef, hRsplit]
              rw [List.mem_cons] at hxR ⊢
              rcases hxR with rfl | hxR
              · exact Or.inl rfl
              · rw [List.mem_append, List.mem_reverse] at hxR
                exact Or.inr (List.mem_append.mpr hxR)
            have hxU : x ∈ U := hHU (hQH x hxQ)
            rw [Finset.mem_sdiff, List.mem_toFinset] at hxU
            exact hxU.right hxC
          rw [List.nodup_append]
          refine ⟨List.nodup_cons.mpr ⟨fun hr0Q => hdisjQ r0 hr0Q (List.mem_cons_self ..), hQnd⟩,
            (List.nodup_cons.mp hRperm_nd).right, fun a ha b hb hab => ?_⟩
          rw [List.mem_cons] at ha
          rcases ha with rfl | haQ
          · exact (List.nodup_cons.mp hRperm_nd).left (hab ▸ hb)
          · exact hdisjQ a haQ (List.mem_cons_of_mem _ (hab ▸ hb))
        have hr0Q_ch : (r0 :: Q).IsChain G.Adj := by
          cases hQ : Q with
          | nil => exact False.elim (hQne hQ)
          | cons q0 qt =>
            have hq0 : q0 = h1 := by
              have hhead := (hQend hQne).left
              simp only [hQ, List.head_cons] at hhead
              exact hhead
            rw [hQ] at hQch
            refine List.IsChain.cons_cons ?_ hQch
            rw [hr0_eq, hq0]
            exact hadj1
        have hP1rev_ch : P1.reverse.IsChain G.Adj :=
          list_isChain_reverse_symm (((hrotC_chain i.val).take _).drop 1)
        have hP2_ch : P2.IsChain G.Adj := (hrotC_chain i.val).drop _
        have hP12_ch : (P1.reverse ++ P2).IsChain G.Adj := by
          refine list_isChain_append_of_adj hP1rev_ch hP2_ch hP1rev_ne hP2ne ?_
          rw [List.getLast_reverse, hP1head, hP2head]
          exact hadj
        have hC'ch : C'.IsChain G.Adj :=
          list_isChain_append_of_adj hr0Q_ch hP12_ch (List.cons_ne_nil r0 Q)
            (List.append_ne_nil_of_right_ne_nil _ hP2ne) (by
              rw [List.getLast_cons hQne, List.head_append_of_ne_nil hP1rev_ne,
                List.head_reverse, (hQend hQne).right, hP1last]
              exact hadj2.symm)
        have hC'ne : C' ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hC'wrap : G.Adj (C'.getLast hC'ne) (C'.head hC'ne) := by
          have hlastC' : C'.getLast hC'ne = P2.getLast hP2ne := by
            have h1 : C'.getLast hC'ne = (P1.reverse ++ P2).getLast
                (List.append_ne_nil_of_right_ne_nil _ hP2ne) :=
              List.getLast_append_of_ne_nil hC'ne (List.append_ne_nil_of_right_ne_nil _ hP2ne)
            have h2 : (P1.reverse ++ P2).getLast (List.append_ne_nil_of_right_ne_nil _ hP2ne) =
                P2.getLast hP2ne :=
              List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ hP2ne) hP2ne
            exact h1.trans h2
          have hheadC' : C'.head hC'ne = r0 := rfl
          rw [hlastC', hheadC', hP2last]
          have hwrap := hrotC_adj i.val (C.length - 1) (by omega)
          have hmod0 : (C.length - 1 + 1) % C.length = 0 := by
            have hsum : C.length - 1 + 1 = C.length := by omega
            rw [hsum, Nat.mod_self]
          simpa only [hmod0] using hwrap
        have hle := hCmax C' ⟨hC'nd, by omega, cyc_of_isChain_and_wrap (by omega) hC'ch hC'wrap⟩
        omega
    have hle := hind I hIindep
    omega

/-- Apex-cone extension of `G` obtained by joining a universal vertex `none` to all of `V`. -/
private def coneGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
  symm := ⟨fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some _ => trivial
    | some _ =>
      cases y with
      | none => trivial
      | some _ => exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some v => exact G.loopless.irrefl v h⟩

/-- **Chvátal–Erdős Hamiltonian path theorem** (Chvátal–Erdős 1972; exact locators not verified
offline): if `G` is `k`-vertex-connected (`Cslib.ForMathlib.SimpleGraph.IsVertexConnected`) and
every independent set has size at most `k + 1`, then `G` has a Hamiltonian path. -/
theorem chvatal_erdos_hasHamiltonianPath
    (G : SimpleGraph V) {k : ℕ}
    (hconn : IsVertexConnected G k)
    (hind : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ k + 1) :
    HasHamiltonianPath G := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  have hconnF := (isVertexConnected_iff_finset G k).mp hconn
  by_cases h1 : Fintype.card V = 1
  · obtain ⟨v0⟩ := hneV
    exact ⟨[v0], List.cons_ne_nil v0 [], List.nodup_singleton v0, by rw [List.length_singleton, h1],
      List.isChain_singleton v0⟩
  have h2 : 2 ≤ Fintype.card V := by
    have := Fintype.card_pos_iff.mpr hneV
    omega
  -- Phase 1: check `(k + 1)`-connectivity and independence bound `≤ k + 1` on `coneGraph G`.
  have hcardCone : 3 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]
    omega
  have hconnCone : IsVertexConnected (coneGraph G) (k + 1) := by
    rw [isVertexConnected_iff_finset]
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Fintype.card_option]
      have := hconnF.left
      omega
    by_cases hnone : (none : Option V) ∈ S
    · let S' : Finset V := Finset.univ.filter fun v : V => some v ∈ S
      have hS'card : S'.card + 1 = S.card := by
        have hbij : (S.erase none).card = S'.card := by
          refine Finset.card_bij (fun x hx => Option.get x ?_) ?_ ?_ ?_
          · exact Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hx).left
          · intro x hx
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [Option.some_get]
            exact (Finset.mem_erase.mp hx).right
          · intro x hx y hy hxy
            have hx' := Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hx).left
            have hy' := Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hy).left
            rw [← Option.some_get hx', ← Option.some_get hy', hxy]
          · intro v hv
            rw [Finset.mem_filter] at hv
            exact ⟨some v, Finset.mem_erase.mpr ⟨Option.some_ne_none v, hv.right⟩, rfl⟩
        rw [← hbij, Finset.card_erase_add_one hnone]
      have hGconn := hconnF.right S' (by omega)
      refine
        { preconnected := fun a b => ?_
          nonempty := ?_ }
      · have ha : a.val ≠ none := fun h => (Finset.mem_sdiff.mp a.property).right (h ▸ hnone)
        have hb : b.val ≠ none := fun h => (Finset.mem_sdiff.mp b.property).right (h ▸ hnone)
        cases ha' : a.val with
        | none => exact False.elim (ha ha')
        | some u =>
          cases hb' : b.val with
          | none => exact False.elim (hb hb')
          | some v =>
            have hu : u ∈ Finset.univ \ S' := by
              rw [Finset.mem_sdiff, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp a.property).right ?_⟩
              rw [ha']
              exact h.right
            have hv : v ∈ Finset.univ \ S' := by
              rw [Finset.mem_sdiff, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp b.property).right ?_⟩
              rw [hb']
              exact h.right
            obtain ⟨w⟩ := hGconn ⟨u, hu⟩ ⟨v, hv⟩
            let fHom : G.induce ((Finset.univ \ S' : Finset V) : Set V) →g
                (coneGraph G).induce ((Finset.univ \ S : Finset (Option V)) : Set (Option V)) :=
              { toFun := fun x => ⟨some x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs =>
                  (Finset.mem_sdiff.mp x.property).right
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩⟩
                map_rel' := fun h => h }
            have hr := (w.map fHom).reachable
            have heqa : fHom ⟨u, hu⟩ = a := Subtype.ext ha'.symm
            have heqb : fHom ⟨v, hv⟩ = b := Subtype.ext hb'.symm
            rwa [heqa, heqb] at hr
      · obtain ⟨⟨u, hu⟩⟩ := hGconn.nonempty
        exact ⟨⟨some u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs =>
          (Finset.mem_sdiff.mp hu).right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)⟩⟩⟩
    · have hnoneU : (none : Option V) ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone⟩
      let root : {x : Option V // x ∈ (Finset.univ \ S : Finset (Option V))} := ⟨none, hnoneU⟩
      have hreach_root : ∀ x, ((coneGraph G).induce ((Finset.univ \ S : Finset (Option V)) :
          Set (Option V))).Reachable root x := by
        intro x
        cases hx : x.val with
        | none =>
          have hrx : root = x := Subtype.ext hx.symm
          rw [hrx]
        | some v =>
          refine SimpleGraph.Adj.reachable ?_
          change (coneGraph G).Adj none x.val
          rw [hx]
          trivial
      exact
        { preconnected := fun a b => (hreach_root a).symm.trans (hreach_root b)
          nonempty := ⟨root⟩ }
  have hindCone : ∀ I : Finset (Option V), (coneGraph G).IsIndepSet (I : Set (Option V)) →
      I.card ≤ k + 1 := by
    intro I hI
    by_cases hnone : (none : Option V) ∈ I
    · have hsub : I ⊆ {none} := by
        intro x hx
        rw [Finset.mem_singleton]
        by_contra hne
        cases hx' : x with
        | none => exact hne hx'
        | some v =>
          have hadj : (coneGraph G).Adj none x := by
            rw [hx']
            trivial
          exact hI (Finset.mem_coe.mpr hnone) (Finset.mem_coe.mpr hx)
            (fun h => hne h.symm) hadj
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    · let I' : Finset V := Finset.univ.filter fun v : V => some v ∈ I
      have hcardEq : I.card = I'.card := by
        refine Finset.card_bij (fun x hx => Option.get x ?_) ?_ ?_ ?_
        · exact Option.isSome_iff_ne_none.mpr (fun h => hnone (h ▸ hx))
        · intro x hx
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Option.some_get]
          exact hx
        · intro x hx y hy hxy
          have hx' := Option.isSome_iff_ne_none.mpr (fun h => hnone (h ▸ hx))
          have hy' := Option.isSome_iff_ne_none.mpr (fun h => hnone (h ▸ hy))
          rw [← Option.some_get hx', ← Option.some_get hy', hxy]
        · intro v hv
          rw [Finset.mem_filter] at hv
          exact ⟨some v, hv.right, rfl⟩
      rw [hcardEq]
      refine hind I' fun u hu v hv huv hadj => ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact hI (Finset.mem_coe.mpr hu.right) (Finset.mem_coe.mpr hv.right)
        (fun h => huv (Option.some.inj h)) hadj
  -- Phase 2: apply `chvatal_erdos_isHamiltonian` to `coneGraph G` and open the cycle at `none`.
  have hHam := chvatal_erdos_isHamiltonian (coneGraph G) hcardCone hconnCone hindCone
  rw [isHamiltonian_iff_exists_cycEquiv (coneGraph G) hcardCone] at hHam
  set N := Fintype.card (Option V) with hN
  obtain ⟨f, hf⟩ := hHam
  have hNeq : N = Fintype.card V + 1 := Fintype.card_option
  let r := f.symm none
  have hfr : f r = none := f.apply_symm_apply none
  have hne_none : ∀ j : Fin (Fintype.card V),
      f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩ ≠ none := by
    intro j heq
    have hv := congrArg Fin.val (f.injective (heq.trans hfr.symm))
    dsimp only at hv
    have hjlt := j.isLt
    refine add_succ_mod_ne (i := j.val) (r := r.val) (n := N) (by omega) ?_
    rw [← hv]
    congr 1
    omega
  let pathElem : Fin (Fintype.card V) → V := fun j =>
    Option.get (f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩)
      (Option.isSome_iff_ne_none.mpr (hne_none j))
  have hsome_path : ∀ j : Fin (Fintype.card V),
      some (pathElem j) = f ⟨(r.val + 1 + j.val) % N, Nat.mod_lt _ (by omega)⟩ :=
    fun j => Option.some_get _
  let l : List V := (List.finRange (Fintype.card V)).map pathElem
  have hlne : l ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    simp only [l, List.length_map, List.length_finRange]
    omega
  refine ⟨l, hlne, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    simp only [l, List.length_map, List.length_finRange] at ha hb
    dsimp only at hab
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hab
    have hsome : f ⟨(r.val + 1 + a.val) % N, Nat.mod_lt _ (by omega)⟩ =
        f ⟨(r.val + 1 + b.val) % N, Nat.mod_lt _ (by omega)⟩ := by
      have ha' := hsome_path ⟨a.val, ha⟩
      have hb' := hsome_path ⟨b.val, hb⟩
      rw [← ha', ← hb', congrArg some hab]
    have hidx := congrArg Fin.val (f.injective hsome)
    dsimp only at hidx
    exact Fin.ext (eq_of_add_mod_eq (n := N) (by omega) (by omega) (r := r.val + 1)
      (by simpa only [Nat.add_comm] using hidx))
  · simp only [l, List.length_map, List.length_finRange]
  · refine list_isChain_of_getElem fun i hi => ?_
    simp only [l, List.length_map, List.length_finRange] at hi
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hadj : (coneGraph G).Adj (f ⟨(r.val + 1 + i) % N, Nat.mod_lt _ (by omega)⟩)
        (f ⟨((r.val + 1 + i) % N + 1) % N, Nat.mod_lt _ (by omega)⟩) :=
      hf ⟨(r.val + 1 + i) % N, Nat.mod_lt _ (by omega)⟩
    have hstep : (⟨((r.val + 1 + i) % N + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        ⟨(r.val + 1 + (i + 1)) % N, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [hstep] at hadj
    have h1 := hsome_path ⟨i, by omega⟩
    have h2 := hsome_path ⟨i + 1, hi⟩
    rw [← h1, ← h2] at hadj
    exact hadj

end ChvatalErdos

end Cslib.Combinatorics.HamiltonianAndGallai
