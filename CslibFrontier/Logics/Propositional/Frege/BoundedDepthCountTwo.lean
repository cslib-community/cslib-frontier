/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
import CslibFrontier.Logics.Propositional.Frege.TseitinUpperBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential `AC⁰`-Frege lower bound and polynomial `Frege` upper bound for `Count₂`

This module formalizes the Ajtai (1990) / Beame–Impagliazzo–Krajíček–Pitassi–Pudlák (1994/1996)
unconditional exponential separation between bounded-depth `AC⁰`-Frege and ordinary non-extended
`Frege` on the odd-set `MOD₂` Counting Principle `Count₂(2n + 1)`
(`Cslib.Logic.PL.CNF.countTwo (2 * n + 1)`) [Ajtai1990], [BeameEtAl1996]:

1. **Symmetric partial graph matchings and decision trees (`Cslib.Logic.PL.CountTwo`):**
   - `PartialGraphMatching m`: partial fixed-point-free involutions on `Fin m`, with edge set
     `edges`, free vertices `free`, edge count `size`, free-pair count `freePairs` on `2 * n + 1`
     vertices (`free.card = 2 * freePairs + 1`), extension family `extensions ρ ℓ`, and the exact
     one-step extension counting identity
     `#(extensions ρ (ℓ - 1)) * (ρ.freePairs - ℓ + 1) = #(extensions ρ ℓ) * (ℓ * (2 * ℓ + 1))`
     (`PartialGraphMatching.card_extensions_sub_one_mul`).
   - `GraphMatchingTree m`: vertex-querying decision trees on partial graph matchings.
   - **`Count₂` Switching Lemma (`exists_extension_canonTree_height_lt`):** Razborov's canonical
     graph-matching decision tree `canonTree` and injective encoding/decoding over
     `AuxStep r ℓ` (`card = 2 * r * (2 * ℓ + 1) ^ 2`), collapsing `< 2 ^ s` disjunctions of width
     `≤ r` to height `< 2 * s` whenever `32 ≤ ℓ`, `2 * ℓ ≤ ρ₀.freePairs`, and
     `128 * r * ℓ ^ 4 ≤ ρ₀.freePairs`.
2. **Stretched-exponential bounded-depth `DMFrege` and `Frege` lower bounds:**
   - Building a depth-`d` `GraphMatchingTree` `k`-evaluation bottom-up with stage budget
     `stageBound 256` proves `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256) ≤ Frege.proofSize L` for every
     canonical `Frege.IsProof` refutation of `Count₂(2n + 1)` of alternation depth `≤ d` when
     `256 ^ (2 * 4 ^ d) ≤ n` (`Frege.two_pow_le_symbolSize_of_countTwo_refutation`), together with
     the matching unbounded-fan-in `DMFrege` lower bound
     (`CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation`).
3. **Polynomial-size non-extended `Frege` upper bound and `AC⁰-Frege <_{exp} Frege` separation:**
   - Balanced masked disjunction trees `maskedOr` agree with balanced masked XOR trees
     (`CslibFrontier/Logics/Propositional/Frege/TseitinUpperBound.lean`) on every vertex's
     incident edges by pairwise disjointness (`atMostOneClause`), and `atLeastOneClause` forces
     every vertex's masked XOR tree to `⊤`. Folding the `2n + 1` vertex parity equations yields
     polynomial total-symbol-size pure `Frege` refutations
     (`Frege.exists_isProof_symbolSize_countTwo`) and proves that no polynomially bounded function
     simulates ordinary `Frege` in depth-`d` `Frege` on `Count₂`
     (`Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo`).

## Main definitions

* `Cslib.Logic.PL.CountTwo.PartialGraphMatching`,
  `Cslib.Logic.PL.CountTwo.PartialGraphMatching.extensions`: partial graph matchings on `Fin m`
  and their `ℓ`-free-pair extensions on `Fin (2 * n + 1)`.
* `Cslib.Logic.PL.CountTwo.GraphMatchingTree`, `Cslib.Logic.PL.CountTwo.canonTree`: graph-matching
  decision trees and canonical switching trees.
* `Cslib.Logic.PL.CountTwo.DMFrege.countTwoHypotheses`: unbounded-fan-in De Morgan `Count₂`
  clauses.
* `Cslib.Logic.PL.Frege.countTwoFregeSizeBound`: explicit polynomial symbol-size upper bound for
  ordinary `Frege` refutations of `Count₂(2n + 1)`.

## Main results

* `Cslib.Logic.PL.CountTwo.PartialGraphMatching.card_extensions_sub_one_mul`: exact one-step
  extension-counting identity for `Count₂(2n + 1)`.
* `Cslib.Logic.PL.CountTwo.exists_extension_canonTree_height_lt`: Ajtai / BIKPP `Count₂`
  Switching Lemma.
* `Cslib.Logic.PL.CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation`,
  `Cslib.Logic.PL.Frege.two_pow_le_symbolSize_of_countTwo_refutation`: unconditional
  `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256)` lower bounds for bounded-depth `DMFrege` and Hilbert
  `Frege` refutations of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.Frege.exists_isProof_symbolSize_countTwo`: polynomial total-symbol-size
  ordinary `Frege` refutations of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.Frege.not_exists_polynomiallyBounded_bdFrege_simulates_countTwo`: unconditional
  exponential separation `AC⁰-Frege <_{exp} Frege` on `Count₂`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL.CountTwo

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-! ### Part 1: Partial fixed-point-free graph matchings -/

/-- A partial fixed-point-free graph matching on `Fin m`: a symmetric partial involution with no
fixed points. -/
@[ext]
structure PartialGraphMatching (m : ℕ) where
  /-- Optional matched partner of each vertex. -/
  toFun : Fin m → Option (Fin m)
  /-- No vertex is matched to itself. -/
  ne_self : ∀ {u v}, toFun u = some v → v ≠ u
  /-- Matching is symmetric. -/
  symm : ∀ {u v}, toFun u = some v → toFun v = some u

namespace PartialGraphMatching

variable {m n : ℕ}

instance : DecidableEq (PartialGraphMatching m) :=
  fun ρ σ => decidable_of_iff (ρ.toFun = σ.toFun)
    ⟨fun h => PartialGraphMatching.ext h, congrArg toFun⟩

instance : Fintype (PartialGraphMatching m) :=
  Fintype.ofEquiv
    {f : Fin m → Option (Fin m) //
      (∀ u v, f u = some v → v ≠ u) ∧ (∀ u v, f u = some v → f v = some u)}
    { toFun := fun ⟨f, hne, hsymm⟩ => ⟨f, fun h => hne _ _ h, fun h => hsymm _ _ h⟩
      invFun := fun ρ => ⟨ρ.toFun, ⟨fun _ _ h => ρ.ne_self h, fun _ _ h => ρ.symm h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Injectivity of `toFun` on matched vertices follows immediately from symmetry. -/
theorem inj (ρ : PartialGraphMatching m) {u₁ u₂ v : Fin m}
    (h₁ : ρ.toFun u₁ = some v) (h₂ : ρ.toFun u₂ = some v) : u₁ = u₂ :=
  Option.some.inj ((ρ.symm h₁).symm.trans (ρ.symm h₂))

/-- The empty partial graph matching. -/
@[expose] def empty : PartialGraphMatching m where
  toFun := fun _ => none
  ne_self := fun h => by cases h
  symm := fun h => by cases h

@[simp] theorem empty_toFun (u : Fin m) : (empty : PartialGraphMatching m).toFun u = none := rfl

/-- Matched vertices (domain). -/
@[expose] def dom (ρ : PartialGraphMatching m) : Finset (Fin m) :=
  Finset.univ.filter fun u => (ρ.toFun u).isSome

/-- Unmatched (free) vertices. -/
@[expose] def free (ρ : PartialGraphMatching m) : Finset (Fin m) :=
  Finset.univ \ ρ.dom

/-- Set of matched undirected edges `{e : CountEdge m | ρ.toFun e.fst = some e.snd}`. -/
@[expose] def edges (ρ : PartialGraphMatching m) : Finset (CountEdge m) :=
  Finset.univ.filter fun e => ρ.toFun e.fst = some e.snd

/-- Number of matched undirected edges. -/
@[expose] def size (ρ : PartialGraphMatching m) : ℕ :=
  ρ.edges.card

theorem mem_dom_iff {ρ : PartialGraphMatching m} {u : Fin m} :
    u ∈ ρ.dom ↔ ∃ v, ρ.toFun u = some v := by
  simp only [dom, mem_filter, mem_univ, true_and, Option.isSome_iff_exists]

theorem mem_free_iff {ρ : PartialGraphMatching m} {u : Fin m} :
    u ∈ ρ.free ↔ ρ.toFun u = none := by
  simp only [free, mem_sdiff, mem_univ, true_and, mem_dom_iff, not_exists,
    Option.eq_none_iff_forall_ne_some]

theorem mem_edges_iff {ρ : PartialGraphMatching m} {e : CountEdge m} :
    e ∈ ρ.edges ↔ ρ.toFun e.fst = some e.snd := by
  simp only [edges, mem_filter, mem_univ, true_and]

@[simp] theorem edges_empty : (empty : PartialGraphMatching m).edges = ∅ := by
  ext e; simp [mem_edges_iff]

@[simp] theorem size_empty : (empty : PartialGraphMatching m).size = 0 := by
  simp [size]

@[simp] theorem dom_empty : (empty : PartialGraphMatching m).dom = ∅ := by
  ext u; simp [mem_dom_iff]

@[simp] theorem free_empty : (empty : PartialGraphMatching m).free = Finset.univ := by
  ext u; simp [mem_free_iff]

private theorem edges_endpoints_disjoint {ρ : PartialGraphMatching m} {e₁ e₂ : CountEdge m}
    (h1 : ρ.toFun e₁.val.1 = some e₁.val.2) (h2 : ρ.toFun e₂.val.1 = some e₂.val.2)
    (hne : e₁ ≠ e₂) :
    e₁.val.1 ≠ e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 ∧ e₁.val.2 ≠ e₂.val.1 ∧ e₁.val.2 ≠ e₂.val.2 :=
  ⟨fun h => hne (Subtype.ext (Prod.ext h (Option.some.inj ((h ▸ h1).symm.trans h2)))),
   fun h => by
     have h12 : e₁.val.2 = e₂.val.1 := Option.some.inj ((h ▸ h1).symm.trans (ρ.symm h2))
     exact absurd (h ▸ h12 ▸ e₁.property) (not_lt.mpr e₂.property.le),
   fun h => by
     have h12 : e₁.val.1 = e₂.val.2 := Option.some.inj ((h ▸ ρ.symm h1).symm.trans h2)
     exact absurd (h ▸ h12 ▸ e₂.property) (not_lt.mpr e₁.property.le),
   fun h => hne (Subtype.ext
     (Prod.ext (Option.some.inj ((h ▸ ρ.symm h1).symm.trans (ρ.symm h2))) h))⟩

/-- The matched vertices partition into the disjoint 2-element endpoint sets of `ρ.edges`, so
`ρ.dom.card = 2 * ρ.size`. -/
theorem card_dom_eq_two_mul_size (ρ : PartialGraphMatching m) : ρ.dom.card = 2 * ρ.size := by
  have hunion : ρ.dom = ρ.edges.biUnion fun e => {e.val.1, e.val.2} := by
    ext u
    simp only [mem_dom_iff, mem_biUnion, mem_edges_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨v, huv⟩
      rcases lt_or_gt_of_ne (ρ.ne_self huv).symm with hlt | hgt
      · exact ⟨⟨(u, v), hlt⟩, huv, Or.inl rfl⟩
      · exact ⟨⟨(v, u), hgt⟩, ρ.symm huv, Or.inr rfl⟩
    · rintro ⟨e, he, rfl | rfl⟩
      · exact ⟨e.val.2, he⟩
      · exact ⟨e.val.1, ρ.symm he⟩
  have hdisj : Set.PairwiseDisjoint (ρ.edges : Set (CountEdge m))
      fun e => ({e.val.1, e.val.2} : Finset (Fin m)) := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨h11, h12, h21, h22⟩ :=
      edges_endpoints_disjoint (mem_edges_iff.mp he₁) (mem_edges_iff.mp he₂) hne
    change Disjoint ({e₁.val.1, e₁.val.2} : Finset (Fin m)) {e₂.val.1, e₂.val.2}
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact h11 h
    · exact h12 h
    · exact h21 h
    · exact h22 h
  rw [hunion, Finset.card_biUnion hdisj]
  have h2 : ∑ e ∈ ρ.edges, ({e.val.1, e.val.2} : Finset (Fin m)).card = ∑ _e ∈ ρ.edges, 2 :=
    Finset.sum_congr rfl fun e _ => Finset.card_pair e.property.ne
  rw [h2, Finset.sum_const_nat (fun _ _ => rfl), mul_comm, size]

theorem card_free_add_two_mul_size (ρ : PartialGraphMatching m) :
    ρ.free.card + 2 * ρ.size = m := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ρ.dom)
  rw [Finset.card_univ, Fintype.card_fin, card_dom_eq_two_mul_size] at h
  exact h

/-- Number of remaining free vertex pairs on `2 * n + 1` vertices
(`free.card = 2 * freePairs + 1`). -/
@[expose] def freePairs (ρ : PartialGraphMatching (2 * n + 1)) : ℕ :=
  n - ρ.size

theorem size_le_of_odd (ρ : PartialGraphMatching (2 * n + 1)) : ρ.size ≤ n := by
  have := ρ.card_free_add_two_mul_size
  omega

theorem freePairs_add_size (ρ : PartialGraphMatching (2 * n + 1)) :
    ρ.freePairs + ρ.size = n := by
  have := ρ.size_le_of_odd
  dsimp only [freePairs]; omega

theorem card_free_eq_two_mul_freePairs_add_one (ρ : PartialGraphMatching (2 * n + 1)) :
    ρ.free.card = 2 * ρ.freePairs + 1 := by
  have h1 := ρ.card_free_add_two_mul_size
  have h2 := ρ.freePairs_add_size
  omega

@[simp] theorem freePairs_empty : (empty : PartialGraphMatching (2 * n + 1)).freePairs = n := by
  simp [freePairs]

/-- Insert an undirected matched edge between two distinct free vertices `u ≠ v`. -/
@[expose] def insertEdge (ρ : PartialGraphMatching m) (u v : Fin m) (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) : PartialGraphMatching m where
  toFun := fun w => if w = u then some v else if w = v then some u else ρ.toFun w
  ne_self := fun {a b} h => by
    split_ifs at h with h1 h2
    · subst h1; injection h with hb; subst hb; exact huv.symm
    · subst h2; injection h with hb; subst hb; exact huv
    · exact ρ.ne_self h
  symm := fun {a b} h => by
    split_ifs at h with h1 h2
    · subst h1; injection h with hb; subst hb
      simp only [huv.symm, ↓reduceIte]
    · subst h2; injection h with hb; subst hb
      simp only [↓reduceIte]
    · have hb1 : b ≠ u := fun hEq => by subst hEq; have := ρ.symm h; rw [hu] at this; cases this
      have hb2 : b ≠ v := fun hEq => by subst hEq; have := ρ.symm h; rw [hv] at this; cases this
      simp only [hb1, hb2, ↓reduceIte]
      exact ρ.symm h

@[simp] theorem insertEdge_toFun_left (ρ : PartialGraphMatching m) {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).toFun u = some v := by
  simp [insertEdge]

@[simp] theorem insertEdge_toFun_right (ρ : PartialGraphMatching m) {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).toFun v = some u := by
  simp [insertEdge, huv.symm]

theorem insertEdge_toFun_ne (ρ : PartialGraphMatching m) {u v w : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) (hwu : w ≠ u) (hwv : w ≠ v) :
    (ρ.insertEdge u v huv hu hv).toFun w = ρ.toFun w := by
  simp [insertEdge, hwu, hwv]

theorem insertEdge_comm (ρ : PartialGraphMatching m) {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    ρ.insertEdge u v huv hu hv = ρ.insertEdge v u huv.symm hv hu := by
  ext w
  by_cases hwu : w = u
  · subst hwu; simp [insertEdge, huv]
  · by_cases hwv : w = v
    · subst hwv; simp [insertEdge, huv.symm]
    · simp [insertEdge, hwu, hwv]

theorem edges_insertEdge (ρ : PartialGraphMatching m) {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).edges = insert (countEdgeOfNe u v huv) ρ.edges := by
  ext e
  simp only [mem_edges_iff, mem_insert]
  constructor
  · intro he
    by_cases h1 : e.fst = u
    · rw [h1, insertEdge_toFun_left] at he
      injection he with h2
      left; symm; exact (countEdgeOfNe_eq_edge_iff huv e).mpr (Or.inl ⟨h1.symm, h2⟩)
    · by_cases h2 : e.fst = v
      · rw [h2, insertEdge_toFun_right] at he
        injection he with h3
        left; symm; exact (countEdgeOfNe_eq_edge_iff huv e).mpr (Or.inr ⟨h3, h2.symm⟩)
      · rw [insertEdge_toFun_ne ρ huv hu hv h1 h2] at he
        exact Or.inr he
  · rintro (rfl | he)
    · unfold countEdgeOfNe
      split_ifs with hlt
      · exact insertEdge_toFun_left ρ huv hu hv
      · exact insertEdge_toFun_right ρ huv hu hv
    · have h1 : e.fst ≠ u := fun hEq => by rw [hEq, hu] at he; cases he
      have h2 : e.fst ≠ v := fun hEq => by rw [hEq, hv] at he; cases he
      rw [insertEdge_toFun_ne ρ huv hu hv h1 h2]
      exact he

theorem size_insertEdge (ρ : PartialGraphMatching m) {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).size = ρ.size + 1 := by
  have hnot : countEdgeOfNe u v huv ∉ ρ.edges := by
    rw [mem_edges_iff]; unfold countEdgeOfNe
    split_ifs <;> simp [hu, hv]
  rw [size, edges_insertEdge, Finset.card_insert_of_notMem hnot, size]

theorem freePairs_insertEdge (ρ : PartialGraphMatching (2 * n + 1)) {u v : Fin (2 * n + 1)}
    (huv : u ≠ v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).freePairs = ρ.freePairs - 1 := by
  simp only [freePairs, size_insertEdge]
  omega

/-- Erase the edge incident to vertex `u` (if any). -/
@[expose] def eraseEdge (ρ : PartialGraphMatching m) (u : Fin m) : PartialGraphMatching m where
  toFun := fun w =>
    match ρ.toFun u with
    | none => ρ.toFun w
    | some v => if w = u ∨ w = v then none else ρ.toFun w
  ne_self := fun {a b} h => by
    cases hu : ρ.toFun u with
    | none => rw [hu] at h; dsimp only at h; exact ρ.ne_self h
    | some v =>
      rw [hu] at h; dsimp only at h
      split_ifs at h
      exact ρ.ne_self h
  symm := fun {a b} h => by
    cases hu : ρ.toFun u with
    | none => rw [hu] at h; dsimp only at h ⊢; exact ρ.symm h
    | some v =>
      rw [hu] at h; dsimp only at h ⊢
      split_ifs at h with ha
      have hbu : b ≠ u := fun hEq => by
        subst hEq
        have := Option.some.inj ((ρ.symm h).symm.trans hu)
        exact ha (Or.inr this)
      have hbv : b ≠ v := fun hEq => by
        subst hEq
        have := Option.some.inj ((ρ.symm h).symm.trans (ρ.symm hu))
        exact ha (Or.inl this)
      simp only [hbu, hbv, or_self, ↓reduceIte]
      exact ρ.symm h

@[simp] theorem eraseEdge_toFun_self (ρ : PartialGraphMatching m) (u : Fin m) :
    (ρ.eraseEdge u).toFun u = none := by
  dsimp only [eraseEdge]
  cases hu : ρ.toFun u with
  | none => rfl
  | some v => simp

theorem eraseEdge_toFun_partner (ρ : PartialGraphMatching m) {u v : Fin m}
    (h : ρ.toFun u = some v) : (ρ.eraseEdge u).toFun v = none := by
  simp [eraseEdge, h]

theorem eraseEdge_toFun_ne (ρ : PartialGraphMatching m) {u v w : Fin m}
    (h : ρ.toFun u = some v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (ρ.eraseEdge u).toFun w = ρ.toFun w := by
  simp [eraseEdge, h, hwu, hwv]

theorem eraseEdge_toFun_of_none (ρ : PartialGraphMatching m) {u : Fin m}
    (h : ρ.toFun u = none) : ρ.eraseEdge u = ρ := by
  ext w; simp [eraseEdge, h]

theorem insertEdge_eraseEdge (ρ : PartialGraphMatching m) {u v : Fin m}
    (h : ρ.toFun u = some v) :
    (ρ.eraseEdge u).insertEdge u v (ρ.ne_self h).symm (eraseEdge_toFun_self ρ u)
      (eraseEdge_toFun_partner ρ h) = ρ := by
  ext w
  by_cases hwu : w = u
  · subst hwu; simp [insertEdge, h]
  · by_cases hwv : w = v
    · subst hwv; simp [insertEdge, (ρ.ne_self h), ρ.symm h]
    · rw [insertEdge_toFun_ne _ _ _ _ hwu hwv, eraseEdge_toFun_ne ρ h hwu hwv]

theorem eraseEdge_insertEdge (ρ : PartialGraphMatching m) {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).eraseEdge u = ρ := by
  ext w
  by_cases hwu : w = u
  · subst hwu; rw [eraseEdge_toFun_self, hu]
  · by_cases hwv : w = v
    · subst hwv; rw [eraseEdge_toFun_partner _ (insertEdge_toFun_left ρ huv hu hv), hv]
    · rw [eraseEdge_toFun_ne _ (insertEdge_toFun_left ρ huv hu hv) hwu hwv,
        insertEdge_toFun_ne ρ huv hu hv hwu hwv]

/-- Extension order: `σ` extends `ρ` if every edge matched in `ρ` is matched identically in `σ`. -/
@[expose] def Extends (σ ρ : PartialGraphMatching m) : Prop :=
  ∀ u v, ρ.toFun u = some v → σ.toFun u = some v

instance (σ ρ : PartialGraphMatching m) : Decidable (σ.Extends ρ) :=
  inferInstanceAs (Decidable (∀ u v, ρ.toFun u = some v → σ.toFun u = some v))

theorem Extends.refl (ρ : PartialGraphMatching m) : ρ.Extends ρ := fun _ _ h => h

theorem Extends.trans {a b c : PartialGraphMatching m} (h1 : a.Extends b) (h2 : b.Extends c) :
    a.Extends c := fun u v h => h1 u v (h2 u v h)

theorem extends_insertEdge {ρ : PartialGraphMatching m} {u v : Fin m} (huv : u ≠ v)
    (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (ρ.insertEdge u v huv hu hv).Extends ρ := fun w z hw => by
  have hwu : w ≠ u := fun hEq => by subst hEq; rw [hu] at hw; cases hw
  have hwv : w ≠ v := fun hEq => by subst hEq; rw [hv] at hw; cases hw
  rw [insertEdge_toFun_ne ρ huv hu hv hwu hwv]; exact hw

theorem Extends.edges_subset {σ ρ : PartialGraphMatching m} (h : σ.Extends ρ) :
    ρ.edges ⊆ σ.edges := fun _ he => mem_edges_iff.mpr (h _ _ (mem_edges_iff.mp he))

theorem Extends.free_subset {σ ρ : PartialGraphMatching m} (h : σ.Extends ρ) :
    σ.free ⊆ ρ.free := fun u hu => by
  rw [mem_free_iff] at hu ⊢
  cases hρ : ρ.toFun u with
  | none => rfl
  | some v => have := h u v hρ; rw [hu] at this; cases this

private theorem Extends.toFun_eq_none {σ ρ : PartialGraphMatching m} (h : σ.Extends ρ)
    {u : Fin m} (hu : σ.toFun u = none) : ρ.toFun u = none :=
  mem_free_iff.mp (h.free_subset (mem_free_iff.mpr hu))

private theorem Extends.toFun_eq_none_of_ne {π ρ : PartialGraphMatching m} (hExt : π.Extends ρ)
    {u v : Fin m} (hπ : π.toFun u = some v) (hρ : ρ.toFun u ≠ some v) : ρ.toFun u = none := by
  cases h : ρ.toFun u with
  | none => rfl
  | some w => exact absurd (Option.some.inj ((hExt u w h).symm.trans hπ) ▸ h) hρ

theorem Extends.freePairs_le {σ ρ : PartialGraphMatching (2 * n + 1)} (h : σ.Extends ρ) :
    σ.freePairs ≤ ρ.freePairs := by
  have := Finset.card_le_card h.edges_subset
  dsimp only [freePairs, size] at *
  omega

theorem Extends.eraseEdge_of_none {σ ρ : PartialGraphMatching m} (h : σ.Extends ρ) {u : Fin m}
    (hu : ρ.toFun u = none) : (σ.eraseEdge u).Extends ρ := by
  intro w z hw
  cases hσu : σ.toFun u with
  | none => rw [eraseEdge_toFun_of_none σ hσu]; exact h w z hw
  | some v =>
    have hwu : w ≠ u := fun hEq => by subst hEq; rw [hu] at hw; cases hw
    have hwv : w ≠ v := fun hEq => by
      have h1 : σ.toFun v = some z := hEq ▸ h w z hw
      have h2 : z = u := Option.some.inj (h1.symm.trans (σ.symm hσu))
      subst h2
      have hContra := ρ.symm hw
      rw [hu] at hContra
      cases hContra
    rw [eraseEdge_toFun_ne σ hσu hwu hwv]
    exact h w z hw

theorem Extends.of_insertEdge_eq {σ ρ : PartialGraphMatching m} (h : σ.Extends ρ) {u v : Fin m}
    (huv : u ≠ v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) (hσ : σ.toFun u = some v) :
    σ.Extends (ρ.insertEdge u v huv hu hv) := by
  intro w z hw
  by_cases hwu : w = u
  · subst hwu; rw [insertEdge_toFun_left] at hw; injection hw with hEq; subst hEq; exact hσ
  · by_cases hwv : w = v
    · subst hwv
      rw [insertEdge_toFun_right] at hw
      injection hw with hEq
      subst hEq
      exact σ.symm hσ
    · rw [insertEdge_toFun_ne ρ huv hu hv hwu hwv] at hw; exact h w z hw

theorem Extends.insertEdge_mono {σ ρ : PartialGraphMatching m} (h : σ.Extends ρ) {u v : Fin m}
    (huv : u ≠ v) (huσ : σ.toFun u = none) (hvσ : σ.toFun v = none)
    (huρ : ρ.toFun u = none) (hvρ : ρ.toFun v = none) :
    (σ.insertEdge u v huv huσ hvσ).Extends (ρ.insertEdge u v huv huρ hvρ) :=
  (extends_insertEdge huv huσ hvσ |>.trans h).of_insertEdge_eq huv huρ hvρ
    (insertEdge_toFun_left σ huv huσ hvσ)

/-- Pairwise consistency of two partial graph matchings: no vertex is matched to two different
partners. -/
@[expose] def Consistent (ρ π : PartialGraphMatching m) : Prop :=
  ∀ u v w, ρ.toFun u = some v → π.toFun u = some w → v = w

instance (ρ π : PartialGraphMatching m) : Decidable (ρ.Consistent π) :=
  inferInstanceAs (Decidable (∀ u v w, ρ.toFun u = some v → π.toFun u = some w → v = w))

theorem Consistent.of_extends {τ ρ π : PartialGraphMatching m}
    (h1 : τ.Extends ρ) (h2 : τ.Extends π) : ρ.Consistent π := fun u v w hρ hπ =>
  Option.some.inj ((h1 u v hρ).symm.trans (h2 u w hπ))

theorem Consistent.symm {ρ π : PartialGraphMatching m} (h : ρ.Consistent π) : π.Consistent ρ :=
  fun u v w hπ hρ => (h u w v hρ hπ).symm

private theorem Consistent.toFun_partner_none {ρ π : PartialGraphMatching m}
    (hcons : ρ.Consistent π) {u v : Fin m} (hπ : π.toFun u = some v) (hu : ρ.toFun u = none) :
    ρ.toFun v = none := by
  cases h : ρ.toFun v with
  | none => rfl
  | some w =>
    have hContra := ρ.symm (hcons v w u h (π.symm hπ) ▸ h)
    rw [hu] at hContra
    cases hContra

/-- Relative matching `π \ ρ`: keeps edges of `π` whose endpoints are both unmatched in `ρ`. -/
@[expose] def diffMatching (π ρ : PartialGraphMatching m) : PartialGraphMatching m where
  toFun := fun u =>
    match π.toFun u with
    | some v => if ρ.toFun u = none ∧ ρ.toFun v = none then some v else none
    | none => none
  ne_self := fun {u v} h => by
    cases hπ : π.toFun u with
    | none => rw [hπ] at h; dsimp only at h; cases h
    | some w =>
      rw [hπ] at h; dsimp only at h
      split_ifs at h
      injection h with hv; subst hv; exact π.ne_self hπ
  symm := fun {u v} h => by
    cases hπ : π.toFun u with
    | none => rw [hπ] at h; dsimp only at h; cases h
    | some w =>
      rw [hπ] at h; dsimp only at h ⊢
      split_ifs at h with hfree
      injection h with hv; subst hv
      rw [π.symm hπ]
      simp [hfree.1, hfree.2]

private theorem diffMatching_toFun_eq_some_iff {π ρ : PartialGraphMatching m} {u v : Fin m} :
    (diffMatching π ρ).toFun u = some v ↔
      π.toFun u = some v ∧ ρ.toFun u = none ∧ ρ.toFun v = none := by
  dsimp only [diffMatching]
  cases hπ : π.toFun u with
  | none => simp
  | some w =>
    dsimp only
    split_ifs with hfree
    · exact ⟨fun h => ⟨h, Option.some.inj h ▸ hfree⟩, fun ⟨h, _⟩ => h⟩
    · exact ⟨(fun h => by cases h),
        fun ⟨h, h1, h2⟩ => absurd ⟨h1, (Option.some.inj h).symm ▸ h2⟩ hfree⟩

theorem size_diffMatching_le {k : ℕ} {π ρ : PartialGraphMatching m}
    (hExt : π.Extends ρ) (hsz : π.size ≤ ρ.size + k) : (diffMatching π ρ).size ≤ k := by
  have hedg : (diffMatching π ρ).edges = π.edges \ ρ.edges := by
    ext e
    simp only [mem_edges_iff, mem_sdiff, diffMatching_toFun_eq_some_iff]
    refine ⟨fun ⟨hπ, hu, _⟩ => ⟨hπ, fun hρ => by rw [hu] at hρ; cases hρ⟩, fun ⟨hπ, hρ⟩ => ?_⟩
    have hu : ρ.toFun e.val.1 = none := hExt.toFun_eq_none_of_ne hπ hρ
    exact ⟨hπ, hu, (Consistent.of_extends hExt (.refl π)).toFun_partner_none hπ hu⟩
  rw [size, hedg, Finset.card_sdiff, Finset.inter_eq_left.mpr hExt.edges_subset]
  unfold size at hsz
  omega

theorem extends_of_extends_diffMatching {σ π ρ : PartialGraphMatching m}
    (hσρ : σ.Extends ρ) (hπρ : π.Extends ρ) (hδ : σ.Extends (diffMatching π ρ)) :
    σ.Extends π := by
  intro u v hπ
  cases hρu : ρ.toFun u with
  | some w => exact hσρ u v (Option.some.inj ((hπρ u w hρu).symm.trans hπ) ▸ hρu)
  | none =>
    exact hδ u v (diffMatching_toFun_eq_some_iff.mpr
      ⟨hπ, hρu, (Consistent.of_extends hπρ (.refl π)).toFun_partner_none hπ hρu⟩)

theorem extends_diffMatching_of_extends {σ π ρ : PartialGraphMatching m} (hσπ : σ.Extends π) :
    σ.Extends (diffMatching π ρ) := fun _ _ hδ =>
  hσπ _ _ (diffMatching_toFun_eq_some_iff.mp hδ).1

/-! ### Extension counting for `Count₂(2n + 1)` -/

/-- Extensions of `ρ` on `2 * n + 1` vertices leaving `ℓ` free pairs (`2 * ℓ + 1` free vertices). -/
@[expose] def extensions (ρ : PartialGraphMatching (2 * n + 1)) (ℓ : ℕ) :
    Finset (PartialGraphMatching (2 * n + 1)) :=
  Finset.univ.filter fun τ => τ.Extends ρ ∧ τ.freePairs = ℓ

theorem mem_extensions_iff {ρ τ : PartialGraphMatching (2 * n + 1)} {ℓ : ℕ} :
    τ ∈ ρ.extensions ℓ ↔ τ.Extends ρ ∧ τ.freePairs = ℓ := by
  simp only [extensions, mem_filter, mem_univ, true_and]

private theorem card_free_edges (S : Finset (Fin m)) :
    2 * (Finset.univ.filter fun e : CountEdge m => e.val.1 ∈ S ∧ e.val.2 ∈ S).card =
      S.card * (S.card - 1) := by
  set E := Finset.univ.filter fun e : CountEdge m => e.val.1 ∈ S ∧ e.val.2 ∈ S
  set P := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hP : P.card = S.card * (S.card - 1) := by
    have hdiag : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h
          ((mem_filter.mp hp₁).2.symm.trans (h.trans (mem_filter.mp hp₂).2)))
        (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
    have htot := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
      (p := fun p : Fin m × Fin m => p.1 = p.2)
    rw [Finset.card_product, hdiag] at htot
    have hmul : S.card * (S.card - 1) + S.card = S.card * S.card := by
      cases S.card with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hPeq : P = (S ×ˢ S).filter fun p => ¬p.1 = p.2 := rfl
    rw [hPeq]; omega
  rw [← hP]
  have hbij : (E ×ˢ (Finset.univ : Finset Bool)).card = P.card := by
    refine Finset.card_bij
      (fun (q : CountEdge m × Bool) _ => if q.2 then (q.1.val.1, q.1.val.2) else (q.1.val.2,
          q.1.val.1))
      ?_ ?_ ?_
    · rintro ⟨e, b⟩ hq
      have he := (mem_filter.mp (mem_product.mp hq).1).2
      cases b <;> simp [P, he.1, he.2, e.property.ne, e.property.ne.symm]
    · rintro ⟨e₁, b₁⟩ _ ⟨e₂, b₂⟩ _ hEq
      cases b₁ <;> cases b₂ <;> dsimp only at hEq
      · injection hEq with ha hb
        exact Prod.ext (Subtype.ext (Prod.ext hb ha)) rfl
      · injection hEq with ha hb
        exact absurd (ha ▸ hb ▸ e₂.property) (not_lt.mpr e₁.property.le)
      · injection hEq with ha hb
        exact absurd (ha ▸ hb ▸ e₂.property) (not_lt.mpr e₁.property.le)
      · injection hEq with ha hb
        exact Prod.ext (Subtype.ext (Prod.ext ha hb)) rfl
    · rintro ⟨u, v⟩ hp
      obtain ⟨huvS, huv⟩ := mem_filter.mp hp
      obtain ⟨huS, hvS⟩ := mem_product.mp huvS
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(⟨(u, v), hlt⟩, true),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, huS, hvS⟩, mem_univ _⟩, rfl⟩
      · refine ⟨(⟨(v, u), hgt⟩, false),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvS, huS⟩, mem_univ _⟩, rfl⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hbij
  exact hbij

/-- **Exact one-step extension counting identity for `Count₂(2n + 1)`**: if `ρ` has
`r = ρ.freePairs` free pairs and `1 ≤ ℓ ≤ r`, then
`#(extensions ρ (ℓ - 1)) * (r - ℓ + 1) = #(extensions ρ ℓ) * (ℓ * (2 * ℓ + 1))`. -/
theorem card_extensions_sub_one_mul {ρ : PartialGraphMatching (2 * n + 1)} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ ρ.freePairs) :
    (ρ.extensions (ℓ - 1)).card * (ρ.freePairs - ℓ + 1) =
      (ρ.extensions ℓ).card * (ℓ * (2 * ℓ + 1)) := by
  set lhsSet := (ρ.extensions (ℓ - 1)).sigma fun τ' => τ'.edges \ ρ.edges
  set rhsSet := (ρ.extensions ℓ).sigma fun τ =>
    Finset.univ.filter fun e : CountEdge (2 * n + 1) => e.val.1 ∈ τ.free ∧ e.val.2 ∈ τ.free
  have hlhs : lhsSet.card = (ρ.extensions (ℓ - 1)).card * (ρ.freePairs - ℓ + 1) := by
    rw [Finset.card_sigma]
    have hcongr : ∑ τ' ∈ ρ.extensions (ℓ - 1), (τ'.edges \ ρ.edges).card =
        ∑ _τ' ∈ ρ.extensions (ℓ - 1), (ρ.freePairs - ℓ + 1) := by
      refine Finset.sum_congr rfl fun τ' hτ' => ?_
      obtain ⟨hExt, hfp⟩ := mem_extensions_iff.mp hτ'
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hExt.edges_subset]
      have h1' := τ'.freePairs_add_size
      have h2' := ρ.freePairs_add_size
      dsimp only [size] at h1' h2'
      omega
    rw [hcongr, Finset.sum_const_nat (fun _ _ => rfl)]
  have hrhs : rhsSet.card = (ρ.extensions ℓ).card * (ℓ * (2 * ℓ + 1)) := by
    rw [Finset.card_sigma]
    have hcongr : ∑ τ ∈ ρ.extensions ℓ,
        (Finset.univ.filter fun e : CountEdge (2 * n + 1) =>
            e.val.1 ∈ τ.free ∧ e.val.2 ∈ τ.free).card =
        ∑ _τ ∈ ρ.extensions ℓ, (ℓ * (2 * ℓ + 1)) := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hfp := (mem_extensions_iff.mp hτ).2
      have hcard := card_free_edges τ.free
      rw [τ.card_free_eq_two_mul_freePairs_add_one, hfp] at hcard
      have hmul : (2 * ℓ + 1) * (2 * ℓ + 1 - 1) = 2 * (ℓ * (2 * ℓ + 1)) := by
        have : 2 * ℓ + 1 - 1 = 2 * ℓ := by omega
        rw [this]; ring
      omega
    rw [hcongr, Finset.sum_const_nat (fun _ _ => rfl)]
  rw [← hlhs, ← hrhs]
  symm
  refine Finset.card_bij
    (fun p hp =>
      let τ := p.1; let e := p.2
      have hfe := (mem_filter.mp (mem_sigma.mp hp).2).2
      ⟨τ.insertEdge e.val.1 e.val.2 e.property.ne (mem_free_iff.mp hfe.1) (mem_free_iff.mp hfe.2),
          e⟩)
    ?_ ?_ ?_
  · rintro ⟨τ, e⟩ hp
    obtain ⟨hτ, he⟩ := mem_sigma.mp hp
    obtain ⟨hExt, hfp⟩ := mem_extensions_iff.mp hτ
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    have hu' := mem_free_iff.mp hu
    have hv' := mem_free_iff.mp hv
    refine mem_sigma.mpr
      ⟨mem_extensions_iff.mpr ⟨(extends_insertEdge e.property.ne hu' hv').trans hExt, ?_⟩,
        mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [freePairs_insertEdge, hfp]
    · rw [edges_insertEdge, countEdgeOfNe_edge]; exact mem_insert_self ..
    · intro hρe
      have := hExt _ _ (mem_edges_iff.mp hρe)
      rw [hu'] at this; cases this
  · rintro ⟨τ₁, e₁⟩ hp₁ ⟨τ₂, e₂⟩ hp₂ hEq
    simp only [Sigma.mk.injEq] at hEq
    obtain ⟨hτEq, heEq⟩ := hEq
    have heEq' : e₁ = e₂ := eq_of_heq heEq
    subst heEq'
    have h1' := (mem_filter.mp (mem_sigma.mp hp₁).2).2
    have h2' := (mem_filter.mp (mem_sigma.mp hp₂).2).2
    have hEr := congrArg (fun σ => σ.eraseEdge e₁.val.1) hτEq
    rw [eraseEdge_insertEdge, eraseEdge_insertEdge] at hEr
    subst hEr; rfl
  · rintro ⟨τ', e⟩ hp'
    obtain ⟨hτ', he⟩ := mem_sigma.mp hp'
    obtain ⟨hExt, hfp⟩ := mem_extensions_iff.mp hτ'
    obtain ⟨heτ', heρ⟩ := mem_sdiff.mp he
    have heFun : τ'.toFun e.val.1 = some e.val.2 := mem_edges_iff.mp heτ'
    have hρu : ρ.toFun e.val.1 = none :=
      hExt.toFun_eq_none_of_ne heFun (fun h => heρ (mem_edges_iff.mpr h))
    have hfpE : (τ'.eraseEdge e.val.1).freePairs = ℓ := by
      have hins := insertEdge_eraseEdge τ' heFun
      have hsz : τ'.size = (τ'.eraseEdge e.val.1).size + 1 := by
        conv_lhs => rw [← hins]
        exact size_insertEdge _ _ _ _
      have h1' := τ'.freePairs_add_size
      have h2' := (τ'.eraseEdge e.val.1).freePairs_add_size
      rw [hfp, hsz] at h1'
      omega
    refine ⟨⟨τ'.eraseEdge e.val.1, e⟩, mem_sigma.mpr ⟨mem_extensions_iff.mpr
      ⟨hExt.eraseEdge_of_none hρu, hfpE⟩, mem_filter.mpr ⟨mem_univ _,
        mem_free_iff.mpr (eraseEdge_toFun_self τ' e.val.1),
        mem_free_iff.mpr (eraseEdge_toFun_partner τ' heFun)⟩⟩, ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    exact insertEdge_eraseEdge τ' heFun

/-- `s`-step extension ratio bound for `Count₂(2n + 1)`. -/
theorem card_extensions_sub_mul_pow_le {ρ : PartialGraphMatching (2 * n + 1)} {ℓ s : ℕ}
    (hs : s ≤ ℓ) (hℓ : ℓ ≤ ρ.freePairs) :
    (ρ.extensions (ℓ - s)).card * (ρ.freePairs - ℓ + 1) ^ s ≤
      (ρ.extensions ℓ).card * (ℓ * (2 * ℓ + 1)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := card_extensions_sub_one_mul (ρ := ρ) (ℓ := ℓ - s) (by omega) (by omega)
    have hsub : ℓ - s - 1 = ℓ - (s + 1) := by omega
    rw [hsub] at hstep
    have h1 : ρ.freePairs - ℓ + 1 ≤ ρ.freePairs - (ℓ - s) + 1 := by omega
    have h2 : (ℓ - s) * (2 * (ℓ - s) + 1) ≤ ℓ * (2 * ℓ + 1) :=
      Nat.mul_le_mul (Nat.sub_le ℓ s) (by omega)
    calc (ρ.extensions (ℓ - (s + 1))).card * (ρ.freePairs - ℓ + 1) ^ (s + 1)
        = (ρ.extensions (ℓ - (s + 1))).card * (ρ.freePairs - ℓ + 1) *
            (ρ.freePairs - ℓ + 1) ^ s := by rw [pow_succ']; ring
      _ ≤ (ρ.extensions (ℓ - (s + 1))).card * (ρ.freePairs - (ℓ - s) + 1) *
            (ρ.freePairs - ℓ + 1) ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = (ρ.extensions (ℓ - s)).card * ((ℓ - s) * (2 * (ℓ - s) + 1)) *
            (ρ.freePairs - ℓ + 1) ^ s := by rw [hstep]
      _ = (ρ.extensions (ℓ - s)).card * (ρ.freePairs - ℓ + 1) ^ s *
            ((ℓ - s) * (2 * (ℓ - s) + 1)) := by ring
      _ ≤ (ρ.extensions ℓ).card * (ℓ * (2 * ℓ + 1)) ^ s * (ℓ * (2 * ℓ + 1)) :=
          Nat.mul_le_mul (ih (by omega)) h2
      _ = (ρ.extensions ℓ).card * (ℓ * (2 * ℓ + 1)) ^ (s + 1) := by rw [pow_succ]; ring

private theorem exists_free_ne (ρ : PartialGraphMatching (2 * n + 1))
    (hfp : 1 ≤ ρ.freePairs) (v : Fin (2 * n + 1)) :
    ∃ u, v ≠ u ∧ ρ.toFun u = none := by
  have hcard : 3 ≤ ρ.free.card := by
    have := ρ.card_free_eq_two_mul_freePairs_add_one
    omega
  have hpos : 0 < (ρ.free.erase v).card :=
    Nat.lt_of_lt_of_le (by omega) (Finset.pred_card_le_card_erase (s := ρ.free) (a := v))
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_erase.mp hu).1.symm, mem_free_iff.mp (Finset.mem_erase.mp hu).2⟩

/-- Nonemptiness of `ρ.extensions ℓ` whenever `ℓ ≤ ρ.freePairs`. -/
theorem extensions_nonempty (ρ : PartialGraphMatching (2 * n + 1)) {ℓ : ℕ}
    (hℓ : ℓ ≤ ρ.freePairs) : (ρ.extensions ℓ).Nonempty := by
  induction hd : ρ.freePairs - ℓ generalizing ρ with
  | zero => exact ⟨ρ, mem_extensions_iff.mpr ⟨.refl ρ, by omega⟩⟩
  | succ k ih =>
    have hpos : 0 < ρ.free.card := by
      have := ρ.card_free_eq_two_mul_freePairs_add_one
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨v, huv, hv'⟩ := ρ.exists_free_ne (by omega) u
    let ρ' := ρ.insertEdge u v huv (mem_free_iff.mp hu) hv'
    have hfp' : ρ'.freePairs = ρ.freePairs - 1 := freePairs_insertEdge ..
    obtain ⟨τ, hτ⟩ := ih ρ' (by omega) (by omega)
    obtain ⟨hExt, hfpτ⟩ := mem_extensions_iff.mp hτ
    exact ⟨τ, mem_extensions_iff.mpr
      ⟨hExt.trans (extends_insertEdge huv (mem_free_iff.mp hu) hv'), hfpτ⟩⟩

end PartialGraphMatching

/-! ### Part 2: Graph-matching decision trees (`GraphMatchingTree`) -/

/-- A vertex-querying matching decision tree on `Fin m`: internal nodes query the matched partner
of vertex `v`. -/
inductive GraphMatchingTree (m : ℕ) where
  /-- Leaf carrying a Boolean truth value. -/
  | leaf (b : Bool)
  | /-- Query vertex `v`, branching on all possible partners `u : Fin m`. -/
    queryVertex (v : Fin m) (branch : Fin m → GraphMatchingTree m)

namespace GraphMatchingTree

variable {m n : ℕ}

/-- Height (maximum query depth) of a graph-matching decision tree. -/
@[expose] def height : GraphMatchingTree m → ℕ
  | .leaf _ => 0
  | .queryVertex _ f => 1 + Finset.univ.sup fun u => (f u).height

@[simp] theorem height_leaf (b : Bool) : (leaf b : GraphMatchingTree m).height = 0 := rfl

private theorem height_branch_le {v : Fin m} {f : Fin m → GraphMatchingTree m} (u : Fin m) :
    (f u).height + 1 ≤ (queryVertex v f).height := by
  rw [height, Nat.add_comm ((f u).height) 1]
  exact Nat.add_le_add_left (Finset.le_sup (f := fun k => (f k).height) (mem_univ u)) 1

/-- Negate every leaf value of a graph-matching decision tree. -/
@[expose] def neg : GraphMatchingTree m → GraphMatchingTree m
  | .leaf b => .leaf (!b)
  | .queryVertex v f => .queryVertex v fun u => (f u).neg

@[simp] theorem height_neg (T : GraphMatchingTree m) : T.neg.height = T.height := by
  induction T with
  | leaf _ => rfl
  | queryVertex _ f ih =>
    simp only [neg, height]
    congr 1
    exact Finset.sup_congr rfl fun u _ => ih u

@[simp] theorem neg_neg (T : GraphMatchingTree m) : T.neg.neg = T := by
  induction T with
  | leaf b => simp [neg]
  | queryVertex v f ih => simp [neg, funext ih]

/-- All leaves `(π, b)` reached by evaluating `T` starting from partial graph matching `ρ`. -/
@[expose] def leaves (ρ : PartialGraphMatching m) :
    GraphMatchingTree m → List (PartialGraphMatching m × Bool)
  | .leaf b => [(ρ, b)]
  | .queryVertex v f =>
    match hv : ρ.toFun v with
    | some u => leaves ρ (f u)
    | none =>
      (List.finRange m).flatMap fun u =>
        if h : v ≠ u ∧ ρ.toFun u = none then
          leaves (ρ.insertEdge v u h.1 hv h.2) (f u)
        else []

@[simp] theorem leaves_leaf (ρ : PartialGraphMatching m) (b : Bool) :
    leaves ρ (.leaf b) = [(ρ, b)] := rfl

theorem leaves_queryVertex_matched {ρ : PartialGraphMatching m} {v u : Fin m}
    {f : Fin m → GraphMatchingTree m} (h : ρ.toFun v = some u) :
    leaves ρ (.queryVertex v f) = leaves ρ (f u) := by
  conv_lhs => rw [leaves]
  split
  · rename_i u' hu'; rw [h] at hu'; injection hu' with hEq; subst hEq; rfl
  · rename_i hnone; rw [h] at hnone; cases hnone

theorem leaves_queryVertex_free {ρ : PartialGraphMatching m} {v : Fin m}
    {f : Fin m → GraphMatchingTree m} (hv : ρ.toFun v = none) :
    leaves ρ (.queryVertex v f) =
      (List.finRange m).flatMap fun u =>
        if h : v ≠ u ∧ ρ.toFun u = none then
          leaves (ρ.insertEdge v u h.1 hv h.2) (f u)
        else [] := by
  conv_lhs => rw [leaves]
  split
  · rename_i u hu; rw [hv] at hu; cases hu
  · rfl

private theorem mem_leaves_queryVertex_free_iff {ρ π : PartialGraphMatching m} {v : Fin m}
    {f : Fin m → GraphMatchingTree m} {b : Bool} (hv : ρ.toFun v = none) :
    (π, b) ∈ leaves ρ (.queryVertex v f) ↔
      ∃ u, ∃ h : v ≠ u ∧ ρ.toFun u = none,
        (π, b) ∈ leaves (ρ.insertEdge v u h.1 hv h.2) (f u) := by
  rw [leaves_queryVertex_free hv, List.mem_flatMap]
  constructor
  · rintro ⟨u, -, hu⟩
    split_ifs at hu with h
    · exact ⟨u, h, hu⟩
    · cases hu
  · rintro ⟨u, h, hu⟩
    exact ⟨u, List.mem_finRange u, by simp [h, hu]⟩

theorem leaves_neg (ρ : PartialGraphMatching m) (T : GraphMatchingTree m) :
    leaves ρ T.neg = (leaves ρ T).map fun p => (p.1, !p.2) := by
  induction T generalizing ρ with
  | leaf b => rfl
  | queryVertex v f ih =>
    cases hv : ρ.toFun v with
    | some u => rw [neg, leaves_queryVertex_matched hv, leaves_queryVertex_matched hv, ih u]
    | none =>
      rw [neg, leaves_queryVertex_free hv, leaves_queryVertex_free hv, List.map_flatMap]
      refine List.flatMap_congr fun u _ => ?_
      split_ifs with h
      · exact ih u _
      · rfl

/-- Every leaf `(π, b)` of `T` above `ρ` extends `ρ` by at most `T.height` matched edges. -/
theorem extends_and_size_le_of_mem_leaves {ρ π : PartialGraphMatching m} {T : GraphMatchingTree m}
    {b : Bool} (hmem : (π, b) ∈ leaves ρ T) :
    π.Extends ρ ∧ π.size ≤ ρ.size + T.height := by
  induction T generalizing ρ with
  | leaf b' =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, -⟩ := hmem
    exact ⟨.refl π, Nat.le_add_right _ _⟩
  | queryVertex v f ih =>
    cases hv : ρ.toFun v with
    | some u =>
      obtain ⟨hext, hsz⟩ := ih u (leaves_queryVertex_matched hv ▸ hmem)
      have hfu := height_branch_le (v := v) (f := f) u
      exact ⟨hext, by omega⟩
    | none =>
      obtain ⟨u, h, humem⟩ := (mem_leaves_queryVertex_free_iff hv).mp hmem
      obtain ⟨hext, hsz⟩ := ih u humem
      have hfu := height_branch_le (v := v) (f := f) u
      rw [PartialGraphMatching.size_insertEdge ρ h.1 hv h.2] at hsz
      exact ⟨hext.trans (PartialGraphMatching.extends_insertEdge h.1 hv h.2), by omega⟩

/-- Monotonicity of leaves under restriction. -/
theorem exists_mem_leaves_of_mem_leaves_of_extends {ρ σ π : PartialGraphMatching m}
    {T : GraphMatchingTree m} {b : Bool} (hσρ : σ.Extends ρ) (hmem : (π, b) ∈ leaves σ T) :
    ∃ π₀, (π₀, b) ∈ leaves ρ T ∧ π.Extends π₀ := by
  induction T generalizing ρ σ with
  | leaf b' =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem ⊢
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨ρ, ⟨rfl, rfl⟩, hσρ⟩
  | queryVertex v f ih =>
    cases hρv : ρ.toFun v with
    | some u =>
      rw [leaves_queryVertex_matched (hσρ v u hρv)] at hmem
      rw [leaves_queryVertex_matched hρv]
      exact ih u hσρ hmem
    | none =>
      cases hσv : σ.toFun v with
      | some u =>
        rw [leaves_queryVertex_matched hσv] at hmem
        have hvu : v ≠ u := (σ.ne_self hσv).symm
        have hρu : ρ.toFun u = none :=
          (PartialGraphMatching.Consistent.of_extends hσρ (.refl σ)).toFun_partner_none hσv hρv
        obtain ⟨π₀, hπ₀, hext⟩ := ih u (hσρ.of_insertEdge_eq hvu hρv hρu hσv) hmem
        exact ⟨π₀, (mem_leaves_queryVertex_free_iff hρv).mpr ⟨u, ⟨hvu, hρu⟩, hπ₀⟩, hext⟩
      | none =>
        obtain ⟨u, hσu, humem⟩ := (mem_leaves_queryVertex_free_iff hσv).mp hmem
        have hρu : ρ.toFun u = none := hσρ.toFun_eq_none hσu.2
        obtain ⟨π₀, hπ₀, hext⟩ := ih u (hσρ.insertEdge_mono hσu.1 hσv hσu.2 hρv hρu) humem
        exact ⟨π₀, (mem_leaves_queryVertex_free_iff hρv).mpr ⟨u, ⟨hσu.1, hρu⟩, hπ₀⟩, hext⟩

/-- Determinism of `GraphMatchingTree` below any leaf. -/
theorem leaves_of_extends_mem_leaves {ρ π τ : PartialGraphMatching m} {T : GraphMatchingTree m}
    {b : Bool} (hmem : (π, b) ∈ leaves ρ T) (hτπ : τ.Extends π) :
    leaves τ T = [(τ, b)] := by
  induction T generalizing ρ with
  | leaf b' =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem ⊢
    exact congrArg (fun x => [(τ, x)]) hmem.2.symm
  | queryVertex v f ih =>
    cases hρv : ρ.toFun v with
    | some u =>
      rw [leaves_queryVertex_matched hρv] at hmem
      have hπρ := (extends_and_size_le_of_mem_leaves hmem).1
      rw [leaves_queryVertex_matched (hτπ v u (hπρ v u hρv))]
      exact ih u hmem
    | none =>
      obtain ⟨u, h, humem⟩ := (mem_leaves_queryVertex_free_iff hρv).mp hmem
      have hπext := (extends_and_size_le_of_mem_leaves humem).1
      have hτv : τ.toFun v = some u :=
        hτπ v u (hπext v u (PartialGraphMatching.insertEdge_toFun_left ρ h.1 hρv h.2))
      rw [leaves_queryVertex_matched hτv]
      exact ih u humem

/-- Nonemptiness of leaves on `2 * n + 1` vertices whenever `T.height ≤ ρ.freePairs`. -/
theorem exists_mem_leaves_of_height_le {ρ : PartialGraphMatching (2 * n + 1)}
    {T : GraphMatchingTree (2 * n + 1)} (hh : T.height ≤ ρ.freePairs) :
    ∃ π b, (π, b) ∈ leaves ρ T := by
  induction T generalizing ρ with
  | leaf b => exact ⟨ρ, b, by simp⟩
  | queryVertex v f ih =>
    cases hv : ρ.toFun v with
    | some u =>
      rw [leaves_queryVertex_matched hv]
      have hfu := height_branch_le (v := v) (f := f) u
      exact ih u (by omega)
    | none =>
      have hfp : 1 ≤ ρ.freePairs := by rw [height] at hh; omega
      obtain ⟨u, hvu, hu'⟩ := ρ.exists_free_ne hfp v
      have hfu : (f u).height ≤ (ρ.insertEdge v u hvu hv hu').freePairs := by
        rw [PartialGraphMatching.freePairs_insertEdge]
        have := height_branch_le (v := v) (f := f) u
        omega
      obtain ⟨π, b, hmem⟩ := ih u hfu
      exact ⟨π, b, (mem_leaves_queryVertex_free_iff hv).mpr ⟨u, ⟨hvu, hu'⟩, hmem⟩⟩

/-- Abstract matching-tree system interface supporting `k`-evaluations. -/
private structure TreeSystem (R T : Type*) where
  extendsRel : R → R → Prop
  extends_refl : ∀ ρ, extendsRel ρ ρ
  extends_trans : ∀ {a b c}, extendsRel a b → extendsRel b c → extendsRel a c
  freeCount : R → ℕ
  height : T → ℕ
  neg : T → T
  leaf : Bool → T
  leaves : R → T → List (R × Bool)
  height_leaf : ∀ b, height (leaf b) = 0
  height_neg : ∀ t, height (neg t) = height t
  neg_neg : ∀ t, neg (neg t) = t
  leaves_leaf : ∀ ρ b, leaves ρ (leaf b) = [(ρ, b)]
  leaves_neg : ∀ ρ t, leaves ρ (neg t) = (leaves ρ t).map fun p => (p.1, !p.2)
  extends_and_free_sub_le : ∀ {ρ π t b}, (π, b) ∈ leaves ρ t →
    extendsRel π ρ ∧ freeCount ρ - height t ≤ freeCount π
  exists_mem_leaves_of_height_le : ∀ {ρ t}, height t ≤ freeCount ρ →
    ∃ π b, (π, b) ∈ leaves ρ t
  leaves_of_extends_mem_leaves : ∀ {ρ π τ t b}, (π, b) ∈ leaves ρ t →
    extendsRel τ π → leaves τ t = [(τ, b)]
  exists_mem_leaves_of_mem_leaves_of_extends : ∀ {ρ σ π t b}, extendsRel σ ρ →
    (π, b) ∈ leaves σ t → ∃ π₀, (π₀, b) ∈ leaves ρ t ∧ extendsRel π π₀

private def TreeSystem.IsValid {R T : Type*} (S : TreeSystem R T) (ρ : R) (t : T) : Prop :=
  ∀ π b, (π, b) ∈ S.leaves ρ t → b = true

private theorem TreeSystem.IsValid.mono {R T : Type*} {S : TreeSystem R T} {ρ σ : R} {t : T}
    (hval : S.IsValid ρ t) (hσρ : S.extendsRel σ ρ) : S.IsValid σ t := fun _ b hmem =>
  let ⟨π₀, hπ₀, _⟩ := S.exists_mem_leaves_of_mem_leaves_of_extends hσρ hmem
  hval π₀ b hπ₀

private theorem TreeSystem.not_isValid_leaf_false {R T : Type*} (S : TreeSystem R T) (ρ : R) :
    ¬ S.IsValid ρ (S.leaf false) := fun h => by
  have h1 := h ρ false (by rw [S.leaves_leaf]; exact List.mem_cons_self ..)
  cases h1

/-- Concrete `TreeSystem` instance for `Count₂(2n + 1)`. -/
private def countTwoTreeSystem (n : ℕ) :
    TreeSystem (PartialGraphMatching (2 * n + 1)) (GraphMatchingTree (2 * n + 1)) where
  extendsRel := PartialGraphMatching.Extends
  extends_refl := PartialGraphMatching.Extends.refl
  extends_trans := PartialGraphMatching.Extends.trans
  freeCount := PartialGraphMatching.freePairs
  height := height
  neg := neg
  leaf := leaf
  leaves := leaves
  height_leaf := height_leaf
  height_neg := height_neg
  neg_neg := neg_neg
  leaves_leaf := leaves_leaf
  leaves_neg := leaves_neg
  extends_and_free_sub_le := fun {ρ π T b} hmem => by
    obtain ⟨hExt, hsz⟩ := extends_and_size_le_of_mem_leaves hmem
    have h1 := ρ.freePairs_add_size
    have h2 := π.freePairs_add_size
    exact ⟨hExt, by omega⟩
  exists_mem_leaves_of_height_le := exists_mem_leaves_of_height_le
  leaves_of_extends_mem_leaves := leaves_of_extends_mem_leaves
  exists_mem_leaves_of_mem_leaves_of_extends := exists_mem_leaves_of_mem_leaves_of_extends

end GraphMatchingTree

/-! ### Part 3: Ajtai / BIKPP `Count₂` Switching Lemma -/

section Switching

variable {n : ℕ}

/-- Canonical duplicate-free list of matched edges of `π`. -/
private def edgesOf (π : PartialGraphMatching (2 * n + 1)) : List (CountEdge (2 * n + 1)) :=
  (List.finRange (2 * n + 1)).flatMap fun u =>
    (List.finRange (2 * n + 1)).filterMap fun v =>
      if h : u < v ∧ π.toFun u = some v then some ⟨(u, v), h.1⟩ else none

private theorem mem_edgesOf_iff {π : PartialGraphMatching (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} : e ∈ edgesOf π ↔ π.toFun e.val.1 = some e.val.2 := by
  simp only [edgesOf, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, hv⟩
    split_ifs at hv with h
    injection hv with he; subst he; exact h.2
  · intro he
    refine ⟨e.val.1, e.val.2, ?_⟩
    have h : e.val.1 < e.val.2 ∧ π.toFun e.val.1 = some e.val.2 := ⟨e.property, he⟩
    simp [h]

private theorem nodup_edgesOf (π : PartialGraphMatching (2 * n + 1)) : (edgesOf π).Nodup := by
  have hsub : ∀ u : Fin (2 * n + 1),
      ((List.finRange (2 * n + 1)).filterMap fun v =>
        if h : u < v ∧ π.toFun u = some v then
          (some ⟨(u, v), h.1⟩ : Option (CountEdge (2 * n + 1)))
        else none).Nodup := by
    intro u
    refine List.Nodup.filterMap (fun v₁ v₂ e h₁ h₂ => ?_) (List.nodup_finRange _)
    split_ifs at h₁ with h1; swap; · simp at h₁
    split_ifs at h₂ with h2; swap; · simp at h₂
    simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
    exact congrArg (fun z : CountEdge (2 * n + 1) => z.val.2) (h₁.trans h₂.symm)
  rw [edgesOf, List.nodup_flatMap]
  refine ⟨fun u _ => hsub u, ?_⟩
  refine (List.nodup_finRange (2 * n + 1)).pairwise_of_forall_ne fun u₁ _ u₂ _ hne e h₁ h₂ => ?_
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at h₁ h₂
  obtain ⟨v₁, hv1⟩ := h₁; obtain ⟨v₂, hv2⟩ := h₂
  split_ifs at hv1 with h1'; split_ifs at hv2 with h2'
  injection hv1 with he1; injection hv2 with he2
  exact hne (congrArg (fun z : CountEdge (2 * n + 1) => z.val.1) (he1.trans he2.symm))

private theorem length_edgesOf (π : PartialGraphMatching (2 * n + 1)) :
    (edgesOf π).length = π.size := by
  rw [← List.toFinset_card_of_nodup (nodup_edgesOf π), PartialGraphMatching.size]
  congr 1; ext e
  simp only [List.mem_toFinset, mem_edgesOf_iff, PartialGraphMatching.mem_edges_iff]

/-- Edges of `π` whose first endpoint is unmatched in `ρ`. -/
private def unmatchedEdges (ρ π : PartialGraphMatching (2 * n + 1)) :
    List (CountEdge (2 * n + 1)) :=
  (edgesOf π).filter fun e => ρ.toFun e.val.1 == none

private theorem mem_unmatchedEdges_iff {ρ π : PartialGraphMatching (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} :
    e ∈ unmatchedEdges ρ π ↔ π.toFun e.val.1 = some e.val.2 ∧ ρ.toFun e.val.1 = none := by
  simp only [unmatchedEdges, List.mem_filter, mem_edgesOf_iff, beq_iff_eq]

private theorem unmatchedEdges_eq_nil_iff {ρ π : PartialGraphMatching (2 * n + 1)}
    (hcons : ρ.Consistent π) : unmatchedEdges ρ π = [] ↔ ρ.Extends π := by
  constructor
  · intro hnil u v hπ
    rcases lt_or_gt_of_ne (π.ne_self hπ).symm with hlt | hgt
    · cases hρ : ρ.toFun u with
      | none =>
        have hmem : (⟨(u, v), hlt⟩ : CountEdge (2 * n + 1)) ∈ unmatchedEdges ρ π :=
          mem_unmatchedEdges_iff.mpr ⟨hπ, hρ⟩
        rw [hnil] at hmem; cases hmem
      | some w => rw [hcons u w v hρ hπ]
    · cases hρ : ρ.toFun v with
      | none =>
        have hmem : (⟨(v, u), hgt⟩ : CountEdge (2 * n + 1)) ∈ unmatchedEdges ρ π :=
          mem_unmatchedEdges_iff.mpr ⟨π.symm hπ, hρ⟩
        rw [hnil] at hmem; cases hmem
      | some w =>
        have hw := hcons v w u hρ (π.symm hπ)
        exact ρ.symm (hw ▸ hρ)
  · intro hext
    rw [List.eq_nil_iff_forall_not_mem]
    intro e hmem
    obtain ⟨hπ, hρ⟩ := mem_unmatchedEdges_iff.mp hmem
    have := hext _ _ hπ
    rw [hρ] at this; cases this

/-- Erase the edges incident to every vertex in `ws`. -/
private def eraseVertices (ρ : PartialGraphMatching (2 * n + 1)) :
    List (Fin (2 * n + 1)) → PartialGraphMatching (2 * n + 1)
  | [] => ρ
  | w :: ws => (eraseVertices ρ ws).eraseEdge w

private theorem eraseVertices_toFun_of_mem {ρ : PartialGraphMatching (2 * n + 1)}
    {ws : List (Fin (2 * n + 1))} {k : Fin (2 * n + 1)} (hk : k ∈ ws) :
    (eraseVertices ρ ws).toFun k = none := by
  induction ws with
  | nil => cases hk
  | cons w ws ih =>
    rcases List.mem_cons.mp hk with rfl | htl
    · exact PartialGraphMatching.eraseEdge_toFun_self _ _
    · have hih := ih htl
      dsimp only [eraseVertices, PartialGraphMatching.eraseEdge]
      cases h : (eraseVertices ρ ws).toFun w with
      | none => exact hih
      | some v => dsimp only; split_ifs <;> [rfl; exact hih]

private theorem eraseVertices_toFun_of_none {ρ : PartialGraphMatching (2 * n + 1)}
    (ws : List (Fin (2 * n + 1))) {k : Fin (2 * n + 1)} (hk : ρ.toFun k = none) :
    (eraseVertices ρ ws).toFun k = none := by
  induction ws with
  | nil => exact hk
  | cons w ws ih =>
    dsimp only [eraseVertices, PartialGraphMatching.eraseEdge]
    cases h : (eraseVertices ρ ws).toFun w with
    | none => exact ih
    | some v => dsimp only; split_ifs <;> [rfl; exact ih]

private theorem eraseVertices_extends {σ ρ : PartialGraphMatching (2 * n + 1)}
    (h : σ.Extends ρ) {ws : List (Fin (2 * n + 1))} (hws : ∀ w ∈ ws, ρ.toFun w = none) :
    (eraseVertices σ ws).Extends ρ := by
  induction ws with
  | nil => exact h
  | cons w ws ih =>
    exact (ih fun x hx => hws x (List.mem_cons_of_mem _ hx)).eraseEdge_of_none
      (hws w List.mem_cons_self)

private theorem eraseVertices_eq_base {σ ρ : PartialGraphMatching (2 * n + 1)}
    (hExt : σ.Extends ρ) {ws : List (Fin (2 * n + 1))}
    (hfree : ∀ w ∈ ws, ρ.toFun w = none)
    (hdiff : ∀ k, σ.toFun k ≠ ρ.toFun k → k ∈ ws) :
    eraseVertices σ ws = ρ := by
  apply PartialGraphMatching.ext
  funext k
  by_cases hk : k ∈ ws
  · rw [eraseVertices_toFun_of_mem hk, hfree k hk]
  · have hEq : σ.toFun k = ρ.toFun k := by_contra fun hne => hk (hdiff k hne)
    cases hρk : ρ.toFun k with
    | none => exact eraseVertices_toFun_of_none ws (hEq.trans hρk)
    | some v => exact eraseVertices_extends hExt hfree k v hρk

/-- Batch-insert a list of edges into a partial graph matching (skipping any edge whose endpoints
are not both free). -/
private def insertAllEdges (ρ : PartialGraphMatching (2 * n + 1)) :
    List (CountEdge (2 * n + 1)) → PartialGraphMatching (2 * n + 1)
  | [] => ρ
  | e :: es =>
    let ρ' := insertAllEdges ρ es
    if h : ρ'.toFun e.val.1 = none ∧ ρ'.toFun e.val.2 = none then
      ρ'.insertEdge e.val.1 e.val.2 e.property.ne h.1 h.2
    else ρ'

/-- Pairwise vertex-disjoint list of edges whose endpoints are all free in `ρ`. -/
private structure FreshEdges (ρ : PartialGraphMatching (2 * n + 1))
    (es : List (CountEdge (2 * n + 1))) : Prop where
  freeLeft : ∀ e ∈ es, ρ.toFun e.val.1 = none
  freeRight : ∀ e ∈ es, ρ.toFun e.val.2 = none
  disjoint : es.Pairwise fun e₁ e₂ =>
    e₁.val.1 ≠ e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 ∧ e₁.val.2 ≠ e₂.val.1 ∧ e₁.val.2 ≠ e₂.val.2

private theorem FreshEdges.of_sublist {ρ : PartialGraphMatching (2 * n + 1)}
    {es₁ es₂ : List (CountEdge (2 * n + 1))} (h : FreshEdges ρ es₂) (hsub : es₁.Sublist es₂) :
    FreshEdges ρ es₁ where
  freeLeft := fun e he => h.freeLeft e (hsub.subset he)
  freeRight := fun e he => h.freeRight e (hsub.subset he)
  disjoint := h.disjoint.sublist hsub

private theorem FreshEdges.of_extends {ρ σ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} (h : FreshEdges σ es) (hExt : σ.Extends ρ) :
    FreshEdges ρ es where
  freeLeft := fun e he => hExt.toFun_eq_none (h.freeLeft e he)
  freeRight := fun e he => hExt.toFun_eq_none (h.freeRight e he)
  disjoint := h.disjoint

private theorem FreshEdges.ne_of_isSome {ρ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} (hf : FreshEdges ρ es) {w a : Fin (2 * n + 1)}
    (hw : ρ.toFun w = some a) : ∀ e ∈ es, w ≠ e.val.1 ∧ w ≠ e.val.2 := fun e he =>
  ⟨(fun h => by have h0 := hf.freeLeft e he; rw [← h, hw] at h0; cases h0),
   (fun h => by have h0 := hf.freeRight e he; rw [← h, hw] at h0; cases h0)⟩

private theorem FreshEdges.of_unmatchedEdges {ρ π : PartialGraphMatching (2 * n + 1)}
    (hcons : ρ.Consistent π) : FreshEdges ρ (unmatchedEdges ρ π) where
  freeLeft := fun _ he => (mem_unmatchedEdges_iff.mp he).2
  freeRight := fun _ he =>
    let ⟨hπ, hρ1⟩ := mem_unmatchedEdges_iff.mp he
    hcons.toFun_partner_none hπ hρ1
  disjoint := ((nodup_edgesOf π).filter _).pairwise_of_forall_ne fun _ he₁ _ he₂ hne =>
    PartialGraphMatching.edges_endpoints_disjoint
      (mem_unmatchedEdges_iff.mp he₁).1 (mem_unmatchedEdges_iff.mp he₂).1 hne

private theorem insertAllEdges_toFun_none {ρ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} {w : Fin (2 * n + 1)}
    (hwρ : ρ.toFun w = none) (hdisj : ∀ e ∈ es, w ≠ e.val.1 ∧ w ≠ e.val.2) :
    (insertAllEdges ρ es).toFun w = none := by
  induction es with
  | nil => exact hwρ
  | cons e es ih =>
    have hih := ih fun e' he' => hdisj e' (List.mem_cons_of_mem _ he')
    obtain ⟨hw1, hw2⟩ := hdisj e List.mem_cons_self
    unfold insertAllEdges
    dsimp only
    split_ifs with h
    · rw [PartialGraphMatching.insertEdge_toFun_ne _ _ _ _ hw1 hw2]; exact hih
    · exact hih

private theorem insertAllEdges_cons_free {ρ : PartialGraphMatching (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} {es : List (CountEdge (2 * n + 1))}
    (hf : FreshEdges ρ (e :: es)) :
    (insertAllEdges ρ es).toFun e.val.1 = none ∧ (insertAllEdges ρ es).toFun e.val.2 = none :=
  have hpair := (List.pairwise_cons.mp hf.disjoint).1
  ⟨insertAllEdges_toFun_none (hf.freeLeft e List.mem_cons_self) fun e' he' =>
      ⟨(hpair e' he').1, (hpair e' he').2.1⟩,
   insertAllEdges_toFun_none (hf.freeRight e List.mem_cons_self) fun e' he' =>
      ⟨(hpair e' he').2.2.1, (hpair e' he').2.2.2⟩⟩

private theorem insertAllEdges_cons_endpoint {ρ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} {a b v : Fin (2 * n + 1)} {e : CountEdge (2 * n + 1)}
    (haρ : ρ.toFun a = none) (hab : a ≠ b)
    (he : (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.2 = a ∧ e.val.1 = b))
    (hdisj : ∀ e' ∈ es, a ≠ e'.val.1 ∧ a ≠ e'.val.2) :
    (some b = some v) ↔
      ρ.toFun a = some v ∨
        ∃ e' ∈ e :: es, (e'.val.1 = a ∧ e'.val.2 = v) ∨ (e'.val.2 = a ∧ e'.val.1 = v) := by
  simp only [Option.some.injEq, haρ, reduceCtorEq, false_or, List.mem_cons, exists_eq_or_imp]
  have hnone : ¬ ∃ e' ∈ es, (e'.val.1 = a ∧ e'.val.2 = v) ∨ (e'.val.2 = a ∧ e'.val.1 = v) := by
    rintro ⟨e', he', ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact (hdisj e' he').1 h1.symm
    · exact (hdisj e' he').2 h1.symm
  simp only [hnone, or_false]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hab.symm]

private theorem insertAllEdges_toFun_eq_some_iff {ρ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} (hf : FreshEdges ρ es) {u v : Fin (2 * n + 1)} :
    (insertAllEdges ρ es).toFun u = some v ↔
      ρ.toFun u = some v ∨ ∃ e ∈ es, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.2 = u ∧ e.val.1 = v) := by
  induction es generalizing u v with
  | nil => simp [insertAllEdges]
  | cons e es ih =>
    have hf' : FreshEdges ρ es := hf.of_sublist (List.sublist_cons_self e es)
    have hpair := (List.pairwise_cons.mp hf.disjoint).1
    obtain ⟨he1, he2⟩ := insertAllEdges_cons_free hf
    rw [insertAllEdges]; simp only [he1, he2, and_self, ↓reduceDIte]
    by_cases hu1 : u = e.val.1
    · subst hu1
      rw [PartialGraphMatching.insertEdge_toFun_left]
      exact insertAllEdges_cons_endpoint (hf.freeLeft e List.mem_cons_self) e.property.ne
        (Or.inl ⟨rfl, rfl⟩) fun e' he' => ⟨(hpair e' he').1, (hpair e' he').2.1⟩
    · by_cases hu2 : u = e.val.2
      · subst hu2
        rw [PartialGraphMatching.insertEdge_toFun_right]
        exact insertAllEdges_cons_endpoint (hf.freeRight e List.mem_cons_self) e.property.ne.symm
          (Or.inr ⟨rfl, rfl⟩) fun e' he' => ⟨(hpair e' he').2.2.1, (hpair e' he').2.2.2⟩
      · rw [PartialGraphMatching.insertEdge_toFun_ne _ _ _ _ hu1 hu2, ih hf']
        refine ⟨fun h => h.elim Or.inl fun ⟨e', he', h'⟩ =>
            Or.inr ⟨e', List.mem_cons_of_mem _ he', h'⟩, ?_⟩
        rintro (hρ | ⟨e', he', h⟩)
        · exact Or.inl hρ
        · rcases List.mem_cons.mp he' with rfl | htl
          · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1.symm hu1
            · exact absurd h1.symm hu2
          · exact Or.inr ⟨e', htl, h⟩

private theorem insertAllEdges_extends {ρ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} (hf : FreshEdges ρ es) :
    (insertAllEdges ρ es).Extends ρ := fun _ _ h =>
  (insertAllEdges_toFun_eq_some_iff hf).mpr (Or.inl h)

private theorem insertAllEdges_freePairs {ρ : PartialGraphMatching (2 * n + 1)}
    {es : List (CountEdge (2 * n + 1))} (hf : FreshEdges ρ es) :
    (insertAllEdges ρ es).freePairs = ρ.freePairs - es.length := by
  induction es with
  | nil => simp [insertAllEdges]
  | cons e es ih =>
    have hf' : FreshEdges ρ es := hf.of_sublist (List.sublist_cons_self e es)
    obtain ⟨he1, he2⟩ := insertAllEdges_cons_free hf
    rw [insertAllEdges]
    simp only [he1, he2, and_self, ↓reduceDIte, PartialGraphMatching.freePairs_insertEdge, ih hf',
      List.length_cons]
    omega

private theorem insertAllEdges_insert_comm {ρ : PartialGraphMatching (2 * n + 1)}
    {u v : Fin (2 * n + 1)} (huv : u ≠ v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none)
    {future : List (CountEdge (2 * n + 1))}
    (hfut : FreshEdges (ρ.insertEdge u v huv hu hv) future) :
    ∃ (huτ : (insertAllEdges ρ future).toFun u = none)
      (hvτ : (insertAllEdges ρ future).toFun v = none),
      insertAllEdges (ρ.insertEdge u v huv hu hv) future =
        (insertAllEdges ρ future).insertEdge u v huv huτ hvτ := by
  have huτ : (insertAllEdges ρ future).toFun u = none :=
    insertAllEdges_toFun_none hu (hfut.ne_of_isSome (PartialGraphMatching.insertEdge_toFun_left ..))
  have hvτ : (insertAllEdges ρ future).toFun v = none :=
    insertAllEdges_toFun_none hv
      (hfut.ne_of_isSome (PartialGraphMatching.insertEdge_toFun_right ..))
  have hfutρ := hfut.of_extends (PartialGraphMatching.extends_insertEdge huv hu hv)
  refine ⟨huτ, hvτ, PartialGraphMatching.ext (funext fun x => ?_)⟩
  by_cases hxu : x = u
  · subst hxu
    rw [PartialGraphMatching.insertEdge_toFun_left]
    exact (insertAllEdges_toFun_eq_some_iff hfut).mpr
      (Or.inl (PartialGraphMatching.insertEdge_toFun_left ρ huv hu hv))
  · by_cases hxv : x = v
    · subst hxv
      rw [PartialGraphMatching.insertEdge_toFun_right]
      exact (insertAllEdges_toFun_eq_some_iff hfut).mpr
        (Or.inl (PartialGraphMatching.insertEdge_toFun_right ρ huv hu hv))
    · rw [PartialGraphMatching.insertEdge_toFun_ne _ huv huτ hvτ hxu hxv]
      have hiff : ∀ w, (insertAllEdges (ρ.insertEdge u v huv hu hv) future).toFun x = some w ↔
          (insertAllEdges ρ future).toFun x = some w := fun w => by
        rw [insertAllEdges_toFun_eq_some_iff hfut, insertAllEdges_toFun_eq_some_iff hfutρ,
          PartialGraphMatching.insertEdge_toFun_ne ρ huv hu hv hxu hxv]
      exact Option.ext fun w => by simp [hiff w]

private theorem eraseVertices_insertAllEdges_append {ρ : PartialGraphMatching (2 * n + 1)}
    {es₁ es₂ : List (CountEdge (2 * n + 1))} (hf : FreshEdges ρ (es₁ ++ es₂)) :
    eraseVertices (insertAllEdges ρ (es₁ ++ es₂)) (es₁.flatMap fun e => [e.val.1, e.val.2]) =
      insertAllEdges ρ es₂ := by
  have hf2 : FreshEdges ρ es₂ := hf.of_sublist (List.sublist_append_right es₁ es₂)
  have hExt : (insertAllEdges ρ (es₁ ++ es₂)).Extends (insertAllEdges ρ es₂) := fun u v h =>
    (insertAllEdges_toFun_eq_some_iff hf).mpr <|
      (insertAllEdges_toFun_eq_some_iff hf2).mp h |>.elim Or.inl fun ⟨e, he, h'⟩ =>
        Or.inr ⟨e, List.mem_append_right _ he, h'⟩
  have hfree : ∀ w ∈ es₁.flatMap fun e => [e.val.1, e.val.2],
      (insertAllEdges ρ es₂).toFun w = none := by
    intro w hw
    obtain ⟨e, he, hw'⟩ := List.mem_flatMap.mp hw
    have hpw := (List.pairwise_append.mp hf.disjoint).2.2 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact insertAllEdges_toFun_none (hf.freeLeft e (List.mem_append_left _ he))
        fun e' he' => ⟨(hpw e' he').1, (hpw e' he').2.1⟩
    · exact insertAllEdges_toFun_none (hf.freeRight e (List.mem_append_left _ he))
        fun e' he' => ⟨(hpw e' he').2.2.1, (hpw e' he').2.2.2⟩
  refine eraseVertices_eq_base hExt hfree fun k hne => ?_
  cases h1 : (insertAllEdges ρ (es₁ ++ es₂)).toFun k with
  | none => exact absurd (h1.trans (hExt.toFun_eq_none h1).symm) hne
  | some z =>
    rcases (insertAllEdges_toFun_eq_some_iff hf).mp h1 with hρ | ⟨e, he, hend⟩
    · exact absurd (h1.trans ((insertAllEdges_toFun_eq_some_iff hf2).mpr (Or.inl hρ)).symm) hne
    · rcases List.mem_append.mp he with he1 | he2
      · exact List.mem_flatMap.mpr ⟨e, he1, by rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
      · exact absurd (h1.trans
          ((insertAllEdges_toFun_eq_some_iff hf2).mpr (Or.inr ⟨e, he2, hend⟩)).symm) hne

/-- First partial graph matching in `F` consistent with `ρ`. -/
private def firstConsistent (F : List (PartialGraphMatching (2 * n + 1)))
    (ρ : PartialGraphMatching (2 * n + 1)) : Option (PartialGraphMatching (2 * n + 1)) :=
  F.find? fun π => decide (ρ.Consistent π)

private theorem firstConsistent_mem_and_consistent {F : List (PartialGraphMatching (2 * n + 1))}
    {ρ π : PartialGraphMatching (2 * n + 1)} (h : firstConsistent F ρ = some π) :
    π ∈ F ∧ ρ.Consistent π := by
  unfold firstConsistent at h
  exact ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true (List.find?_some (p := fun π => decide (ρ.Consistent π)) h)⟩

private theorem firstConsistent_none_iff {F : List (PartialGraphMatching (2 * n + 1))}
    {ρ : PartialGraphMatching (2 * n + 1)} :
    firstConsistent F ρ = none ↔ ∀ π ∈ F, ¬ ρ.Consistent π := by
  simp only [firstConsistent, List.find?_eq_none, decide_eq_true_eq]

private theorem firstConsistent_eq_of_extends {F : List (PartialGraphMatching (2 * n + 1))}
    {ρ σ π : PartialGraphMatching (2 * n + 1)} (hfc : firstConsistent F ρ = some π)
    (hExt : σ.Extends ρ) (hcons : σ.Consistent π) : firstConsistent F σ = some π := by
  induction F with
  | nil => simp [firstConsistent] at hfc
  | cons a l ih =>
    simp only [firstConsistent, List.find?_cons] at hfc ⊢
    by_cases hρa : ρ.Consistent a
    · simp only [decide_eq_true hρa] at hfc
      injection hfc with ha; subst ha
      simp [hcons]
    · have hσa : ¬ σ.Consistent a := fun hc =>
        hρa fun u v w hρ ha => hc u v w (hExt u v hρ) ha
      simp only [decide_eq_false hρa, decide_eq_false hσa] at hfc ⊢
      exact ih hfc

/-- Query vertex `v` if it is currently free in `ρ`, then continue with `cont`. -/
private def queryVertexIfFree (v : Fin (2 * n + 1))
    (cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1))
    (ρ : PartialGraphMatching (2 * n + 1)) : GraphMatchingTree (2 * n + 1) :=
  match hv : ρ.toFun v with
  | some _ => cont ρ
  | none =>
    .queryVertex v fun v' =>
      if h : v ≠ v' ∧ ρ.toFun v' = none then
        cont (ρ.insertEdge v v' h.1 hv h.2)
      else .leaf false

private theorem queryVertexIfFree_matched {v u : Fin (2 * n + 1)}
    {cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)}
    {ρ : PartialGraphMatching (2 * n + 1)} (h : ρ.toFun v = some u) :
    queryVertexIfFree v cont ρ = cont ρ := by
  unfold queryVertexIfFree
  split
  · rfl
  · rename_i hnone; rw [h] at hnone; cases hnone

private theorem queryVertexIfFree_free {v : Fin (2 * n + 1)}
    {cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)}
    {ρ : PartialGraphMatching (2 * n + 1)} (hv : ρ.toFun v = none) :
    queryVertexIfFree v cont ρ =
      .queryVertex v fun v' =>
        if h : v ≠ v' ∧ ρ.toFun v' = none then
          cont (ρ.insertEdge v v' h.1 hv h.2)
        else .leaf false := by
  unfold queryVertexIfFree
  split
  · rename_i u hu; rw [hv] at hu; cases hu
  · rfl

/-- Query both endpoints of every edge in `es` sequentially, then invoke `cont` at the resulting
extension. -/
private def queryEdges : List (CountEdge (2 * n + 1)) →
    (PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)) →
    PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)
  | [], cont, ρ => cont ρ
  | e :: es, cont, ρ =>
    queryVertexIfFree e.val.1 (queryVertexIfFree e.val.2 (queryEdges es cont)) ρ

private def countTwoCanonTreeAux (F : List (PartialGraphMatching (2 * n + 1))) :
    ℕ → PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)
  | 0, _ => .leaf false
  | fuel + 1, ρ =>
    match firstConsistent F ρ with
    | none => .leaf false
    | some π =>
      match unmatchedEdges ρ π with
      | [] => .leaf true
      | e :: es => queryEdges (e :: es) (countTwoCanonTreeAux F fuel) ρ

/-- Canonical graph-matching decision tree for a disjunction `F` of partial graph matchings above
base matching `ρ`. -/
def canonTree (F : List (PartialGraphMatching (2 * n + 1)))
    (ρ : PartialGraphMatching (2 * n + 1)) : GraphMatchingTree (2 * n + 1) :=
  countTwoCanonTreeAux F (F.length + 1) ρ

private theorem leaves_queryVertexIfFree_spec {v : Fin (2 * n + 1)}
    {cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)}
    {ρ σ : PartialGraphMatching (2 * n + 1)} {b : Bool}
    (hmem : (σ, b) ∈ GraphMatchingTree.leaves ρ (queryVertexIfFree v cont ρ)) :
    ∃ ρ', ρ'.Extends ρ ∧ (σ, b) ∈ GraphMatchingTree.leaves ρ' (cont ρ') ∧
      (ρ'.toFun v).isSome := by
  cases hv : ρ.toFun v with
  | some u =>
    rw [queryVertexIfFree_matched hv] at hmem
    exact ⟨ρ, .refl ρ, hmem, by simp [hv]⟩
  | none =>
    rw [queryVertexIfFree_free hv] at hmem
    obtain ⟨v', h, hv'mem⟩ := (GraphMatchingTree.mem_leaves_queryVertex_free_iff hv).mp hmem
    simp only [eq_true h, ↓reduceDIte] at hv'mem
    exact ⟨ρ.insertEdge v v' h.1 hv h.2,
      PartialGraphMatching.extends_insertEdge h.1 hv h.2, hv'mem,
      by simp [PartialGraphMatching.insertEdge_toFun_left]⟩

private theorem leaves_queryEdges_spec {es : List (CountEdge (2 * n + 1))}
    {cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)}
    {ρ σ : PartialGraphMatching (2 * n + 1)} {b : Bool}
    (hmem : (σ, b) ∈ GraphMatchingTree.leaves ρ (queryEdges es cont ρ)) :
    ∃ ρ', ρ'.Extends ρ ∧ (σ, b) ∈ GraphMatchingTree.leaves ρ' (cont ρ') ∧
      ∀ e ∈ es, (ρ'.toFun e.val.1).isSome ∧ (ρ'.toFun e.val.2).isSome := by
  induction es generalizing ρ with
  | nil => exact ⟨ρ, .refl ρ, hmem, fun _ h => by cases h⟩
  | cons e es ih =>
    rw [queryEdges] at hmem
    obtain ⟨ρ₁, hExt1, hmem1, hmatched1⟩ := leaves_queryVertexIfFree_spec hmem
    obtain ⟨ρ₂, hExt2, hmem2, hmatched2⟩ := leaves_queryVertexIfFree_spec hmem1
    obtain ⟨ρ', hExt3, hcont, hall⟩ := ih hmem2
    refine ⟨ρ', (hExt3.trans hExt2).trans hExt1, hcont, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | htl
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hmatched1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmatched2
      exact ⟨by simp [hExt3 _ _ (hExt2 _ _ hu)], by simp [hExt3 _ _ hv]⟩
    · exact hall e' htl

private theorem countTwoCanonTreeAux_leaf_spec {F : List (PartialGraphMatching (2 * n + 1))}
    {fuel : ℕ} {ρ σ : PartialGraphMatching (2 * n + 1)} {b : Bool}
    (hfuel : (F.filter fun π => decide (ρ.Consistent π)).length < fuel)
    (hmem : (σ, b) ∈ GraphMatchingTree.leaves ρ (countTwoCanonTreeAux F fuel ρ)) :
    (b = true → ∃ π ∈ F, σ.Extends π) ∧ (b = false → ∀ π ∈ F, ¬ σ.Consistent π) := by
  induction fuel generalizing ρ with
  | zero => omega
  | succ fuel ih =>
    unfold countTwoCanonTreeAux at hmem
    cases hfc : firstConsistent F ρ with
    | none =>
      rw [hfc] at hmem; dsimp only at hmem
      simp only [GraphMatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨(fun h => by cases h), fun _ => firstConsistent_none_iff.mp hfc⟩
    | some π =>
      rw [hfc] at hmem; dsimp only at hmem
      obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
      cases hun : unmatchedEdges ρ π with
      | nil =>
        rw [hun] at hmem; dsimp only at hmem
        simp only [GraphMatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨fun _ => ⟨π, hπF, (unmatchedEdges_eq_nil_iff hπcons).mp hun⟩,
          (fun h => by cases h)⟩
      | cons e es =>
        rw [hun] at hmem; dsimp only at hmem
        obtain ⟨ρ', hExt, hcont, hall⟩ := leaves_queryEdges_spec hmem
        by_cases hcons' : ρ'.Consistent π
        · have hExtπ : ρ'.Extends π := by
            rw [← unmatchedEdges_eq_nil_iff hcons', List.eq_nil_iff_forall_not_mem]
            intro e' he'
            obtain ⟨hπe', hρ'e'⟩ := mem_unmatchedEdges_iff.mp he'
            have hmemUn : e' ∈ e :: es :=
              hun ▸ mem_unmatchedEdges_iff.mpr ⟨hπe', hExt.toFun_eq_none hρ'e'⟩
            have his := (hall e' hmemUn).1
            rw [hρ'e'] at his; cases his
          have hfc' : firstConsistent F ρ' = some π :=
            firstConsistent_eq_of_extends hfc hExt hcons'
          cases fuel with
          | zero =>
            have hpos : 0 < (F.filter fun τ => decide (ρ.Consistent τ)).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hπF, decide_eq_true hπcons⟩)
            omega
          | succ fuel' =>
            unfold countTwoCanonTreeAux at hcont
            rw [hfc'] at hcont; dsimp only at hcont
            rw [(unmatchedEdges_eq_nil_iff hcons').mpr hExtπ] at hcont; dsimp only at hcont
            simp only [GraphMatchingTree.leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hcont
            obtain ⟨rfl, rfl⟩ := hcont
            exact ⟨fun _ => ⟨π, hπF, hExtπ⟩, (fun h => by cases h)⟩
        · have hlt : (F.filter fun τ => decide (ρ'.Consistent τ)).length <
              (F.filter fun τ => decide (ρ.Consistent τ)).length := by
            obtain ⟨l₁, l₂, hF⟩ := List.append_of_mem hπF
            have himp : ∀ l : List (PartialGraphMatching (2 * n + 1)),
                (l.filter fun τ => decide (ρ'.Consistent τ)).length ≤
                  (l.filter fun τ => decide (ρ.Consistent τ)).length := fun l => by
              simp only [← List.countP_eq_length_filter]
              exact List.countP_mono_left fun τ _ h =>
                decide_eq_true fun u v w hρ hτ => of_decide_eq_true h u v w (hExt u v hρ) hτ
            have h1 := himp l₁
            have h2 := himp l₂
            simp only [hF, List.filter_append, List.filter_cons, List.length_append,
              decide_eq_true hπcons, decide_eq_false hcons', ↓reduceIte, Bool.false_eq_true,
              List.length_cons]
            omega
          exact ih (by omega) hcont

/-- Semantic soundness of `true`-leaves of `canonTree`. -/
theorem canonTree_leaf_true_iff {F : List (PartialGraphMatching (2 * n + 1))}
    {ρ σ : PartialGraphMatching (2 * n + 1)} {b : Bool}
    (hmem : (σ, b) ∈ GraphMatchingTree.leaves ρ (canonTree F ρ)) :
    b = true → ∃ π ∈ F, σ.Extends π :=
  (countTwoCanonTreeAux_leaf_spec (Nat.lt_succ_of_le (List.length_filter_le ..)) hmem).1

/-- Semantic soundness of `false`-leaves of `canonTree`. -/
theorem canonTree_leaf_false_iff {F : List (PartialGraphMatching (2 * n + 1))}
    {ρ σ : PartialGraphMatching (2 * n + 1)} {b : Bool}
    (hmem : (σ, b) ∈ GraphMatchingTree.leaves ρ (canonTree F ρ)) :
    b = false → ∀ π ∈ F, ¬ σ.Consistent π :=
  (countTwoCanonTreeAux_leaf_spec (Nat.lt_succ_of_le (List.length_filter_le ..)) hmem).2

/-! #### Razborov encoding & decoding for `Count₂` Switching Lemma -/

private inductive QueryEdgesTrace :
    List (CountEdge (2 * n + 1)) → PartialGraphMatching (2 * n + 1) →
    PartialGraphMatching (2 * n + 1) → ℕ → Prop
  | nil {ρ} : QueryEdgesTrace [] ρ ρ 0
  | skipBoth {e es ρ ρ' h} :
      (ρ.toFun e.val.1).isSome → (ρ.toFun e.val.2).isSome →
      QueryEdgesTrace es ρ ρ' h → QueryEdgesTrace (e :: es) ρ ρ' h
  | sndOnly {e es ρ ρ' h} :
      (ρ.toFun e.val.1).isSome → (hv : ρ.toFun e.val.2 = none) →
      (v' : Fin (2 * n + 1)) → (hne : e.val.2 ≠ v') → (hv' : ρ.toFun v' = none) →
      QueryEdgesTrace es (ρ.insertEdge e.val.2 v' hne hv hv') ρ' h →
      QueryEdgesTrace (e :: es) ρ ρ' (h + 1)
  | fstOnly {e es ρ ρ' h} :
      (hu : ρ.toFun e.val.1 = none) →
      (u' : Fin (2 * n + 1)) → (hne : e.val.1 ≠ u') → (hu' : ρ.toFun u' = none) →
      ((ρ.insertEdge e.val.1 u' hne hu hu').toFun e.val.2).isSome →
      QueryEdgesTrace es (ρ.insertEdge e.val.1 u' hne hu hu') ρ' h →
      QueryEdgesTrace (e :: es) ρ ρ' (h + 1)
  | both {e es ρ ρ' h} :
      (hu : ρ.toFun e.val.1 = none) →
      (u' : Fin (2 * n + 1)) → (hne1 : e.val.1 ≠ u') → (hu' : ρ.toFun u' = none) →
      (hv : (ρ.insertEdge e.val.1 u' hne1 hu hu').toFun e.val.2 = none) →
      (v' : Fin (2 * n + 1)) → (hne2 : e.val.2 ≠ v') →
      (hv' : (ρ.insertEdge e.val.1 u' hne1 hu hu').toFun v' = none) →
      QueryEdgesTrace es
        ((ρ.insertEdge e.val.1 u' hne1 hu hu').insertEdge e.val.2 v' hne2 hv hv') ρ' h →
      QueryEdgesTrace (e :: es) ρ ρ' (h + 2)

private theorem QueryEdgesTrace.extends {es : List (CountEdge (2 * n + 1))}
    {ρ ρ' : PartialGraphMatching (2 * n + 1)} {h : ℕ} (tr : QueryEdgesTrace es ρ ρ' h) :
    ρ'.Extends ρ := by
  induction tr with
  | nil => exact .refl _
  | skipBoth _ _ _ ih => exact ih
  | sndOnly _ hv v' hne hv' _ ih =>
    exact ih.trans (PartialGraphMatching.extends_insertEdge hne hv hv')
  | fstOnly hu u' hne hu' _ _ ih =>
    exact ih.trans (PartialGraphMatching.extends_insertEdge hne hu hu')
  | both hu u' hne1 hu' hv v' hne2 hv' _ ih =>
    exact (ih.trans (PartialGraphMatching.extends_insertEdge hne2 hv hv')).trans
      (PartialGraphMatching.extends_insertEdge hne1 hu hu')

private theorem QueryEdgesTrace.height_le_two_mul {es : List (CountEdge (2 * n + 1))}
    {ρ ρ' : PartialGraphMatching (2 * n + 1)} {h : ℕ} (tr : QueryEdgesTrace es ρ ρ' h) :
    h ≤ 2 * es.length := by
  induction tr <;> simp only [List.length_nil, List.length_cons] <;> omega

private theorem QueryEdgesTrace.matched_all {es : List (CountEdge (2 * n + 1))}
    {ρ ρ' : PartialGraphMatching (2 * n + 1)} {h : ℕ} (tr : QueryEdgesTrace es ρ ρ' h) :
    ∀ e ∈ es, (ρ'.toFun e.val.1).isSome ∧ (ρ'.toFun e.val.2).isSome := by
  induction tr with
  | nil => intro _ hm; cases hm
  | skipBoth hu hv rest ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htl
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
      exact ⟨by simp [rest.extends _ _ ha], by simp [rest.extends _ _ hb]⟩
    · exact ih e' htl
  | sndOnly hu hv v' hne hv' rest ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htl
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hu
      have hStep := PartialGraphMatching.extends_insertEdge hne hv hv'
      exact ⟨by simp [rest.extends _ _ (hStep _ _ ha)],
        by simp [rest.extends _ _ (PartialGraphMatching.insertEdge_toFun_left _ hne hv hv')]⟩
    · exact ih e' htl
  | fstOnly hu u' hne hu' hv rest ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htl
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
      exact ⟨by simp [rest.extends _ _ (PartialGraphMatching.insertEdge_toFun_left _ hne hu hu')],
        by simp [rest.extends _ _ hb]⟩
    · exact ih e' htl
  | both hu u' hne1 hu' hv v' hne2 hv' rest ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htl
    · have hStep2 := PartialGraphMatching.extends_insertEdge hne2 hv hv'
      exact ⟨by simp [rest.extends _ _ (hStep2 _ _
          (PartialGraphMatching.insertEdge_toFun_left _ hne1 hu hu'))],
        by simp [rest.extends _ _ (PartialGraphMatching.insertEdge_toFun_left _ hne2 hv hv')]⟩
    · exact ih e' htl

private theorem QueryEdgesTrace.nil_eq {ρ ρ' : PartialGraphMatching (2 * n + 1)} {h : ℕ}
    (tr : QueryEdgesTrace [] ρ ρ' h) : ρ' = ρ := by
  cases tr; rfl

private theorem exists_of_le_one_add_sup {α : Type*} [Fintype α] {f : α → ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hle : k ≤ 1 + Finset.univ.sup f) : ∃ a : α, k - 1 ≤ f a := by
  obtain ⟨a, -, ha⟩ :=
    (Finset.le_sup_iff (s := Finset.univ) (f := f) (by change 0 < k - 1; omega)).mp (by omega)
  exact ⟨a, ha⟩

private theorem exists_of_le_height_queryVertexIfFree {v : Fin (2 * n + 1)}
    {cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)}
    {ρ : PartialGraphMatching (2 * n + 1)} {k : ℕ} (hk : 2 ≤ k)
    (hle : k ≤ (queryVertexIfFree v cont ρ).height) :
    ((ρ.toFun v).isSome ∧ k ≤ (cont ρ).height) ∨
    ∃ (hv : ρ.toFun v = none) (v' : Fin (2 * n + 1)) (hne : v ≠ v') (hv' : ρ.toFun v' = none),
      k - 1 ≤ (cont (ρ.insertEdge v v' hne hv hv')).height := by
  rcases Option.eq_none_or_eq_some (ρ.toFun v) with hv | ⟨u, hv⟩
  · rw [queryVertexIfFree_free hv, GraphMatchingTree.height] at hle
    obtain ⟨v', hv'le⟩ := exists_of_le_one_add_sup hk hle
    split_ifs at hv'le with h
    · exact Or.inr ⟨hv, v', h.1, h.2, hv'le⟩
    · simp only [GraphMatchingTree.height_leaf] at hv'le; omega
  · rw [queryVertexIfFree_matched hv] at hle
    exact Or.inl ⟨by simp [hv], hle⟩

private theorem exists_queryEdgesTrace_of_height
    {es : List (CountEdge (2 * n + 1))}
    {cont : PartialGraphMatching (2 * n + 1) → GraphMatchingTree (2 * n + 1)}
    {ρ : PartialGraphMatching (2 * n + 1)} {k : ℕ}
    (hk : 2 * es.length < k) (hle : k ≤ (queryEdges es cont ρ).height) :
    ∃ ρ' h, QueryEdgesTrace es ρ ρ' h ∧ k - h ≤ (cont ρ').height := by
  induction es generalizing ρ k with
  | nil => exact ⟨ρ, 0, .nil, by simpa [queryEdges] using hle⟩
  | cons e es ih =>
    simp only [List.length_cons] at hk
    rw [queryEdges] at hle
    rcases exists_of_le_height_queryVertexIfFree (by omega) hle with
      ⟨hisu, h1⟩ | ⟨hu, u', hne1, hu', h1⟩
    · rcases exists_of_le_height_queryVertexIfFree (by omega) h1 with
        ⟨hisv, h2⟩ | ⟨hv, v', hne2, hv', h2⟩
      · obtain ⟨ρ', h, tr, hcont⟩ := ih (by omega) h2
        exact ⟨ρ', h, .skipBoth hisu hisv tr, hcont⟩
      · obtain ⟨ρ', h', tr, hcont⟩ := ih (by omega) h2
        exact ⟨ρ', h' + 1, .sndOnly hisu hv v' hne2 hv' tr, by omega⟩
    · rcases exists_of_le_height_queryVertexIfFree (by omega) h1 with
        ⟨hisv, h2⟩ | ⟨hv, v', hne2, hv', h2⟩
      · obtain ⟨ρ', h', tr, hcont⟩ := ih (by omega) h2
        exact ⟨ρ', h' + 1, .fstOnly hu u' hne1 hu' hisv tr, by omega⟩
      · obtain ⟨ρ', h', tr, hcont⟩ := ih (by omega) (by omega : k - 2 ≤ _)
        exact ⟨ρ', h' + 2, .both hu u' hne1 hu' hv v' hne2 hv' tr, by omega⟩

/-- Multi-stage witness extracted from a high canonical graph-matching tree
(`2 * need ≤ height`). -/
private inductive BadWitness (F : List (PartialGraphMatching (2 * n + 1))) :
    ℕ → PartialGraphMatching (2 * n + 1) → List (CountEdge (2 * n + 1)) → Prop
  | last {need : ℕ} {ρ π : PartialGraphMatching (2 * n + 1)}
      (hneed : 1 ≤ need)
      (hfc : firstConsistent F ρ = some π)
      (hlen : need ≤ (unmatchedEdges ρ π).length) :
      BadWitness F need ρ ((unmatchedEdges ρ π).take need)
  | step {need h : ℕ} {ρ ρ' π : PartialGraphMatching (2 * n + 1)}
      {future : List (CountEdge (2 * n + 1))}
      (hfc : firstConsistent F ρ = some π)
      (hne : unmatchedEdges ρ π ≠ [])
      (hlt : (unmatchedEdges ρ π).length < need)
      (tr : QueryEdgesTrace (unmatchedEdges ρ π) ρ ρ' h)
      (rest : BadWitness F (need - (unmatchedEdges ρ π).length) ρ' future) :
      BadWitness F need ρ (unmatchedEdges ρ π ++ future)

private theorem exists_badWitness {F : List (PartialGraphMatching (2 * n + 1))}
    {fuel need : ℕ} {ρ : PartialGraphMatching (2 * n + 1)}
    (hneed : 1 ≤ need) (hle : 2 * need ≤ (countTwoCanonTreeAux F fuel ρ).height) :
    ∃ future, BadWitness F need ρ future := by
  induction fuel generalizing need ρ with
  | zero => simp only [countTwoCanonTreeAux, GraphMatchingTree.height_leaf] at hle; omega
  | succ fuel ih =>
    unfold countTwoCanonTreeAux at hle
    cases hfc : firstConsistent F ρ with
    | none =>
      rw [hfc] at hle; dsimp only at hle
      simp only [GraphMatchingTree.height_leaf] at hle; omega
    | some π =>
      rw [hfc] at hle; dsimp only at hle
      cases hun : unmatchedEdges ρ π with
      | nil =>
        rw [hun] at hle; dsimp only at hle
        simp only [GraphMatchingTree.height_leaf] at hle; omega
      | cons e es =>
        rw [hun] at hle; dsimp only at hle
        have hne : unmatchedEdges ρ π ≠ [] := by rw [hun]; exact List.cons_ne_nil _ _
        by_cases hlen : need ≤ (unmatchedEdges ρ π).length
        · exact ⟨(unmatchedEdges ρ π).take need, .last hneed hfc hlen⟩
        · push Not at hlen
          rw [← hun] at hle
          obtain ⟨ρ', h, tr, hcont⟩ :=
            exists_queryEdgesTrace_of_height (k := 2 * need) (by omega) hle
          have hhle := tr.height_le_two_mul
          obtain ⟨future, hw⟩ := ih (need := need - (unmatchedEdges ρ π).length) (ρ := ρ')
            (by omega) (by omega)
          exact ⟨unmatchedEdges ρ π ++ future, .step hfc hne hlen tr hw⟩

private theorem BadWitness.length_eq {F : List (PartialGraphMatching (2 * n + 1))}
    {need : ℕ} {ρ : PartialGraphMatching (2 * n + 1)} {future : List (CountEdge (2 * n + 1))}
    (w : BadWitness F need ρ future) : future.length = need := by
  induction w with
  | last _ _ hlen => simp [List.length_take, Nat.min_eq_left hlen]
  | step _ _ hlt _ _ ih => simp [List.length_append, ih]; omega

private theorem BadWitness.freshEdges {F : List (PartialGraphMatching (2 * n + 1))}
    {need : ℕ} {ρ : PartialGraphMatching (2 * n + 1)} {future : List (CountEdge (2 * n + 1))}
    (w : BadWitness F need ρ future) : FreshEdges ρ future := by
  induction w with
  | last _ hfc _ =>
    exact (FreshEdges.of_unmatchedEdges (firstConsistent_mem_and_consistent hfc).2).of_sublist
      (List.take_sublist ..)
  | @step need h ρ ρ' π future hfc _ _ tr rest ih =>
    have hps := FreshEdges.of_unmatchedEdges (firstConsistent_mem_and_consistent hfc).2
    have hfutρ := ih.of_extends tr.extends
    refine ⟨fun e he => (List.mem_append.mp he).elim (hps.freeLeft e) (hfutρ.freeLeft e),
      fun e he => (List.mem_append.mp he).elim (hps.freeRight e) (hfutρ.freeRight e),
      List.pairwise_append.mpr ⟨hps.disjoint, hfutρ.disjoint, fun e₁ he₁ e₂ he₂ => ?_⟩⟩
    have hm1 := tr.matched_all e₁ he₁
    have hf1 := ih.freeLeft e₂ he₂
    have hf2 := ih.freeRight e₂ he₂
    refine ⟨(fun h => by rw [h, hf1] at hm1; cases hm1.1),
      (fun h => by rw [h, hf2] at hm1; cases hm1.1),
      (fun h => by rw [h, hf1] at hm1; cases hm1.2),
      (fun h => by rw [h, hf2] at hm1; cases hm1.2)⟩

/-- Auxiliary record per edge step in the `Count₂` Razborov encoding
(`card = 2 * r * (2 * ℓ + 1) ^ 2`). -/
private structure AuxStep (r ℓ : ℕ) where
  edgeIdx : Fin r
  endOfStage : Bool
  fstRank : Fin (2 * ℓ + 1)
  sndRank : Fin (2 * ℓ + 1)

private def auxStepEquiv (r ℓ : ℕ) :
    AuxStep r ℓ ≃ Fin r × Bool × Fin (2 * ℓ + 1) × Fin (2 * ℓ + 1) where
  toFun s := (s.edgeIdx, s.endOfStage, s.fstRank, s.sndRank)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (r ℓ : ℕ) : Fintype (AuxStep r ℓ) :=
  Fintype.ofEquiv _ (auxStepEquiv r ℓ).symm

private theorem card_auxStep (r ℓ : ℕ) :
    Fintype.card (AuxStep r ℓ) = 2 * r * (2 * ℓ + 1) ^ 2 := by
  rw [Fintype.card_congr (auxStepEquiv r ℓ), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
  ring

private def findIdxOf {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if a = x then 0 else findIdxOf a xs + 1

private theorem findIdxOf_lt {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    findIdxOf a l < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold findIdxOf
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, ↓reduceIte, List.length_cons]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left hax))

private theorem getElem?_findIdxOf {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    l[findIdxOf a l]? = some a := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold findIdxOf
    by_cases hax : a = x
    · subst hax; simp
    · simp only [hax, ↓reduceIte, List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp h).resolve_left hax)

private def splitStages {r ℓ : ℕ} : List (AuxStep r ℓ) → List (List (AuxStep r ℓ))
  | [] => []
  | s :: rest =>
    if s.endOfStage then [s] :: splitStages rest
    else
      match splitStages rest with
      | [] => [[s]]
      | c :: cs => (s :: c) :: cs

/-- Replay a single vertex query on top of `τ` using free-vertex rank `rk`. -/
private def replayVertex {ℓ : ℕ} (v : Fin (2 * n + 1)) (rk : Fin (2 * ℓ + 1))
    (τ : PartialGraphMatching (2 * n + 1)) (ins : List (Fin (2 * n + 1))) :
    Option (PartialGraphMatching (2 * n + 1) × List (Fin (2 * n + 1))) :=
  match hv : τ.toFun v with
  | some _ => some (τ, ins)
  | none =>
    match (τ.free.sort (· ≤ ·))[rk.val]? with
    | some v' =>
      if h : v ≠ v' ∧ τ.toFun v' = none then
        some (τ.insertEdge v v' h.1 hv h.2, v :: v' :: ins)
      else none
    | none => none

private theorem replayVertex_matched {ℓ : ℕ} {v a : Fin (2 * n + 1)} {rk : Fin (2 * ℓ + 1)}
    {τ : PartialGraphMatching (2 * n + 1)} {ins : List (Fin (2 * n + 1))}
    (h : τ.toFun v = some a) : replayVertex v rk τ ins = some (τ, ins) := by
  unfold replayVertex
  split
  · rfl
  · rename_i hnone; rw [h] at hnone; cases hnone

private theorem replayVertex_free {ℓ : ℕ} {v v' : Fin (2 * n + 1)} {rk : Fin (2 * ℓ + 1)}
    {τ : PartialGraphMatching (2 * n + 1)} {ins : List (Fin (2 * n + 1))}
    (hv : τ.toFun v = none) (hrk : (τ.free.sort (· ≤ ·))[rk.val]? = some v')
    (hne : v ≠ v') (hv' : τ.toFun v' = none) :
    replayVertex v rk τ ins = some (τ.insertEdge v v' hne hv hv', v :: v' :: ins) := by
  unfold replayVertex
  split
  · rename_i u hu; rw [hv] at hu; cases hu
  · simp only [hrk]
    simp only [eq_true (And.intro hne hv'), ↓reduceDIte]

/-- Replay one stage of `QueryEdgesTrace` on top of `τ = insertAllEdges ρ future`. -/
private def replayStage {r ℓ : ℕ} :
    List (AuxStep r ℓ) → List (CountEdge (2 * n + 1)) →
    PartialGraphMatching (2 * n + 1) → List (Fin (2 * n + 1)) →
    Option (PartialGraphMatching (2 * n + 1) × List (Fin (2 * n + 1)))
  | [], [], τ, ins => some (τ, ins)
  | st :: ss, e :: es, τ, ins =>
    match replayVertex e.val.1 st.fstRank τ ins with
    | none => none
    | some (τ₁, ins₁) =>
      match replayVertex e.val.2 st.sndRank τ₁ ins₁ with
      | none => none
      | some (τ₂, ins₂) => replayStage ss es τ₂ ins₂
  | _, _, _, _ => none

private def decodeChunks {r ℓ : ℕ} (F : List (PartialGraphMatching (2 * n + 1))) :
    List (List (AuxStep r ℓ)) → PartialGraphMatching (2 * n + 1) →
    List (Fin (2 * n + 1)) → Option (PartialGraphMatching (2 * n + 1))
  | [], _, _ => none
  | [ch], τ, ins =>
    match firstConsistent F τ with
    | none => none
    | some π =>
      match ch.mapM fun st => (edgesOf π)[st.edgeIdx.val]? with
      | none => none
      | some ps => some (eraseVertices (eraseVertices τ (ps.flatMap fun e => [e.val.1,
          e.val.2])) ins)
  | ch :: c₂ :: cs, τ, ins =>
    match firstConsistent F τ with
    | none => none
    | some π =>
      match ch.mapM fun st => (edgesOf π)[st.edgeIdx.val]? with
      | none => none
      | some ps =>
        let τ₀ := eraseVertices τ (ps.flatMap fun e => [e.val.1, e.val.2])
        match replayStage ch ps τ₀ ins with
        | none => none
        | some (τNext, insNext) => decodeChunks F (c₂ :: cs) τNext insNext

private theorem decodeChunks_cons_of_ne_nil {r ℓ : ℕ}
    (F : List (PartialGraphMatching (2 * n + 1)))
    (ch : List (AuxStep r ℓ)) {rest : List (List (AuxStep r ℓ))} (hrest : rest ≠ [])
    {τ τ' : PartialGraphMatching (2 * n + 1)} {π : PartialGraphMatching (2 * n + 1)}
    {ps : List (CountEdge (2 * n + 1))} {ins ins' : List (Fin (2 * n + 1))}
    (hfc : firstConsistent F τ = some π)
    (hmap : (ch.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some ps)
    (hrep : replayStage ch ps (eraseVertices τ (ps.flatMap fun e => [e.val.1, e.val.2])) ins =
      some (τ', ins')) :
    decodeChunks F (ch :: rest) τ ins = decodeChunks F rest τ' ins' := by
  cases rest with
  | nil => exact absurd rfl hrest
  | cons c cs => simp only [decodeChunks, hfc, hmap, hrep]

private def decode {r ℓ s : ℕ} (F : List (PartialGraphMatching (2 * n + 1)))
    (code : PartialGraphMatching (2 * n + 1) × (Fin s → AuxStep r ℓ)) :
    Option (PartialGraphMatching (2 * n + 1)) :=
  decodeChunks F (splitStages (List.ofFn code.2)) code.1 []

private theorem exists_freeRank {ℓ : ℕ} {ρ : PartialGraphMatching (2 * n + 1)}
    {future : List (CountEdge (2 * n + 1))} (hρℓ : ρ.freePairs ≤ ℓ)
    (hfut : FreshEdges ρ future) {w : Fin (2 * n + 1)}
    (hw : (insertAllEdges ρ future).toFun w = none) :
    ∃ rk : Fin (2 * ℓ + 1), ((insertAllEdges ρ future).free.sort (· ≤ ·))[rk.val]? = some w := by
  have hmem : w ∈ (insertAllEdges ρ future).free.sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (PartialGraphMatching.mem_free_iff.mpr hw)
  have hlen : ((insertAllEdges ρ future).free.sort (· ≤ ·)).length ≤ 2 * ℓ + 1 := by
    rw [Finset.length_sort, PartialGraphMatching.card_free_eq_two_mul_freePairs_add_one,
      insertAllEdges_freePairs hfut]
    omega
  exact ⟨⟨findIdxOf w _, (findIdxOf_lt hmem).trans_le hlen⟩, getElem?_findIdxOf hmem⟩

private theorem encodeLastChunk {r ℓ : ℕ} {π : PartialGraphMatching (2 * n + 1)}
    (hπ : π.size ≤ r) {ps : List (CountEdge (2 * n + 1))} (hne : ps ≠ [])
    (hsub : ∀ e ∈ ps, π.toFun e.val.1 = some e.val.2) :
    ∃ ch : List (AuxStep r ℓ),
      ch.length = ps.length ∧ splitStages ch = [ch] ∧
      (ch.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some ps := by
  let z : Fin (2 * ℓ + 1) := ⟨0, Nat.succ_pos _⟩
  let mkStep (e : CountEdge (2 * n + 1)) (he : e ∈ ps) (isLast : Bool) : AuxStep r ℓ :=
    have hmem : e ∈ edgesOf π := mem_edgesOf_iff.mpr (hsub e he)
    ⟨⟨findIdxOf e (edgesOf π), (findIdxOf_lt hmem).trans_le (by rw [length_edgesOf]; exact hπ)⟩,
      isLast, z, z⟩
  induction ps with
  | nil => exact absurd rfl hne
  | cons e ps ih =>
    have hmem : e ∈ edgesOf π := mem_edgesOf_iff.mpr (hsub e List.mem_cons_self)
    cases ps with
    | nil =>
      refine ⟨[mkStep e List.mem_cons_self true], rfl, by simp [splitStages, mkStep],
        by simp [mkStep, getElem?_findIdxOf hmem]⟩
    | cons q qs =>
      obtain ⟨ch, hlen, hsplit, hmap⟩ :=
        ih (List.cons_ne_nil _ _) fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨mkStep e List.mem_cons_self false :: ch, by simp [hlen],
        by simp [splitStages, mkStep, hsplit], by simp [mkStep, getElem?_findIdxOf hmem, hmap]⟩

private theorem insertEdge_ins_spec {ρ : PartialGraphMatching (2 * n + 1)}
    {u v : Fin (2 * n + 1)} (huv : u ≠ v) (hu : ρ.toFun u = none) (hv : ρ.toFun v = none) :
    (∀ k ∈ [u, v], ρ.toFun k = none) ∧
    (∀ k, (ρ.insertEdge u v huv hu hv).toFun k ≠ ρ.toFun k → k ∈ [u, v]) := by
  refine ⟨fun k hk => ?_, fun k hne => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  · by_contra h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact hne (PartialGraphMatching.insertEdge_toFun_ne ρ huv hu hv h.1 h.2)

private theorem ins_compose {ρ₁ ρ₂ ρ₃ : PartialGraphMatching (2 * n + 1)}
    {ins₁ ins₂ : List (Fin (2 * n + 1))}
    (hExt₁ : ρ₂.Extends ρ₁)
    (hfree₁ : ∀ k ∈ ins₁, ρ₁.toFun k = none)
    (hdiff₁ : ∀ k, ρ₂.toFun k ≠ ρ₁.toFun k → k ∈ ins₁)
    (hfree₂ : ∀ k ∈ ins₂, ρ₂.toFun k = none)
    (hdiff₂ : ∀ k, ρ₃.toFun k ≠ ρ₂.toFun k → k ∈ ins₂) :
    (∀ k ∈ ins₂ ++ ins₁, ρ₁.toFun k = none) ∧
    (∀ k, ρ₃.toFun k ≠ ρ₁.toFun k → k ∈ ins₂ ++ ins₁) := by
  refine ⟨fun k hk => (List.mem_append.mp hk).elim
    (fun h => hExt₁.toFun_eq_none (hfree₂ k h)) (hfree₁ k), fun k hne => ?_⟩
  by_cases h : ρ₂.toFun k = ρ₁.toFun k
  · exact List.mem_append_left _ (hdiff₂ k (h ▸ hne))
  · exact List.mem_append_right _ (hdiff₁ k h)

private theorem encodeStageChunk_cons {r ℓ : ℕ}
    {π ρ ρNext ρ' : PartialGraphMatching (2 * n + 1)} (hπ : π.size ≤ r)
    {e : CountEdge (2 * n + 1)} {ps future : List (CountEdge (2 * n + 1))} {h : ℕ}
    (he : π.toFun e.val.1 = some e.val.2) (rk1 rk2 : Fin (2 * ℓ + 1))
    (stepIns : List (Fin (2 * n + 1))) (hstepExt : ρNext.Extends ρ)
    (hstepFree : ∀ k ∈ stepIns, ρ.toFun k = none)
    (hstepDiff : ∀ k, ρNext.toFun k ≠ ρ.toFun k → k ∈ stepIns)
    (hreplay : ∀ (isLast : Bool) (ss : List (AuxStep r ℓ)) (ins : List (Fin (2 * n + 1))),
      replayStage (⟨⟨findIdxOf e (edgesOf π),
        (findIdxOf_lt (mem_edgesOf_iff.mpr he)).trans_le (by rw [length_edgesOf]; exact hπ)⟩,
        isLast, rk1, rk2⟩ :: ss) (e :: ps) (insertAllEdges ρ future) ins =
        replayStage ss ps (insertAllEdges ρNext future) (stepIns ++ ins))
    (hrest : QueryEdgesTrace ps ρNext ρ' h)
    (ih : ps ≠ [] →
      ∃ chunk : List (AuxStep r ℓ),
        chunk.length = ps.length ∧
        (∀ rest, splitStages (chunk ++ rest) = chunk :: splitStages rest) ∧
        (chunk.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some ps ∧
        ∀ ins : List (Fin (2 * n + 1)),
          ∃ insNew : List (Fin (2 * n + 1)),
            replayStage chunk ps (insertAllEdges ρNext future) ins =
              some (insertAllEdges ρ' future, insNew ++ ins) ∧
            (∀ k ∈ insNew, ρNext.toFun k = none) ∧
            (∀ k, ρ'.toFun k ≠ ρNext.toFun k → k ∈ insNew)) :
    ∃ chunk : List (AuxStep r ℓ),
      chunk.length = (e :: ps).length ∧
      (∀ rest, splitStages (chunk ++ rest) = chunk :: splitStages rest) ∧
      (chunk.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some (e :: ps) ∧
      ∀ ins : List (Fin (2 * n + 1)),
        ∃ insNew : List (Fin (2 * n + 1)),
          replayStage chunk (e :: ps) (insertAllEdges ρ future) ins =
            some (insertAllEdges ρ' future, insNew ++ ins) ∧
          (∀ k ∈ insNew, ρ.toFun k = none) ∧
          (∀ k, ρ'.toFun k ≠ ρ.toFun k → k ∈ insNew) := by
  have hmem : e ∈ edgesOf π := mem_edgesOf_iff.mpr he
  have hidx : findIdxOf e (edgesOf π) < r :=
    (findIdxOf_lt hmem).trans_le (by rw [length_edgesOf]; exact hπ)
  cases ps with
  | nil =>
    have hEq := hrest.nil_eq; subst hEq
    refine ⟨[⟨⟨findIdxOf e (edgesOf π), hidx⟩, true, rk1, rk2⟩], rfl,
      fun rest => by simp [splitStages], by simp [getElem?_findIdxOf hmem], fun ins => ?_⟩
    exact ⟨stepIns, by rw [hreplay]; rfl, hstepFree, hstepDiff⟩
  | cons q qs =>
    obtain ⟨ch, hlen, hsplit, hmap, hrep⟩ := ih (List.cons_ne_nil _ _)
    refine ⟨⟨⟨findIdxOf e (edgesOf π), hidx⟩, false, rk1, rk2⟩ :: ch, by simp [hlen],
      fun rest => by
        conv_lhs => rw [List.cons_append]; unfold splitStages
        simp only [Bool.false_eq_true, ↓reduceIte, hsplit rest],
      by simp [getElem?_findIdxOf hmem, hmap], fun ins => ?_⟩
    obtain ⟨insNew, hrepEq, hfree, hdiff⟩ := hrep (stepIns ++ ins)
    obtain ⟨hfree', hdiff'⟩ := ins_compose hstepExt hstepFree hstepDiff hfree hdiff
    exact ⟨insNew ++ stepIns, by rw [hreplay, hrepEq, List.append_assoc], hfree', hdiff'⟩

private theorem encodeStageChunk {r ℓ : ℕ} {π ρ ρ' : PartialGraphMatching (2 * n + 1)}
    (hπ : π.size ≤ r) (hρℓ : ρ.freePairs ≤ ℓ)
    {ps future : List (CountEdge (2 * n + 1))} {h : ℕ}
    (tr : QueryEdgesTrace ps ρ ρ' h) (hne : ps ≠ [])
    (hsub : ∀ e ∈ ps, π.toFun e.val.1 = some e.val.2)
    (hfut : FreshEdges ρ' future) :
    ∃ chunk : List (AuxStep r ℓ),
      chunk.length = ps.length ∧
      (∀ rest, splitStages (chunk ++ rest) = chunk :: splitStages rest) ∧
      (chunk.mapM fun st => (edgesOf π)[st.edgeIdx.val]?) = some ps ∧
      ∀ ins : List (Fin (2 * n + 1)),
        ∃ insNew : List (Fin (2 * n + 1)),
          replayStage chunk ps (insertAllEdges ρ future) ins =
            some (insertAllEdges ρ' future, insNew ++ ins) ∧
          (∀ k ∈ insNew, ρ.toFun k = none) ∧
          (∀ k, ρ'.toFun k ≠ ρ.toFun k → k ∈ insNew) := by
  let z : Fin (2 * ℓ + 1) := ⟨0, Nat.succ_pos _⟩
  induction tr with
  | nil => exact absurd rfl hne
  | @skipBoth e ps ρ ρ' h hu hv rest ih =>
    have hfutρ := hfut.of_extends rest.extends
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hu
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
    have haτ := insertAllEdges_extends hfutρ _ _ ha
    have hbτ := insertAllEdges_extends hfutρ _ _ hb
    exact encodeStageChunk_cons hπ (hsub e List.mem_cons_self) z z [] (.refl ρ)
      (fun _ h => by cases h) (fun _ h => absurd rfl h)
      (fun _ _ _ => by
        rw [replayStage, replayVertex_matched haτ]
        dsimp only
        rw [replayVertex_matched hbτ]
        rfl) rest
      (fun hne' => ih hρℓ hne' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hfut)
  | @sndOnly e ps ρ ρ' h hu hv v' hne_v hv' rest ih =>
    have hExt₁ := PartialGraphMatching.extends_insertEdge hne_v hv hv'
    have hfut₁ := hfut.of_extends rest.extends
    have hfutρ := hfut₁.of_extends hExt₁
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hu
    have haτ := insertAllEdges_extends hfutρ _ _ ha
    obtain ⟨hvτ, hv'τ, hcomm⟩ := insertAllEdges_insert_comm hne_v hv hv' hfut₁
    obtain ⟨rk2, hrk2⟩ := exists_freeRank hρℓ hfutρ hv'τ
    obtain ⟨hfree, hdiff⟩ := insertEdge_ins_spec hne_v hv hv'
    exact encodeStageChunk_cons hπ (hsub e List.mem_cons_self) z rk2 [e.val.2, v'] hExt₁
      hfree hdiff
      (fun _ _ _ => by
        rw [replayStage, replayVertex_matched haτ]
        dsimp only
        rw [replayVertex_free hvτ hrk2 hne_v hv'τ, ← hcomm]
        rfl) rest
      (fun hne' => ih (hExt₁.freePairs_le.trans hρℓ) hne'
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hfut)
  | @fstOnly e ps ρ ρ' h hu u' hne_u hu' hv rest ih =>
    have hExt₁ := PartialGraphMatching.extends_insertEdge hne_u hu hu'
    have hfut₁ := hfut.of_extends rest.extends
    have hfutρ := hfut₁.of_extends hExt₁
    obtain ⟨huτ, hu'τ, hcomm⟩ := insertAllEdges_insert_comm hne_u hu hu' hfut₁
    obtain ⟨rk1, hrk1⟩ := exists_freeRank hρℓ hfutρ hu'τ
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
    have hbτ :
        ((insertAllEdges ρ future).insertEdge e.val.1 u' hne_u huτ hu'τ).toFun e.val.2 = some b :=
      hcomm ▸ insertAllEdges_extends hfut₁ _ _ hb
    obtain ⟨hfree, hdiff⟩ := insertEdge_ins_spec hne_u hu hu'
    exact encodeStageChunk_cons hπ (hsub e List.mem_cons_self) rk1 z [e.val.1, u'] hExt₁
      hfree hdiff
      (fun _ _ _ => by
        rw [replayStage, replayVertex_free huτ hrk1 hne_u hu'τ]
        dsimp only
        rw [replayVertex_matched hbτ, ← hcomm]
        rfl) rest
      (fun hne' => ih (hExt₁.freePairs_le.trans hρℓ) hne'
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hfut)
  | @both e ps ρ ρ' h hu u' hne1 hu' hv v' hne2 hv' rest ih =>
    have hExt₁ := PartialGraphMatching.extends_insertEdge hne1 hu hu'
    have hExt₂ := PartialGraphMatching.extends_insertEdge hne2 hv hv'
    have hfut₂ := hfut.of_extends rest.extends
    have hfut₁ := hfut₂.of_extends hExt₂
    have hfutρ := hfut₁.of_extends hExt₁
    obtain ⟨huτ, hu'τ, hcomm₁⟩ := insertAllEdges_insert_comm hne1 hu hu' hfut₁
    obtain ⟨hvτ, hv'τ, hcomm₂⟩ := insertAllEdges_insert_comm hne2 hv hv' hfut₂
    obtain ⟨rk1, hrk1⟩ := exists_freeRank hρℓ hfutρ hu'τ
    obtain ⟨rk2, hrk2⟩ := exists_freeRank (hExt₁.freePairs_le.trans hρℓ) hfut₁ hv'τ
    obtain ⟨hfree₁, hdiff₁⟩ := insertEdge_ins_spec hne1 hu hu'
    obtain ⟨hfree₂, hdiff₂⟩ := insertEdge_ins_spec hne2 hv hv'
    obtain ⟨hfree, hdiff⟩ := ins_compose hExt₁ hfree₁ hdiff₁ hfree₂ hdiff₂
    exact encodeStageChunk_cons hπ (hsub e List.mem_cons_self) rk1 rk2 [e.val.2, v', e.val.1, u']
      (hExt₂.trans hExt₁) hfree hdiff
      (fun _ _ _ => by
        rw [replayStage, replayVertex_free huτ hrk1 hne1 hu'τ]
        dsimp only
        rw [← hcomm₁, replayVertex_free hvτ hrk2 hne2 hv'τ]
        dsimp only
        rw [← hcomm₂]
        rfl) rest
      (fun hne' => ih ((hExt₂.trans hExt₁).freePairs_le.trans hρℓ) hne'
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hfut)

private theorem encodeBadWitness {r ℓ : ℕ} {F : List (PartialGraphMatching (2 * n + 1))}
    (hF : ∀ π ∈ F, π.size ≤ r) {need : ℕ} {ρ : PartialGraphMatching (2 * n + 1)}
    {future : List (CountEdge (2 * n + 1))} (hρℓ : ρ.freePairs ≤ ℓ)
    (w : BadWitness F need ρ future) :
    ∃ aux : List (AuxStep r ℓ),
      aux.length = need ∧ splitStages aux ≠ [] ∧
      ∀ (ρBase : PartialGraphMatching (2 * n + 1)) (ins : List (Fin (2 * n + 1))),
        ρ.Extends ρBase →
        (∀ k ∈ ins, ρBase.toFun k = none) →
        (∀ k, ρ.toFun k ≠ ρBase.toFun k → k ∈ ins) →
        decodeChunks F (splitStages aux) (insertAllEdges ρ future) ins = some ρBase := by
  induction w with
  | @last need ρ π hneed hfc hlen =>
    obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
    set ps := (unmatchedEdges ρ π).take need
    have hfresh : FreshEdges ρ ps :=
      (FreshEdges.of_unmatchedEdges hπcons).of_sublist (List.take_sublist need _)
    have hpsSub : ∀ e ∈ ps, π.toFun e.val.1 = some e.val.2 := fun e he =>
      (mem_unmatchedEdges_iff.mp (List.mem_of_mem_take he)).1
    have hpsLen : ps.length = need := by simp [ps, List.length_take, Nat.min_eq_left hlen]
    obtain ⟨ch, hchLen, hsplit, hmap⟩ :=
      encodeLastChunk (ℓ := ℓ) (hF π hπF) (List.ne_nil_of_length_pos (by omega)) hpsSub
    refine ⟨ch, hchLen.trans hpsLen, by rw [hsplit]; exact List.cons_ne_nil _ _,
      fun ρBase ins hExtBase hinsFree hinsDiff => ?_⟩
    have hconsτ : (insertAllEdges ρ ps).Consistent π := by
      intro u v w h₁ h₂
      rcases (insertAllEdges_toFun_eq_some_iff hfresh).mp h₁ with
        hρ₁ | ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hπcons u v w hρ₁ h₂
      · exact Option.some.inj ((hpsSub e he).symm.trans h₂)
      · exact Option.some.inj ((π.symm (hpsSub e he)).symm.trans h₂)
    have hfcτ : firstConsistent F (insertAllEdges ρ ps) = some π :=
      firstConsistent_eq_of_extends hfc (insertAllEdges_extends hfresh) hconsτ
    have herase : eraseVertices (insertAllEdges ρ ps) (ps.flatMap fun e => [e.val.1,
        e.val.2]) = ρ := by
      simpa [insertAllEdges] using
        eraseVertices_insertAllEdges_append (ρ := ρ) (es₁ := ps) (es₂ := [])
        (by simpa using hfresh)
    rw [hsplit]
    conv_lhs => unfold decodeChunks
    simp only [hfcτ, hmap, herase]
    exact congrArg some (eraseVertices_eq_base hExtBase hinsFree hinsDiff)
  | @step need h ρ ρ' π future hfc hne hlt tr rest ih =>
    obtain ⟨hπF, hπcons⟩ := firstConsistent_mem_and_consistent hfc
    set ps := unmatchedEdges ρ π
    obtain ⟨auxRest, hauxLen, hauxSplitNe, hdecRest⟩ := ih (tr.extends.freePairs_le.trans hρℓ)
    have hpsSub : ∀ e ∈ ps, π.toFun e.val.1 = some e.val.2 := fun e he =>
      (mem_unmatchedEdges_iff.mp he).1
    obtain ⟨ch, hchLen, hsplitAll, hmap, hrep⟩ :=
      encodeStageChunk (ℓ := ℓ) (hF π hπF) hρℓ tr hne hpsSub rest.freshEdges
    have hsplit : splitStages (ch ++ auxRest) = ch :: splitStages auxRest := hsplitAll auxRest
    refine ⟨ch ++ auxRest, by simp [hchLen, hauxLen]; omega,
      by rw [hsplit]; exact List.cons_ne_nil _ _, fun ρBase ins hExtBase hinsFree hinsDiff => ?_⟩
    have hbigFresh : FreshEdges ρ (ps ++ future) :=
      (BadWitness.step hfc hne hlt tr rest).freshEdges
    have hτExtπ : (insertAllEdges ρ (ps ++ future)).Extends π := by
      intro u v hπ
      rw [insertAllEdges_toFun_eq_some_iff hbigFresh]
      cases hρu : ρ.toFun u with
      | some w => exact Or.inl (congrArg some (hπcons u w v hρu hπ))
      | none =>
        rcases lt_or_gt_of_ne (π.ne_self hπ).symm with hlt' | hgt'
        · exact Or.inr ⟨⟨(u, v), hlt'⟩, List.mem_append_left future
            (mem_unmatchedEdges_iff.mpr ⟨hπ, hρu⟩), Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨⟨(v, u), hgt'⟩, List.mem_append_left future
            (mem_unmatchedEdges_iff.mpr ⟨π.symm hπ, hπcons.toFun_partner_none hπ hρu⟩),
            Or.inr ⟨rfl, rfl⟩⟩
    have hfcτ : firstConsistent F (insertAllEdges ρ (ps ++ future)) = some π :=
      firstConsistent_eq_of_extends hfc (insertAllEdges_extends hbigFresh)
        (PartialGraphMatching.Consistent.of_extends (.refl _) hτExtπ)
    obtain ⟨insNew, hrepEq, hnewFree, hnewDiff⟩ := hrep ins
    rw [hsplit, decodeChunks_cons_of_ne_nil F ch hauxSplitNe hfcτ hmap
      (by rw [eraseVertices_insertAllEdges_append hbigFresh, hrepEq])]
    obtain ⟨hfree', hdiff'⟩ := ins_compose hExtBase hinsFree hinsDiff hnewFree hnewDiff
    exact hdecRest ρBase (insNew ++ ins) (tr.extends.trans hExtBase) hfree' hdiff'

/-- **`Count₂` Switching Lemma (counting form)**: for any disjunction `F` of partial graph matchings
of size `≤ r`, the number of `ℓ`-free-pair extensions `ρ` of `ρ₀` whose canonical tree has height
`≥ 2 * s` satisfies the Razborov switching bound. -/
theorem card_bad_canonTree_mul_pow_le {ρ₀ : PartialGraphMatching (2 * n + 1)} {ℓ s r : ℕ}
    {F : List (PartialGraphMatching (2 * n + 1))}
    (hF : ∀ π ∈ F, π.size ≤ r) (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ) (hℓ : ℓ ≤ ρ₀.freePairs) :
    ((ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card *
        (ρ₀.freePairs - ℓ + 1) ^ s ≤
      (ρ₀.extensions ℓ).card * (2 * r * ℓ * (2 * ℓ + 1) ^ 3) ^ s := by
  set bad := (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hinjCard : bad.card ≤ (ρ₀.extensions (ℓ - s)).card * (2 * r * (2 * ℓ + 1) ^ 2) ^ s := by
    have hex : ∀ ρ : bad, ∃ code : (ρ₀.extensions (ℓ - s)) × (Fin s → AuxStep r ℓ),
        decode F (code.1.val, code.2) = some ρ.val := fun ρ => by
      obtain ⟨hρExt, hbad⟩ := Finset.mem_filter.mp ρ.property
      obtain ⟨hExt₀, hfpρ⟩ := PartialGraphMatching.mem_extensions_iff.mp hρExt
      obtain ⟨future, hw⟩ := exists_badWitness hs1 hbad
      obtain ⟨aux, hauxLen, -, hdec⟩ := encodeBadWitness hF (le_of_eq hfpρ) hw
      let f : Fin s → AuxStep r ℓ := fun k => aux[k.val]'(hauxLen ▸ k.isLt)
      have hfList : List.ofFn f = aux :=
        List.ext_getElem (by simp [hauxLen]) fun i hi _ => by simp [f]
      have hfresh := hw.freshEdges
      have hρStarMem : insertAllEdges ρ.val future ∈ ρ₀.extensions (ℓ - s) :=
        PartialGraphMatching.mem_extensions_iff.mpr
          ⟨(insertAllEdges_extends hfresh).trans hExt₀,
            by rw [insertAllEdges_freePairs hfresh, hfpρ, hw.length_eq]⟩
      refine ⟨(⟨insertAllEdges ρ.val future, hρStarMem⟩, f), ?_⟩
      unfold decode
      rw [hfList]
      exact hdec ρ.val [] (.refl ρ.val) (fun _ h => by cases h) (fun _ h => absurd rfl h)
    classical
    choose enc henc using hex
    have hle : bad.card ≤ Fintype.card ((ρ₀.extensions (ℓ - s)) × (Fin s → AuxStep r ℓ)) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective enc fun x y h =>
        Subtype.ext (Option.some.inj ((henc x).symm.trans (h ▸ henc y)))
    rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, card_auxStep, Fintype.card_fin]
      at hle
  have hratio := PartialGraphMatching.card_extensions_sub_mul_pow_le (ρ := ρ₀) hsℓ hℓ
  calc bad.card * (ρ₀.freePairs - ℓ + 1) ^ s
      ≤ (ρ₀.extensions (ℓ - s)).card * (2 * r * (2 * ℓ + 1) ^ 2) ^ s *
          (ρ₀.freePairs - ℓ + 1) ^ s := Nat.mul_le_mul_right _ hinjCard
    _ = (ρ₀.extensions (ℓ - s)).card * (ρ₀.freePairs - ℓ + 1) ^ s *
          (2 * r * (2 * ℓ + 1) ^ 2) ^ s := by ring
    _ ≤ (ρ₀.extensions ℓ).card * (ℓ * (2 * ℓ + 1)) ^ s * (2 * r * (2 * ℓ + 1) ^ 2) ^ s :=
        Nat.mul_le_mul_right _ hratio
    _ = (ρ₀.extensions ℓ).card * ((ℓ * (2 * ℓ + 1)) * (2 * r * (2 * ℓ + 1) ^ 2)) ^ s := by
        rw [mul_assoc, ← mul_pow]
    _ = (ρ₀.extensions ℓ).card * (2 * r * ℓ * (2 * ℓ + 1) ^ 3) ^ s := by congr 2; ring

private theorem two_pow_mul_card_bad_le {ρ₀ : PartialGraphMatching (2 * n + 1)} {ℓ s r : ℕ}
    {F : List (PartialGraphMatching (2 * n + 1))}
    (hF : ∀ π ∈ F, π.size ≤ r) (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ) (hℓ32 : 32 ≤ ℓ)
    (hℓhalf : 2 * ℓ ≤ ρ₀.freePairs) (hparam : 128 * r * ℓ ^ 4 ≤ ρ₀.freePairs) :
    2 ^ s * ((ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card ≤
      (ρ₀.extensions ℓ).card := by
  set bad := (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height
  have hbase : 2 * (2 * r * ℓ * (2 * ℓ + 1) ^ 3) ≤ ρ₀.freePairs - ℓ + 1 := by
    have hcube : (2 * ℓ + 1) ^ 3 ≤ 9 * ℓ ^ 3 := by
      have hsq : 32 * ℓ ^ 2 ≤ ℓ ^ 3 := by
        calc 32 * ℓ ^ 2 ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_right _ hℓ32
          _ = ℓ ^ 3 := by ring
      nlinarith
    have h36 : 2 * (2 * r * ℓ * (2 * ℓ + 1) ^ 3) ≤ 64 * r * ℓ ^ 4 := by
      calc 2 * (2 * r * ℓ * (2 * ℓ + 1) ^ 3)
          = 4 * r * ℓ * (2 * ℓ + 1) ^ 3 := by ring
        _ ≤ 4 * r * ℓ * (9 * ℓ ^ 3) := Nat.mul_le_mul_left _ hcube
        _ = 36 * r * ℓ ^ 4 := by ring
        _ ≤ 64 * r * ℓ ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h128 : 128 * r * ℓ ^ 4 = 2 * (64 * r * ℓ ^ 4) := by ring
    omega
  have hmul : (2 ^ s * bad.card) * (ρ₀.freePairs - ℓ + 1) ^ s ≤
      (ρ₀.extensions ℓ).card * (ρ₀.freePairs - ℓ + 1) ^ s :=
    calc (2 ^ s * bad.card) * (ρ₀.freePairs - ℓ + 1) ^ s
        = 2 ^ s * (bad.card * (ρ₀.freePairs - ℓ + 1) ^ s) := by ring
      _ ≤ 2 ^ s * ((ρ₀.extensions ℓ).card * (2 * r * ℓ * (2 * ℓ + 1) ^ 3) ^ s) :=
          Nat.mul_le_mul_left _ (card_bad_canonTree_mul_pow_le hF hs1 hsℓ (by omega))
      _ = (ρ₀.extensions ℓ).card * (2 * (2 * r * ℓ * (2 * ℓ + 1) ^ 3)) ^ s := by
          rw [← mul_assoc, mul_comm (2 ^ s), mul_assoc, ← mul_pow]
      _ ≤ (ρ₀.extensions ℓ).card * (ρ₀.freePairs - ℓ + 1) ^ s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase s)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))

/-- **Ajtai / BIKPP `Count₂` Switching Lemma**: for a family `ℱ` of `< 2 ^ s` disjunctions of
partial graph matchings of size `≤ r` on `2 * n + 1` vertices, when `32 ≤ ℓ`,
`2 * ℓ ≤ ρ₀.freePairs`, and `128 * r * ℓ ^ 4 ≤ ρ₀.freePairs`, there exists `ρ ∈ ρ₀.extensions ℓ`
collapsing every `canonTree F ρ` to height `< 2 * s`. -/
theorem exists_extension_canonTree_height_lt {ρ₀ : PartialGraphMatching (2 * n + 1)} {ℓ s r : ℕ}
    {ℱ : Finset (List (PartialGraphMatching (2 * n + 1)))}
    (hℱwidth : ∀ F ∈ ℱ, ∀ π ∈ F, π.size ≤ r) (hℱcard : ℱ.card < 2 ^ s)
    (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ) (hℓ32 : 32 ≤ ℓ)
    (hℓhalf : 2 * ℓ ≤ ρ₀.freePairs) (hparam : 128 * r * ℓ ^ 4 ≤ ρ₀.freePairs) :
    ∃ ρ ∈ ρ₀.extensions ℓ, ∀ F ∈ ℱ, (canonTree F ρ).height < 2 * s := by
  by_contra hnone
  push Not at hnone
  have hcov : ρ₀.extensions ℓ ⊆ ℱ.biUnion fun F =>
      (ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height := fun ρ hρ => by
    obtain ⟨F, hF, hge⟩ := hnone ρ hρ
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨hρ, hge⟩⟩
  have hsum := Finset.sum_le_card_nsmul ℱ
    (fun F => 2 ^ s * ((ρ₀.extensions ℓ).filter fun ρ => 2 * s ≤ (canonTree F ρ).height).card)
    (ρ₀.extensions ℓ).card
    fun F hF => two_pow_mul_card_bad_le (hℱwidth F hF) hs1 hsℓ hℓ32 hℓhalf hparam
  rw [← Finset.mul_sum, smul_eq_mul] at hsum
  have hle := (Nat.mul_le_mul_left (2 ^ s)
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)).trans hsum
  exact (Nat.le_of_mul_le_mul_right hle
    (Finset.card_pos.mpr (PartialGraphMatching.extensions_nonempty ρ₀ (by omega)))).not_gt hℱcard

end Switching

/-! ### Part 4: `k`-evaluation and exponential bounded-depth `DMFrege` & `Frege` lower bounds -/

section LowerBound

/-- Generalized backwards stage budget across switching stages:
`stageBound C s 0 = 32 * s` and `stageBound C s (k + 1) = C * s * (stageBound C s k) ^ 4`. -/
private def stageBound (C s : ℕ) : ℕ → ℕ
  | 0 => 32 * s
  | k + 1 => C * s * (stageBound C s k) ^ 4

private theorem thirtytwo_mul_le_stageBound {C : ℕ} (hC : 32 ≤ C) (s k : ℕ) (hs : 1 ≤ s) :
    32 * s ≤ stageBound C s k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold stageBound
    have hpow : 1 ≤ (stageBound C s k) ^ 4 := Nat.pow_pos (by omega)
    have hmul : C * s ≤ C * s * (stageBound C s k) ^ 4 := Nat.le_mul_of_pos_right _ hpow
    have hcs : 32 * s ≤ C * s := Nat.mul_le_mul_right s hC
    omega

private theorem stageBound_le_pow {C : ℕ} (hC : 32 ≤ C) (s k : ℕ) (hs : 1 ≤ s) :
    stageBound C s k ≤ (C * s) ^ (2 * 4 ^ k) := by
  have hCs : 1 ≤ C * s := Nat.mul_pos (by omega) hs
  have hstrong : stageBound C s k ≤ (C * s) ^ (2 * 4 ^ k - 1) := by
    induction k with
    | zero => exact (Nat.mul_le_mul_right s hC).trans (by simp)
    | succ k ih =>
      have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      calc stageBound C s (k + 1)
          = C * s * (stageBound C s k) ^ 4 := rfl
        _ ≤ C * s * ((C * s) ^ (2 * 4 ^ k - 1)) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ih 4)
        _ = (C * s) ^ (1 + 4 * (2 * 4 ^ k - 1)) := by
            rw [← pow_mul, ← pow_succ', add_comm, mul_comm 4]
        _ ≤ (C * s) ^ (2 * 4 ^ (k + 1) - 1) :=
            Nat.pow_le_pow_right hCs (by rw [pow_succ]; omega)
  exact hstrong.trans (Nat.pow_le_pow_right hCs (Nat.sub_le _ 1))

private theorem stageBound_le_of_floor {C : ℕ} (hC : 32 ≤ C) (n d : ℕ)
    (hn : C ^ (2 * 4 ^ d) ≤ n) :
    let s := Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C
    1 ≤ s ∧ stageBound C s d ≤ n := by
  set k : ℕ := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by push_cast [k]; rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  have hfloorC : C ≤ Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) :=
    Nat.le_floor ((PHP.pow_le_iff_le_rpow_one_div hkpos).mp hn)
  set s := Nat.floor ((n : ℝ) ^ (1 / (k : ℝ))) / C
  have hs1 : 1 ≤ s := Nat.div_pos hfloorC (by omega)
  have hCs : ((C * s : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    (Nat.cast_le.mpr (Nat.mul_div_le _ C)).trans (Nat.floor_le (by positivity))
  have hpow : (C * s) ^ k ≤ n := (PHP.pow_le_iff_le_rpow_one_div hkpos).mpr hCs
  simpa [s, hkcast] using And.intro hs1 ((stageBound_le_pow hC s d hs1).trans hpow)

/-- For every constant `C ≥ 1`, depth `d`, and exponent `c`, the stretched exponential
`2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / C)` eventually dominates `n ^ c`. -/
theorem exists_forall_pow_lt_two_pow_floor_div {C : ℕ} (hC : 1 ≤ C) (d c : ℕ) :
    ∃ n₀ : ℕ, C ^ (2 * 4 ^ d) ≤ n₀ ∧
      ∀ n ≥ n₀, n ^ c < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / C) := by
  set k := 2 * 4 ^ d
  have hkcast : (k : ℝ) = (2 * 4 ^ d : ℝ) := by push_cast [k]; rfl
  have hkpos : 0 < k := by
    have := Nat.one_le_pow d 4 (by omega)
    omega
  obtain ⟨s₀, hs₀1, hs₀⟩ := PHP.exists_forall_pow_lt_two_pow C (c * k)
  refine ⟨(C * s₀) ^ k, Nat.pow_le_pow_left (Nat.le_mul_of_pos_right C hs₀1) k, fun n hn => ?_⟩
  set x : ℝ := (n : ℝ) ^ (1 / (k : ℝ))
  set s := Nat.floor x / C
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hsge : s₀ ≤ s := (Nat.le_div_iff_mul_le hC).mpr <| by
    rw [mul_comm]
    exact Nat.le_floor ((PHP.pow_le_iff_le_rpow_one_div hkpos).mp hn)
  have hnlt : n < (C * (s + 1)) ^ k := by
    by_contra hge
    have hfl : C * (s + 1) ≤ Nat.floor x :=
      Nat.le_floor ((PHP.pow_le_iff_le_rpow_one_div hkpos).mp (not_lt.mp hge))
    have hdiv := Nat.lt_div_mul_add (a := Nat.floor x) (b := C) hC
    change Nat.floor x < s * C + C at hdiv
    nlinarith
  have hgoal : n ^ c < 2 ^ s :=
    (Nat.pow_le_pow_left hnlt.le c).trans_lt (by rw [← pow_mul, mul_comm k c]; exact hs₀ s hsge)
  simpa [s, x, hkcast] using hgoal

/-- Abstract depth-`j` matching-tree `k`-evaluation over a `TreeSystem`. -/
private structure TreeKEval {V R T : Type*} (S : GraphMatchingTree.TreeSystem R T) (s : ℕ)
    (𝒮 : Finset (DMFormula V)) (j : ℕ) where
  ρ : R
  tree : DMFormula V → T
  heightLt : ∀ f ∈ 𝒮, f.depth ≤ j → S.height (tree f) < 2 * s
  treeNeg : ∀ f, tree f.neg = S.neg (tree f)
  treeOrNil : tree (.or []) = S.leaf false
  evalOrIff : ∀ f ∈ 𝒮, f.depth ≤ j → ∀ fs, f = .or fs →
    ∀ τ, S.extendsRel τ ρ → ∀ b, S.leaves τ (tree f) = [(τ, b)] →
      (b = true ↔ ∃ g ∈ fs, S.leaves τ (tree g) = [(τ, true)])

namespace TreeKEval

private theorem extendByTree {R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {π : R} {t : T}
    (hht : S.height t ≤ S.freeCount π) :
    ∃ τ b, S.extendsRel τ π ∧ S.freeCount π - S.height t ≤ S.freeCount τ ∧
      S.leaves τ t = [(τ, b)] := by
  obtain ⟨τ, b, hmem⟩ := S.exists_mem_leaves_of_height_le hht
  obtain ⟨hExt, hfree⟩ := S.extends_and_free_sub_le hmem
  exact ⟨τ, b, hExt, hfree, S.leaves_of_extends_mem_leaves hmem (S.extends_refl τ)⟩

private theorem extendByList {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {π : R} {fs : List (DMFormula V)}
    (hfs : ∀ f ∈ fs, f ∈ 𝒮 ∧ f.depth ≤ d) (hfree : fs.length * (2 * s) ≤ S.freeCount π) :
    ∃ τ, S.extendsRel τ π ∧ S.freeCount π - fs.length * (2 * s) ≤ S.freeCount τ ∧
      ∀ f ∈ fs, ∃ b, S.leaves τ (E.tree f) = [(τ, b)] := by
  induction fs generalizing π with
  | nil => exact ⟨π, S.extends_refl π, by simp, fun _ h => by cases h⟩
  | cons a l ih =>
    have ha := hfs a (List.mem_cons_self ..)
    have hht : S.height (E.tree a) < 2 * s := E.heightLt a ha.1 ha.2
    simp only [List.length_cons, Nat.add_mul, one_mul] at hfree ⊢
    obtain ⟨π₁, ba, hExt₁, hfree₁, hleaf₁⟩ :=
      extendByTree (S := S) (π := π) (t := E.tree a) (by omega)
    obtain ⟨τ, hExt₂, hfree₂, hdec⟩ := ih (π := π₁)
      (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) (by omega)
    refine ⟨τ, S.extends_trans hExt₂ hExt₁, by omega, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hl
    · have hmem₁ : (π₁, ba) ∈ S.leaves π₁ (E.tree f) := by
        rw [hleaf₁]; exact List.mem_cons_self ..
      exact ⟨ba, S.leaves_of_extends_mem_leaves hmem₁ hExt₂⟩
    · exact hdec f hl

private theorem extendFromLeaf {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    {f : DMFormula V} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) (fs : List (DMFormula V)) (hlen : fs.length ≤ 14)
    (hfs : ∀ g ∈ fs, g ∈ 𝒮 ∧ g.depth ≤ d) :
    ∃ τ : R, S.extendsRel τ π ∧ S.extendsRel τ E.ρ ∧
      (15 - fs.length) * (2 * s) ≤ S.freeCount τ ∧
      S.leaves τ (E.tree f) = [(τ, b)] ∧
      ∀ g ∈ fs, ∃ bg, S.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨hπExt, hπfreeSub⟩ := S.extends_and_free_sub_le hleaf
  have hht := E.heightLt f hfS hfdep
  obtain ⟨τ, hτρ, hτfree, hdec⟩ :=
    E.extendByList (π := π) hfs ((Nat.mul_le_mul_right (2 * s) (by omega)).trans (by omega))
  exact ⟨τ, hτρ, S.extends_trans hτρ hπExt, by rw [Nat.sub_mul]; omega,
    S.leaves_of_extends_mem_leaves hleaf hτρ, hdec⟩

private theorem extendFromLeaf1 {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g : DMFormula V} (hfS : f ∈ 𝒮) (hgS : g ∈ 𝒮)
    {π : R} {b : Bool} (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ bg, S.extendsRel τ π ∧ S.extendsRel τ E.ρ ∧ 28 * s ≤ S.freeCount τ ∧
      S.leaves τ (E.tree f) = [(τ, b)] ∧ S.leaves τ (E.tree g) = [(τ, bg)] := by
  obtain ⟨τ, hτπ, hτρ, hτf, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g] (by simp) fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨hgS, hdepS _ hgS⟩
  obtain ⟨bg, hbg⟩ := hdec g (List.mem_cons_self ..)
  exact ⟨τ, bg, hτπ, hτρ, by simp at hτf; omega, hdet, hbg⟩

private theorem extendFromLeaf2 {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g₁ g₂ : DMFormula V}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂, S.extendsRel τ E.ρ ∧ S.leaves τ (E.tree f) = [(τ, b)] ∧
      S.leaves τ (E.tree g₁) = [(τ, b₁)] ∧ S.leaves τ (E.tree g₂) = [(τ, b₂)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g₁, g₂] (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hg₁S, hdepS _ hg₁S⟩
      · exact ⟨hg₂S, hdepS _ hg₂S⟩
  obtain ⟨b₁, hb₁⟩ := hdec g₁ (List.mem_cons_self ..)
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨τ, b₁, b₂, hτρ, hdet, hb₁, hb₂⟩

private theorem extendFromLeaf3 {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hdepS : ∀ x ∈ 𝒮, x.depth ≤ d) {f g₁ g₂ g₃ : DMFormula V}
    (hfS : f ∈ 𝒮) (hg₁S : g₁ ∈ 𝒮) (hg₂S : g₂ ∈ 𝒮) (hg₃S : g₃ ∈ 𝒮) {π : R} {b : Bool}
    (hleaf : (π, b) ∈ S.leaves E.ρ (E.tree f)) :
    ∃ τ b₁ b₂ b₃, S.extendsRel τ E.ρ ∧ S.leaves τ (E.tree f) = [(τ, b)] ∧
      S.leaves τ (E.tree g₁) = [(τ, b₁)] ∧ S.leaves τ (E.tree g₂) = [(τ, b₂)] ∧
      S.leaves τ (E.tree g₃) = [(τ, b₃)] := by
  obtain ⟨τ, -, hτρ, -, hdet, hdec⟩ := E.extendFromLeaf hfree hfS (hdepS _ hfS) hleaf
    [g₁, g₂, g₃] (by simp) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hg₁S, hdepS _ hg₁S⟩
      · exact ⟨hg₂S, hdepS _ hg₂S⟩
      · exact ⟨hg₃S, hdepS _ hg₃S⟩
  obtain ⟨b₁, hb₁⟩ := hdec g₁ (List.mem_cons_self ..)
  obtain ⟨b₂, hb₂⟩ := hdec g₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨b₃, hb₃⟩ :=
    hdec g₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact ⟨τ, b₁, b₂, b₃, hτρ, hdet, hb₁, hb₂, hb₃⟩

private theorem eval_eq_true_of_isValid {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T}
    {s d : ℕ} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {f : DMFormula V}
    (hval : S.IsValid E.ρ (E.tree f)) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) : b = true :=
  (hval.mono hτρ) τ b (hleaf ▸ List.mem_cons_self ..)

private theorem exists_true_child_of_isValid {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T}
    {s d : ℕ} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {fs : List (DMFormula V)}
    (hS : .or fs ∈ 𝒮) (hdep : (DMFormula.or fs).depth ≤ d)
    (hval : S.IsValid E.ρ (E.tree (.or fs))) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree (.or fs)) = [(τ, b)]) :
    ∃ x ∈ fs, S.leaves τ (E.tree x) = [(τ, true)] := by
  have hb := E.eval_eq_true_of_isValid hval hτρ hleaf
  subst hb
  exact (E.evalOrIff _ hS hdep fs rfl τ hτρ true hleaf).mp rfl

private theorem eval_neg_iff {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {τ : R} {f : DMFormula V} {b : Bool}
    (h : S.leaves τ (E.tree f) = [(τ, b)]) : S.leaves τ (E.tree f.neg) = [(τ, !b)] := by
  rw [E.treeNeg, S.leaves_neg, h]; rfl

private theorem eval_disjuncts_iff {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {f : DMFormula V}
    (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {b : Bool} (hleaf : S.leaves τ (E.tree f) = [(τ, b)]) :
    b = true ↔ ∃ g ∈ f.disjuncts, S.leaves τ (E.tree g) = [(τ, true)] := by
  cases f with
  | or fs => exact E.evalOrIff (.or fs) hfS hfdep fs rfl τ hτρ b hleaf
  | lit _ _ | and _ =>
    simp only [DMFormula.disjuncts, List.mem_singleton, exists_eq_left, hleaf, List.singleton_inj,
      Prod.mk.injEq, true_and]

private theorem eval_mkOr_two {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮)
    (hZS : DMFormula.mkOr [X, Y] ∈ 𝒮) (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d)
    (hZd : (DMFormula.mkOr [X, Y]).depth ≤ d) {τ : R} (hτρ : S.extendsRel τ E.ρ)
    {bX bY bZ : Bool} (hX : S.leaves τ (E.tree X) = [(τ, bX)])
    (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkOr [X, Y])) = [(τ, bZ)]) :
    bZ = (bX || bY) := by
  have hnorm : ∀ f ∈ [X, Y], f.IsNormal := fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> assumption
  have hdisj : (DMFormula.mkOr [X, Y]).disjuncts = X.disjuncts ++ Y.disjuncts := by
    rw [DMFormula.disjuncts_mkOr_of_isNormal hnorm]; simp [DMFormula.flattenOr]
  rw [Bool.eq_iff_iff, Bool.or_eq_true, E.eval_disjuncts_iff hZS hZd hτρ hZ, hdisj,
    E.eval_disjuncts_iff hXS hXd hτρ hX, E.eval_disjuncts_iff hYS hYd hτρ hY]
  constructor
  · rintro ⟨g, hg, hgleaf⟩
    rcases List.mem_append.mp hg with h1 | h2
    · exact Or.inl ⟨g, h1, hgleaf⟩
    · exact Or.inr ⟨g, h2, hgleaf⟩
  · rintro (⟨g, hg, hgleaf⟩ | ⟨g, hg, hgleaf⟩)
    · exact ⟨g, List.mem_append_left _ hg, hgleaf⟩
    · exact ⟨g, List.mem_append_right _ hg, hgleaf⟩

private theorem eval_mkImp {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮) (hZS : DMFormula.mkImp X Y ∈ 𝒮)
    (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d) (hZd : (DMFormula.mkImp X Y).depth ≤ d)
    {τ : R} (hτρ : S.extendsRel τ E.ρ) {bX bY bZ : Bool}
    (hX : S.leaves τ (E.tree X) = [(τ, bX)]) (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkImp X Y)) = [(τ, bZ)]) :
    bZ = (!bX || bY) :=
  E.eval_mkOr_two hXn.neg hYn (hneg X hXS) hYS hZS (by simpa using hXd) hYd hZd hτρ
    (E.eval_neg_iff hX) hY hZ

private theorem eval_mkAnd_two {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) {X Y : DMFormula V}
    (hXn : X.IsNormal) (hYn : Y.IsNormal) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hXS : X ∈ 𝒮) (hYS : Y ∈ 𝒮) (hZS : DMFormula.mkAnd [X, Y] ∈ 𝒮)
    (hXd : X.depth ≤ d) (hYd : Y.depth ≤ d) (hZd : (DMFormula.mkAnd [X, Y]).depth ≤ d)
    {τ : R} (hτρ : S.extendsRel τ E.ρ) {bX bY bZ : Bool}
    (hX : S.leaves τ (E.tree X) = [(τ, bX)]) (hY : S.leaves τ (E.tree Y) = [(τ, bY)])
    (hZ : S.leaves τ (E.tree (DMFormula.mkAnd [X, Y])) = [(τ, bZ)]) :
    bZ = (bX && bY) := by
  have hZneg : S.leaves τ (E.tree (DMFormula.mkOr [X.neg, Y.neg])) = [(τ, !bZ)] := by
    have h1 := E.eval_neg_iff hZ; simpa [DMFormula.mkAnd] using h1
  have hSneg : DMFormula.mkOr [X.neg, Y.neg] ∈ 𝒮 := by
    have := hneg _ hZS; simpa [DMFormula.mkAnd] using this
  have hDneg : (DMFormula.mkOr [X.neg, Y.neg]).depth ≤ d := by
    have := hZd; simpa [DMFormula.mkAnd] using this
  have hor := E.eval_mkOr_two hXn.neg hYn.neg (hneg X hXS) (hneg Y hYS) hSneg
    (by simpa using hXd) (by simpa using hYd) hDneg hτρ
    (E.eval_neg_iff hX) (E.eval_neg_iff hY) hZneg
  cases bX <;> cases bY <;> cases bZ <;> simp at hor ⊢

private theorem isValid_andIntro {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula V)}
    (hconclS : DMFormula.or (.and gs :: fs) ∈ 𝒮)
    (hpremS : ∀ g ∈ gs, DMFormula.or (g :: fs) ∈ 𝒮)
    (hpremVal : ∀ g ∈ gs, S.IsValid E.ρ (E.tree (.or (g :: fs)))) :
    S.IsValid E.ρ (E.tree (.or (.and gs :: fs))) := by
  intro π b hleaf
  have handS := hchildS _ hconclS (.and gs) (List.mem_cons_self ..)
  obtain ⟨τ, ba, hτπ, hτρ, hτfree, hdet, hba⟩ :=
    E.extendFromLeaf1 hEfree hdepS hconclS handS hleaf
  by_cases hbaT : ba = true
  · subst hbaT
    exact (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr
      ⟨.and gs, List.mem_cons_self .., hba⟩
  · have hbaF : ba = false := Bool.eq_false_iff.mpr hbaT
    subst hbaF
    have horNegS : DMFormula.or (gs.map DMFormula.neg) ∈ 𝒮 :=
      DMFormula.neg_and gs ▸ hnegS _ handS
    have hnegTrue : S.leaves τ (E.tree (.or (gs.map DMFormula.neg))) = [(τ, true)] :=
      DMFormula.neg_and gs ▸ E.eval_neg_iff hba
    obtain ⟨gn, hgn, hgnleaf⟩ :=
      (E.evalOrIff _ horNegS (hdepS _ horNegS) _ rfl τ hτρ true hnegTrue).mp rfl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgn
    have hgFalse : S.leaves τ (E.tree g) = [(τ, false)] :=
      DMFormula.neg_neg g ▸ E.eval_neg_iff hgnleaf
    have hpgS := hpremS g hg
    obtain ⟨τ', hτ'τ, -, hdec'⟩ := E.extendByList (π := τ) (fs := [.or (g :: fs)])
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨hpgS, hdepS _ hpgS⟩)
      (by simp; omega)
    obtain ⟨bp, hbp⟩ := hdec' _ (List.mem_cons_self ..)
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpgS (hdepS _ hpgS)
      (hpremVal g hg) (S.extends_trans hτ'τ hτρ) hbp
    rcases List.mem_cons.mp hx with rfl | hxfs
    · have hdetg := S.leaves_of_extends_mem_leaves (hgFalse ▸ List.mem_cons_self ..) hτ'τ
      rw [hxleaf] at hdetg
      simp at hdetg
    · have hdet' := S.leaves_of_extends_mem_leaves hleaf (S.extends_trans hτ'τ hτπ)
      exact (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ' (S.extends_trans hτ'τ hτρ)
        b hdet').mpr ⟨x, List.mem_cons_of_mem _ hxfs, hxleaf⟩

private theorem isValid_cut {V R T : Type*} {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d) (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {fs gs : List (DMFormula V)} {a : DMFormula V}
    (hconclS : DMFormula.or (fs ++ gs) ∈ 𝒮)
    (h1S : DMFormula.or (a :: fs) ∈ 𝒮) (h2S : DMFormula.or (a.neg :: gs) ∈ 𝒮)
    (hval1 : S.IsValid E.ρ (E.tree (.or (a :: fs))))
    (hval2 : S.IsValid E.ρ (E.tree (.or (a.neg :: gs)))) :
    S.IsValid E.ρ (E.tree (.or (fs ++ gs))) := by
  intro π b hleaf
  have haS := hchildS _ h1S a (List.mem_cons_self ..)
  obtain ⟨τ, ba, b1, b2, hτρ, hdet, hba, hb1, hb2⟩ :=
    E.extendFromLeaf3 hEfree hdepS hconclS haS h1S h2S hleaf
  refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
  have cutSide {g : DMFormula V} {xs : List (DMFormula V)} {bx : Bool}
      (hgS : DMFormula.or (g :: xs) ∈ 𝒮) (hval : S.IsValid E.ρ (E.tree (.or (g :: xs))))
      (hbx : S.leaves τ (E.tree (.or (g :: xs))) = [(τ, bx)])
      (hgfalse : S.leaves τ (E.tree g) = [(τ, false)])
      (hsub : ∀ x ∈ xs, x ∈ fs ++ gs) :
      ∃ x ∈ fs ++ gs, S.leaves τ (E.tree x) = [(τ, true)] := by
    obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hgS (hdepS _ hgS) hval hτρ hbx
    rcases List.mem_cons.mp hx with rfl | hxxs
    · simp [hgfalse] at hxleaf
    · exact ⟨x, hsub x hxxs, hxleaf⟩
  cases ba with
  | false =>
    exact cutSide h1S hval1 hb1 hba (fun _ h => List.mem_append_left _ h)
  | true =>
    exact cutSide h2S hval2 hb2 (E.eval_neg_iff hba) (fun _ h => List.mem_append_right _ h)

end TreeKEval

private theorem not_refutable_of_treeKEval_dm {V R T : Type*}
    {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {Γ L : List (DMFormula V)} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d)
    (hEfree : 32 * s ≤ S.freeCount E.ρ) (hmemS : ∀ f ∈ L, f ∈ 𝒮)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮)
    (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) (hproof : PHP.DMFrege.IsProof Γ L) (href : .or [] ∈ L)
    (hhyp : ∀ γ ∈ Γ, γ ∈ 𝒮 → S.IsValid E.ρ (E.tree γ)) : False := by
  have stepCons {a : DMFormula V} {L₀ : List (DMFormula V)}
      (ih : (∀ x ∈ L₀, x ∈ 𝒮) → ∀ x ∈ L₀, S.IsValid E.ρ (E.tree x))
      (ha : (∀ x ∈ L₀, x ∈ 𝒮) → (∀ x ∈ L₀, S.IsValid E.ρ (E.tree x)) → a ∈ 𝒮 →
        S.IsValid E.ρ (E.tree a))
      (hsub : ∀ x ∈ a :: L₀, x ∈ 𝒮) : ∀ x ∈ a :: L₀, S.IsValid E.ρ (E.tree x) :=
    let hsub₀ : ∀ x ∈ L₀, x ∈ 𝒮 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    List.forall_mem_cons.mpr ⟨ha hsub₀ (ih hsub₀) (hsub a (List.mem_cons_self ..)), ih hsub₀⟩
  have hvalid : ∀ L', PHP.DMFrege.IsProof Γ L' → (∀ f ∈ L', f ∈ 𝒮) →
      ∀ f ∈ L', S.IsValid E.ρ (E.tree f) := by
    intro L' hp
    induction hp with
    | nil =>
      intro _ _ hm
      cases hm
    | hyp _ hγ ih => exact stepCons ih fun _ _ haS => hhyp _ hγ haS
    | excludedMiddle g _ ih =>
      refine stepCons ih fun _ _ horS π b hleaf => ?_
      obtain ⟨τ, bg, -, hτρ, -, hdet, hbg⟩ :=
        E.extendFromLeaf1 hEfree hdepS horS (hchildS _ horS g (List.mem_cons_self ..)) hleaf
      refine (E.evalOrIff _ horS (hdepS _ horS) _ rfl τ hτρ b hdet).mpr ?_
      cases bg with
      | true => exact ⟨g, List.mem_cons_self .., hbg⟩
      | false => exact ⟨g.neg, List.mem_cons_of_mem _ (List.mem_cons_self ..), E.eval_neg_iff hbg⟩
    | weaken _ hmem hsublist ih =>
      refine stepCons ih fun hsub₀ ih₀ hgsS π b hleaf => ?_
      have hfsS := hsub₀ _ hmem
      obtain ⟨τ, bf, -, hτρ, -, hdet, hbf⟩ := E.extendFromLeaf1 hEfree hdepS hgsS hfsS hleaf
      obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hfsS (hdepS _ hfsS) (ih₀ _ hmem)
        hτρ hbf
      exact (E.evalOrIff _ hgsS (hdepS _ hgsS) _ rfl τ hτρ b hdet).mpr ⟨x, hsublist x hx, hxleaf⟩
    | @orMerge _ fs₁ fs₂ fs₃ _ hmem ih =>
      refine stepCons ih fun hsub₀ ih₀ hconclS π b hleaf => ?_
      have hpremS := hsub₀ _ hmem
      have hfs₂S := hchildS _ hpremS (.or fs₂) (by simp)
      obtain ⟨τ, bp, -, hτρ, -, hdet, hbp⟩ := E.extendFromLeaf1 hEfree hdepS hconclS hpremS hleaf
      obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpremS (hdepS _ hpremS)
        (ih₀ _ hmem) hτρ hbp
      refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h1 | rfl) | h3
      · exact ⟨x, by simp [h1], hxleaf⟩
      · obtain ⟨y, hy, hyleaf⟩ :=
          (E.evalOrIff _ hfs₂S (hdepS _ hfs₂S) fs₂ rfl τ hτρ true hxleaf).mp rfl
        exact ⟨y, by simp [hy], hyleaf⟩
      · exact ⟨x, by simp [h3], hxleaf⟩
    | @orUnmerge _ fs₁ fs₂ fs₃ _ hmem ih =>
      refine stepCons ih fun hsub₀ ih₀ hconclS π b hleaf => ?_
      have hpremS := hsub₀ _ hmem
      have hfs₂S := hchildS _ hconclS (.or fs₂) (by simp)
      obtain ⟨τ, bp, b2, hτρ, hdet, hbp, hb2⟩ :=
        E.extendFromLeaf2 hEfree hdepS hconclS hpremS hfs₂S hleaf
      obtain ⟨x, hx, hxleaf⟩ := E.exists_true_child_of_isValid hpremS (hdepS _ hpremS)
        (ih₀ _ hmem) hτρ hbp
      refine (E.evalOrIff _ hconclS (hdepS _ hconclS) _ rfl τ hτρ b hdet).mpr ?_
      simp only [List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact ⟨x, by simp [h1], hxleaf⟩
      · have hb2True := (E.evalOrIff _ hfs₂S (hdepS _ hfs₂S) fs₂ rfl τ hτρ b2 hb2).mpr
          ⟨x, h2, hxleaf⟩
        subst hb2True
        exact ⟨.or fs₂, by simp, hb2⟩
      · exact ⟨x, by simp [h3], hxleaf⟩
    | @andIntro _ fs gs _ hprem ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        E.isValid_andIntro hEfree hnegS hchildS hdepS hconclS
          (fun g hg => hsub₀ _ (hprem g hg)) (fun g hg => ih₀ _ (hprem g hg))
    | @cut _ fs gs a _ h1 h2 ih =>
      exact stepCons ih fun hsub₀ ih₀ hconclS =>
        E.isValid_cut hEfree hchildS hdepS hconclS (hsub₀ _ h1) (hsub₀ _ h2) (ih₀ _ h1) (ih₀ _ h2)
  have hbot : S.IsValid E.ρ (E.tree (.or [])) := hvalid L hproof hmemS (.or []) href
  rw [E.treeOrNil] at hbot
  exact S.not_isValid_leaf_false E.ρ hbot

private structure CountTwoKEval (n s : ℕ) (𝒮 : Finset (DMFormula (CountEdge (2 * n + 1))))
    (j : ℕ) extends TreeKEval (GraphMatchingTree.countTwoTreeSystem n) s 𝒮 j where
  treeLitTrue : ∀ e : CountEdge (2 * n + 1),
    tree (.lit e true) = .queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))

private def baseTree (n : ℕ) :
    DMFormula (CountEdge (2 * n + 1)) → GraphMatchingTree (2 * n + 1)
  | .lit e true => .queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))
  | .lit e false => (GraphMatchingTree.queryVertex e.val.1 fun u =>
      .leaf (decide (u = e.val.2))).neg
  | .or _ => .leaf false
  | .and _ => .leaf true

private theorem baseTree_neg (n : ℕ) (f : DMFormula (CountEdge (2 * n + 1))) :
    baseTree n f.neg = (baseTree n f).neg := by
  cases f with
  | lit e pos =>
    cases pos
    · rw [DMFormula.neg_lit, Bool.not_false, baseTree, baseTree, GraphMatchingTree.neg_neg]
    · rw [DMFormula.neg_lit]; rfl
  | or fs => rw [DMFormula.neg_or]; rfl
  | and fs => rw [DMFormula.neg_and]; rfl

private theorem height_baseTree_lit (n : ℕ) (e : CountEdge (2 * n + 1)) (pos : Bool) :
    (baseTree n (.lit e pos)).height = 1 := by
  cases pos
  · change
      ((GraphMatchingTree.queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))).neg).height = 1
    rw [GraphMatchingTree.height_neg, GraphMatchingTree.height]; simp
  · change (GraphMatchingTree.queryVertex e.val.1 fun u => .leaf (decide (u = e.val.2))).height = 1
    rw [GraphMatchingTree.height]; simp

private def mkBaseCountTwoKEval (n s : ℕ) (hs : 1 ≤ s)
    (𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))) : CountTwoKEval n s 𝒮 0 where
  ρ := PartialGraphMatching.empty
  tree := baseTree n
  heightLt := fun f _ hdep => by
    cases f with
    | lit e pos => change (baseTree n (.lit e pos)).height < 2 * s; rw [height_baseTree_lit]; omega
    | or fs => simp [GraphMatchingTree.countTwoTreeSystem, baseTree]; omega
    | and fs => simp [GraphMatchingTree.countTwoTreeSystem, baseTree]; omega
  treeNeg := baseTree_neg n
  treeOrNil := rfl
  evalOrIff := fun f _ hdep fs hf τ _ b hleaf => by
    subst hf
    cases fs with
    | nil =>
      simp only [GraphMatchingTree.countTwoTreeSystem, baseTree, GraphMatchingTree.leaves_leaf,
        List.singleton_inj, Prod.mk.injEq, true_and] at hleaf
      subst hleaf; simp
    | cons _ _ => rw [DMFormula.depth_or_cons] at hdep; omega
  treeLitTrue := fun _ => rfl

private def dnfOf {n s j : ℕ} {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))}
    (E : CountTwoKEval n s 𝒮 j) (fs : List (DMFormula (CountEdge (2 * n + 1)))) :
    List (PartialGraphMatching (2 * n + 1)) :=
  fs.flatMap fun g =>
    ((GraphMatchingTree.leaves E.ρ (E.tree g)).filter Prod.snd).map fun p =>
      PartialGraphMatching.diffMatching p.1 E.ρ

private theorem mem_dnfOf_iff {n s j : ℕ} {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))}
    (E : CountTwoKEval n s 𝒮 j) {fs : List (DMFormula (CountEdge (2 * n + 1)))}
    {δ : PartialGraphMatching (2 * n + 1)} :
    δ ∈ dnfOf E fs ↔
      ∃ g ∈ fs, ∃ π, (π, true) ∈ GraphMatchingTree.leaves E.ρ (E.tree g) ∧
        δ = PartialGraphMatching.diffMatching π E.ρ := by
  simp only [dnfOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨g, hg, π, b, ⟨hmem, hb⟩, rfl⟩
    cases b with
    | false => cases hb
    | true => exact ⟨g, hg, π, hmem, rfl⟩
  · rintro ⟨g, hg, π, hmem, rfl⟩
    exact ⟨g, hg, π, true, ⟨hmem, rfl⟩, rfl⟩

private theorem evalOrIff_canonTree_dnfOf {n s j : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))}
    (E : CountTwoKEval n s 𝒮 j) {ρ' τ : PartialGraphMatching (2 * n + 1)}
    (hρ'Ext : ρ'.Extends E.ρ) (hτρ' : τ.Extends ρ')
    {fs : List (DMFormula (CountEdge (2 * n + 1)))} {b : Bool}
    (hleaf : GraphMatchingTree.leaves τ (canonTree (dnfOf E fs) ρ') = [(τ, b)]) :
    b = true ↔ ∃ g ∈ fs, GraphMatchingTree.leaves τ (E.tree g) = [(τ, true)] := by
  obtain ⟨σ, hσleaf, hτσ⟩ :=
    GraphMatchingTree.exists_mem_leaves_of_mem_leaves_of_extends hτρ'
      (hleaf ▸ List.mem_cons_self ..)
  constructor
  · rintro rfl
    obtain ⟨δ, hδmem, hσδ⟩ := canonTree_leaf_true_iff hσleaf rfl
    obtain ⟨g, hg, π, hπleaf, rfl⟩ := (mem_dnfOf_iff E).mp hδmem
    have hπExt := (GraphMatchingTree.extends_and_size_le_of_mem_leaves hπleaf).1
    have hσExt := (GraphMatchingTree.extends_and_size_le_of_mem_leaves hσleaf).1
    have hσπ : σ.Extends π :=
      PartialGraphMatching.extends_of_extends_diffMatching (hσExt.trans hρ'Ext) hπExt hσδ
    exact ⟨g, hg, GraphMatchingTree.leaves_of_extends_mem_leaves hπleaf (hτσ.trans hσπ)⟩
  · rintro ⟨g, hg, hgleaf⟩
    obtain ⟨π, hπleaf, hτπ⟩ :=
      GraphMatchingTree.exists_mem_leaves_of_mem_leaves_of_extends (hτρ'.trans hρ'Ext)
        (hgleaf ▸ List.mem_cons_self ..)
    have hδmem : PartialGraphMatching.diffMatching π E.ρ ∈ dnfOf E fs :=
      (mem_dnfOf_iff E).mpr ⟨g, hg, π, hπleaf, rfl⟩
    have hcons : σ.Consistent (PartialGraphMatching.diffMatching π E.ρ) :=
      PartialGraphMatching.Consistent.of_extends hτσ
        (PartialGraphMatching.extends_diffMatching_of_extends hτπ)
    cases b with
    | true => rfl
    | false => exact absurd hcons (canonTree_leaf_false_iff hσleaf rfl _ hδmem)

private theorem exists_stepExtension {n s j k : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : CountTwoKEval n s 𝒮 j) (hfree : stageBound 256 s (k + 1) ≤ E.ρ.freePairs) :
    ∃ ρ' ∈ E.ρ.extensions (stageBound 256 s k),
      ∀ fs, DMFormula.or fs ∈ 𝒮 → fs ≠ [] → (DMFormula.or fs).depth = j + 1 →
        (canonTree (dnfOf E fs) ρ').height < 2 * s := by
  set ℓ := stageBound 256 s k
  set Sstage := 𝒮.filter fun f => f.IsNonemptyOr ∧ f.depth = j + 1
  set ℱ := Sstage.image fun f => dnfOf E f.orChildren
  have hℱcard : ℱ.card < 2 ^ s :=
    Finset.card_image_le.trans_lt <|
      (Finset.card_le_card fun f hf =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2.1⟩).trans_lt
      hcard
  have hℱwidth : ∀ F ∈ ℱ, ∀ δ ∈ F, δ.size ≤ 2 * s := by
    intro F hF δ hδ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hfS, hor, hdep'⟩ := Finset.mem_filter.mp hf
    cases f with
    | lit _ _ | and _ => simp [DMFormula.IsNonemptyOr] at hor
    | or fs =>
      obtain ⟨g, hg, π, hleaf, rfl⟩ := (mem_dnfOf_iff E).mp hδ
      have hg' : g ∈ fs := hg
      have hht : (E.tree g).height < 2 * s :=
        E.heightLt g (hchild fs hfS g hg') (by have := DMFormula.depth_lt_of_mem_or hg'; omega)
      obtain ⟨hExt, hsz⟩ := GraphMatchingTree.extends_and_size_le_of_mem_leaves hleaf
      exact PartialGraphMatching.size_diffMatching_le hExt (by omega)
  have hℓ32 : 32 * s ≤ ℓ := thirtytwo_mul_le_stageBound (by omega) s k hs
  have hparam : 128 * (2 * s) * ℓ ^ 4 ≤ E.ρ.freePairs :=
    (show 128 * (2 * s) * ℓ ^ 4 = stageBound 256 s (k + 1) by unfold stageBound; ring).trans_le
      hfree
  have hℓhalf : 2 * ℓ ≤ E.ρ.freePairs := by
    have hpow : ℓ ≤ ℓ ^ 4 :=
      (pow_one ℓ).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  obtain ⟨ρ', hρ'mem, hgood⟩ :=
    exists_extension_canonTree_height_lt hℱwidth hℱcard hs (by omega) (by omega) hℓhalf hparam
  refine ⟨ρ', hρ'mem, fun fs hfs hne hdep => ?_⟩
  cases fs with
  | nil => exact absurd rfl hne
  | cons g gs =>
    exact hgood _ (Finset.mem_image.mpr ⟨.or (g :: gs),
      Finset.mem_filter.mpr ⟨hfs, trivial, hdep⟩, rfl⟩)

private theorem stepCountTwoKEval {n s j k : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (E : CountTwoKEval n s 𝒮 j) (hfree : stageBound 256 s (k + 1) ≤ E.ρ.freePairs) :
    ∃ E' : CountTwoKEval n s 𝒮 (j + 1), stageBound 256 s k ≤ E'.ρ.freePairs := by
  obtain ⟨ρ', hρ'mem, hgood⟩ := exists_stepExtension hs hchild hcard E hfree
  obtain ⟨hρ'Ext, hρ'Free⟩ := PartialGraphMatching.mem_extensions_iff.mp hρ'mem
  let nextTree (f : DMFormula (CountEdge (2 * n + 1))) : GraphMatchingTree (2 * n + 1) :=
    match f with
    | .or fs => if (DMFormula.or fs).depth = j + 1 then canonTree (dnfOf E fs) ρ' else E.tree f
    | .and fs =>
      if (DMFormula.and fs).depth = j + 1 then (canonTree (dnfOf E (fs.map DMFormula.neg)) ρ').neg
      else E.tree f
    | .lit _ _ => E.tree f
  have hnext_lt : ∀ g, g.depth ≤ j → nextTree g = E.tree g := fun g hg => by
    cases g with
    | lit _ _ => rfl
    | or fs => simp [nextTree, show (DMFormula.or fs).depth ≠ j + 1 by omega]
    | and fs => simp [nextTree, show (DMFormula.and fs).depth ≠ j + 1 by omega]
  have hnextNeg : ∀ f, nextTree f.neg = (nextTree f).neg := fun f => by
    cases f with
    | lit v pos =>
      simpa [DMFormula.neg_lit, nextTree, GraphMatchingTree.countTwoTreeSystem] using
        E.treeNeg (.lit v pos)
    | or fs =>
      have hdep : (DMFormula.and (fs.map DMFormula.neg)).depth = (DMFormula.or fs).depth := by
        rw [← DMFormula.neg_or, DMFormula.depth_neg]
      simp only [DMFormula.neg_or, nextTree, hdep]
      split_ifs
      · simp [List.map_map, show (DMFormula.neg ∘ DMFormula.neg) = id from funext DMFormula.neg_neg]
      · simpa [DMFormula.neg_or, GraphMatchingTree.countTwoTreeSystem] using E.treeNeg (.or fs)
    | and fs =>
      have hdep : (DMFormula.or (fs.map DMFormula.neg)).depth = (DMFormula.and fs).depth := by
        rw [← DMFormula.neg_and, DMFormula.depth_neg]
      simp only [DMFormula.neg_and, nextTree, hdep]
      split_ifs
      · simp
      · simpa [DMFormula.neg_and, GraphMatchingTree.countTwoTreeSystem] using E.treeNeg (.and fs)
  refine ⟨{
    ρ := ρ'
    tree := nextTree
    heightLt := fun f hfS hfdep => by
      by_cases hle : f.depth ≤ j
      · rw [hnext_lt f hle]; exact E.heightLt f hfS hle
      · have heq : f.depth = j + 1 := by omega
        cases f with
        | lit _ _ => simp at heq
        | or fs =>
          cases fs with
          | nil => simp at heq
          | cons g gs =>
            simp only [nextTree, heq, ↓reduceIte]
            exact hgood _ hfS (List.cons_ne_nil _ _) heq
        | and fs =>
          cases fs with
          | nil => simp at heq
          | cons g gs =>
            simp only [GraphMatchingTree.countTwoTreeSystem, nextTree, heq, ↓reduceIte,
              GraphMatchingTree.height_neg]
            have hnegMem : DMFormula.or ((g :: gs).map DMFormula.neg) ∈ 𝒮 := by
              rw [← DMFormula.neg_and]; exact hneg _ hfS
            have hnegDep : (DMFormula.or ((g :: gs).map DMFormula.neg)).depth = j + 1 := by
              rw [← DMFormula.neg_and, DMFormula.depth_neg]; exact heq
            exact hgood _ hnegMem (List.cons_ne_nil _ _) hnegDep
    treeNeg := hnextNeg
    treeLitTrue := E.treeLitTrue
    treeOrNil := by simp [nextTree, E.treeOrNil]
    evalOrIff := fun f hfS hfdep fs hfEq τ hτρ' b hleaf => by
      subst hfEq
      have hchildEq : ∀ g ∈ fs, nextTree g = E.tree g := fun g hg =>
        hnext_lt g (by have := DMFormula.depth_lt_of_mem_or hg; omega)
      by_cases hle : (DMFormula.or fs).depth ≤ j
      · rw [hnext_lt (.or fs) hle] at hleaf
        rw [E.evalOrIff (.or fs) hfS hle fs rfl τ (hτρ'.trans hρ'Ext) b hleaf]
        exact exists_congr fun g => and_congr_right fun hg => by rw [hchildEq g hg]
      · have heq : (DMFormula.or fs).depth = j + 1 := by omega
        simp only [nextTree, heq, ↓reduceIte] at hleaf
        change GraphMatchingTree.leaves τ (canonTree (dnfOf E fs) ρ') = [(τ, b)] at hleaf
        rw [evalOrIff_canonTree_dnfOf E hρ'Ext hτρ' hleaf]
        exact exists_congr fun g => and_congr_right fun hg => by
          rw [hchildEq g hg]; rfl
  }, hρ'Free.ge⟩

private theorem exists_countTwoKEval {n d s : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (hs : 1 ≤ s)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮)
    (hchild : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ g ∈ fs, g ∈ 𝒮)
    (hcard : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s)
    (hn : stageBound 256 s d ≤ n) :
    ∃ E : CountTwoKEval n s 𝒮 d, 32 * s ≤ E.ρ.freePairs := by
  have haux : ∀ j, j ≤ d →
      ∃ E : CountTwoKEval n s 𝒮 j, stageBound 256 s (d - j) ≤ E.ρ.freePairs := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨mkBaseCountTwoKEval n s hs 𝒮, ?_⟩
      simpa [mkBaseCountTwoKEval] using hn
    | succ j ih =>
      obtain ⟨E, hEfree⟩ := ih (by omega)
      have hsub : d - j = (d - (j + 1)) + 1 := by omega
      rw [hsub] at hEfree
      exact stepCountTwoKEval hs hneg hchild hcard E hEfree
  obtain ⟨E, hE⟩ := haux d le_rfl
  rw [Nat.sub_self] at hE
  exact ⟨E, hE⟩

private theorem leaves_lit_true_eq_true {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    {τ : PartialGraphMatching (2 * n + 1)} {u v : Fin (2 * n + 1)} (huv : u ≠ v)
    (h : τ.toFun u = some v) :
    GraphMatchingTree.leaves τ (E.tree (.lit (countEdgeOfNe u v huv) true)) = [(τ, true)] := by
  rw [E.treeLitTrue]
  have he : τ.toFun (countEdgeOfNe u v huv).val.1 = some (countEdgeOfNe u v huv).val.2 := by
    unfold countEdgeOfNe
    split_ifs
    · exact h
    · exact τ.symm h
  rw [GraphMatchingTree.leaves_queryVertex_matched he]
  simp

private theorem leaves_lit_false_eq_true {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    {τ : PartialGraphMatching (2 * n + 1)} {e : CountEdge (2 * n + 1)} {w : Fin (2 * n + 1)}
    (h : τ.toFun e.val.1 = some w) (hne : w ≠ e.val.2) :
    GraphMatchingTree.leaves τ (E.tree (.lit e false)) = [(τ, true)] := by
  have hlit : DMFormula.lit e false = (DMFormula.lit e true).neg := (DMFormula.neg_lit e true).symm
  rw [hlit, E.treeNeg]
  change GraphMatchingTree.leaves τ (E.tree (.lit e true)).neg = [(τ, true)]
  rw [GraphMatchingTree.leaves_neg, E.treeLitTrue,
    GraphMatchingTree.leaves_queryVertex_matched h]
  simp [hne]

private theorem CountTwoKEval.extends_and_freePairs_of_mem_leaves {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ E.ρ.freePairs) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {π : PartialGraphMatching (2 * n + 1)} {b : Bool}
    (hleaf : (π, b) ∈ GraphMatchingTree.leaves E.ρ (E.tree f)) :
    π.Extends E.ρ ∧ 2 ≤ π.freePairs := by
  obtain ⟨hπExt, hπsz⟩ := GraphMatchingTree.extends_and_size_le_of_mem_leaves hleaf
  have hht : (E.tree f).height < 2 * s := E.heightLt f hfS hfdep
  have h1 := E.ρ.freePairs_add_size
  have h2 := π.freePairs_add_size
  exact ⟨hπExt, by omega⟩

/-- Validity of `atLeastOneClause u` under any `CountTwoKEval` leaving `≥ 32 * s` free pairs. -/
private theorem isValid_atLeastOneClause {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ E.ρ.freePairs) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    (u : Fin (2 * n + 1))
    (hdisj : ∀ (v : Fin (2 * n + 1)) (h : u ≠ v),
      DMFormula.lit (countEdgeOfNe u v h) true ∈ f.disjuncts) :
    (GraphMatchingTree.countTwoTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfree⟩ := E.extends_and_freePairs_of_mem_leaves hfree hs hfS hfdep hleaf
  have hstep : ∃ (π' : PartialGraphMatching (2 * n + 1)) (v : Fin (2 * n + 1)) (huv : u ≠ v),
      π'.Extends π ∧ π'.toFun u = some v := by
    cases hu : π.toFun u with
    | some v => exact ⟨π, v, (π.ne_self hu).symm, .refl π, hu⟩
    | none =>
      obtain ⟨v, huv, hv'⟩ := π.exists_free_ne (by omega) u
      exact ⟨π.insertEdge u v huv hu hv', v, huv,
        PartialGraphMatching.extends_insertEdge huv hu hv',
        PartialGraphMatching.insertEdge_toFun_left π huv hu hv'⟩
  obtain ⟨π', v, huv, hExt', huvMatch⟩ := hstep
  have hdet := GraphMatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
  exact (E.toTreeKEval.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
    ⟨.lit (countEdgeOfNe u v huv) true, hdisj v huv, leaves_lit_true_eq_true E huv huvMatch⟩

/-- Validity of `atMostOneClause u v w` under any `CountTwoKEval` leaving `≥ 32 * s` free pairs. -/
private theorem isValid_atMostOneClause {n s d : ℕ}
    {𝒮 : Finset (DMFormula (CountEdge (2 * n + 1)))} (E : CountTwoKEval n s 𝒮 d)
    (hfree : 32 * s ≤ E.ρ.freePairs) (hs : 1 ≤ s)
    {f : DMFormula (CountEdge (2 * n + 1))} (hfS : f ∈ 𝒮) (hfdep : f.depth ≤ d)
    {u v w : Fin (2 * n + 1)} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hdisj₁ : DMFormula.lit (countEdgeOfNe u v huv) false ∈ f.disjuncts)
    (hdisj₂ : DMFormula.lit (countEdgeOfNe u w huw) false ∈ f.disjuncts) :
    (GraphMatchingTree.countTwoTreeSystem n).IsValid E.ρ (E.tree f) := by
  intro π b hleaf
  obtain ⟨hπExt, hπfree⟩ := E.extends_and_freePairs_of_mem_leaves hfree hs hfS hfdep hleaf
  have hclose : ∀ {x : Fin (2 * n + 1)} (hux : u ≠ x), π.toFun u ≠ some x →
      DMFormula.lit (countEdgeOfNe u x hux) false ∈ f.disjuncts → b = true := by
    intro x hux hne hdisj
    set e := countEdgeOfNe u x hux
    have hnot : π.toFun e.val.1 ≠ some e.val.2 := fun hEq => by
      dsimp only [e, countEdgeOfNe] at hEq
      split_ifs at hEq
      · exact hne hEq
      · exact hne (π.symm hEq)
    have hkill : ∃ (π' : PartialGraphMatching (2 * n + 1)) (z : Fin (2 * n + 1)),
        π'.Extends π ∧ π'.toFun e.val.1 = some z ∧ z ≠ e.val.2 := by
      cases he1 : π.toFun e.val.1 with
      | some z => exact ⟨π, z, .refl π, he1, fun hEq => hnot (hEq ▸ he1)⟩
      | none =>
        have hcard : 5 ≤ π.free.card := by
          have := π.card_free_eq_two_mul_freePairs_add_one; omega
        have hpos : 0 < ((π.free.erase e.val.1).erase e.val.2).card := by
          have h1 := Finset.pred_card_le_card_erase (s := π.free) (a := e.val.1)
          have h2 := Finset.pred_card_le_card_erase (s := π.free.erase e.val.1) (a := e.val.2)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        obtain ⟨hz2, hz'⟩ := Finset.mem_erase.mp hz
        obtain ⟨hz1, hzFree⟩ := Finset.mem_erase.mp hz'
        have hzNone := PartialGraphMatching.mem_free_iff.mp hzFree
        exact ⟨π.insertEdge e.val.1 z hz1.symm he1 hzNone, z,
          PartialGraphMatching.extends_insertEdge hz1.symm he1 hzNone,
          PartialGraphMatching.insertEdge_toFun_left π hz1.symm he1 hzNone, hz2⟩
    obtain ⟨π', z, hExt', hz, hzne⟩ := hkill
    have hdet := GraphMatchingTree.leaves_of_extends_mem_leaves hleaf hExt'
    exact (E.toTreeKEval.eval_disjuncts_iff hfS hfdep (hExt'.trans hπExt) hdet).mpr
      ⟨.lit e false, hdisj, leaves_lit_false_eq_true E hz hzne⟩
  by_cases hmatch : π.toFun u = some v
  · exact hclose huw (fun h' => hvw (Option.some.inj (hmatch.symm.trans h'))) hdisj₂
  · exact hclose huv hmatch hdisj₁

private theorem exists_countTwoKEval_biUnion {n d s : ℕ} {α : Type*} [DecidableEq α]
    (L : List α) (cl : α → Finset (DMFormula (CountEdge (2 * n + 1)))) (sz : α → ℕ)
    (hneg : ∀ a, ∀ f ∈ cl a, f.neg ∈ cl a)
    (hchild : ∀ a, ∀ fs, DMFormula.or fs ∈ cl a → ∀ x ∈ fs, x ∈ cl a)
    (hdep : ∀ a ∈ L, ∀ f ∈ cl a, f.depth ≤ d)
    (hcard : ∀ a, ((cl a).filter DMFormula.IsNonemptyOr).card ≤ sz a)
    (hlt : (L.map sz).sum < 2 ^ s) (hs : 1 ≤ s) (hn : stageBound 256 s d ≤ n) :
    let 𝒮 := L.toFinset.biUnion cl
    (∀ f ∈ 𝒮, f.neg ∈ 𝒮) ∧ (∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮) ∧
    (∀ f ∈ 𝒮, f.depth ≤ d) ∧ ∃ E : CountTwoKEval n s 𝒮 d, 32 * s ≤ E.ρ.freePairs := by
  intro 𝒮
  have hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮 := fun f hf => by
    obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    exact Finset.mem_biUnion.mpr ⟨a, ha, hneg a f hfa⟩
  have hchildS : ∀ fs, DMFormula.or fs ∈ 𝒮 → ∀ x ∈ fs, x ∈ 𝒮 := fun fs hfs x hx => by
    obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp hfs
    exact Finset.mem_biUnion.mpr ⟨a, ha, hchild a fs hmem x hx⟩
  have hdepS : ∀ f ∈ 𝒮, f.depth ≤ d := fun f hf => by
    obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.mp hf
    exact hdep a (List.mem_toFinset.mp ha) f hfa
  have hcardS : (𝒮.filter DMFormula.IsNonemptyOr).card < 2 ^ s :=
    (card_filter_biUnion_toFinset_le cl sz hcard L).trans_lt hlt
  exact ⟨hnegS, hchildS, hdepS, exists_countTwoKEval hs hnegS hchildS hcardS hn⟩

end LowerBound

namespace DMFrege

open Cslib.Logic.PL.PHP.DMFrege

/-- Unbounded-fan-in De Morgan `Count₂(2n + 1)` hypotheses. -/
@[expose] def countTwoHypotheses (n : ℕ) : List (DMFormula (CountEdge (2 * n + 1))) :=
  (List.finRange (2 * n + 1)).map (fun u =>
    .or ((List.finRange (2 * n + 1)).filterMap fun v =>
      if h : u ≠ v then some (.lit (countEdgeOfNe u v h) true) else none)) ++
  (List.finRange (2 * n + 1)).flatMap fun u =>
    (List.finRange (2 * n + 1)).flatMap fun v =>
      (List.finRange (2 * n + 1)).filterMap fun w =>
        if h : v < w ∧ u ≠ v ∧ u ≠ w then
          let ⟨_, huv, huw⟩ := h
          some (.or [.lit (countEdgeOfNe u v huv) false, .lit (countEdgeOfNe u w huw) false])
        else none

theorem mem_countTwoHypotheses {n : ℕ} {f : DMFormula (CountEdge (2 * n + 1))} :
    f ∈ countTwoHypotheses n ↔
      (∃ u : Fin (2 * n + 1),
        f = .or ((List.finRange (2 * n + 1)).filterMap fun v =>
          if h : u ≠ v then some (.lit (countEdgeOfNe u v h) true) else none)) ∨
      (∃ (u v w : Fin (2 * n + 1)) (_ : v < w) (huv : u ≠ v) (huw : u ≠ w),
        f = .or [.lit (countEdgeOfNe u v huv) false, .lit (countEdgeOfNe u w huw) false]) := by
  rw [countTwoHypotheses, List.mem_append]
  refine or_congr (by simp [eq_comm]) ?_
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨fun ⟨u, v, w, hw⟩ => ?_, fun ⟨u, v, w, hvw, huv, huw, hf⟩ =>
    ⟨u, v, w, by simp [hvw, huv, huw, hf]⟩⟩
  split_ifs at hw with h
  exact ⟨u, v, w, h.1, h.2.1, h.2.2, (Option.some.inj hw).symm⟩

private theorem two_pow_le_proofSize_of_stageBound {n d s : ℕ}
    {L : List (DMFormula (CountEdge (2 * n + 1)))}
    (hproof : PHP.DMFrege.IsProof (countTwoHypotheses n) L) (href : .or [] ∈ L)
    (hdepth : ∀ f ∈ L, f.depth ≤ d) (hs : 1 ≤ s) (hn : stageBound 256 s d ≤ n) :
    2 ^ s ≤ PHP.DMFrege.proofSize L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hnegS, hchildS, hdepS, E, hEfree⟩ := exists_countTwoKEval_biUnion L
    DMFormula.closure DMFormula.subSize
    (fun _ _ => DMFormula.neg_mem_closure_of_mem)
    (fun _ _ hmem _ hx => DMFormula.child_mem_closure hmem hx)
    (fun g hg _ hfg => (DMFormula.depth_le_of_mem_closure hfg).trans (hdepth g hg))
    DMFormula.card_filter_isNonemptyOr_closure_le hlt hs hn
  have hmemS : ∀ f ∈ L, f ∈ L.toFinset.biUnion DMFormula.closure := fun f hf =>
    Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf, DMFormula.self_mem_closure f⟩
  exact not_refutable_of_treeKEval_dm E.toTreeKEval hEfree hmemS hnegS hchildS hdepS
    hproof href fun γ hγ hγS => by
      rcases mem_countTwoHypotheses.mp hγ with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
      · refine isValid_atLeastOneClause E hEfree hs hγS (hdepS _ hγS) u fun v huv => ?_
        simp only [DMFormula.disjuncts, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨v, by simp [huv]⟩
      · exact isValid_atMostOneClause E hEfree hs hγS (hdepS _ hγS) huv huw hvw.ne
          (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **Ajtai (1990) / BIKPP (1994/1996) exponential lower bound for unbounded-fan-in De Morgan
`AC⁰`-Frege refutations of `Count₂(2n + 1)`** [Ajtai1990], [BeameEtAl1996]. -/
theorem two_pow_le_proofSize_of_countTwo_refutation {n d : ℕ}
    {L : List (DMFormula (CountEdge (2 * n + 1)))}
    (hproof : PHP.DMFrege.IsProof (countTwoHypotheses n) L) (href : .or [] ∈ L)
    (hdepth : ∀ f ∈ L, f.depth ≤ d) (hn : 256 ^ (2 * 4 ^ d) ≤ n) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 256) ≤ PHP.DMFrege.proofSize L := by
  obtain ⟨hs1, hbd⟩ := stageBound_le_of_floor (C := 256) (by omega) n d hn
  exact two_pow_le_proofSize_of_stageBound hproof href hdepth hs1 hbd

/-- Superpolynomial lower bound for unbounded-fan-in `AC⁰`-Frege refutations of `Count₂(2n + 1)`. -/
theorem exists_forall_pow_lt_proofSize_of_countTwo_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (CountEdge (2 * n + 1))),
      PHP.DMFrege.IsProof (countTwoHypotheses n) L → .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      n ^ c < PHP.DMFrege.proofSize L := by
  obtain ⟨n₀, hn₀, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 256) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le
      (two_pow_le_proofSize_of_countTwo_refutation hproof href hdepth (hn₀.trans hn))⟩

end DMFrege

end Cslib.Logic.PL.CountTwo

namespace Cslib.Logic.PL.Frege

open Cslib.Logic.PL Cslib.Logic.PL.PHP Cslib.Logic.PL.CountTwo

private theorem eval_toDM_subst_tree {α V R T : Type*} [DecidableEq V]
    {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    {σ : α → Formula V} {τ : R} (hτρ : S.extendsRel τ E.ρ) {val : α → Bool}
    (hval : ∀ i, (∃ v, S.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, v)]) →
      S.leaves τ (E.tree (Formula.toDM (σ i))) = [(τ, val i)])
    {P : Proposition α} (hsub : Formula.dmClosure (P.subst σ) ⊆ 𝒮)
    (hdec : ∀ U ∈ subList P, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) :
    S.leaves τ (E.tree (Formula.toDM (P.subst σ))) = [(τ, P.eval val)] := by
  have binStep {x y : Proposition α} {Z : Formula V} {op : Bool → Bool → Bool}
      (hsubZ : DMFormula.insertPair (Formula.toDM Z)
        (Formula.dmClosure (x.subst σ) ∪ Formula.dmClosure (y.subst σ)) ⊆ 𝒮)
      (ihx : Formula.dmClosure (x.subst σ) ⊆ 𝒮 →
        (∀ U ∈ subList x, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) →
        S.leaves τ (E.tree (Formula.toDM (x.subst σ))) = [(τ, x.eval val)])
      (ihy : Formula.dmClosure (y.subst σ) ⊆ 𝒮 →
        (∀ U ∈ subList y, ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)]) →
        S.leaves τ (E.tree (Formula.toDM (y.subst σ))) = [(τ, y.eval val)])
      (hvZ : ∃ v, S.leaves τ (E.tree (Formula.toDM Z)) = [(τ, v)])
      (hdecXY : ∀ U ∈ subList x ++ subList y,
        ∃ v, S.leaves τ (E.tree (Formula.toDM (U.subst σ))) = [(τ, v)])
      (hop : ∀ {vZ},
        Formula.toDM (x.subst σ) ∈ 𝒮 → Formula.toDM (y.subst σ) ∈ 𝒮 → Formula.toDM Z ∈ 𝒮 →
        S.leaves τ (E.tree (Formula.toDM (x.subst σ))) = [(τ, x.eval val)] →
        S.leaves τ (E.tree (Formula.toDM (y.subst σ))) = [(τ, y.eval val)] →
        S.leaves τ (E.tree (Formula.toDM Z)) = [(τ, vZ)] → vZ = op (x.eval val) (y.eval val)) :
      S.leaves τ (E.tree (Formula.toDM Z)) = [(τ, op (x.eval val) (y.eval val))] := by
    obtain ⟨vZ, hvZ⟩ := hvZ
    have hsubX := Formula.subset_insertPair_union.1.trans hsubZ
    have hsubY := Formula.subset_insertPair_union.2.trans hsubZ
    rw [← hop (hsubX (Formula.toDM_mem_dmClosure _)) (hsubY (Formula.toDM_mem_dmClosure _))
      (hsubZ (Finset.mem_insert_self _ _))
      (ihx hsubX fun U hU => hdecXY U (List.mem_append_left _ hU))
      (ihy hsubY fun U hU => hdecXY U (List.mem_append_right _ hU)) hvZ]
    exact hvZ
  induction P with
  | atom i => exact hval i (hdec (.atom i) (List.mem_cons_self ..))
  | falsum => simp [Proposition.subst, Formula.toDM, E.treeOrNil, S.leaves_leaf]
  | and x y ihx ihy =>
    rw [Proposition.eval_and_bool]
    exact binStep hsub ihx ihy (hdec (.and x y) (List.mem_cons_self ..))
      (fun U hU => hdec U (List.mem_cons_of_mem _ hU)) fun hX hY hZ hx hy hvZ =>
      E.eval_mkAnd_two (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hneg hX hY hZ
        (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ
  | or x y ihx ihy =>
    rw [Proposition.eval_or_bool]
    exact binStep hsub ihx ihy (hdec (.or x y) (List.mem_cons_self ..))
      (fun U hU => hdec U (List.mem_cons_of_mem _ hU)) fun hX hY hZ hx hy hvZ =>
      E.eval_mkOr_two (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hX hY hZ
        (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ
  | imp x y ihx ihy =>
    rw [Proposition.eval_imp_bool]
    exact binStep (op := fun a b => !a || b) hsub ihx ihy (hdec (.imp x y) (List.mem_cons_self ..))
      (fun U hU => hdec U (List.mem_cons_of_mem _ hU)) fun hX hY hZ hx hy hvZ =>
      E.eval_mkImp (Formula.isNormal_toDM _) (Formula.isNormal_toDM _) hneg hX hY hZ
        (hdepS _ hX) (hdepS _ hY) (hdepS _ hZ) hτρ hx hy hvZ

private theorem isValid_toDM_of_schema_tree {V R T : Type*} [DecidableEq V]
    {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (P : Proposition (Fin 3)) (hlen : (subList P).length ≤ 14)
    (htaut : ∀ a b c : Bool, P.eval (env3 a b c) = true) (A B C : Formula V)
    (hsub : Formula.dmClosure (P.subst (env3 A B C)) ⊆ 𝒮) :
    S.IsValid E.ρ (E.tree (Formula.toDM (P.subst (env3 A B C)))) := by
  classical
  intro π b hleaf
  have hS := hsub (Formula.toDM_mem_dmClosure _)
  have hlist : ∀ x ∈ (subList P).map fun U => Formula.toDM (U.subst (env3 A B C)),
      x ∈ 𝒮 ∧ x.depth ≤ d := by
    intro x hx
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hx
    have hUS := hsub (dmClosure_subst_subset_of_mem_subList hU (Formula.toDM_mem_dmClosure _))
    exact ⟨hUS, hdepS _ hUS⟩
  obtain ⟨τ, -, hτρ, -, htop, hdec⟩ := E.extendFromLeaf hfree hS (hdepS _ hS) hleaf
    _ ((List.length_map _).trans_le hlen) hlist
  let val (i : Fin 3) : Bool :=
    if h : ∃ v, S.leaves τ (E.tree (Formula.toDM (env3 A B C i))) = [(τ, v)] then h.choose
    else false
  have hev := eval_toDM_subst_tree E hneg hdepS hτρ (val := val)
    (fun i h => by
      dsimp only [val]
      rw [dite_eq_left h]
      exact h.choose_spec)
    hsub (fun U hU => hdec _ (List.mem_map.mpr ⟨U, hU, rfl⟩))
  have hvalEq : val = env3 (val 0) (val 1) (val 2) := funext fun | 0 | 1 | 2 => rfl
  rw [hvalEq, htaut, htop] at hev
  exact (Prod.mk.inj (List.cons.inj hev).1).2

private theorem isAxiom_exists_schema {V : Type*} {φ : Formula V} (hax : IsAxiom φ) :
    ∃ (P : Proposition (Fin 3)) (A B C : Formula V),
      φ = P.subst (env3 A B C) ∧ (subList P).length ≤ 14 ∧
        ∀ a b c : Bool, P.eval (env3 a b c) = true := by
  cases hax with
  | k A B =>
    exact ⟨.imp (.atom 0) (.imp (.atom 1) (.atom 0)), A, B, A, rfl, by decide, by decide⟩
  | s A B C =>
    exact ⟨.imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
      (.imp (.imp (.atom 0) (.atom 1)) (.imp (.atom 0) (.atom 2))),
      A, B, C, rfl, by decide, by decide⟩
  | dne A =>
    exact ⟨.imp (.imp (.imp (.atom 0) .falsum) .falsum) (.atom 0),
      A, A, A, rfl, by decide, by decide⟩
  | andElimL A B =>
    exact ⟨.imp (.and (.atom 0) (.atom 1)) (.atom 0), A, B, A, rfl, by decide, by decide⟩
  | andElimR A B =>
    exact ⟨.imp (.and (.atom 0) (.atom 1)) (.atom 1), A, B, A, rfl, by decide, by decide⟩
  | andIntro A B =>
    exact ⟨.imp (.atom 0) (.imp (.atom 1) (.and (.atom 0) (.atom 1))),
      A, B, A, rfl, by decide, by decide⟩
  | orIntroL A B =>
    exact ⟨.imp (.atom 0) (.or (.atom 0) (.atom 1)), A, B, A, rfl, by decide, by decide⟩
  | orIntroR A B =>
    exact ⟨.imp (.atom 1) (.or (.atom 0) (.atom 1)), A, B, A, rfl, by decide, by decide⟩
  | orElim A B C =>
    exact ⟨.imp (.imp (.atom 0) (.atom 2))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.or (.atom 0) (.atom 1)) (.atom 2))),
      A, B, C, rfl, by decide, by decide⟩

private theorem isValid_toDM_of_isAxiom_tree {V R T : Type*} [DecidableEq V]
    {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hfree : 32 * s ≤ S.freeCount E.ρ)
    (hneg : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    {φ : Formula V} (hax : IsAxiom φ) (hsub : Formula.dmClosure φ ⊆ 𝒮) :
    S.IsValid E.ρ (E.tree (Formula.toDM φ)) := by
  obtain ⟨P, A, B, C, rfl, hlen, htaut⟩ := isAxiom_exists_schema hax
  exact isValid_toDM_of_schema_tree E hfree hneg hdepS P hlen htaut A B C hsub

private theorem isValid_toDM_mp_tree {V R T : Type*}
    {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ} {𝒮 : Finset (DMFormula V)}
    (E : TreeKEval S s 𝒮 d) (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d) {A B : Formula V}
    (hAS : Formula.toDM A ∈ 𝒮) (hBS : Formula.toDM B ∈ 𝒮) (hABS : Formula.toDM (.imp A B) ∈ 𝒮)
    (hvalA : S.IsValid E.ρ (E.tree (Formula.toDM A)))
    (hvalAB : S.IsValid E.ρ (E.tree (Formula.toDM (.imp A B)))) :
    S.IsValid E.ρ (E.tree (Formula.toDM B)) := by
  intro π b hleaf
  obtain ⟨τ, bA, bAB, hτρ, hdet, hbA, hbAB⟩ :=
    E.extendFromLeaf2 hEfree hdepS hBS hAS hABS hleaf
  have hbATrue := E.eval_eq_true_of_isValid hvalA hτρ hbA
  have hbABTrue := E.eval_eq_true_of_isValid hvalAB hτρ hbAB
  subst hbATrue
  subst hbABTrue
  simpa using (E.eval_mkImp (Formula.isNormal_toDM A) (Formula.isNormal_toDM B) hnegS
    hAS hBS hABS (hdepS _ hAS) (hdepS _ hBS) (hdepS _ hABS) hτρ hbA hdet hbAB).symm

private theorem not_refutable_of_treeKEval_frege {V R T : Type*} [DecidableEq V]
    {S : GraphMatchingTree.TreeSystem R T} {s d : ℕ}
    {Γ L : List (Formula V)} {𝒮 : Finset (DMFormula V)} (E : TreeKEval S s 𝒮 d)
    (hEfree : 32 * s ≤ S.freeCount E.ρ)
    (hsubS : ∀ φ ∈ L, Formula.dmClosure φ ⊆ 𝒮)
    (hnegS : ∀ f ∈ 𝒮, f.neg ∈ 𝒮) (hdepS : ∀ f ∈ 𝒮, f.depth ≤ d)
    (hproof : IsProof Γ L) (href : (⊥ : Formula V) ∈ L)
    (hhyp : ∀ γ ∈ Γ, Formula.toDM γ ∈ 𝒮 → S.IsValid E.ρ (E.tree (Formula.toDM γ))) : False := by
  have hvalid : ∀ L', IsProof Γ L' → (∀ φ ∈ L', Formula.dmClosure φ ⊆ 𝒮) →
      ∀ φ ∈ L', S.IsValid E.ρ (E.tree (Formula.toDM φ)) := by
    intro L' hp
    induction hp with
    | nil =>
      intro _ _ hm
      cases hm
    | hyp _ hγ ih =>
      intro hsub
      exact List.forall_mem_cons.mpr
        ⟨hhyp _ hγ (hsub _ (List.mem_cons_self ..) (Formula.toDM_mem_dmClosure _)),
         ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)⟩
    | ax _ hax ih =>
      intro hsub
      exact List.forall_mem_cons.mpr
        ⟨isValid_toDM_of_isAxiom_tree E hEfree hnegS hdepS hax (hsub _ (List.mem_cons_self ..)),
         ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)⟩
    | @mp L₀ A B _ hA hAB ih =>
      intro hsub
      have hsub₀ : ∀ x ∈ L₀, Formula.dmClosure x ⊆ 𝒮 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      exact List.forall_mem_cons.mpr
        ⟨isValid_toDM_mp_tree E hEfree hnegS hdepS
          (hsub₀ A hA (Formula.toDM_mem_dmClosure A))
          (hsub B (List.mem_cons_self ..) (Formula.toDM_mem_dmClosure B))
          (hsub₀ (.imp A B) hAB (Formula.toDM_mem_dmClosure _))
          (ih hsub₀ A hA) (ih hsub₀ (.imp A B) hAB),
         ih hsub₀⟩
  have hbot : S.IsValid E.ρ (E.tree (Formula.toDM (⊥ : Formula V))) :=
    hvalid L hproof hsubS ⊥ href
  change S.IsValid E.ρ (E.tree (.or [])) at hbot
  rw [E.treeOrNil] at hbot
  exact S.not_isValid_leaf_false E.ρ hbot

private theorem two_pow_le_symbolSize_of_countTwo_stageBound {n d s : ℕ}
    {L : List (Formula (CountEdge (2 * n + 1)))}
    (hproof : IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hs : 1 ≤ s) (hn : stageBound 256 s d ≤ n) :
    2 ^ s ≤ proofSize L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hnegS, _, hdepS, E, hEfree⟩ := exists_countTwoKEval_biUnion L
    Formula.dmClosure Proposition.size
    (fun _ _ => Formula.neg_mem_dmClosure_of_mem)
    (fun _ _ hmem _ hx => Formula.child_mem_dmClosure hmem hx)
    (fun φ hφ _ hmem => (Formula.depth_le_altDepth_of_mem_dmClosure hmem).trans (hdepth φ hφ))
    Formula.card_filter_isNonemptyOr_dmClosure_le hlt hs hn
  have hsubS : ∀ φ ∈ L, Formula.dmClosure φ ⊆ L.toFinset.biUnion Formula.dmClosure :=
    fun φ hφ _ hx => Finset.mem_biUnion.mpr ⟨φ, List.mem_toFinset.mpr hφ, hx⟩
  exact not_refutable_of_treeKEval_frege E.toTreeKEval hEfree hsubS hnegS hdepS hproof href
    fun γ hγ hdmS => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hγ
      rcases CNF.mem_countTwo.mp hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
      · refine isValid_atLeastOneClause E hEfree hs hdmS (hdepS _ hdmS) u fun v huv => ?_
        rw [Formula.disjuncts_toDM_clause]
        refine List.mem_map.mpr ⟨(countEdgeOfNe u v huv, true), List.mem_dedup.mpr ?_, rfl⟩
        simp only [CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨v, by simp [huv]⟩
      · refine isValid_atMostOneClause E hEfree hs hdmS (hdepS _ hdmS) huv huw hvw.ne ?_ ?_
        · rw [Formula.disjuncts_toDM_clause]
          exact List.mem_map.mpr ⟨(countEdgeOfNe u v huv, false),
            List.mem_dedup.mpr (by simp [CNF.atMostOneClause]), rfl⟩
        · rw [Formula.disjuncts_toDM_clause]
          exact List.mem_map.mpr ⟨(countEdgeOfNe u w huw, false),
            List.mem_dedup.mpr (by simp [CNF.atMostOneClause]), rfl⟩

/-- **Ajtai (1990) / BIKPP (1994/1996) exponential lower bound for bounded-depth Hilbert–Frege
refutations of `Count₂(2n + 1)`** [Ajtai1990], [BeameEtAl1996]: for all `n, d` with
`256 ^ (2 * 4 ^ d) ≤ n`, every canonical `Frege.IsProof` refutation `L` with
`∀ φ ∈ L, φ.altDepth ≤ d` satisfies `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 256) ≤ Frege.proofSize L`. -/
theorem two_pow_le_symbolSize_of_countTwo_refutation {n d : ℕ}
    {L : List (Formula (CountEdge (2 * n + 1)))}
    (hproof : IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L)
    (href : ⊥ ∈ L) (hdepth : ∀ φ ∈ L, Formula.altDepth φ ≤ d)
    (hn : 256 ^ (2 * 4 ^ d) ≤ n) :
    2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 256) ≤ proofSize L := by
  obtain ⟨hs1, hbd⟩ := stageBound_le_of_floor (C := 256) (by omega) n d hn
  exact two_pow_le_symbolSize_of_countTwo_stageBound hproof href hdepth hs1 hbd

/-- Superpolynomial lower bound for canonical bounded-depth Hilbert–Frege refutations of
`Count₂(2n + 1)`. -/
theorem exists_forall_pow_lt_symbolSize_of_countTwo_refutation (d c : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (Formula (CountEdge (2 * n + 1))),
      IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L →
      ⊥ ∈ L → (∀ φ ∈ L, Formula.altDepth φ ≤ d) → n ^ c < proofSize L := by
  obtain ⟨n₀, hn₀, hdom⟩ := exists_forall_pow_lt_two_pow_floor_div (C := 256) (by omega) d c
  exact ⟨n₀, fun n hn L hproof href hdepth =>
    (hdom n hn).trans_le
      (two_pow_le_symbolSize_of_countTwo_refutation hproof href hdepth (hn₀.trans hn))⟩

/-! ### Part 5: Polynomial-size non-extended `Frege` upper bound and `AC⁰-Frege <_{exp} Frege` -/

section UpperBound

open Cslib.Logic.PL.Frege.Formula

attribute [local simp] Formula.size_var Formula.size_bot Formula.size_neg subst_atom subst_falsum

private def DerivesIn {V : Type*} (Γ : List (Formula V)) (φ : Formula V) (s : ℕ) : Prop :=
  ∃ M, IsProof Γ M ∧ φ ∈ M ∧ proofSize M ≤ s

private theorem DerivesIn.mono {V : Type*} {Γ : List (Formula V)} {φ : Formula V} {s t : ℕ}
    (h : DerivesIn Γ φ s) (hst : s ≤ t) : DerivesIn Γ φ t :=
  let ⟨M, hM, hφ, hs⟩ := h
  ⟨M, hM, hφ, hs.trans hst⟩

private theorem DerivesIn.dHyp {V : Type*} {Γ : List (Formula V)} {φ : Formula V} (h : φ ∈ Γ) :
    DerivesIn Γ φ φ.size :=
  ⟨[φ], IsProof.nil.hyp h, List.mem_cons_self, by simp⟩

private theorem DerivesIn.dMp {V : Type*} {Γ : List (Formula V)} {φ ψ : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivesIn Γ (imp φ ψ) s₁) (h₂ : DerivesIn Γ φ s₂) :
    DerivesIn Γ ψ (ψ.size + s₁ + s₂) := by
  obtain ⟨M₁, hM₁, h1, hs₁⟩ := h₁
  obtain ⟨M₂, hM₂, h2, hs₂⟩ := h₂
  refine ⟨ψ :: (M₂ ++ M₁), (hM₁.append hM₂).mp (List.mem_append_left _ h2)
    (List.mem_append_right _ h1), List.mem_cons_self, ?_⟩
  simp only [proofSize_cons, proofSize_append]
  omega

private theorem derivesIn_of_derivableInSizeAndWidth {V : Type*} {Γ : List (Formula V)}
    {φ : Formula V} {n w : ℕ} (h : DerivableInSizeAndWidth Γ φ n w) :
    DerivesIn Γ φ (n * w) :=
  let ⟨L, hL, hφ, _, hps⟩ := h.exists_proofSize_le
  ⟨L, hL, hφ, hps⟩

private abbrev v0 : Formula (Fin 4) := var 0
private abbrev v1 : Formula (Fin 4) := var 1
private abbrev v2 : Formula (Fin 4) := var 2
private abbrev v3 : Formula (Fin 4) := var 3

private def countTautC : ℕ := 3 * 10 ^ 13

private theorem hundred_le_countTautC : 100 ≤ countTautC := by decide

private theorem derives_taut4 {V : Type*} {Γ : List (Formula V)} (ψ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, ψ.eval ![a, b, c, d] = true)
    (hbd : ψ.size ≤ 210) (A B C D : Formula V) {M : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {target : Formula V} (ht : Proposition.subst ![A, B, C, D] ψ = target := by rfl) :
    DerivesIn Γ target (countTautC * (M + 1)) := by
  subst ht
  refine (derivesIn_of_derivableInSizeAndWidth (tpl_valid ψ hbd hψ A B C D hA hB hC hD)).mono ?_
  rw [show 35000000 * (700000 * (M + 1)) = 24500000000000 * (M + 1) by ring]
  exact Nat.mul_le_mul_right (M + 1) (by decide : 24500000000000 ≤ countTautC)

private theorem derives_taut4_mp1 {V : Type*} {Γ : List (Formula V)}
    (ψ₁ ψ₂ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, (imp ψ₁ ψ₂).eval ![a, b, c, d] = true)
    (hbd : (imp ψ₁ ψ₂).size ≤ 210)
    (A B C D : Formula V) {M s₁ : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {P Q : Formula V} (h1 : DerivesIn Γ P s₁)
    (hP : Proposition.subst ![A, B, C, D] ψ₁ = P := by rfl)
    (hQ : Proposition.subst ![A, B, C, D] ψ₂ = Q := by rfl) :
    DerivesIn Γ Q (Q.size + countTautC * (M + 1) + s₁) :=
  (derives_taut4 (imp ψ₁ ψ₂) hψ hbd A B C D hA hB hC hD
    (by simp only [Proposition.subst, hP, hQ]; rfl)).dMp h1

private theorem derives_taut4_mp2 {V : Type*} {Γ : List (Formula V)}
    (ψ₁ ψ₂ ψ₃ : Formula (Fin 4))
    (hψ : ∀ a b c d : Bool, (imp ψ₁ (imp ψ₂ ψ₃)).eval ![a, b, c, d] = true)
    (hbd : (imp ψ₁ (imp ψ₂ ψ₃)).size ≤ 210)
    (A B C D : Formula V) {M s₁ s₂ : ℕ}
    (hA : A.size ≤ M) (hB : B.size ≤ M) (hC : C.size ≤ M) (hD : D.size ≤ M)
    {P Q R : Formula V} (h1 : DerivesIn Γ P s₁) (h2 : DerivesIn Γ Q s₂)
    (hP : Proposition.subst ![A, B, C, D] ψ₁ = P := by rfl)
    (hQ : Proposition.subst ![A, B, C, D] ψ₂ = Q := by rfl)
    (hR : Proposition.subst ![A, B, C, D] ψ₃ = R := by rfl) :
    DerivesIn Γ R (R.size + (Q.size + R.size + 1 + countTautC * (M + 1) + s₁) + s₂) :=
  ((derives_taut4 (imp ψ₁ (imp ψ₂ ψ₃)) hψ hbd A B C D hA hB hC hD
    (by simp only [Proposition.subst, hP, hQ, hR]; rfl)).dMp h1).dMp h2

private theorem derives_imp_neg_bot {V : Type*} {Γ : List (Formula V)} (e : V) :
    DerivesIn Γ (imp (var e) (Proposition.neg ⊥)) (countTautC * 2) :=
  derives_taut4 (imp v0 (Proposition.neg ⊥)) (by decide) (by decide) (var e) ⊥ ⊥ ⊥
    (M := 1) le_rfl le_rfl le_rfl le_rfl

private def bnodes (k : ℕ) : ℕ :=
  if k = 0 then 1 else 2 * k - 1

private theorem bnodes_le (k : ℕ) : bnodes k ≤ 2 * k + 1 := by
  unfold bnodes; split_ifs <;> omega

private theorem bnodes_split {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = c) :
    bnodes a + bnodes b + 1 = bnodes c := by
  unfold bnodes
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

private theorem bnodes_mul_pow_le {c C a b k : ℕ} (hab : a ≤ b) :
    c * C * bnodes a * (b + 1) ^ k ≤ (2 * c) * C * (b + 1) ^ (k + 1) := by
  have hbn : bnodes a ≤ 2 * (b + 1) := (bnodes_le a).trans (by omega)
  calc c * C * bnodes a * (b + 1) ^ k
      ≤ c * C * (2 * (b + 1)) * (b + 1) ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbn)
    _ = (2 * c) * C * (b + 1) ^ (k + 1) := by rw [pow_succ]; ring

/-- Balanced binary disjunction tree over `es` matching the split structure of `maskedXor`. -/
private def maskedOr {E : Type*} (p : E → Bool) (es : List E) : Formula E :=
  match es with
  | [] => ⊥
  | [e] => if p e then var e else ⊥
  | a :: b :: rest =>
    let l := a :: b :: rest
    let mid := l.length / 2
    .or (maskedOr p (l.take mid)) (maskedOr p (l.drop mid))
termination_by es.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private theorem maskedOr_nil {E : Type*} (p : E → Bool) : maskedOr p [] = ⊥ := by
  unfold maskedOr; rfl

private theorem maskedOr_singleton {E : Type*} (p : E → Bool) (e : E) :
    maskedOr p [e] = if p e then var e else ⊥ := by
  unfold maskedOr; rfl

private theorem maskedOr_cons_cons {E : Type*} (p : E → Bool) (a b : E) (rest : List E) :
    let l := a :: b :: rest
    maskedOr p l = .or (maskedOr p (l.take (l.length / 2)))
      (maskedOr p (l.drop (l.length / 2))) := by
  intro l; conv_lhs => unfold maskedOr

private theorem balancedSplit_rec {E : Type*} {P : List E → Prop}
    (hnil : P []) (hsingle : ∀ e, P [e])
    (hsplit : ∀ (a b : E) (rest : List E),
      let l := a :: b :: rest
      let L := l.take (l.length / 2)
      let R := l.drop (l.length / 2)
      L.length < l.length → R.length < l.length →
      1 ≤ L.length → 1 ≤ R.length →
      L.length + R.length = l.length →
      bnodes L.length + bnodes R.length + 1 = bnodes l.length →
      L ++ R = l → P L → P R → P l) :
    ∀ es, P es := by
  intro es
  induction hn : es.length using Nat.strong_induction_on generalizing es with
  | ind k ih =>
    match es with
    | [] => exact hnil
    | [e] => exact hsingle e
    | a :: b :: rest =>
      subst hn
      set l := a :: b :: rest
      set L := l.take (l.length / 2)
      set R := l.drop (l.length / 2)
      have hL_lt : L.length < l.length := by simp [L, l]; omega
      have hR_lt : R.length < l.length := by simp [R, l]; omega
      have hL1 : 1 ≤ L.length := by simp [L, l]; omega
      have hR1 : 1 ≤ R.length := by simp [R, l]; omega
      have hsum : L.length + R.length = l.length := by simp [L, R, l]; omega
      exact hsplit a b rest hL_lt hR_lt hL1 hR1 hsum (bnodes_split hL1 hR1 hsum)
        (List.take_append_drop ..) (ih L.length hL_lt L rfl) (ih R.length hR_lt R rfl)

private theorem size_maskedOr_le_bnodes {E : Type*} (p : E → Bool) (es : List E) :
    (maskedOr p es).size ≤ bnodes es.length := by
  revert es
  refine balancedSplit_rec (by simp [maskedOr_nil, bnodes])
    (fun e => by cases h : p e <;> simp [maskedOr_singleton, h, bnodes])
    (fun a b rest _ _ _ _ _ hbn _ ihL ihR => ?_)
  rw [maskedOr_cons_cons]
  change (maskedOr p _).size + (maskedOr p _).size + 1 ≤ bnodes _
  omega

private theorem size_maskedOr_le {E : Type*} (p : E → Bool) (es : List E) :
    (maskedOr p es).size ≤ 2 * es.length + 1 :=
  (size_maskedOr_le_bnodes p es).trans (bnodes_le es.length)

private theorem size_maskedOr_le_of_le {E : Type*} (p : E → Bool) {es : List E} {M : ℕ}
    (h : 2 * es.length + 1 ≤ M) : (maskedOr p es).size ≤ M :=
  (size_maskedOr_le p es).trans h

/-- Incidence mask of vertex `u` on `CountEdge (2 * n + 1)`. -/
private def vertexMask {n : ℕ} (u : Fin (2 * n + 1)) (e : CountEdge (2 * n + 1)) : Bool :=
  decide (e.val.1 = u ∨ e.val.2 = u)

private def otherEndpoint {m : ℕ} (u : Fin m) (e : CountEdge m) : Fin m :=
  if e.val.1 = u then e.val.2 else e.val.1

private theorem otherEndpoint_spec {n : ℕ} {u : Fin (2 * n + 1)} {e : CountEdge (2 * n + 1)}
    (hu : vertexMask u e = true) :
    ∃ hne : u ≠ otherEndpoint u e, countEdgeOfNe u (otherEndpoint u e) hne = e := by
  simp only [vertexMask, decide_eq_true_eq] at hu
  rcases hu with h1 | h2
  · have hoe : otherEndpoint u e = e.val.2 := by simp [otherEndpoint, h1]
    have hne : u ≠ otherEndpoint u e := by rw [hoe]; exact h1 ▸ e.property.ne
    exact ⟨hne, (countEdgeOfNe_eq_edge_iff hne e).mpr (Or.inl ⟨h1.symm, hoe⟩)⟩
  · have hne1 : e.val.1 ≠ u := h2 ▸ e.property.ne
    have hoe : otherEndpoint u e = e.val.1 := by simp [otherEndpoint, hne1]
    have hne : u ≠ otherEndpoint u e := by rw [hoe]; exact hne1.symm
    exact ⟨hne, (countEdgeOfNe_eq_edge_iff hne e).mpr (Or.inr ⟨h2.symm, hoe⟩)⟩

private theorem countEdgeOfNe_congr_right {m : ℕ} {u x y : Fin m} (hx : u ≠ x) (hy : u ≠ y)
    (h : x = y) : countEdgeOfNe u x hx = countEdgeOfNe u y hy := by
  subst h; rfl

private theorem atMostOneClause_mem_countTwo {n : ℕ} {u v₁ v₂ : Fin (2 * n + 1)}
    (hlt : v₁ < v₂) (hv1 : u ≠ v₁) (hv2 : u ≠ v₂)
    (hne : countEdgeOfNe u v₁ hv1 ≠ countEdgeOfNe u v₂ hv2) :
    imp (var (countEdgeOfNe u v₁ hv1)) (imp (var (countEdgeOfNe u v₂ hv2)) ⊥) ∈
      (CNF.countTwo (2 * n + 1)).map Clause.toFormula := by
  refine List.mem_map.mpr ⟨CNF.atMostOneClause u v₁ v₂ hv1 hv2,
    CNF.mem_countTwo.mpr (Or.inr ⟨u, v₁, v₂, hlt, hv1, hv2, rfl⟩), ?_⟩
  have hnd : ([(countEdgeOfNe u v₁ hv1, false), (countEdgeOfNe u v₂ hv2, false)] :
      Clause (CountEdge (2 * n + 1))).Nodup := by simp [hne]
  simp only [CNF.atMostOneClause, Clause.toFormula, hnd.dedup, List.map_cons, List.map_nil,
    Literal.negFormula, Bool.false_eq_true, ↓reduceIte, imps_cons, imps_nil]

private theorem derives_edge_imp_not_edge {n : ℕ} {u : Fin (2 * n + 1)}
    {e₁ e₂ : CountEdge (2 * n + 1)} (h1 : vertexMask u e₁ = true) (h2 : vertexMask u e₂ = true)
    (hne : e₁ ≠ e₂) :
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (var e₁) (Proposition.neg (var e₂))) (2 * countTautC + 20) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  obtain ⟨hv1, he1⟩ := otherEndpoint_spec h1
  obtain ⟨hv2, he2⟩ := otherEndpoint_spec h2
  set v₁ := otherEndpoint u e₁
  set v₂ := otherEndpoint u e₂
  have hvne : v₁ ≠ v₂ := fun hEq =>
    hne (he1.symm.trans ((countEdgeOfNe_congr_right hv1 hv2 hEq).trans he2))
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · have hmem : imp (var e₁) (imp (var e₂) ⊥) ∈ Γ := by
      rw [← he1, ← he2]
      exact atMostOneClause_mem_countTwo hlt hv1 hv2 (he1.symm ▸ he2.symm ▸ hne)
    exact (DerivesIn.dHyp hmem).mono (by simp [Proposition.size, countTautC])
  · have hmem : imp (var e₂) (imp (var e₁) ⊥) ∈ Γ := by
      rw [← he1, ← he2]
      exact atMostOneClause_mem_countTwo hgt hv2 hv1 (he1.symm ▸ he2.symm ▸ hne.symm)
    exact (derives_taut4_mp1 (imp v0 (imp v1 ⊥)) (imp v1 (imp v0 ⊥))
      (by decide) (by decide) (var e₂) (var e₁) ⊥ ⊥ (M := 1) le_rfl le_rfl le_rfl le_rfl
      (DerivesIn.dHyp hmem)).mono (by simp [Proposition.size]; omega)

private theorem derives_edge_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    {e₁ : CountEdge (2 * n + 1)} (he₁ : vertexMask u e₁ = true) :
    ∀ (R : List (CountEdge (2 * n + 1))), e₁ ∉ R →
      DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (var e₁) (Proposition.neg (maskedOr (vertexMask u) R)))
        (10 * countTautC * bnodes R.length * (R.length + 1)) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil]
      exact (derives_imp_neg_bot e₁).mono (by simp [bnodes, countTautC]))
    (fun e₂ hnot => by
      rw [maskedOr_singleton]
      by_cases hm2 : vertexMask u e₂ = true
      · simp only [hm2, ↓reduceIte]
        exact (derives_edge_imp_not_edge he₁ hm2 (fun h => hnot (by simp [h]))).mono
          (by simp [bnodes, countTautC])
      · simp only [hm2, Bool.false_eq_true, ↓reduceIte]
        exact (derives_imp_neg_bot e₁).mono (by simp [bnodes, countTautC]))
    (fun a b rest hL_lt hR_lt _ _ _ hbn _ ihL ihR hnot => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R' := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * l.length + 1
  have hsL : (maskedOr (vertexMask u) L).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsR : (maskedOr (vertexMask u) R').size ≤ M := size_maskedOr_le_of_le _ (by omega)
  refine (derives_taut4_mp2 (imp v0 (Proposition.neg v1)) (imp v0 (Proposition.neg v2))
      (imp v0 (Proposition.neg (.or v1 v2))) (by decide) (by decide)
      (var e₁) (maskedOr (vertexMask u) L) (maskedOr (vertexMask u) R') ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M])
      (ihL fun h => hnot (List.mem_of_mem_take h))
      (ihR fun h => hnot (List.mem_of_mem_drop h))).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hLle := Nat.mul_le_mul_left (10 * C * bnodes L.length)
    (show L.length + 1 ≤ l.length + 1 by omega)
  have hRle := Nat.mul_le_mul_left (10 * C * bnodes R'.length)
    (show R'.length + 1 ≤ l.length + 1 by omega)
  simp only [Proposition.size]
  rw [← hbn]
  dsimp only [M] at hsL hsR ⊢
  nlinarith

private theorem derives_maskedOr_imp_not_maskedOr {n : ℕ} (u : Fin (2 * n + 1))
    (R : List (CountEdge (2 * n + 1))) :
    ∀ (L : List (CountEdge (2 * n + 1))), (∀ e ∈ L, e ∉ R) →
      DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (maskedOr (vertexMask u) L) (Proposition.neg (maskedOr (vertexMask u) R)))
        (20 * countTautC * bnodes L.length * (L.length + R.length + 1) ^ 2) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  have hbot : ∀ k : ℕ, 1 ≤ bnodes k →
      DerivesIn Γ (imp ⊥ (Proposition.neg (maskedOr (vertexMask u) R)))
        (20 * countTautC * bnodes k * (k + R.length + 1) ^ 2) := fun k hbk => by
    refine (derives_taut4 (Γ := Γ) (imp ⊥ (Proposition.neg v0)) (by decide) (by decide)
      (maskedOr (vertexMask u) R) ⊥ ⊥ ⊥ (M := 2 * R.length + 1) (size_maskedOr_le _ R)
      (by simp) (by simp) (by simp)).mono ?_
    have h1 : 20 * (k + R.length + 1) ^ 2 ≤ 20 * bnodes k * (k + R.length + 1) ^ 2 := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left _ hbk)
    have hfac : (2 * R.length + 1) + 1 ≤ 20 * bnodes k * (k + R.length + 1) ^ 2 :=
      ((show (2 * R.length + 1) + 1 ≤ 20 * (k + R.length + 1) by omega).trans
        (Nat.mul_le_mul_left 20 (Nat.le_self_pow (by decide) _))).trans h1
    calc countTautC * (2 * R.length + 1 + 1)
        ≤ countTautC * (20 * bnodes k * (k + R.length + 1) ^ 2) := Nat.mul_le_mul_left _ hfac
      _ = 20 * countTautC * bnodes k * (k + R.length + 1) ^ 2 := by ring
  refine balancedSplit_rec
    (fun _ => by rw [maskedOr_nil]; exact hbot 0 (by simp [bnodes]))
    (fun e₁ hdisj => by
      rw [maskedOr_singleton]
      by_cases hm1 : vertexMask u e₁ = true
      · simp only [hm1, ↓reduceIte]
        refine (derives_edge_imp_not_maskedOr u hm1 R (hdisj e₁ List.mem_cons_self)).mono ?_
        have h1 : 10 * countTautC * bnodes R.length * (R.length + 1) ≤
            20 * countTautC * (R.length + 1) ^ 2 := by
          simpa only [pow_one] using
            bnodes_mul_pow_le (c := 10) (C := countTautC) (a := R.length) (b := R.length) (k := 1)
              le_rfl
        have h2 : 20 * countTautC * (R.length + 1) ^ 2 ≤
            20 * countTautC * (1 + R.length + 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        have hbn1 : bnodes [e₁].length = 1 := rfl
        rw [hbn1, mul_one]
        exact h1.trans h2
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
        exact hbot 1 (by simp [bnodes]))
    (fun a b rest hL1_lt hL2_lt _ _ _ hbn _ ih1 ih2 hdisj => ?_)
  set l := a :: b :: rest
  set L₁ := l.take (l.length / 2)
  set L₂ := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * (l.length + R.length) + 1
  have hs1 : (maskedOr (vertexMask u) L₁).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hs2 : (maskedOr (vertexMask u) L₂).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsR : (maskedOr (vertexMask u) R).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  refine (derives_taut4_mp2 (imp v0 (Proposition.neg v2)) (imp v1 (Proposition.neg v2))
      (imp (.or v0 v1) (Proposition.neg v2)) (by decide) (by decide)
      (maskedOr (vertexMask u) L₁) (maskedOr (vertexMask u) L₂) (maskedOr (vertexMask u) R) ⊥
      (M := M) hs1 hs2 hsR (by simp [M])
      (ih1 fun e he => hdisj e (List.mem_of_mem_take he))
      (ih2 fun e he => hdisj e (List.mem_of_mem_drop he))).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hsq : l.length + R.length + 1 ≤ (l.length + R.length + 1) ^ 2 :=
    Nat.le_mul_self _ |>.trans (by rw [pow_two])
  have hL1m := Nat.mul_le_mul_left (20 * C * bnodes L₁.length)
    (Nat.pow_le_pow_left (show L₁.length + R.length + 1 ≤ l.length + R.length + 1 by omega) 2)
  have hL2m := Nat.mul_le_mul_left (20 * C * bnodes L₂.length)
    (Nat.pow_le_pow_left (show L₂.length + R.length + 1 ≤ l.length + R.length + 1 by omega) 2)
  simp only [Proposition.size]
  rw [← hbn]
  dsimp only [M] at hs1 hs2 hsR ⊢
  nlinarith

private theorem derives_maskedOr_iff_maskedXor {n : ℕ} (u : Fin (2 * n + 1)) :
    ∀ (es : List (CountEdge (2 * n + 1))), es.Nodup →
      DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (Formula.iff (maskedOr (vertexMask u) es) (maskedXor (vertexMask u) es))
        (100 * countTautC * bnodes es.length * (es.length + 1) ^ 3) := by
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  have hrefl : ∀ (φ : Formula (CountEdge (2 * n + 1))), φ.size ≤ 1 →
      DerivesIn Γ (Formula.iff φ φ) (countTautC * 2) := fun φ hφ =>
    derives_taut4 (Γ := Γ) (Formula.iff v0 v0) (by decide) (by decide)
      φ ⊥ ⊥ ⊥ (M := 1) hφ le_rfl le_rfl le_rfl
  refine balancedSplit_rec
    (fun _ => by
      rw [maskedOr_nil, maskedXor_nil]
      exact (hrefl ⊥ le_rfl).mono (by simp [bnodes, countTautC]))
    (fun e _ => by
      rw [maskedOr_singleton, maskedXor_singleton]
      exact (hrefl _ (by cases vertexMask u e <;> rfl)).mono (by simp [bnodes, countTautC]))
    (fun a b rest hL_lt hR_lt _ _ hsum hbn hsplitEq ihL ihR hnd => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R := l.drop (l.length / 2)
  rw [← hsplitEq] at hnd
  obtain ⟨hndL, hndR, hdisj⟩ := List.nodup_append.mp hnd
  have hnot := derives_maskedOr_imp_not_maskedOr u R L fun e he hR => hdisj e he e hR rfl
  rw [maskedOr_cons_cons, maskedXor_cons_cons]
  set M := 10 * (l.length + 1) ^ 3
  have hlin3 : 2 * l.length + 1 ≤ M := by
    have h1 : l.length + 1 ≤ (l.length + 1) ^ 3 :=
      (pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    dsimp only [M]; omega
  have hsOL : (maskedOr (vertexMask u) L).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsOR : (maskedOr (vertexMask u) R).size ≤ M := size_maskedOr_le_of_le _ (by omega)
  have hsXL : (maskedXor (vertexMask u) L).size ≤ M :=
    (size_maskedXor_le _ L).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))
  have hsXR : (maskedXor (vertexMask u) R).size ≤ M :=
    (size_maskedXor_le _ R).trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 3))
  refine ((((derives_taut4 (Γ := Γ)
      (imp (Formula.iff v0 v2) (imp (Formula.iff v1 v3) (imp (imp v0 (Proposition.neg v1))
        (Formula.iff (.or v0 v1) (xor v2 v3))))) (by decide) (by decide)
      (maskedOr (vertexMask u) L) (maskedOr (vertexMask u) R)
      (maskedXor (vertexMask u) L) (maskedXor (vertexMask u) R) hsOL hsOR hsXL hsXR).dMp
      (ihL hndL)).dMp (ihR hndR)).dMp hnot).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hm3 : 1 ≤ (l.length + 1) ^ 3 := Nat.one_le_pow 3 (l.length + 1) (Nat.succ_pos _)
  have hnot_le : 20 * C * bnodes L.length * (L.length + R.length + 1) ^ 2 ≤
      40 * C * (l.length + 1) ^ 3 := by
    rw [hsum]
    exact bnodes_mul_pow_le (c := 20) (C := C) (k := 2) (le_of_lt hL_lt)
  have hLle := Nat.mul_le_mul_left (100 * C * bnodes L.length)
    (Nat.pow_le_pow_left (show L.length + 1 ≤ l.length + 1 by omega) 3)
  have hRle := Nat.mul_le_mul_left (100 * C * bnodes R.length)
    (Nat.pow_le_pow_left (show R.length + 1 ≤ l.length + 1 by omega) 3)
  simp only [Proposition.size, Formula.size_iff, size_xor]
  rw [← hbn]
  dsimp only [M] at hsOL hsOR hsXL hsXR ⊢
  nlinarith

private theorem derives_edge_imp_maskedOr {E : Type*} {Γ : List (Formula E)} (p : E → Bool)
    {e : E} (hp : p e = true) :
    ∀ (es : List E), e ∈ es →
      DerivesIn Γ (imp (var e) (maskedOr p es)) (10 * countTautC * (es.length + 1) ^ 2) := by
  refine balancedSplit_rec
    (fun hmem => by cases hmem)
    (fun e' hmem => by
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [maskedOr_singleton, hp]; simp only [↓reduceIte]
      have ht : DerivesIn Γ (imp (var e) (var e)) (countTautC * (1 + 1)) :=
        derives_taut4 (Γ := Γ) (imp v0 v0) (by decide) (by decide)
          (var e) ⊥ ⊥ ⊥ (M := 1) le_rfl le_rfl le_rfl le_rfl
      exact ht.mono (by simp [countTautC]))
    (fun a b rest hL_lt hR_lt _ _ _ _ hsplit ihL ihR hmem => ?_)
  set l := a :: b :: rest
  set L := l.take (l.length / 2)
  set R := l.drop (l.length / 2)
  rw [maskedOr_cons_cons]
  set M := 2 * l.length + 1
  have hsL : (maskedOr p L).size ≤ M := size_maskedOr_le_of_le p (by omega)
  have hsR : (maskedOr p R).size ≤ M := size_maskedOr_le_of_le p (by omega)
  have hfinish : ∀ {side : List E} (hslt : side.length < l.length)
      (h : DerivesIn Γ (imp (var e) (.or (maskedOr p L) (maskedOr p R)))
        ((imp (var e) (.or (maskedOr p L) (maskedOr p R))).size +
          countTautC * (M + 1) + 10 * countTautC * (side.length + 1) ^ 2)),
      DerivesIn Γ (imp (var e) (.or (maskedOr p L) (maskedOr p R)))
        (10 * countTautC * (l.length + 1) ^ 2) := fun {side} hslt h => by
    refine h.mono ?_
    have hc : 100 ≤ countTautC := hundred_le_countTautC
    generalize countTautC = C at *
    have hsq : (side.length + 1) ^ 2 + (l.length + 1) ≤ (l.length + 1) ^ 2 := by
      have : side.length + 1 ≤ l.length := by omega
      nlinarith
    simp only [Proposition.size]
    dsimp only [M] at hsL hsR ⊢
    nlinarith
  rcases List.mem_append.mp (hsplit.symm ▸ hmem) with hL | hR
  · exact hfinish hL_lt (derives_taut4_mp1 (imp v0 v1) (imp v0 (.or v1 v2))
      (by decide) (by decide) (var e) (maskedOr p L) (maskedOr p R) ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M]) (ihL hL))
  · exact hfinish hR_lt (derives_taut4_mp1 (imp v0 v2) (imp v0 (.or v1 v2))
      (by decide) (by decide) (var e) (maskedOr p L) (maskedOr p R) ⊥ (M := M)
      (by simp [M]) hsL hsR (by simp [M]) (ihR hR))

private theorem size_imps_negFormula_le {V : Type*} (ms : List (Literal V)) :
    (imps (ms.map Literal.negFormula) ⊥).size ≤ 4 * ms.length + 1 := by
  induction ms with
  | nil => simp [imps]
  | cons a t iht =>
    have ha : (Literal.negFormula a).size ≤ 3 := by
      rcases a with ⟨e, b⟩
      cases b <;> simp [Literal.negFormula, Proposition.size]
    simp only [List.map_cons, imps_cons, Proposition.size, List.length_cons]; omega

private theorem atLeastOneClause_dedup_spec {n : ℕ} (u : Fin (2 * n + 1)) :
    let ls := (CNF.atLeastOneClause u).dedup
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    (∀ l ∈ ls, l.2 = true ∧ vertexMask u l.1 = true) ∧ ls.length ≤ es.length := by
  intro ls es
  have hspec : ∀ l ∈ ls, l.2 = true ∧ vertexMask u l.1 = true := fun l hl => by
    have hmem := List.mem_dedup.mp hl
    simp only [CNF.atLeastOneClause, List.mem_filterMap, List.mem_finRange, true_and] at hmem
    obtain ⟨v, hv⟩ := hmem
    split_ifs at hv with huv
    injection hv with hl'; subst hl'
    refine ⟨rfl, ?_⟩
    simp only [vertexMask, countEdgeOfNe]
    split_ifs <;> simp
  refine ⟨hspec, ?_⟩
  have hinj : ls.toFinset.card ≤ ((ls.map Prod.fst).toFinset).card :=
    Finset.card_le_card_of_injOn Prod.fst
      (fun l hl => Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨l, List.mem_toFinset.mp (Finset.mem_coe.mp hl), rfl⟩)))
      fun l₁ hl₁ l₂ hl₂ hEq => Prod.ext hEq
        ((hspec l₁ (List.mem_toFinset.mp (Finset.mem_coe.mp hl₁))).1.trans
          (hspec l₂ (List.mem_toFinset.mp (Finset.mem_coe.mp hl₂))).1.symm)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup (CNF.atLeastOneClause u)),
    show es.length = (Finset.univ : Finset (CountEdge (2 * n + 1))).card from
      Finset.length_toList _]
  exact hinj.trans (Finset.card_le_univ _)

private theorem derives_strip_atLeastOneClause {n : ℕ} (u : Fin (2 * n + 1))
    (es : List (CountEdge (2 * n + 1))) (hes : ∀ e, e ∈ es)
    (ms : List (Literal (CountEdge (2 * n + 1)))) :
    (∀ l ∈ ms, l.2 = true ∧ vertexMask u l.1 = true) →
    ms.length ≤ es.length →
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (vertexMask u) es)) (imps (ms.map Literal.negFormula) ⊥))
      (10 * countTautC * (es.length + 1) +
        (es.length - ms.length) * (25 * countTautC * (es.length + 1) ^ 2)) →
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (vertexMask u) es)) ⊥)
      (10 * countTautC * (es.length + 1) +
        es.length * (25 * countTautC * (es.length + 1) ^ 2)) := by
  have hG_sz : (maskedOr (vertexMask u) es).size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  induction ms with
  | nil =>
    intro _ _ hder
    simpa only [List.map_nil, imps_nil, List.length_nil, Nat.sub_zero] using hder
  | cons l tl ih =>
    intro hms hlen hder
    obtain ⟨hl2, hlmask⟩ := hms l List.mem_cons_self
    have hnegF : Literal.negFormula l = Proposition.neg (var l.1) := by
      simp [Literal.negFormula, hl2]
    have hng_ne : DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (Proposition.neg (maskedOr (vertexMask u) es)) (Proposition.neg (var l.1))) _ :=
      derives_taut4_mp1 (imp v0 v1) (imp (Proposition.neg v1) (Proposition.neg v0))
        (by decide) (by decide) (var l.1) (maskedOr (vertexMask u) es) ⊥ ⊥ (M := 2 * es.length + 1)
        (by simp) hG_sz (by simp) (by simp)
        (derives_edge_imp_maskedOr (Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula)
          (vertexMask u) hlmask es (hes l.1))
    set Rest := imps (tl.map Literal.negFormula) ⊥
    have hRest_sz : Rest.size ≤ 4 * es.length + 1 :=
      (size_imps_negFormula_le tl).trans (by simp only [List.length_cons] at hlen; omega)
    set M := 4 * es.length + 5
    simp only [List.map_cons, imps_cons, hnegF] at hder
    have hnext : DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
        (imp (Proposition.neg (maskedOr (vertexMask u) es)) Rest) _ :=
      derives_taut4_mp2 (imp v0 (imp v1 v2)) (imp v0 v1) (imp v0 v2)
        (by decide) (by decide)
        (Proposition.neg (maskedOr (vertexMask u) es)) (Proposition.neg (var l.1)) Rest ⊥ (M := M)
        (by simp only [Formula.size_neg, M]; omega)
        (by simp only [Formula.size_neg, Formula.size_var, M]; omega)
        (by dsimp only [M]; omega) (by simp [M]) hder hng_ne
    refine ih (fun x hx => hms x (List.mem_cons_of_mem _ hx)) (by simp at hlen; omega)
      (hnext.mono ?_)
    have hsubEq : es.length - tl.length = (es.length - (l :: tl).length) + 1 := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hc : 100 ≤ countTautC := hundred_le_countTautC
    generalize countTautC = C at *
    have hsq : es.length + 1 ≤ (es.length + 1) ^ 2 :=
      Nat.le_mul_self _ |>.trans (by rw [pow_two])
    rw [hsubEq, Nat.add_mul, one_mul]
    simp only [Proposition.size]
    dsimp only [M]
    nlinarith

private theorem derives_neg_maskedOr_imp_bot {n : ℕ} (u : Fin (2 * n + 1)) :
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (imp (Proposition.neg (maskedOr (vertexMask u) es)) ⊥)
      (10 * countTautC * (es.length + 1) +
        es.length * (25 * countTautC * (es.length + 1) ^ 2)) := by
  intro es
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set G := maskedOr (vertexMask u) es
  have hG_sz : G.size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  set ls := (CNF.atLeastOneClause u).dedup
  obtain ⟨hls_spec, hls_len⟩ := atLeastOneClause_dedup_spec u
  change ∀ l ∈ ls, l.2 = true ∧ vertexMask u l.1 = true at hls_spec
  change ls.length ≤ es.length at hls_len
  have hcl_mem : imps (ls.map Literal.negFormula) ⊥ ∈ Γ :=
    List.mem_map.mpr ⟨CNF.atLeastOneClause u, CNF.mem_countTwo.mpr (Or.inl ⟨u, rfl⟩), rfl⟩
  have hcl_sz := size_imps_negFormula_le ls
  set M := 4 * es.length + 5
  have hlift : DerivesIn Γ (imp (Proposition.neg G) (imps (ls.map Literal.negFormula) ⊥)) _ :=
    derives_taut4_mp1 v0 (imp v1 v0) (by decide) (by decide)
      (imps (ls.map Literal.negFormula) ⊥) (Proposition.neg G) ⊥ ⊥ (M := M)
      (by dsimp only [M]; omega) (by simp only [Formula.size_neg, M]; omega)
      (by simp [M]) (by simp [M]) (DerivesIn.dHyp hcl_mem)
  refine derives_strip_atLeastOneClause u es (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    ls hls_spec hls_len (hlift.mono ?_)
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  simp only [Proposition.size]
  dsimp only [M]
  exact (show _ ≤ 10 * C * (es.length + 1) by nlinarith).trans (Nat.le_add_right _ _)

private theorem derives_vertex_maskedXor_true {n : ℕ} (u : Fin (2 * n + 1)) :
    let es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
    DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Formula.iff (maskedXor (vertexMask u) es) (boolConst true))
      (1000 * countTautC * (es.length + 1) ^ 4) := by
  intro es
  set Γ := (CNF.countTwo (2 * n + 1)).map Clause.toFormula
  set G := maskedOr (vertexMask u) es
  set X := maskedXor (vertexMask u) es
  have hG_sz : G.size ≤ 2 * es.length + 1 := size_maskedOr_le _ es
  have hX_sz : X.size ≤ 10 * (es.length + 1) ^ 3 := size_maskedXor_le _ es
  have hG_der : DerivesIn Γ G _ :=
    derives_taut4_mp1 (imp (Proposition.neg v0) ⊥) v0 (by decide) (by decide)
      G ⊥ ⊥ ⊥ (M := 2 * es.length + 1) hG_sz (by simp) (by simp) (by simp)
      (derives_neg_maskedOr_imp_bot u)
  have hGX := derives_maskedOr_iff_maskedXor u es (Finset.nodup_toList _)
  set M := 10 * (es.length + 1) ^ 3
  have hm3 : 1 ≤ (es.length + 1) ^ 3 := Nat.one_le_pow 3 (es.length + 1) (Nat.succ_pos _)
  have hG_le : G.size ≤ M := by
    have h1 : es.length + 1 ≤ (es.length + 1) ^ 3 :=
      (pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    dsimp only [M]; omega
  refine (derives_taut4_mp2 v0 (Formula.iff v0 v1) (Formula.iff v1 (boolConst true))
      (by decide) (by decide) G X ⊥ ⊥ (M := M) hG_le hX_sz
      (by simp [M]; omega) (by simp [M]; omega) hG_der hGX).mono ?_
  have hc : 100 ≤ countTautC := hundred_le_countTautC
  generalize countTautC = C at *
  have hGX_le : 100 * C * bnodes es.length * (es.length + 1) ^ 3 ≤
      200 * C * (es.length + 1) ^ 4 :=
    bnodes_mul_pow_le (c := 100) (C := C) (a := es.length) (b := es.length) (k := 3) le_rfl
  have hbc := size_boolConst_le (V := CountEdge (2 * n + 1)) true
  have hpow34 : (es.length + 1) ^ 3 ≤ (es.length + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hpow14 : es.length + 1 ≤ (es.length + 1) ^ 4 :=
    (pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have hespow : es.length * (25 * C * (es.length + 1) ^ 2) ≤ 25 * C * (es.length + 1) ^ 4 :=
    calc es.length * (25 * C * (es.length + 1) ^ 2)
        ≤ (es.length + 1) * (25 * C * (es.length + 1) ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = 25 * C * (es.length + 1) ^ 3 := by ring
      _ ≤ 25 * C * (es.length + 1) ^ 4 := Nat.mul_le_mul_left _ hpow34
  simp only [Formula.size_iff]
  dsimp only [M, G, X] at hG_sz hG_le hX_sz ⊢
  change _ ≤ _
  nlinarith

private theorem foldl_xor_vertexMask_false {n : ℕ} (e : CountEdge (2 * n + 1)) :
    ((List.finRange (2 * n + 1)).map fun u => (vertexMask u, true)).foldl
      (fun acc pc => acc ^^ pc.1 e) false = false := by
  rw [List.foldl_map]
  have haux : ∀ (ls : List (Fin (2 * n + 1))) (b : Bool), ls.Nodup →
      ls.foldl (fun acc u => acc ^^ vertexMask u e) b =
        (b ^^ decide (e.val.1 ∈ ls) ^^ decide (e.val.2 ∈ ls)) := by
    intro ls
    induction ls with
    | nil => intro b _; simp
    | cons a t ih =>
      intro b hnd
      obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih _ hndt]
      by_cases h1 : e.val.1 = a
      · subst h1
        have h2 : e.val.2 ≠ e.val.1 := e.property.ne.symm
        simp only [vertexMask, true_or, decide_true, List.mem_cons, h2, false_or, ha,
          decide_false]
        cases b <;> cases decide (e.val.2 ∈ t) <;> rfl
      · by_cases h2 : e.val.2 = a
        · subst h2
          simp only [vertexMask, or_true, decide_true, List.mem_cons, h1, false_or, ha,
            decide_false]
          cases b <;> cases decide (e.val.1 ∈ t) <;> rfl
        · simp only [vertexMask, h1, h2, or_self, decide_false, Bool.xor_false, List.mem_cons,
            false_or]
  rw [haux _ false (List.nodup_finRange _)]
  simp [List.mem_finRange]

private theorem foldl_xor_true_odd (n : ℕ) :
    ((List.finRange (2 * n + 1)).map fun u : Fin (2 * n + 1) => (vertexMask u, true)).foldl
      (fun acc pc => acc ^^ pc.2) false = true := by
  rw [List.foldl_map]
  have haux : ∀ (m : ℕ) (ls : List (Fin m)) (b : Bool),
      ls.foldl (fun acc _ => acc ^^ true) b = if ls.length % 2 = 0 then b else !b := by
    intro m ls
    induction ls with
    | nil => intro b; simp
    | cons _ t ih =>
      intro b
      rw [List.foldl_cons, ih, List.length_cons]
      cases b <;> rcases Nat.mod_two_eq_zero_or_one t.length with h | h <;> simp [h] <;> omega
  rw [haux _ _ false, List.length_finRange]
  have hodd : (2 * n + 1) % 2 = 1 := by omega
  simp [hodd]

private theorem treeNodes_mul_cubic_le (m a b c d : ℕ) (h : 2 * a * (b + c) ≤ d) :
    a * treeNodes m * (b * (m + 1) ^ 3 + c) ≤ d * (m + 1) ^ 4 := by
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have htn : treeNodes m ≤ 2 * (m + 1) := (treeNodes_le m).trans (by omega)
  have hbc : b * (m + 1) ^ 3 + c ≤ (b + c) * (m + 1) ^ 3 := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c hm3) _
  calc a * treeNodes m * (b * (m + 1) ^ 3 + c)
      ≤ a * (2 * (m + 1)) * ((b + c) * (m + 1) ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left a htn) hbc
    _ = (2 * a * (b + c)) * (m + 1) ^ 4 := by ring
    _ ≤ d * (m + 1) ^ 4 := Nat.mul_le_mul_right _ h

private theorem derives_maskedXor_false_bot {E : Type*} {Γ : List (Formula E)} (es : List E)
    (hnd : es.Nodup) :
    DerivesIn Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (600000000000000 * (es.length + 1) ^ 4) :=
  (derivesIn_of_derivableInSizeAndWidth (maskedXor_false_iff_bot (Γ := Γ) es hnd)).mono
    (treeNodes_mul_cubic_le _ _ _ _ _ (by decide))

private theorem derives_maskedXor_xor_comb {E : Type*} {Γ : List (Formula E)}
    (p₁ p₂ : E → Bool) (es : List E) :
    DerivesIn Γ
      (Formula.iff (xor (maskedXor p₁ es) (maskedXor p₂ es))
        (maskedXor (fun e => p₁ e ^^ p₂ e) es))
      (40000000000000000 * (es.length + 1) ^ 4) :=
  (derivesIn_of_derivableInSizeAndWidth (maskedXor_xor_iff (Γ := Γ) p₁ p₂ es)).mono
    (treeNodes_mul_cubic_le _ _ _ _ _ (by decide))

private theorem derives_bot_of_maskedXor_handshake {E : Type*} {Γ : List (Formula E)}
    (es : List E) (hnd : es.Nodup) (items : List ((E → Bool) × Bool)) (B : ℕ)
    (hitems : ∀ pc ∈ items, DerivesIn Γ (Formula.iff (maskedXor pc.1 es) (boolConst pc.2)) B)
    (hmask : ∀ e, items.foldl (fun acc pc => acc ^^ pc.1 e) false = false)
    (hcharge : items.foldl (fun acc pc => acc ^^ pc.2) false = true) :
    DerivesIn Γ ⊥ (10 ^ 17 * (items.length + 1) * (B + (es.length + 1) ^ 4)) := by
  set m := es.length
  have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
  have hm34 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)
  have hfold : ∀ vs : List ((E → Bool) × Bool), (∀ pc ∈ vs, pc ∈ items) →
      let p : E → Bool := fun e => vs.foldl (fun acc pc => acc ^^ pc.1 e) false
      let c : Bool := vs.foldl (fun acc pc => acc ^^ pc.2) false
      DerivesIn Γ (Formula.iff (maskedXor p es) (boolConst c))
        (600000000000000 * (m + 1) ^ 4 +
          vs.length * (B + 50000000000000000 * (m + 1) ^ 4)) := by
    intro vs hvs
    induction vs using List.reverseRecOn with
    | nil =>
      simpa only [List.foldl_nil, List.length_nil, zero_mul, add_zero, boolConst,
        Bool.false_eq_true, ↓reduceIte] using derives_maskedXor_false_bot (Γ := Γ) es hnd
    | append_singleton vs pc ih =>
      have ih' := ih fun x hx => hvs x (List.mem_append_left [pc] hx)
      have hpc := hitems pc (hvs pc (List.mem_append_right vs List.mem_cons_self))
      let p_vs : E → Bool := fun e => vs.foldl (fun acc q => acc ^^ q.1 e) false
      let c_vs : Bool := vs.foldl (fun acc q => acc ^^ q.2) false
      let p_next : E → Bool := fun e => (vs ++ [pc]).foldl (fun acc q => acc ^^ q.1 e) false
      have hmask_eq : (fun e => p_vs e ^^ pc.1 e) = p_next := funext fun e => by
        simp [p_vs, p_next]
      have hcomb : DerivesIn Γ
          (Formula.iff (xor (maskedXor p_vs es) (maskedXor pc.1 es)) (maskedXor p_next es))
          (40000000000000000 * (m + 1) ^ 4) :=
        hmask_eq ▸ derives_maskedXor_xor_comb (Γ := Γ) p_vs pc.1 es
      have hA : (maskedXor p_vs es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le p_vs es
      have hB : (maskedXor pc.1 es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le pc.1 es
      have hD : (maskedXor p_next es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le p_next es
      have hsc := derivesIn_of_derivableInSizeAndWidth
        (tpl_stepConst (Γ := Γ) c_vs pc.2 (maskedXor p_vs es) (maskedXor pc.1 es)
          (maskedXor p_next es) hA hB hD)
      have hstep := ((hsc.dMp ih').dMp hpc).dMp hcomb
      have hch_eq : (c_vs ^^ pc.2) = (vs ++ [pc]).foldl (fun acc q => acc ^^ q.2) false := by
        simp [c_vs]
      rw [hch_eq] at hstep
      refine hstep.mono ?_
      have hbc2 := size_boolConst_le (V := E) pc.2
      have hbc3 := size_boolConst_le (V := E) ((vs ++ [pc]).foldl (fun acc q => acc ^^ q.2) false)
      simp only [Proposition.size, Formula.size_iff, size_xor, List.length_append,
        List.length_singleton, Nat.add_mul, one_mul]
      omega
  have htop := hfold items (fun _ h => h)
  have hmask' : (fun e => items.foldl (fun acc pc => acc ^^ pc.1 e) false) = fun _ => false :=
    funext hmask
  rw [hmask', hcharge] at htop
  have hfalse : DerivesIn Γ (Formula.iff (maskedXor (fun _ => false) es) ⊥)
      (600000000000000 * (m + 1) ^ 4) :=
    derives_maskedXor_false_bot (Γ := Γ) es hnd
  have hFsz : (maskedXor (fun _ => false) es).size ≤ 10 * (m + 1) ^ 3 := size_maskedXor_le _ es
  have hcontra := derivesIn_of_derivableInSizeAndWidth
    (tpl_contra (Γ := Γ) (maskedXor (fun _ => false) es) hFsz)
  refine ((hcontra.dMp htop).dMp hfalse).mono ?_
  have hitemB : items.length * B ≤ (items.length + 1) * B :=
    Nat.mul_le_mul_right B (Nat.le_succ _)
  have h10 : 10 ^ 17 = 100000000000000000 := by decide
  rw [h10]
  simp only [Proposition.size, Formula.size_iff, Bot.bot]
  have hlin : 100000000000000000 * (items.length + 1) * (B + (m + 1) ^ 4) =
      100000000000000000 * ((items.length + 1) * B) +
      100000000000000000 * (items.length * (m + 1) ^ 4) +
      100000000000000000 * (m + 1) ^ 4 := by ring
  have hsum : items.length * (B + 50000000000000000 * (m + 1) ^ 4) =
      items.length * B + 50000000000000000 * (items.length * (m + 1) ^ 4) := by ring
  rw [hlin, hsum]
  omega

end UpperBound

/-- Explicit polynomial total-symbol-size upper bound for ordinary non-extended `Frege` refutations
of `Count₂(2n + 1)`. -/
def countTwoFregeSizeBound (n : ℕ) : ℕ :=
  10 ^ 17 * (2 * n + 2) *
    (1000 * countTautC * ((2 * n + 1) ^ 2 + 1) ^ 4 + ((2 * n + 1) ^ 2 + 1) ^ 4)

/-- `countTwoFregeSizeBound` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_countTwoFregeSizeBound :
    PolynomiallyBounded countTwoFregeSizeBound := by
  unfold countTwoFregeSizeBound
  fun_prop

/-- **Polynomial-size non-extended `Frege` upper bound for `Count₂(2n + 1)`**: ordinary
Hilbert–Frege (`Frege.IsProof`) refutes `CNF.countTwo (2 * n + 1)` with total symbol size at most
`countTwoFregeSizeBound n` (`O(n ^ 9)`). -/
theorem exists_isProof_symbolSize_countTwo (n : ℕ) :
    ∃ L, IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
      ⊥ ∈ L ∧ proofSize L ≤ countTwoFregeSizeBound n := by
  set es := (Finset.univ : Finset (CountEdge (2 * n + 1))).toList
  set items := (List.finRange (2 * n + 1)).map fun u => (vertexMask u, true)
  have hitems : ∀ pc ∈ items, DerivesIn ((CNF.countTwo (2 * n + 1)).map Clause.toFormula)
      (Formula.iff (maskedXor pc.1 es) (boolConst pc.2))
      (1000 * countTautC * (es.length + 1) ^ 4) := by
    intro pc hpc
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hpc
    exact derives_vertex_maskedXor_true u
  obtain ⟨L, hL, hbot, hsz⟩ :=
    derives_bot_of_maskedXor_handshake es (Finset.nodup_toList _) items
      (1000 * countTautC * (es.length + 1) ^ 4)
      hitems (fun e => foldl_xor_vertexMask_false e) (foldl_xor_true_odd n)
  refine ⟨L, hL, hbot, hsz.trans ?_⟩
  have hlen_items : items.length + 1 = 2 * n + 2 := by simp [items]
  have hlen_es : es.length ≤ (2 * n + 1) ^ 2 := by
    rw [show es.length = Fintype.card (CountEdge (2 * n + 1)) from Finset.length_toList _]
    have hle : Fintype.card (CountEdge (2 * n + 1)) ≤
        Fintype.card (Fin (2 * n + 1) × Fin (2 * n + 1)) := Fintype.card_subtype_le _
    simpa [Fintype.card_prod, Fintype.card_fin, pow_two] using hle
  have hpow4 : (es.length + 1) ^ 4 ≤ ((2 * n + 1) ^ 2 + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  rw [hlen_items]
  unfold countTwoFregeSizeBound
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hpow4) hpow4)

/-- **Unconditional exponential separation `AC⁰-Frege <_{exp} Frege` on the `MOD₂` Counting
Principle (`Count₂`)** [Ajtai1990], [BeameEtAl1996]: for every fixed alternation depth `d`, no
polynomially bounded function translates ordinary `Frege` refutations of `Count₂(2n + 1)` into
depth-`d` `Frege` refutations. -/
theorem not_exists_polynomiallyBounded_bdFrege_simulates_countTwo (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
      (∃ L, IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L ∧
        ⊥ ∈ L ∧ proofSize L ≤ s) →
      ∃ L', IsProof ((CNF.countTwo (2 * n + 1)).map Clause.toFormula) L' ∧
        ⊥ ∈ L' ∧ (∀ φ ∈ L', Formula.altDepth φ ≤ d) ∧ proofSize L' ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨k, hfk⟩ := hf.comp polynomiallyBounded_countTwoFregeSizeBound
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hfk
  obtain ⟨n₁, hn₁⟩ := hfk
  obtain ⟨n₀, hn₀⟩ := exists_forall_pow_lt_symbolSize_of_countTwo_refutation d k
  let N := max n₀ n₁
  obtain ⟨L', hL', hbot', hdep', hsz'⟩ := hsim N (countTwoFregeSizeBound N)
    (exists_isProof_symbolSize_countTwo N)
  have hlb := hn₀ N (le_max_left ..) L' hL' hbot' hdep'
  have hub := hsz'.trans (hn₁ N (le_max_right ..))
  omega

end Cslib.Logic.PL.Frege

