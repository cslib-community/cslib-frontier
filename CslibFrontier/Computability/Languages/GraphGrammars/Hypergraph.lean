/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import Mathlib.Basic.Finite.Sum

/-!
# Hypergraphs with External Nodes and Hyperedge Replacement

This module pins the hypergraph, isomorphism, and hyperedge-replacement conventions for
hyperedge replacement (HR) context-free graph grammars
([Engelfriet, pp. 125–213][Engelfriet1997]; [Habel][Habel1992];
[Drewes–Kreowski–Habel][DrewesKreowskiHabel1997]).

## Pinned Conventions and Comparison with Existing APIs

* **Hypergraphs with boundary pins (`Cslib.GraphGrammars.Hypergraph`):** A hypergraph of
  boundary type `k : ℕ` over a ranked edge-label alphabet `(L, rank : L → ℕ)` consists of a
  vertex type `V`, a hyperedge type `E`, edge labels `label : E → L`, ordered attachment lists
  `att : E → List V` of length `rank (label e)` (so parallel edges, self-loops, and repeated
  attachment nodes are permitted), and an injective external-node tuple `ext : Fin k ↪ V`
  (pairwise distinct gluing pins, matching the standard distinct-external-node convention of
  [Engelfriet1997] and [DrewesKreowskiHabel1997]).
* **Comparison with existing graph structures:** Unlike `SimpleGraph V` (unlabeled, loopless,
  binary), `Cslib.Multigraph` (`E → Sym2 V`, unlabeled unordered binary), and
  `Cslib.HypergraphMultiCut.Hypergraph V E` (`E → Finset V`, unlabeled unordered hyperedges
  without boundary pins), HR rewriting requires labeled hyperedges with *ordered* attachment
  sequences and designated external pins. `Hypergraph.primalGraph` projects any hypergraph to a
  `SimpleGraph`, and `Hypergraph.toMultigraph` bridges binary (`rank = 2`) hypergraphs directly
  to `Cslib.Multigraph.toSimpleGraph`.
* **Hyperedge replacement (`Hypergraph.replace`):** Replacing a hyperedge `e₀` of `H` by a
  replacement hypergraph `R` of matching boundary type `rank (H.label e₀)` removes `e₀`, adds
  the internal vertices `R.Internal := {v : R.V // v ∉ Set.range R.ext}` disjointly to `H.V`,
  and glues each external pin `R.ext i` onto `H.attAt e₀ i` via `Hypergraph.glueMap`. Because
  `R.ext` is injective, the pushout requires no vertex quotient on `H.V`, even when `H.att e₀`
  repeats vertices (e.g., self-loops).

## Main definitions

* `Cslib.GraphGrammars.Hypergraph`: labeled ordered-attachment hypergraph with `k` distinct
  external nodes.
* `Cslib.GraphGrammars.Hypergraph.handle`, `Cslib.GraphGrammars.Hypergraph.discrete`,
  `Cslib.GraphGrammars.Hypergraph.mapLabel`: single-edge handle, discrete boundary graph, and
  rank-preserving edge relabeling.
* `Cslib.GraphGrammars.Hypergraph.primalGraph`, `Cslib.GraphGrammars.Hypergraph.toMultigraph`:
  underlying simple graph and binary multigraph projections.
* `Cslib.GraphGrammars.Hypergraph.Iso` (`≃ₕ`): hypergraph isomorphism preserving labels,
  ordered attachments, and external pins.
* `Cslib.GraphGrammars.Hypergraph.replace`: hyperedge replacement `H[e₀ / R]`.

## Main results

* `Cslib.GraphGrammars.Hypergraph.toSimpleGraph_toMultigraph`: for binary hypergraphs, the
  multigraph projection has the same underlying simple graph as `primalGraph`.
* `Cslib.GraphGrammars.Hypergraph.Iso.primalGraph_treewidth_eq`: isomorphic hypergraphs have
  equal primal-graph treewidth.
* `Cslib.GraphGrammars.Hypergraph.replaceHandleLeftIso`,
  `Cslib.GraphGrammars.Hypergraph.replaceHandleRightIso`: left and right identity laws for
  handle replacement.
* `Cslib.GraphGrammars.Hypergraph.replaceIsoCongr`: replacement respects isomorphism.
* `Cslib.GraphGrammars.Hypergraph.replaceCommIso`: commutativity (local confluence) of
  replacing two distinct hyperedges.
* `Cslib.GraphGrammars.Hypergraph.replaceAssocIso`: associativity of nested hyperedge
  replacement.
* `Cslib.GraphGrammars.Hypergraph.card_replace_V`,
  `Cslib.GraphGrammars.Hypergraph.card_replace_E`: exact vertex and edge counts after
  replacement.

## References

* [J. Engelfriet, *Context-Free Graph Grammars*][Engelfriet1997]
* [F. Drewes, H.-J. Kreowski, and A. Habel, *Hyperedge Replacement Graph
  Grammars*][DrewesKreowskiHabel1997]
* [A. Habel, *Hyperedge Replacement: Grammars and Languages*][Habel1992]
-/

public section

namespace Cslib.GraphGrammars

universe uL uL'

/-- A labeled, ordered-attachment hypergraph of boundary type `k` over edge labels `L` with
arity function `rank : L → ℕ`. Attachment sequences may repeat vertices (allowing self-loops
and higher-arity multi-attachments), while the `k` external (gluing) vertices are pairwise
distinct (`Fin k ↪ V`). -/
structure Hypergraph {L : Type uL} (rank : L → ℕ) (k : ℕ) where
  /-- The vertex type. -/
  V : Type
  /-- The hyperedge type. -/
  E : Type
  /-- The label assigned to each hyperedge. -/
  label : E → L
  /-- The ordered sequence of attachment vertices of each hyperedge. -/
  att : E → List V
  /-- Each hyperedge's attachment list has length equal to the rank of its label. -/
  length_att : ∀ e, (att e).length = rank (label e)
  /-- The ordered sequence of pairwise distinct external (gluing) nodes. -/
  ext : Fin k ↪ V

namespace Hypergraph

variable {L : Type uL} {L' : Type uL'} {rank : L → ℕ} {rank' : L' → ℕ} {k k₁ k₂ : ℕ}

/-- The `i`-th attachment vertex of hyperedge `e` in `H`. -/
@[expose] def attAt (H : Hypergraph rank k) (e : H.E) (i : Fin (rank (H.label e))) : H.V :=
  (H.att e)[i.val]'(by rw [H.length_att e]; exact i.isLt)

theorem attAt_mem_att (H : Hypergraph rank k) (e : H.E) (i : Fin (rank (H.label e))) :
    H.attAt e i ∈ H.att e :=
  List.getElem_mem _

theorem mem_att_iff_exists_attAt (H : Hypergraph rank k) (e : H.E) {v : H.V} :
    v ∈ H.att e ↔ ∃ i : Fin (rank (H.label e)), H.attAt e i = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, H.length_att e ▸ hn⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by rw [H.length_att e]; exact i.isLt, rfl⟩

/-- Internal (non-external) vertices of `H`. -/
abbrev Internal (H : Hypergraph rank k) : Type :=
  { v : H.V // v ∉ Set.range H.ext }

/-- Reindex the boundary arity of `H` along an equality `k₁ = k₂`. -/
@[expose] def castExt (H : Hypergraph rank k₁) (hk : k₁ = k₂) : Hypergraph rank k₂ where
  V := H.V
  E := H.E
  label := H.label
  att := H.att
  length_att := H.length_att
  ext := ⟨fun i => H.ext (i.cast hk.symm), fun _ _ h =>
    Fin.ext (by simpa using congrArg Fin.val (H.ext.injective h))⟩

@[simp] theorem castExt_ext (H : Hypergraph rank k₁) (hk : k₁ = k₂) (i : Fin k₂) :
    (H.castExt hk).ext i = H.ext (i.cast hk.symm) := rfl

@[simp] theorem castExt_rfl (H : Hypergraph rank k) : H.castExt rfl = H := by
  cases H
  rfl

/-- The single-hyperedge handle (`a•`) with label `a`, `rank a` vertices `Fin (rank a)` serving
both as attachments and as external nodes, and a single edge. -/
@[expose] def handle (rank : L → ℕ) (a : L) : Hypergraph rank (rank a) where
  V := Fin (rank a)
  E := Unit
  label _ := a
  att _ := List.finRange (rank a)
  length_att _ := List.length_finRange
  ext := Function.Embedding.refl _

/-- The unique hyperedge of `handle rank a`. -/
@[expose] def handleEdge (rank : L → ℕ) (a : L) : (handle rank a).E := ()

@[simp] theorem handle_label (rank : L → ℕ) (a : L) :
    (handle rank a).label (handleEdge rank a) = a := rfl

@[simp] theorem attAt_handle (rank : L → ℕ) (a : L) (i : Fin (rank a)) :
    (handle rank a).attAt (handleEdge rank a) i = i := by
  simp [handle, handleEdge, attAt]

/-- The discrete (edgeless) hypergraph with `k` external vertices `Fin k`. -/
@[expose] def discrete (rank : L → ℕ) (k : ℕ) : Hypergraph rank k where
  V := Fin k
  E := Empty
  label e := e.elim
  att e := e.elim
  length_att e := e.elim
  ext := Function.Embedding.refl _

/-- Relabel the edges of `H` along a rank-preserving map `f : L → L'`. -/
@[expose] def mapLabel (H : Hypergraph rank k) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) : Hypergraph rank' k where
  V := H.V
  E := H.E
  label e := f (H.label e)
  att := H.att
  length_att e := (H.length_att e).trans (hf (H.label e)).symm
  ext := H.ext

/-- View an edge `e : H.E` as an edge of `H.mapLabel f hf`. -/
@[expose] def mapLabelEdge (H : Hypergraph rank k) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) (e : H.E) : (H.mapLabel f hf).E := e

@[simp] theorem mapLabel_label (H : Hypergraph rank k) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) (e : H.E) :
    (H.mapLabel f hf).label (H.mapLabelEdge f hf e) = f (H.label e) := rfl

@[simp] theorem mapLabel_att (H : Hypergraph rank k) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) (e : H.E) :
    (H.mapLabel f hf).att (H.mapLabelEdge f hf e) = H.att e := rfl

@[simp] theorem mapLabel_ext (H : Hypergraph rank k) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) (i : Fin k) :
    (H.mapLabel f hf).ext i = H.ext i := rfl

@[simp] theorem attAt_mapLabel (H : Hypergraph rank k) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) (e : H.E) (i : Fin (rank' (f (H.label e)))) :
    (H.mapLabel f hf).attAt (H.mapLabelEdge f hf e) i =
      H.attAt e (i.cast (hf (H.label e))) := rfl

/-! ### Underlying Simple Graph and Multigraph Projections -/

/-- The primal (Gaifman) simple graph of `H`: two distinct vertices are adjacent iff they
co-occur in the attachment list of some hyperedge. -/
@[expose] def primalGraph (H : Hypergraph rank k) : SimpleGraph H.V where
  Adj u v := u ≠ v ∧ ∃ e : H.E, u ∈ H.att e ∧ v ∈ H.att e
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨e, hu, hv⟩ := h.2; ⟨e, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem primalGraph_adj (H : Hypergraph rank k) {u v : H.V} :
    H.primalGraph.Adj u v ↔ u ≠ v ∧ ∃ e : H.E, u ∈ H.att e ∧ v ∈ H.att e :=
  Iff.rfl

/-- Endpoint map viewing a binary hypergraph (every hyperedge of rank `2`) as a
`Cslib.Multigraph` (`E → Sym2 V`). -/
@[expose] def toMultigraph (H : Hypergraph rank k) (h2 : ∀ e : H.E, rank (H.label e) = 2)
    (e : H.E) : Sym2 H.V :=
  s((H.att e)[0]'(by rw [H.length_att, h2 e]; omega),
    (H.att e)[1]'(by rw [H.length_att, h2 e]; omega))

/-- For a binary hypergraph, the simple graph underlying `toMultigraph` coincides with
`primalGraph`. -/
theorem toSimpleGraph_toMultigraph (H : Hypergraph rank k)
    (h2 : ∀ e : H.E, rank (H.label e) = 2) :
    Cslib.Multigraph.toSimpleGraph (H.toMultigraph h2) = H.primalGraph := by
  ext u v
  rw [Cslib.Multigraph.toSimpleGraph_adj, primalGraph_adj]
  refine and_congr_right fun huv => exists_congr fun e => ?_
  have hlen : (H.att e).length = 2 := (H.length_att e).trans (h2 e)
  match hlist : H.att e with
  | [a, b] =>
    simp only [toMultigraph, hlist, List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq_iff,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨by tauto, by tauto⟩
    · rintro ⟨rfl | rfl, rfl | rfl⟩
      · exact absurd rfl huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huv
  | [] | [_] | _ :: _ :: _ :: _ =>
    simp [hlist] at hlen

/-! ### Hypergraph Isomorphism -/

/-- An isomorphism between two `k`-hypergraphs: bijections on vertices and edges preserving
labels, ordered attachment lists, and external nodes. -/
structure Iso (H₁ H₂ : Hypergraph rank k) where
  /-- Bijection between vertex types. -/
  vertexEquiv : H₁.V ≃ H₂.V
  /-- Bijection between edge types. -/
  edgeEquiv : H₁.E ≃ H₂.E
  /-- Edge labels are preserved. -/
  map_label : ∀ e, H₂.label (edgeEquiv e) = H₁.label e
  /-- Ordered attachment lists are preserved. -/
  map_att : ∀ e, H₂.att (edgeEquiv e) = (H₁.att e).map vertexEquiv
  /-- External nodes are preserved in order. -/
  map_ext : ∀ i, H₂.ext i = vertexEquiv (H₁.ext i)

/-- Notation for hypergraph isomorphism. -/
scoped infix:25 " ≃ₕ " => Hypergraph.Iso

namespace Iso

/-- Reflexive isomorphism. -/
@[expose] def refl (H : Hypergraph rank k) : H ≃ₕ H where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  map_label _ := rfl
  map_att _ := by simp
  map_ext _ := rfl

/-- Inverse isomorphism. -/
@[expose] def symm {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) : H₂ ≃ₕ H₁ where
  vertexEquiv := φ.vertexEquiv.symm
  edgeEquiv := φ.edgeEquiv.symm
  map_label e := by
    have h := φ.map_label (φ.edgeEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  map_att e := by
    have h := φ.map_att (φ.edgeEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h
    rw [h, List.map_map]
    simp
  map_ext i := by
    rw [φ.map_ext i, Equiv.symm_apply_apply]

/-- Composition of hypergraph isomorphisms. -/
@[expose] def trans {H₁ H₂ H₃ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) (ψ : H₂ ≃ₕ H₃) :
    H₁ ≃ₕ H₃ where
  vertexEquiv := φ.vertexEquiv.trans ψ.vertexEquiv
  edgeEquiv := φ.edgeEquiv.trans ψ.edgeEquiv
  map_label e := by rw [Equiv.trans_apply, ψ.map_label, φ.map_label]
  map_att e := by
    rw [Equiv.trans_apply, ψ.map_att, φ.map_att, List.map_map]
    rfl
  map_ext i := by rw [ψ.map_ext, φ.map_ext, Equiv.trans_apply]

theorem map_attAt {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) (e : H₁.E)
    (i : Fin (rank (H₁.label e))) :
    H₂.attAt (φ.edgeEquiv e) (i.cast (congrArg rank (φ.map_label e).symm)) =
      φ.vertexEquiv (H₁.attAt e i) := by
  simp only [attAt, Fin.val_cast]
  have h := φ.map_att e
  simp only [h, List.getElem_map]

/-- Transport an isomorphism along `castExt`. -/
@[expose] def castExt {H₁ H₂ : Hypergraph rank k₁} (φ : H₁ ≃ₕ H₂) (hk : k₁ = k₂) :
    H₁.castExt hk ≃ₕ H₂.castExt hk where
  vertexEquiv := φ.vertexEquiv
  edgeEquiv := φ.edgeEquiv
  map_label := φ.map_label
  map_att := φ.map_att
  map_ext i := φ.map_ext (i.cast hk.symm)

/-- Transport an isomorphism along a rank-preserving relabeling. -/
@[expose] def mapLabel {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) (f : L → L')
    (hf : ∀ a, rank' (f a) = rank a) :
    H₁.mapLabel f hf ≃ₕ H₂.mapLabel f hf where
  vertexEquiv := φ.vertexEquiv
  edgeEquiv := φ.edgeEquiv
  map_label e := congrArg f (φ.map_label e)
  map_att := φ.map_att
  map_ext := φ.map_ext

/-- An isomorphism of hypergraphs induces an isomorphism of their primal simple graphs. -/
@[expose] def toPrimalGraphIso {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) :
    H₁.primalGraph ≃g H₂.primalGraph where
  toEquiv := φ.vertexEquiv
  map_rel_iff' {u v} := by
    rw [primalGraph_adj, primalGraph_adj]
    refine and_congr (not_congr φ.vertexEquiv.apply_eq_iff_eq) ?_
    constructor
    · rintro ⟨e, hu, hv⟩
      refine ⟨φ.edgeEquiv.symm e, ?_, ?_⟩
      · have h := φ.map_att (φ.edgeEquiv.symm e)
        rw [Equiv.apply_symm_apply] at h
        rw [h, List.mem_map] at hu
        obtain ⟨x, hx, hxu⟩ := hu
        rwa [← φ.vertexEquiv.injective hxu]
      · have h := φ.map_att (φ.edgeEquiv.symm e)
        rw [Equiv.apply_symm_apply] at h
        rw [h, List.mem_map] at hv
        obtain ⟨x, hx, hxv⟩ := hv
        rwa [← φ.vertexEquiv.injective hxv]
    · rintro ⟨e, hu, hv⟩
      exact ⟨φ.edgeEquiv e, by rw [φ.map_att]; exact List.mem_map_of_mem hu,
        by rw [φ.map_att]; exact List.mem_map_of_mem hv⟩

/-- Isomorphic hypergraphs have equal primal-graph treewidth. -/
theorem primalGraph_treewidth_eq {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) :
    H₁.primalGraph.treewidth = H₂.primalGraph.treewidth :=
  φ.toPrimalGraphIso.treewidth_eq

/-- Induced bijection on internal vertices. -/
@[expose] def internalEquiv {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) :
    H₁.Internal ≃ H₂.Internal where
  toFun v := ⟨φ.vertexEquiv v.val, by
    rintro ⟨i, hi⟩
    apply v.property
    exact ⟨i, φ.vertexEquiv.injective ((φ.map_ext i).symm.trans hi)⟩⟩
  invFun w := ⟨φ.vertexEquiv.symm w.val, by
    rintro ⟨i, hi⟩
    apply w.property
    refine ⟨i, ?_⟩
    rw [φ.map_ext i, hi, Equiv.apply_symm_apply]⟩
  left_inv v := Subtype.ext (φ.vertexEquiv.symm_apply_apply v.val)
  right_inv w := Subtype.ext (φ.vertexEquiv.apply_symm_apply w.val)

end Iso

/-! ### Hyperedge Replacement -/

open scoped Classical in
/-- Gluing map sending each vertex of the replacement hypergraph `R` into `H.V ⊕ R.Internal`:
the `i`-th external node `R.ext i` is glued to the `i`-th attachment node `H.attAt e₀ i` of
`e₀`, while internal vertices of `R` are injected freshly via `Sum.inr`. -/
noncomputable def glueMap (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (v : R.V) : H.V ⊕ R.Internal :=
  if h : v ∈ Set.range R.ext then
    Sum.inl (H.attAt e₀ h.choose)
  else
    Sum.inr ⟨v, h⟩

@[simp] theorem glueMap_ext (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (i : Fin (rank (H.label e₀))) :
    H.glueMap e₀ R (R.ext i) = Sum.inl (H.attAt e₀ i) := by
  unfold glueMap
  split_ifs with h
  · rw [R.ext.injective h.choose_spec]
  · exact False.elim (h ⟨i, rfl⟩)

@[simp] theorem glueMap_internal (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (v : R.Internal) :
    H.glueMap e₀ R v.val = Sum.inr v := by
  unfold glueMap
  split_ifs with h
  · exact False.elim (v.property h)
  · rfl

theorem glueMap_eq_inl_iff (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) {v : R.V} {u : H.V} :
    H.glueMap e₀ R v = Sum.inl u ↔ ∃ i, R.ext i = v ∧ H.attAt e₀ i = u := by
  by_cases h : v ∈ Set.range R.ext
  · obtain ⟨i, rfl⟩ := h
    rw [glueMap_ext]
    simp only [Sum.inl.injEq]
    constructor
    · intro hu
      exact ⟨i, rfl, hu⟩
    · rintro ⟨j, hj, hu⟩
      rw [← R.ext.injective hj]
      exact hu
  · rw [H.glueMap_internal e₀ R ⟨v, h⟩]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨i, rfl, -⟩
    exact h ⟨i, rfl⟩

theorem glueMap_eq_inr_iff (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) {v : R.V} {w : R.Internal} :
    H.glueMap e₀ R v = Sum.inr w ↔ v = w.val := by
  by_cases h : v ∈ Set.range R.ext
  · obtain ⟨i, rfl⟩ := h
    rw [glueMap_ext]
    simp only [reduceCtorEq, false_iff]
    intro heq
    exact w.property ⟨i, heq⟩
  · rw [H.glueMap_internal e₀ R ⟨v, h⟩]
    simp only [Sum.inr.injEq, Subtype.ext_iff]

/-- Replace hyperedge `e₀` of `H` by the hypergraph `R` of matching boundary type
`rank (H.label e₀)`. The hyperedge `e₀` is removed, `R`'s internal vertices are added
disjointly, and `R.ext i` is identified with `H.attAt e₀ i`. -/
@[expose] noncomputable def replace (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) : Hypergraph rank k where
  V := H.V ⊕ R.Internal
  E := { e : H.E // e ≠ e₀ } ⊕ R.E
  label
    | .inl e => H.label e.val
    | .inr e' => R.label e'
  att
    | .inl e => (H.att e.val).map Sum.inl
    | .inr e' => (R.att e').map (H.glueMap e₀ R)
  length_att e := by
    cases e with
    | inl e => simp [H.length_att]
    | inr e' => simp [R.length_att]
  ext := H.ext.trans ⟨Sum.inl, Sum.inl_injective⟩

/-- View an untouched edge `e ≠ e₀` of `H` as an edge of `H.replace e₀ R`. -/
@[expose] def replaceEdgeOld (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e : H.E) (he : e ≠ e₀) :
    (H.replace e₀ R).E :=
  Sum.inl ⟨e, he⟩

/-- View an edge `e'` of `R` as an edge of `H.replace e₀ R`. -/
@[expose] def replaceEdgeNew (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e' : R.E) :
    (H.replace e₀ R).E :=
  Sum.inr e'

@[simp] theorem replace_label_old (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e : H.E) (he : e ≠ e₀) :
    (H.replace e₀ R).label (H.replaceEdgeOld e₀ R e he) = H.label e := rfl

@[simp] theorem replace_label_new (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e' : R.E) :
    (H.replace e₀ R).label (H.replaceEdgeNew e₀ R e') = R.label e' := rfl

@[simp] theorem replace_att_old (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e : H.E) (he : e ≠ e₀) :
    (H.replace e₀ R).att (H.replaceEdgeOld e₀ R e he) = (H.att e).map Sum.inl := rfl

@[simp] theorem replace_att_new (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e' : R.E) :
    (H.replace e₀ R).att (H.replaceEdgeNew e₀ R e') = (R.att e').map (H.glueMap e₀ R) := rfl

@[simp] theorem replace_ext (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (i : Fin k) :
    (H.replace e₀ R).ext i = Sum.inl (H.ext i) := rfl

@[simp] theorem attAt_replace_old (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e : H.E) (he : e ≠ e₀)
    (i : Fin (rank (H.label e))) :
    (H.replace e₀ R).attAt (H.replaceEdgeOld e₀ R e he) i = Sum.inl (H.attAt e i) := by
  simp [replaceEdgeOld, replace, attAt]

@[simp] theorem attAt_replace_new (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) (e' : R.E)
    (i : Fin (rank (R.label e'))) :
    (H.replace e₀ R).attAt (H.replaceEdgeNew e₀ R e') i = H.glueMap e₀ R (R.attAt e' i) := by
  simp [replaceEdgeNew, replace, attAt]

/-! ### Algebraic Laws of Hyperedge Replacement -/

open scoped Classical in
/-- Right identity: replacing a hyperedge by its own handle yields an isomorphic hypergraph. -/
noncomputable def replaceHandleRightIso (H : Hypergraph rank k) (e₀ : H.E) :
    H.replace e₀ (handle rank (H.label e₀)) ≃ₕ H :=
  let vFun : H.V ⊕ (handle rank (H.label e₀)).Internal → H.V
    | .inl v => v
    | .inr v => False.elim (v.property ⟨v.val, rfl⟩)
  { vertexEquiv :=
      { toFun := vFun
        invFun := Sum.inl
        left_inv := fun
          | .inl _ => rfl
          | .inr v => False.elim (v.property ⟨v.val, rfl⟩)
        right_inv _ := rfl }
    edgeEquiv :=
      let eFun : { e : H.E // e ≠ e₀ } ⊕ Unit → H.E
        | .inl e => e.val
        | .inr () => e₀
      let eInv (e : H.E) : { e : H.E // e ≠ e₀ } ⊕ Unit :=
        if h : e = e₀ then .inr () else .inl ⟨e, h⟩
      { toFun := eFun
        invFun := eInv
        left_inv := fun
          | .inl e => by
            dsimp only [eFun, eInv]
            split_ifs with h
            · exact False.elim (e.property h)
            · rfl
          | .inr () => by
            dsimp only [eFun, eInv]
            split_ifs with h
            · rfl
            · exact False.elim (h rfl)
        right_inv e := by
          dsimp only [eFun, eInv]
          split_ifs with h
          · exact h.symm
          · rfl }
    map_label := fun
      | .inl _ => rfl
      | .inr () => rfl
    map_att := fun
      | .inl e => by
        refine (List.map_id (H.att e.val)).symm.trans ?_
        refine Eq.trans ?_ List.map_map.symm
        exact List.map_congr_left fun _ _ => rfl
      | .inr () => by
        refine Eq.trans ?_ List.map_map.symm
        refine List.ext_getElem ?_ fun n h₁ _ => ?_
        · simp only [List.length_map, handle, List.length_finRange, H.length_att]
          rfl
        · have hn : n < rank (H.label e₀) := by
            have h' : n < (H.att e₀).length := h₁
            simpa [H.length_att] using h'
          have hg : H.glueMap e₀ (handle rank (H.label e₀)) ⟨n, hn⟩ =
              Sum.inl (H.attAt e₀ ⟨n, hn⟩) :=
            H.glueMap_ext e₀ (handle rank (H.label e₀)) ⟨n, hn⟩
          simp only [List.getElem_map]
          have hfin : ((handle rank (H.label e₀)).att ())[n]'(by simp [handle, hn]) =
              (⟨n, hn⟩ : Fin (rank (H.label e₀))) := by
            simp [handle]
          change (H.att e₀)[n]'(H.length_att e₀ ▸ hn) =
            vFun (H.glueMap e₀ (handle rank (H.label e₀))
              (((handle rank (H.label e₀)).att ())[n]'(by simp [handle, hn])))
          rw [hfin, hg]
          rfl
    map_ext _ := rfl }

/-- Left identity: replacing the sole edge of a handle `a•` by `R` yields a hypergraph
isomorphic to `R`. -/
noncomputable def replaceHandleLeftIso (a : L) (R : Hypergraph rank (rank a)) :
    (handle rank a).replace (handleEdge rank a) R ≃ₕ R :=
  let vFun : Fin (rank a) ⊕ R.Internal → R.V
    | .inl i => R.ext i
    | .inr v => v.val
  { vertexEquiv :=
      { toFun := vFun
        invFun := (handle rank a).glueMap (handleEdge rank a) R
        left_inv := fun
          | .inl i =>
            ((handle rank a).glueMap_ext (handleEdge rank a) R i).trans
              (congrArg Sum.inl (attAt_handle rank a i))
          | .inr v => (handle rank a).glueMap_internal (handleEdge rank a) R v
        right_inv v := by
          by_cases h : v ∈ Set.range R.ext
          · obtain ⟨i, rfl⟩ := h
            have hg := (handle rank a).glueMap_ext (handleEdge rank a) R i
            rw [attAt_handle] at hg
            exact (congrArg vFun hg).trans rfl
          · exact (congrArg vFun ((handle rank a).glueMap_internal (handleEdge rank a) R
              ⟨v, h⟩)).trans rfl }
    edgeEquiv :=
      { toFun := fun
          | .inl e => False.elim (e.property rfl)
          | .inr e' => e'
        invFun := Sum.inr
        left_inv := fun
          | .inl e => False.elim (e.property rfl)
          | .inr _ => rfl
        right_inv _ := rfl }
    map_label := fun
      | .inl e => False.elim (e.property rfl)
      | .inr _ => rfl
    map_att := fun
      | .inl e => False.elim (e.property rfl)
      | .inr e' => by
        refine (List.map_id (R.att e')).symm.trans ?_
        refine (List.map_congr_left fun v _ => ?_).trans List.map_map.symm
        change v = vFun ((handle rank a).glueMap (handleEdge rank a) R v)
        by_cases h : v ∈ Set.range R.ext
        · obtain ⟨i, rfl⟩ := h
          have hg := (handle rank a).glueMap_ext (handleEdge rank a) R i
          rw [attAt_handle] at hg
          exact (congrArg vFun hg).symm
        · exact (congrArg vFun ((handle rank a).glueMap_internal (handleEdge rank a) R
            ⟨v, h⟩)).symm
    map_ext _ := rfl }

/-- Replacement respects hypergraph isomorphism in both arguments. -/
noncomputable def replaceIsoCongr {H₁ H₂ : Hypergraph rank k} (φ : H₁ ≃ₕ H₂) (e₀ : H₁.E)
    (R₁ : Hypergraph rank (rank (H₁.label e₀)))
    (R₂ : Hypergraph rank (rank (H₂.label (φ.edgeEquiv e₀))))
    (ψ : R₁.castExt (congrArg rank (φ.map_label e₀).symm) ≃ₕ R₂) :
    H₁.replace e₀ R₁ ≃ₕ H₂.replace (φ.edgeEquiv e₀) R₂ :=
  let castInt : R₁.Internal ≃ (R₁.castExt (congrArg rank (φ.map_label e₀).symm)).Internal :=
    Equiv.subtypeEquivRight fun v => by
      simp only [Set.mem_range]
      constructor
      · rintro h ⟨i, hi⟩
        exact h ⟨i.cast (congrArg rank (φ.map_label e₀)), hi⟩
      · rintro h ⟨i, hi⟩
        refine h ⟨i.cast (congrArg rank (φ.map_label e₀)).symm, ?_⟩
        rw [castExt_ext]
        have hcast : (i.cast (congrArg rank (φ.map_label e₀)).symm).cast
            (congrArg rank (φ.map_label e₀)) = i := Fin.ext rfl
        rw [hcast]
        exact hi
  let vEq : (H₁.V ⊕ R₁.Internal) ≃ (H₂.V ⊕ R₂.Internal) :=
    Equiv.sumCongr φ.vertexEquiv (castInt.trans ψ.internalEquiv)
  { vertexEquiv := vEq
    edgeEquiv := Equiv.sumCongr
      { toFun := fun e => ⟨φ.edgeEquiv e.val, fun h => e.property (φ.edgeEquiv.injective h)⟩
        invFun := fun e => ⟨φ.edgeEquiv.symm e.val, fun h =>
          e.property (by rw [← Equiv.apply_symm_apply φ.edgeEquiv e.val, h])⟩
        left_inv e := Subtype.ext (φ.edgeEquiv.symm_apply_apply e.val)
        right_inv e := Subtype.ext (φ.edgeEquiv.apply_symm_apply e.val) }
      ψ.edgeEquiv
    map_label := fun
      | .inl e => φ.map_label e.val
      | .inr e' => ψ.map_label e'
    map_att := fun
      | .inl e => by
        change (H₂.att (φ.edgeEquiv e.val)).map Sum.inl = ((H₁.att e.val).map Sum.inl).map vEq
        rw [φ.map_att e.val, List.map_map, List.map_map]
        rfl
      | .inr e' => by
        refine (congrArg (List.map (H₂.glueMap (φ.edgeEquiv e₀) R₂)) (ψ.map_att e')).trans ?_
        refine List.map_map.trans ?_
        refine (List.map_congr_left fun v _ => ?_).trans List.map_map.symm
        change H₂.glueMap (φ.edgeEquiv e₀) R₂ (ψ.vertexEquiv v) = vEq (H₁.glueMap e₀ R₁ v)
        by_cases h : v ∈ Set.range R₁.ext
        · obtain ⟨i, rfl⟩ := h
          have h1 := H₁.glueMap_ext e₀ R₁ i
          have h2 : ψ.vertexEquiv (R₁.ext i) =
              R₂.ext (i.cast (congrArg rank (φ.map_label e₀).symm)) := by
            have hme := ψ.map_ext (i.cast (congrArg rank (φ.map_label e₀).symm))
            simpa [castExt_ext] using hme.symm
          have h3 := H₂.glueMap_ext (φ.edgeEquiv e₀) R₂
            (i.cast (congrArg rank (φ.map_label e₀).symm))
          rw [h2, h3, φ.map_attAt e₀ i, h1]
          rfl
        · have h1 := H₁.glueMap_internal e₀ R₁ ⟨v, h⟩
          have hw : ψ.vertexEquiv v ∉ Set.range R₂.ext :=
            (ψ.internalEquiv (castInt ⟨v, h⟩)).property
          have h2 := H₂.glueMap_internal (φ.edgeEquiv e₀) R₂ ⟨ψ.vertexEquiv v, hw⟩
          rw [h2, h1]
          rfl
    map_ext i := congrArg Sum.inl (φ.map_ext i) }

/-- **Commutativity (local confluence) of independent hyperedge replacements:** replacing two
distinct hyperedges `e₁ ≠ e₂` of `H` in either order produces isomorphic hypergraphs. -/
noncomputable def replaceCommIso (H : Hypergraph rank k) {e₁ e₂ : H.E} (hne : e₁ ≠ e₂)
    (R₁ : Hypergraph rank (rank (H.label e₁)))
    (R₂ : Hypergraph rank (rank (H.label e₂))) :
    (H.replace e₁ R₁).replace (H.replaceEdgeOld e₁ R₁ e₂ hne.symm) R₂ ≃ₕ
      (H.replace e₂ R₂).replace (H.replaceEdgeOld e₂ R₂ e₁ hne) R₁ :=
  let vFun : (H.V ⊕ R₁.Internal) ⊕ R₂.Internal → (H.V ⊕ R₂.Internal) ⊕ R₁.Internal
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr v₁) => .inr v₁
    | .inr v₂ => .inl (.inr v₂)
  { vertexEquiv :=
      { toFun := vFun
        invFun := fun
          | .inl (.inl v) => .inl (.inl v)
          | .inl (.inr v₂) => .inr v₂
          | .inr v₁ => .inl (.inr v₁)
        left_inv := fun
          | .inl (.inl _) => rfl
          | .inl (.inr _) => rfl
          | .inr _ => rfl
        right_inv := fun
          | .inl (.inl _) => rfl
          | .inl (.inr _) => rfl
          | .inr _ => rfl }
    edgeEquiv :=
      { toFun := fun
          | .inl ⟨.inl ⟨e, he₁⟩, he₂⟩ =>
            .inl ⟨.inl ⟨e, fun h => he₂ (by subst h; rfl)⟩, fun h => he₁ (by cases h; rfl)⟩
          | .inl ⟨.inr e', _⟩ => .inr e'
          | .inr e'' => .inl ⟨.inr e'', Sum.inr_ne_inl⟩
        invFun := fun
          | .inl ⟨.inl ⟨e, he₂⟩, he₁⟩ =>
            .inl ⟨.inl ⟨e, fun h => he₁ (by subst h; rfl)⟩, fun h => he₂ (by cases h; rfl)⟩
          | .inl ⟨.inr e'', _⟩ => .inr e''
          | .inr e' => .inl ⟨.inr e', Sum.inr_ne_inl⟩
        left_inv := fun
          | .inl ⟨.inl ⟨_, _⟩, _⟩ => rfl
          | .inl ⟨.inr _, _⟩ => rfl
          | .inr _ => rfl
        right_inv := fun
          | .inl ⟨.inl ⟨_, _⟩, _⟩ => rfl
          | .inl ⟨.inr _, _⟩ => rfl
          | .inr _ => rfl }
    map_label := fun
      | .inl ⟨.inl ⟨_, _⟩, _⟩ => rfl
      | .inl ⟨.inr _, _⟩ => rfl
      | .inr _ => rfl
    map_att := fun
      | .inl ⟨.inl ⟨e, _⟩, _⟩ => by
        refine List.map_map.trans ?_
        refine Eq.trans ?_ (List.map_map.trans List.map_map).symm
        exact List.map_congr_left fun _ _ => rfl
      | .inl ⟨.inr e', _⟩ => by
        refine (List.map_congr_left fun v _ => ?_).trans
          (List.map_map.trans List.map_map).symm
        change (H.replace e₂ R₂).glueMap (H.replaceEdgeOld e₂ R₂ e₁ hne) R₁ v =
          vFun (Sum.inl (H.glueMap e₁ R₁ v))
        by_cases h : v ∈ Set.range R₁.ext
        · obtain ⟨i, rfl⟩ := h
          have h1 := H.glueMap_ext e₁ R₁ i
          have h2 := (H.replace e₂ R₂).glueMap_ext (H.replaceEdgeOld e₂ R₂ e₁ hne) R₁ i
          rw [attAt_replace_old] at h2
          exact h2.trans (congrArg (fun x => vFun (Sum.inl x)) h1).symm
        · have h1 := H.glueMap_internal e₁ R₁ ⟨v, h⟩
          have h2 := (H.replace e₂ R₂).glueMap_internal (H.replaceEdgeOld e₂ R₂ e₁ hne) R₁ ⟨v, h⟩
          exact h2.trans (congrArg (fun x => vFun (Sum.inl x)) h1).symm
      | .inr e'' => by
        refine List.map_map.trans ?_
        refine (List.map_congr_left fun v _ => ?_).trans List.map_map.symm
        change Sum.inl (H.glueMap e₂ R₂ v) =
          vFun ((H.replace e₁ R₁).glueMap (H.replaceEdgeOld e₁ R₁ e₂ hne.symm) R₂ v)
        by_cases h : v ∈ Set.range R₂.ext
        · obtain ⟨i, rfl⟩ := h
          have h1 := (H.replace e₁ R₁).glueMap_ext (H.replaceEdgeOld e₁ R₁ e₂ hne.symm) R₂ i
          rw [attAt_replace_old] at h1
          have h2 := H.glueMap_ext e₂ R₂ i
          exact (congrArg Sum.inl h2).trans (congrArg vFun h1).symm
        · have h1 := (H.replace e₁ R₁).glueMap_internal (H.replaceEdgeOld e₁ R₁ e₂ hne.symm)
            R₂ ⟨v, h⟩
          have h2 := H.glueMap_internal e₂ R₂ ⟨v, h⟩
          exact (congrArg Sum.inl h2).trans (congrArg vFun h1).symm
    map_ext _ := rfl }

/-- The internal vertices of `R₁.replace e₂ R₂` decompose canonically as
`R₁.Internal ⊕ R₂.Internal`. -/
@[expose] def internalReplaceEquiv (R₁ : Hypergraph rank k) (e₂ : R₁.E)
    (R₂ : Hypergraph rank (rank (R₁.label e₂))) :
    R₁.Internal ⊕ R₂.Internal ≃ (R₁.replace e₂ R₂).Internal where
  toFun
    | .inl v₁ => ⟨.inl v₁.val, by
        rintro ⟨i, hi⟩
        exact v₁.property ⟨i, Sum.inl.inj hi⟩⟩
    | .inr v₂ => ⟨.inr v₂, by
        rintro ⟨i, hi⟩
        exact Sum.inl_ne_inr hi⟩
  invFun
    | ⟨.inl v₁, hv⟩ => .inl ⟨v₁, fun ⟨i, hi⟩ => hv ⟨i, congrArg Sum.inl hi⟩⟩
    | ⟨.inr v₂, _⟩ => .inr v₂
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl

/-- **Associativity of nested hyperedge replacement:** replacing `e₁` in `H` by `R₁` and then
replacing an edge `e₂` of `R₁` by `R₂` yields the same hypergraph (up to isomorphism) as
replacing `e₁` in `H` by `R₁.replace e₂ R₂`. -/
noncomputable def replaceAssocIso (H : Hypergraph rank k) (e₁ : H.E)
    (R₁ : Hypergraph rank (rank (H.label e₁))) (e₂ : R₁.E)
    (R₂ : Hypergraph rank (rank (R₁.label e₂))) :
    (H.replace e₁ R₁).replace (H.replaceEdgeNew e₁ R₁ e₂) R₂ ≃ₕ
      H.replace e₁ (R₁.replace e₂ R₂) :=
  let vEq : (H.V ⊕ R₁.Internal) ⊕ R₂.Internal ≃ H.V ⊕ (R₁.replace e₂ R₂).Internal :=
    (Equiv.sumAssoc H.V R₁.Internal R₂.Internal).trans
      (Equiv.sumCongr (Equiv.refl H.V) (internalReplaceEquiv R₁ e₂ R₂))
  { vertexEquiv := vEq
    edgeEquiv :=
      { toFun := fun
          | .inl ⟨.inl e, _⟩ => .inl e
          | .inl ⟨.inr e', he'⟩ => .inr (.inl ⟨e', fun h => he' (congrArg Sum.inr h)⟩)
          | .inr e'' => .inr (.inr e'')
        invFun := fun
          | .inl e => .inl ⟨.inl e, Sum.inl_ne_inr⟩
          | .inr (.inl e') => .inl ⟨.inr e'.val, fun h => e'.property (Sum.inr.inj h)⟩
          | .inr (.inr e'') => .inr e''
        left_inv := fun
          | .inl ⟨.inl _, _⟩ => rfl
          | .inl ⟨.inr _, _⟩ => rfl
          | .inr _ => rfl
        right_inv := fun
          | .inl _ => rfl
          | .inr (.inl _) => rfl
          | .inr (.inr _) => rfl }
    map_label := fun
      | .inl ⟨.inl _, _⟩ => rfl
      | .inl ⟨.inr _, _⟩ => rfl
      | .inr _ => rfl
    map_att := fun
      | .inl ⟨.inl e, _⟩ => by
        refine Eq.trans ?_ (List.map_map.trans List.map_map).symm
        exact List.map_congr_left fun _ _ => rfl
      | .inl ⟨.inr e', _⟩ => by
        refine List.map_map.trans ?_
        refine (List.map_congr_left fun v _ => ?_).trans
          (List.map_map.trans List.map_map).symm
        change H.glueMap e₁ (R₁.replace e₂ R₂) (Sum.inl v) = vEq (Sum.inl (H.glueMap e₁ R₁ v))
        by_cases h : v ∈ Set.range R₁.ext
        · obtain ⟨i, rfl⟩ := h
          have h1 := H.glueMap_ext e₁ R₁ i
          have h2 := H.glueMap_ext e₁ (R₁.replace e₂ R₂) i
          exact h2.trans (congrArg (fun x => vEq (Sum.inl x)) h1).symm
        · have h1 := H.glueMap_internal e₁ R₁ ⟨v, h⟩
          have h2 := H.glueMap_internal e₁ (R₁.replace e₂ R₂)
            (internalReplaceEquiv R₁ e₂ R₂ (.inl ⟨v, h⟩))
          exact h2.trans (congrArg (fun x => vEq (Sum.inl x)) h1).symm
      | .inr e'' => by
        refine List.map_map.trans ?_
        refine (List.map_congr_left fun v _ => ?_).trans List.map_map.symm
        change H.glueMap e₁ (R₁.replace e₂ R₂) (R₁.glueMap e₂ R₂ v) =
          vEq ((H.replace e₁ R₁).glueMap (H.replaceEdgeNew e₁ R₁ e₂) R₂ v)
        by_cases h₂ : v ∈ Set.range R₂.ext
        · obtain ⟨i, rfl⟩ := h₂
          have hL := R₁.glueMap_ext e₂ R₂ i
          have hR := (H.replace e₁ R₁).glueMap_ext (H.replaceEdgeNew e₁ R₁ e₂) R₂ i
          rw [attAt_replace_new] at hR
          by_cases h₁ : R₁.attAt e₂ i ∈ Set.range R₁.ext
          · obtain ⟨j, hj⟩ := h₁
            have h1 := H.glueMap_ext e₁ R₁ j
            have h2 := H.glueMap_ext e₁ (R₁.replace e₂ R₂) j
            have hL' : R₁.glueMap e₂ R₂ (R₂.ext i) = (R₁.replace e₂ R₂).ext j :=
              hL.trans (congrArg Sum.inl hj.symm)
            have hR' : (H.replace e₁ R₁).glueMap (H.replaceEdgeNew e₁ R₁ e₂) R₂ (R₂.ext i) =
                Sum.inl (Sum.inl (H.attAt e₁ j)) :=
              hR.trans (congrArg Sum.inl ((congrArg (H.glueMap e₁ R₁) hj.symm).trans h1))
            exact ((congrArg (H.glueMap e₁ (R₁.replace e₂ R₂)) hL').trans h2).trans
              (congrArg vEq hR').symm
          · have h1 := H.glueMap_internal e₁ R₁ ⟨R₁.attAt e₂ i, h₁⟩
            have h2 := H.glueMap_internal e₁ (R₁.replace e₂ R₂)
              (internalReplaceEquiv R₁ e₂ R₂ (.inl ⟨R₁.attAt e₂ i, h₁⟩))
            have hR' : (H.replace e₁ R₁).glueMap (H.replaceEdgeNew e₁ R₁ e₂) R₂ (R₂.ext i) =
                Sum.inl (Sum.inr ⟨R₁.attAt e₂ i, h₁⟩) :=
              hR.trans (congrArg Sum.inl h1)
            exact ((congrArg (H.glueMap e₁ (R₁.replace e₂ R₂)) hL).trans h2).trans
              (congrArg vEq hR').symm
        · have hL := R₁.glueMap_internal e₂ R₂ ⟨v, h₂⟩
          have hR := (H.replace e₁ R₁).glueMap_internal (H.replaceEdgeNew e₁ R₁ e₂) R₂ ⟨v, h₂⟩
          have h2 := H.glueMap_internal e₁ (R₁.replace e₂ R₂)
            (internalReplaceEquiv R₁ e₂ R₂ (.inr ⟨v, h₂⟩))
          exact ((congrArg (H.glueMap e₁ (R₁.replace e₂ R₂)) hL).trans h2).trans
            (congrArg vEq hR).symm
    map_ext _ := rfl }

/-- Relabeling commutes with hyperedge replacement up to isomorphism. -/
noncomputable def replaceMapLabelIso (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀)))
    (f : L → L') (hf : ∀ a, rank' (f a) = rank a) :
    (H.replace e₀ R).mapLabel f hf ≃ₕ
      (H.mapLabel f hf).replace (H.mapLabelEdge f hf e₀)
        ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm) :=
  let iEq : R.Internal ≃ ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm).Internal :=
    Equiv.subtypeEquivRight fun v => by
      simp only [Set.mem_range]
      constructor
      · rintro h ⟨i, hi⟩
        exact h ⟨i.cast (hf (H.label e₀)), hi⟩
      · rintro h ⟨i, hi⟩
        refine h ⟨i.cast (hf (H.label e₀)).symm, ?_⟩
        rw [castExt_ext, mapLabel_ext]
        have hcast : (i.cast (hf (H.label e₀)).symm).cast (hf (H.label e₀)) = i := Fin.ext rfl
        rw [hcast]
        exact hi
  let vEq := Equiv.sumCongr (Equiv.refl H.V) iEq
  { vertexEquiv := vEq
    edgeEquiv := Equiv.refl _
    map_label e := by cases e <;> rfl
    map_att := fun
      | .inl e => by
        refine Eq.trans ?_ List.map_map.symm
        exact List.map_congr_left fun _ _ => rfl
      | .inr e' => by
        refine (List.map_congr_left fun v _ => ?_).trans List.map_map.symm
        change (H.mapLabel f hf).glueMap (H.mapLabelEdge f hf e₀)
            ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm) v =
          vEq (H.glueMap e₀ R v)
        by_cases h : v ∈ Set.range R.ext
        · obtain ⟨i, rfl⟩ := h
          have h1 := H.glueMap_ext e₀ R i
          have h2 := (H.mapLabel f hf).glueMap_ext (H.mapLabelEdge f hf e₀)
            ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm)
            (i.cast (hf (H.label e₀)).symm)
          have hext : ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm).ext
              (i.cast (hf (H.label e₀)).symm) = R.ext i := by
            rw [castExt_ext, mapLabel_ext]
            have hcast : (i.cast (hf (H.label e₀)).symm).cast (hf (H.label e₀)) = i := Fin.ext rfl
            rw [hcast]
          have h2' := (congrArg ((H.mapLabel f hf).glueMap (H.mapLabelEdge f hf e₀)
            ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm)) hext.symm).trans h2
          exact h2'.trans (congrArg vEq h1).symm
        · have h1 := H.glueMap_internal e₀ R ⟨v, h⟩
          have h2 := (H.mapLabel f hf).glueMap_internal (H.mapLabelEdge f hf e₀)
            ((R.mapLabel f hf).castExt (hf (H.label e₀)).symm) (iEq ⟨v, h⟩)
          exact h2.trans (congrArg vEq h1).symm
    map_ext _ := rfl }

/-! ### Finiteness and Cardinality under Replacement -/

instance finite_replace_V (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) [Finite H.V] [Finite R.V] :
    Finite (H.replace e₀ R).V :=
  inferInstanceAs (Finite (H.V ⊕ R.Internal))

instance finite_replace_E (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) [Finite H.E] [Finite R.E] :
    Finite (H.replace e₀ R).E :=
  inferInstanceAs (Finite ({ e : H.E // e ≠ e₀ } ⊕ R.E))

/-- Exact vertex count of a finite hypergraph after replacing `e₀` by `R`:
`|V(H[e₀ / R])| = |V(H)| + (|V(R)| - rank(label e₀))`. -/
theorem card_replace_V (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) [Finite H.V] [Finite R.V] :
    Nat.card (H.replace e₀ R).V = Nat.card H.V + (Nat.card R.V - rank (H.label e₀)) := by
  classical
  have := Fintype.ofFinite H.V
  have := Fintype.ofFinite R.V
  simp only [replace, Nat.card_eq_fintype_card, Fintype.card_sum]
  congr 1
  have hcompl : Fintype.card R.Internal =
      Fintype.card R.V - Fintype.card { v : R.V // v ∈ Set.range R.ext } :=
    Fintype.card_subtype_compl (fun v : R.V => v ∈ Set.range R.ext)
  have hrange : Fintype.card { v : R.V // v ∈ Set.range R.ext } = rank (H.label e₀) := by
    let e : Fin (rank (H.label e₀)) ≃ { v : R.V // v ∈ Set.range R.ext } :=
      Equiv.ofBijective (fun i => ⟨R.ext i, ⟨i, rfl⟩⟩)
        ⟨fun _ _ h => R.ext.injective (congrArg Subtype.val h),
          fun x => let ⟨i, hi⟩ := x.property; ⟨i, Subtype.ext hi⟩⟩
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  omega

/-- Exact hyperedge count of a finite hypergraph after replacing `e₀` by `R`:
`|E(H[e₀ / R])| = |E(H)| - 1 + |E(R)|`. -/
theorem card_replace_E (H : Hypergraph rank k) (e₀ : H.E)
    (R : Hypergraph rank (rank (H.label e₀))) [Finite H.E] [Finite R.E] :
    Nat.card (H.replace e₀ R).E = Nat.card H.E - 1 + Nat.card R.E := by
  classical
  have := Fintype.ofFinite H.E
  have := Fintype.ofFinite R.E
  simp only [replace, Nat.card_eq_fintype_card, Fintype.card_sum]
  congr 1
  have hcompl : Fintype.card { e : H.E // e ≠ e₀ } =
      Fintype.card H.E - Fintype.card { e : H.E // e = e₀ } :=
    Fintype.card_subtype_compl (fun e : H.E => e = e₀)
  have hone : Fintype.card { e : H.E // e = e₀ } = 1 :=
    Fintype.card_unique
  omega

/-! ### Boundary Witnesses -/

-- Boundary 1: replacing a self-loop edge (`att = [0, 0]`, non-injective attachment) by a
-- 2-pin hypergraph `R` (distinct external pins `0, 1` plus an internal vertex `2`) glues
-- both pins onto the single host vertex while keeping the internal vertex distinct.
private example :
    let rank : Unit → ℕ := fun _ => 2
    let extW : Fin 2 ↪ Fin 3 :=
      ⟨Fin.castLE (by omega), fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let loopH : Hypergraph rank 1 :=
      { V := Fin 1, E := Unit, label := fun _ => (), att := fun _ => [0, 0],
        length_att := fun _ => rfl, ext := Function.Embedding.refl _ }
    let wedgeR : Hypergraph rank 2 :=
      { V := Fin 3, E := Fin 2, label := fun _ => (),
        att := fun i => if i = 0 then [0, 2] else [2, 1],
        length_att := fun i => by fin_cases i <;> rfl, ext := extW }
    have h2 : (2 : Fin 3) ∉ Set.range wedgeR.ext := by
      rintro ⟨i, hi⟩
      fin_cases i <;> exact absurd (congrArg Fin.val hi) (by decide)
    Nat.card (loopH.replace () wedgeR).V = 2 ∧
      (loopH.replace () wedgeR).att (.inr 0) = [.inl 0, .inr ⟨2, h2⟩] := by
  intro rank extW loopH wedgeR h2
  refine ⟨?_, ?_⟩
  · rw [card_replace_V]
    simp [loopH, wedgeR, rank, Nat.card_eq_fintype_card]
  · simp only [replace, wedgeR, ↓reduceIte, List.map_cons, List.map_nil]
    have h0 : (0 : Fin 3) = wedgeR.ext 0 := rfl
    congr 1
    · rw [h0]
      exact loopH.glueMap_ext () wedgeR 0
    · congr 1
      exact loopH.glueMap_internal () wedgeR ⟨2, h2⟩

-- Boundary 2: negative non-isomorphism witness between two 2-pin hypergraphs with identical
-- vertex and edge counts whose external pins are ordered differently.
private example :
    let rank : Unit → ℕ := fun _ => 2
    let H₁ : Hypergraph rank 2 :=
      { V := Fin 2, E := Unit, label := fun _ => (), att := fun _ => [0, 1],
        length_att := fun _ => rfl, ext := Function.Embedding.refl _ }
    let H₂ : Hypergraph rank 2 :=
      { V := Fin 2, E := Unit, label := fun _ => (), att := fun _ => [1, 0],
        length_att := fun _ => rfl, ext := Function.Embedding.refl _ }
    IsEmpty (H₁ ≃ₕ H₂) := by
  refine ⟨fun φ => ?_⟩
  have h0 := φ.map_ext 0
  have h1 := φ.map_ext 1
  have ha := φ.map_att ()
  have heq : φ.edgeEquiv () = () := rfl
  rw [heq] at ha
  simp only [List.map_cons, List.map_nil] at ha
  have h0' : φ.vertexEquiv 0 = 0 := h0.symm
  have h1' : φ.vertexEquiv 1 = 1 := h1.symm
  rw [h0', h1'] at ha
  exact absurd (List.cons.inj ha).1 (by decide)

end Hypergraph

end Cslib.GraphGrammars
