/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/CFI.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Cai–Fürer–Immerman graphs over complete base graphs

For a base vertex count `m` and a twist function `f : Fin m → ZMod 2`, the **Cai–Fürer–Immerman
graph** `SimpleGraph.cfiGraph m f` replaces each vertex `v : Fin m` of the complete graph `K_m` by
the parity gadget of assignments `α : {w : Fin m // w ≠ v} → ZMod 2` summing to `f v`, and replaces
each undirected edge `e = s(v, w)` (`v ≠ w`) by a pair of edge vertices `edge e he 0`, `edge e he 1`
joined to one another and to a dedicated `apex e he` vertex ([CaiFurerImmerman1992], Section 6).

* **Uncoloring via triangles.** Joining each edge pair `{edge e he 0, edge e he 1}` to `apex e he`
  places every edge and apex vertex in a triangle, whereas gadget vertices never have two adjacent
  neighbors and therefore lie in no triangles. For `3 ≤ m`, every `edge` vertex has at least one
  `gadget` neighbor while every neighbor of `apex` lies in a triangle, so any uncolored graph
  isomorphism `cfiGraph m f ≃g cfiGraph m g` preserves the three vertex sorts (`gadget`, `edge`,
  `apex`) and induces a base permutation `π : Fin m ≃ Fin m` (cf. [CaiFurerImmerman1992],
  Section 6).
* **Edge-twist classification.** Twisting `f` at both endpoints of an edge `u ≠ w` (`f + Pi.single u
  1 + Pi.single w 1`) yields an isomorphic graph (`SimpleGraph.cfiFlipIso`), and for `3 ≤ m` two CFI
  graphs `cfiGraph m f` and `cfiGraph m g` are isomorphic if and only if `∑ v, f v = ∑ v, g v`
  (`SimpleGraph.nonempty_iso_cfiGraph_iff_sum_eq`, [CaiFurerImmerman1992], Section 6).
* **Even and odd lower-bound family.** Setting `m = 2 * k + 4` gives the non-isomorphic pair
  `SimpleGraph.cfiEven k` (`f = 0`) and `SimpleGraph.cfiOdd k` (`f = Pi.single 0 1`), together with
  vertex supports of size at most `2` and the local bijection `SimpleGraph.cfiBaseEquiv` used in
  `CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI` to win the infinite `(k + 1)`-pebble
  bijective game. Using `K_{2k + 4}` avoids degree-`3` expanders at the cost of `O(k · 2^{2k})`
  vertices rather than `O(k)`.

## Main definitions

* `SimpleGraph.CFIVertex`: vertices of the CFI graph over `K_m` with twist `f : Fin m → ZMod 2`.
* `SimpleGraph.cfiGraph`: the uncolored simple CFI graph on `CFIVertex m f`.
* `SimpleGraph.cfiGraphIsoCfiGraphOnTop`: canonical isomorphism identifying `cfiGraph m f` with
  `cfiGraphOn (⊤ : SimpleGraph (Fin m)) f`.
* `SimpleGraph.cfiEven`, `SimpleGraph.cfiOdd`: the even (`f = 0`) and odd (`f = Pi.single 0 1`) CFI
  graphs over `K_{2k + 4}`.
* `SimpleGraph.CFIVertex.support`: the base-vertex support (`{v}` or `e.toFinset`) of a CFI vertex.
* `SimpleGraph.CFIVertex.castAway`: retyping a CFI vertex across twists that agree off `u`.
* `SimpleGraph.cfiFlipIso`, `SimpleGraph.cfiFlipUpdateIso`, `SimpleGraph.cfiSingleFlipIso`,
  `SimpleGraph.cfiSingleIso`: graph isomorphisms shifting twists along edges of `K_m`.
* `SimpleGraph.cfiBaseEquiv`: the coordinate bijection `CFIVertex m 0 ≃ CFIVertex m (Pi.single u 1)`
  flipping coordinate `w ≠ u` inside the `u`-gadget.

## Main results

* `SimpleGraph.CFIVertex.card_support_le_two`: every CFI vertex has support of size at most `2`.
* `SimpleGraph.isEmpty_iso_cfiGraph_of_sum_ne`, `SimpleGraph.not_nonempty_iso_cfiGraph_of_sum_ne`,
  `SimpleGraph.nonempty_iso_cfiGraph_iff_sum_eq`: `cfiGraph m f` and `cfiGraph m g` (`3 ≤ m`) are
  isomorphic iff `∑ v, f v = ∑ v, g v`.
* `SimpleGraph.isEmpty_iso_cfiEven_cfiOdd`, `SimpleGraph.not_nonempty_iso_cfiEven_cfiOdd`:
  `cfiEven k` and `cfiOdd k` are non-isomorphic for every `k : ℕ`.
* `SimpleGraph.cfiBaseEquiv_eq_castAway`, `SimpleGraph.cfiSingleFlipIso_castAway_of_notMem`,
  `SimpleGraph.cfiSingleFlipIso_castAway_eq_cfiBaseEquiv`,
  `SimpleGraph.cfiSingleFlipIso_castAway_eq_cfiBaseEquiv_of_mem`: compatibility equations between
  `cfiBaseEquiv`, `castAway` and `cfiSingleFlipIso`.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
-/

public section

namespace SimpleGraph

/-! ### Vertices and adjacency of CFI graphs -/

/-- Vertices of the uncolored Cai–Fürer–Immerman graph over `K_m` with twist `f : Fin m → ZMod 2`:
* `gadget v α hα`: an assignment `α` on directions `w ≠ v` whose `ZMod 2`-sum equals `f v`;
* `edge e he b`: one of the two vertices on the undirected edge `e` of `K_m`, labeled by `b`;
* `apex e he`: a triangle apex joined to both `edge e he 0` and `edge e he 1` so that uncolored
  graph isomorphisms preserve vertex roles. -/
inductive CFIVertex (m : ℕ) (f : Fin m → ZMod 2) : Type
  /-- A parity-`f v` gadget vertex over base vertex `v : Fin m`. -/
  | gadget (v : Fin m) (α : {w : Fin m // w ≠ v} → ZMod 2) (hα : ∑ w, α w = f v)
  /-- One of the two vertices associated with a non-diagonal undirected edge `e` of `K_m`. -/
  | edge (e : Sym2 (Fin m)) (he : ¬ e.IsDiag) (b : ZMod 2)
  /-- The uncoloring triangle apex associated with a non-diagonal undirected edge `e` of `K_m`. -/
  | apex (e : Sym2 (Fin m)) (he : ¬ e.IsDiag)
  deriving DecidableEq

section FintypeAndNonempty

instance {m : ℕ} {f : Fin m → ZMod 2} : Fintype (CFIVertex m f) :=
  Fintype.ofEquiv
    (((v : Fin m) × {α : {w : Fin m // w ≠ v} → ZMod 2 // ∑ w, α w = f v}) ⊕
      (({e : Sym2 (Fin m) // ¬ e.IsDiag} × ZMod 2) ⊕ {e : Sym2 (Fin m) // ¬ e.IsDiag}))
    { toFun
        | .inl ⟨v, ⟨α, hα⟩⟩ => .gadget v α hα
        | .inr (.inl ⟨⟨e, he⟩, b⟩) => .edge e he b
        | .inr (.inr ⟨e, he⟩) => .apex e he
      invFun
        | .gadget v α hα => .inl ⟨v, ⟨α, hα⟩⟩
        | .edge e he b => .inr (.inl ⟨⟨e, he⟩, b⟩)
        | .apex e he => .inr (.inr ⟨e, he⟩)
      left_inv y := by rcases y with ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

instance {n : ℕ} {f : Fin (n + 2) → ZMod 2} : Inhabited (CFIVertex (n + 2) f) :=
  ⟨.apex s(0, 1) (Sym2.mk_isDiag_iff.not.2 Fin.zero_ne_one)⟩

/-- Whenever `2 ≤ m`, `CFIVertex m f` is nonempty. -/
theorem CFIVertex.nonempty_of_two_le {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ZMod 2) :
    Nonempty (CFIVertex m f) :=
  ⟨.apex s(⟨0, by omega⟩, ⟨1, by omega⟩)
    (Sym2.mk_isDiag_iff.not.2 (by simp only [Fin.ext_iff, zero_ne_one, not_false_eq_true]))⟩

end FintypeAndNonempty

private def cfiAdj {m : ℕ} {f : Fin m → ZMod 2} : CFIVertex m f → CFIVertex m f → Prop
  | .gadget v α _, .edge e _ b => ∃ w : {w : Fin m // w ≠ v}, e = s(v, w.val) ∧ b = α w
  | .edge e _ b, .gadget v α _ => ∃ w : {w : Fin m // w ≠ v}, e = s(v, w.val) ∧ b = α w
  | .edge e₁ _ b₁, .edge e₂ _ b₂ => e₁ = e₂ ∧ b₁ ≠ b₂
  | .edge e₁ _ _, .apex e₂ _ => e₁ = e₂
  | .apex e₁ _, .edge e₂ _ _ => e₁ = e₂
  | _, _ => False

private theorem cfiAdj_symm {m : ℕ} {f : Fin m → ZMod 2} {x y : CFIVertex m f}
    (h : cfiAdj x y) : cfiAdj y x := by
  cases x <;> cases y <;> simp only [cfiAdj] at h ⊢
  all_goals first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩

private theorem cfiAdj_irrefl {m : ℕ} {f : Fin m → ZMod 2} (x : CFIVertex m f) :
    ¬ cfiAdj x x := by
  cases x <;> simp only [cfiAdj, ne_eq, not_true_eq_false, and_false, not_false_eq_true]

/-- The uncolored Cai–Fürer–Immerman simple graph over `K_m` with twist `f : Fin m → ZMod 2`. -/
def cfiGraph (m : ℕ) (f : Fin m → ZMod 2) : SimpleGraph (CFIVertex m f) where
  Adj := cfiAdj
  symm := ⟨fun _ _ => cfiAdj_symm⟩
  loopless := ⟨cfiAdj_irrefl⟩

section AdjSimp

variable {m : ℕ} {f : Fin m → ZMod 2}

@[simp] theorem cfiGraph_adj_gadget_edge (v : Fin m) (α : {w : Fin m // w ≠ v} → ZMod 2)
    (hα : ∑ w, α w = f v) (e : Sym2 (Fin m)) (he : ¬ e.IsDiag) (b : ZMod 2) :
    (cfiGraph m f).Adj (.gadget v α hα) (.edge e he b) ↔
      ∃ w : {w : Fin m // w ≠ v}, e = s(v, w.val) ∧ b = α w := by
  rfl

@[simp] theorem cfiGraph_adj_edge_gadget (e : Sym2 (Fin m)) (he : ¬ e.IsDiag) (b : ZMod 2)
    (v : Fin m) (α : {w : Fin m // w ≠ v} → ZMod 2) (hα : ∑ w, α w = f v) :
    (cfiGraph m f).Adj (.edge e he b) (.gadget v α hα) ↔
      ∃ w : {w : Fin m // w ≠ v}, e = s(v, w.val) ∧ b = α w := by
  rfl

@[simp] theorem cfiGraph_adj_edge_edge (e₁ : Sym2 (Fin m)) (he₁ : ¬ e₁.IsDiag) (b₁ : ZMod 2)
    (e₂ : Sym2 (Fin m)) (he₂ : ¬ e₂.IsDiag) (b₂ : ZMod 2) :
    (cfiGraph m f).Adj (.edge e₁ he₁ b₁) (.edge e₂ he₂ b₂) ↔ e₁ = e₂ ∧ b₁ ≠ b₂ := by
  rfl

@[simp] theorem cfiGraph_adj_edge_apex (e₁ : Sym2 (Fin m)) (he₁ : ¬ e₁.IsDiag) (b : ZMod 2)
    (e₂ : Sym2 (Fin m)) (he₂ : ¬ e₂.IsDiag) :
    (cfiGraph m f).Adj (.edge e₁ he₁ b) (.apex e₂ he₂) ↔ e₁ = e₂ := by
  rfl

@[simp] theorem cfiGraph_adj_apex_edge (e₁ : Sym2 (Fin m)) (he₁ : ¬ e₁.IsDiag)
    (e₂ : Sym2 (Fin m)) (he₂ : ¬ e₂.IsDiag) (b : ZMod 2) :
    (cfiGraph m f).Adj (.apex e₁ he₁) (.edge e₂ he₂ b) ↔ e₁ = e₂ := by
  rfl

@[simp] theorem not_cfiGraph_adj_gadget_gadget (v₁ : Fin m) (α₁ : {w : Fin m // w ≠ v₁} → ZMod 2)
    (hα₁ : ∑ w, α₁ w = f v₁) (v₂ : Fin m) (α₂ : {w : Fin m // w ≠ v₂} → ZMod 2)
    (hα₂ : ∑ w, α₂ w = f v₂) :
    ¬ (cfiGraph m f).Adj (.gadget v₁ α₁ hα₁) (.gadget v₂ α₂ hα₂) := by
  exact id

@[simp] theorem not_cfiGraph_adj_gadget_apex (v : Fin m) (α : {w : Fin m // w ≠ v} → ZMod 2)
    (hα : ∑ w, α w = f v) (e : Sym2 (Fin m)) (he : ¬ e.IsDiag) :
    ¬ (cfiGraph m f).Adj (.gadget v α hα) (.apex e he) := by
  exact id

@[simp] theorem not_cfiGraph_adj_apex_gadget (e : Sym2 (Fin m)) (he : ¬ e.IsDiag)
    (v : Fin m) (α : {w : Fin m // w ≠ v} → ZMod 2) (hα : ∑ w, α w = f v) :
    ¬ (cfiGraph m f).Adj (.apex e he) (.gadget v α hα) := by
  exact id

@[simp] theorem not_cfiGraph_adj_apex_apex (e₁ : Sym2 (Fin m)) (he₁ : ¬ e₁.IsDiag)
    (e₂ : Sym2 (Fin m)) (he₂ : ¬ e₂.IsDiag) :
    ¬ (cfiGraph m f).Adj (.apex e₁ he₁) (.apex e₂ he₂) := by
  exact id

end AdjSimp

instance {m : ℕ} {f : Fin m → ZMod 2} : DecidableRel (cfiGraph m f).Adj
  | .gadget v α hα, .edge e he b => decidable_of_iff' _ (cfiGraph_adj_gadget_edge v α hα e he b)
  | .edge e he b, .gadget v α hα => decidable_of_iff' _ (cfiGraph_adj_edge_gadget e he b v α hα)
  | .edge e₁ he₁ b₁, .edge e₂ he₂ b₂ =>
    decidable_of_iff' _ (cfiGraph_adj_edge_edge e₁ he₁ b₁ e₂ he₂ b₂)
  | .edge e₁ he₁ b, .apex e₂ he₂ => decidable_of_iff' _ (cfiGraph_adj_edge_apex e₁ he₁ b e₂ he₂)
  | .apex e₁ he₁, .edge e₂ he₂ b => decidable_of_iff' _ (cfiGraph_adj_apex_edge e₁ he₁ e₂ he₂ b)
  | .gadget v₁ α₁ hα₁, .gadget v₂ α₂ hα₂ =>
    isFalse (not_cfiGraph_adj_gadget_gadget v₁ α₁ hα₁ v₂ α₂ hα₂)
  | .gadget v α hα, .apex e he => isFalse (not_cfiGraph_adj_gadget_apex v α hα e he)
  | .apex e he, .gadget v α hα => isFalse (not_cfiGraph_adj_apex_gadget e he v α hα)
  | .apex e₁ he₁, .apex e₂ he₂ => isFalse (not_cfiGraph_adj_apex_apex e₁ he₁ e₂ he₂)

/-- The even Cai–Fürer–Immerman graph at dimension `k`: `cfiGraph (2 * k + 4) 0`. -/
abbrev cfiEven (k : ℕ) : SimpleGraph (CFIVertex (2 * k + 4) 0) :=
  cfiGraph (2 * k + 4) 0

/-- The odd Cai–Fürer–Immerman graph at dimension `k`: `cfiGraph (2 * k + 4) (Pi.single 0 1)`. -/
abbrev cfiOdd (k : ℕ) : SimpleGraph (CFIVertex (2 * k + 4) (Pi.single 0 1)) :=
  cfiGraph (2 * k + 4) (Pi.single 0 1)

/-! ### Base-vertex support and twist retyping away from a vertex -/

section SupportAndCast

variable {m : ℕ} {f g : Fin m → ZMod 2}

/-- The set of base vertices in `Fin m` on which a CFI vertex lives (`{v}` on `gadget v`, and the
two endpoints `e.toFinset` on `edge e` and `apex e`). -/
def CFIVertex.support : CFIVertex m f → Finset (Fin m)
  | .gadget v _ _ => {v}
  | .edge e _ _ => e.toFinset
  | .apex e _ => e.toFinset

@[simp] theorem CFIVertex.support_gadget (v : Fin m) (α : {w : Fin m // w ≠ v} → ZMod 2)
    (hα : ∑ w, α w = f v) : (CFIVertex.gadget v α hα).support = {v} := by
  rw [CFIVertex.support]

@[simp] theorem CFIVertex.support_edge (e : Sym2 (Fin m)) (he : ¬ e.IsDiag) (b : ZMod 2) :
    (CFIVertex.edge e he b : CFIVertex m f).support = e.toFinset := by
  rw [CFIVertex.support]

@[simp] theorem CFIVertex.support_apex (e : Sym2 (Fin m)) (he : ¬ e.IsDiag) :
    (CFIVertex.apex e he : CFIVertex m f).support = e.toFinset := by
  rw [CFIVertex.support]

/-- Every CFI vertex has base-vertex support of size at most `2`. -/
theorem CFIVertex.card_support_le_two (x : CFIVertex m f) : x.support.card ≤ 2 := by
  cases x with
  | gadget v _ _ => simp
  | edge e he _ | apex e he => exact (Sym2.card_toFinset_of_not_isDiag e he).le

/-- If two distinct base vertices `u ≠ w` both lie in `x.support`, then no third vertex `w'`
distinct from `u` and `w` lies in `x.support`. -/
theorem CFIVertex.notMem_support_of_mem_mem_ne {u w w' : Fin m} {x : CFIVertex m f}
    (hu : u ∈ x.support) (hw : w ∈ x.support) (huw : u ≠ w) (huw' : w' ≠ u) (hww' : w' ≠ w) :
    w' ∉ x.support := by
  intro hw'
  have h3 := (Finset.card_le_card (s := {u, w, w'})
    (by simp [Finset.insert_subset_iff, *])).trans x.card_support_le_two
  simp [huw, huw'.symm, hww'.symm] at h3

/-- Retype a CFI vertex from twist `f` to twist `g` when `f` and `g` agree outside `u` and
`u ∉ x.support`. -/
def CFIVertex.castAway (u : Fin m) (hfg : ∀ v ≠ u, f v = g v) :
    (x : CFIVertex m f) → u ∉ x.support → CFIVertex m g
  | .gadget v α hα, hu =>
    .gadget v α (hα.trans (hfg v fun hvu => hu (by simp only [support_gadget,
      Finset.mem_singleton, hvu.symm])))
  | .edge e he b, _ => .edge e he b
  | .apex e he, _ => .apex e he

/-- `CFIVertex.castAway` is injective on vertices avoiding `u`. -/
theorem CFIVertex.castAway_inj {u : Fin m} {hfg : ∀ v ≠ u, f v = g v}
    {x y : CFIVertex m f} (hx : u ∉ x.support) (hy : u ∉ y.support) :
    x.castAway u hfg hx = y.castAway u hfg hy ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases x <;> cases y <;> simp only [castAway, gadget.injEq, edge.injEq, apex.injEq, reduceCtorEq]
    at h ⊢
  all_goals exact h

/-- `CFIVertex.castAway` preserves and reflects adjacency in `cfiGraph`. -/
theorem cfiGraph_adj_castAway_iff {u : Fin m} {hfg : ∀ v ≠ u, f v = g v}
    {x y : CFIVertex m f} (hx : u ∉ x.support) (hy : u ∉ y.support) :
    (cfiGraph m g).Adj (x.castAway u hfg hx) (y.castAway u hfg hy) ↔ (cfiGraph m f).Adj x y := by
  cases x <;> cases y <;> rw [CFIVertex.castAway, CFIVertex.castAway, cfiGraph, cfiGraph] <;> rfl

end SupportAndCast

/-! ### Canonical isomorphism with `cfiGraphOn (⊤ : SimpleGraph (Fin m))` -/

section TopIso

variable {m : ℕ}

private theorem mem_edgeSet_top_iff {V : Type*} {e : Sym2 V} :
    e ∈ (⊤ : SimpleGraph V).edgeSet ↔ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ v w => simp [Sym2.mk_isDiag_iff]

private def cfiDirEquivTop (v : Fin m) :
    {w : Fin m // w ≠ v} ≃ {w : Fin m // (⊤ : SimpleGraph (Fin m)).Adj v w} where
  toFun w := ⟨w.val, w.property.symm⟩
  invFun w := ⟨w.val, w.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def cfiVertexEquivTop (f : Fin m → ZMod 2) :
    CFIVertex m f ≃ CFIVertexOn (⊤ : SimpleGraph (Fin m)) f where
  toFun
    | .gadget v α hα =>
      .gadget v (fun w => α ((cfiDirEquivTop v).symm w))
        ((cfiDirEquivTop v).symm.sum_comp α |>.trans hα)
    | .edge e he b => .edge e (mem_edgeSet_top_iff.2 he) b
    | .apex e he => .apex e (mem_edgeSet_top_iff.2 he)
  invFun
    | .gadget v α hα =>
      .gadget v (fun w => α (cfiDirEquivTop v w))
        ((cfiDirEquivTop v).sum_comp α |>.trans hα)
    | .edge e he b => .edge e (mem_edgeSet_top_iff.1 he) b
    | .apex e he => .apex e (mem_edgeSet_top_iff.1 he)
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Canonical graph isomorphism identifying `cfiGraph m f` over `K_m` with the general CFI
construction `cfiGraphOn (⊤ : SimpleGraph (Fin m)) f`. -/
def cfiGraphIsoCfiGraphOnTop (f : Fin m → ZMod 2) :
    cfiGraph m f ≃g cfiGraphOn (⊤ : SimpleGraph (Fin m)) f where
  toEquiv := cfiVertexEquivTop f
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;>
      simp only [cfiVertexEquivTop, Equiv.coe_fn_mk,
        cfiGraphOn_adj_gadget_edge, cfiGraphOn_adj_edge_gadget,
        cfiGraphOn_adj_edge_edge, cfiGraphOn_adj_edge_apex, cfiGraphOn_adj_apex_edge,
        not_cfiGraphOn_adj_gadget_gadget, not_cfiGraphOn_adj_gadget_apex,
        not_cfiGraphOn_adj_apex_gadget, not_cfiGraphOn_adj_apex_apex,
        cfiGraph_adj_gadget_edge, cfiGraph_adj_edge_gadget,
        cfiGraph_adj_edge_edge, cfiGraph_adj_edge_apex, cfiGraph_adj_apex_edge,
        not_cfiGraph_adj_gadget_gadget, not_cfiGraph_adj_gadget_apex,
        not_cfiGraph_adj_apex_gadget, not_cfiGraph_adj_apex_apex]
    · exact ⟨fun ⟨w, he, hb⟩ => ⟨(cfiDirEquivTop _).symm w, he, hb⟩,
        fun ⟨w, he, hb⟩ => ⟨cfiDirEquivTop _ w, he, hb⟩⟩
    · exact ⟨fun ⟨w, he, hb⟩ => ⟨(cfiDirEquivTop _).symm w, he, hb⟩,
        fun ⟨w, he, hb⟩ => ⟨cfiDirEquivTop _ w, he, hb⟩⟩

end TopIso

/-! ### Edge-twist isomorphisms and Duplicator's local bijection -/

section EdgeTwist

open scoped CharTwo

variable {m : ℕ}

private theorem sum_add_single_one {v : Fin m} (α : {z : Fin m // z ≠ v} → ZMod 2)
    (w : {z : Fin m // z ≠ v}) :
    (∑ z, (α + Pi.single w 1 : {z : Fin m // z ≠ v} → ZMod 2) z) = (∑ z, α z) + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']

/-- **Edge-twist isomorphism** ([CaiFurerImmerman1992], Section 6): twisting `f` by `1` at both
endpoints of an edge `u ≠ w` of `K_m` gives an isomorphic CFI graph. -/
def cfiFlipIso {f g : Fin m → ZMod 2} {u w : Fin m} (huw : u ≠ w)
    (hfg : g = f + Pi.single u 1 + Pi.single w 1) :
    cfiGraph m f ≃g cfiGraph m g :=
  (cfiGraphIsoCfiGraphOnTop f).trans
    ((cfiFlipIsoOn (B := (⊤ : SimpleGraph (Fin m))) huw hfg).trans
      (cfiGraphIsoCfiGraphOnTop g).symm)

/-- `Function.update` form of `SimpleGraph.cfiFlipIso`. -/
def cfiFlipUpdateIso {u w : Fin m} (huw : u ≠ w) (f : Fin m → ZMod 2) :
    cfiGraph m f ≃g cfiGraph m (Function.update (Function.update f u (f u + 1)) w (f w + 1)) :=
  cfiFlipIso huw (by
    ext v
    rcases eq_or_ne v w with rfl | hvw <;> rcases eq_or_ne v u with rfl | hvu <;>
      simp_all)

/-- Shifting a single-vertex twist from `w` to a distinct vertex `u` (`u ≠ w`) via the edge-twist
isomorphism along `s(u, w)`. -/
def cfiSingleFlipIso {u w : Fin m} (huw : u ≠ w) :
    cfiGraph m (Pi.single w 1) ≃g cfiGraph m (Pi.single u 1) :=
  cfiFlipIso huw (by
    ext v
    simp only [Pi.add_apply]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add])

/-- Shifting a single-vertex twist between arbitrary vertices `u, w : Fin m`. -/
def cfiSingleIso (u w : Fin m) :
    cfiGraph m (Pi.single w 1) ≃g cfiGraph m (Pi.single u 1) :=
  if huw : u = w then huw ▸ Iso.refl else cfiSingleFlipIso huw

private def cfiBaseMap {f g : Fin m → ZMod 2} (u w : Fin m) (hwu : w ≠ u)
    (hu_eq : g u = f u + 1) (haway : ∀ v ≠ u, g v = f v) :
    CFIVertex m f → CFIVertex m g
  | .gadget v α hα =>
    if hvu : v = u then
      .gadget v (α + Pi.single ⟨w, hvu ▸ hwu⟩ 1) (by
        rw [sum_add_single_one, hα, hvu, hu_eq])
    else
      .gadget v α (hα.trans (haway v hvu).symm)
  | .edge e he b => .edge e he b
  | .apex e he => .apex e he

private theorem cfiBaseMap_cfiBaseMap {f g : Fin m → ZMod 2} {u w : Fin m} (hwu : w ≠ u)
    {h₁ : g u = f u + 1} {h₁' : ∀ v ≠ u, g v = f v} {h₂ : f u = g u + 1}
    {h₂' : ∀ v ≠ u, f v = g v} (x : CFIVertex m f) :
    cfiBaseMap u w hwu h₂ h₂' (cfiBaseMap u w hwu h₁ h₁' x) = x := by
  cases x with
  | gadget v α hα =>
    by_cases hvu : v = u
    · simp only [cfiBaseMap, dite_eq_left hvu]
      congr 1
      funext i
      exact CharTwo.add_cancel_right _ _
    · rw [cfiBaseMap, dite_eq_right hvu, cfiBaseMap, dite_eq_right hvu]
  | edge _ _ _ | apex _ _ => rfl

/-- Duplicator's local coordinate bijection `CFIVertex m 0 ≃ CFIVertex m (Pi.single u 1)`, which
flips coordinate `w` (`w ≠ u`) on `gadget u` and acts as the identity everywhere else. -/
def cfiBaseEquiv (u w : Fin m) (hwu : w ≠ u) :
    CFIVertex m 0 ≃ CFIVertex m (Pi.single u 1) :=
  have hu1 : (Pi.single u 1 : Fin m → ZMod 2) u = (0 : Fin m → ZMod 2) u + 1 := by
    simp only [Pi.single_eq_same, Pi.zero_apply, zero_add]
  have hu2 : (0 : Fin m → ZMod 2) u = (Pi.single u 1 : Fin m → ZMod 2) u + 1 := by
    simp only [Pi.zero_apply, Pi.single_eq_same, CharTwo.add_self_eq_zero]
  have haway1 : ∀ v ≠ u, (Pi.single u 1 : Fin m → ZMod 2) v = (0 : Fin m → ZMod 2) v :=
    fun v hv => by simp only [Pi.single_eq_of_ne hv, Pi.zero_apply]
  have haway2 : ∀ v ≠ u, (0 : Fin m → ZMod 2) v = (Pi.single u 1 : Fin m → ZMod 2) v :=
    fun v hv => (haway1 v hv).symm
  { toFun := cfiBaseMap u w hwu hu1 haway1
    invFun := cfiBaseMap u w hwu hu2 haway2
    left_inv := cfiBaseMap_cfiBaseMap hwu
    right_inv := cfiBaseMap_cfiBaseMap hwu }

/-- Away from `u`, `cfiBaseEquiv u w hwu` agrees with `CFIVertex.castAway u`. -/
theorem cfiBaseEquiv_eq_castAway {u w : Fin m} (hwu : w ≠ u)
    (hfg : ∀ v ≠ u, (0 : Fin m → ZMod 2) v = (Pi.single u 1 : Fin m → ZMod 2) v)
    (x : CFIVertex m 0) (hu : u ∉ x.support) :
    cfiBaseEquiv u w hwu x = x.castAway u hfg hu := by
  cases x with
  | gadget v α hα =>
    simp only [CFIVertex.support_gadget, Finset.mem_singleton] at hu
    simp [cfiBaseEquiv, cfiBaseMap, CFIVertex.castAway, Ne.symm hu]
  | edge _ _ _ | apex _ _ => rfl

/-- On vertices whose support avoids both `u` and `w`, `cfiSingleFlipIso huw` commutes with
`CFIVertex.castAway`. -/
theorem cfiSingleFlipIso_castAway_of_notMem {u w : Fin m} (huw : u ≠ w)
    (hfw : ∀ v ≠ w, (0 : Fin m → ZMod 2) v = (Pi.single w 1 : Fin m → ZMod 2) v)
    (hfu : ∀ v ≠ u, (0 : Fin m → ZMod 2) v = (Pi.single u 1 : Fin m → ZMod 2) v)
    (x : CFIVertex m 0) (hu : u ∉ x.support) (hw : w ∉ x.support) :
    cfiSingleFlipIso huw (x.castAway w hfw hw) = x.castAway u hfu hu := by
  cases x with
  | gadget v α hα =>
    simp only [CFIVertex.support_gadget, Finset.mem_singleton] at hu hw
    simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
      cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop]
    rw [cfiFlipIsoOn_gadget_of_ne (B := (⊤ : SimpleGraph (Fin m))) huw _ (Ne.symm hu) (Ne.symm hw)]
    rfl
  | edge e he b =>
    have hne : e ≠ s(u, w) := fun h => hu (by simp [h])
    simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
      cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop]
    rw [cfiFlipIsoOn_edge_of_ne (B := (⊤ : SimpleGraph (Fin m))) huw _ _ hne]
    rfl
  | apex e he =>
    simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
      cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop]
    rw [cfiFlipIsoOn_apex (B := (⊤ : SimpleGraph (Fin m))) huw]
    rfl

/-- On any vertex `x` with `w ∉ x.support`, `cfiSingleFlipIso huw` carries `x.castAway w` to
`cfiBaseEquiv u w huw.symm x`. -/
theorem cfiSingleFlipIso_castAway_eq_cfiBaseEquiv {u w : Fin m} (huw : u ≠ w)
    (hfw : ∀ v ≠ w, (0 : Fin m → ZMod 2) v = (Pi.single w 1 : Fin m → ZMod 2) v)
    (x : CFIVertex m 0) (hw : w ∉ x.support) :
    cfiSingleFlipIso huw (x.castAway w hfw hw) = cfiBaseEquiv u w huw.symm x := by
  cases x with
  | gadget v α hα =>
    simp only [CFIVertex.support_gadget, Finset.mem_singleton] at hw
    by_cases hvu : v = u
    · subst hvu
      simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
        cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop,
        cfiBaseEquiv, cfiBaseMap, ↓reduceDIte]
      rw [cfiFlipIsoOn_gadget_left (B := (⊤ : SimpleGraph (Fin m))) huw]
      change CFIVertex.gadget v _ _ = CFIVertex.gadget v _ _
      congr 1
      funext z
      simp only [Pi.add_apply, cfiDirEquivTop, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      congr 1
      by_cases hzw : z.val = w
      · have h1 : (⟨z.val, z.property.symm⟩ : {z : Fin m // (⊤ : SimpleGraph (Fin m)).Adj v z}) =
            ⟨w, huw⟩ := Subtype.ext hzw
        have h2 : z = ⟨w, huw.symm⟩ := Subtype.ext hzw
        rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same]
      · have h1 : (⟨z.val, z.property.symm⟩ : {z : Fin m // (⊤ : SimpleGraph (Fin m)).Adj v z}) ≠
            ⟨w, huw⟩ := fun h => hzw (congrArg Subtype.val h)
        have h2 : z ≠ ⟨w, huw.symm⟩ := fun h => hzw (congrArg Subtype.val h)
        rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
        cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop,
        cfiBaseEquiv, cfiBaseMap, dite_eq_right hvu]
      rw [cfiFlipIsoOn_gadget_of_ne (B := (⊤ : SimpleGraph (Fin m))) huw _ hvu (Ne.symm hw)]
      rfl
  | edge e he b =>
    have hne : e ≠ s(u, w) := fun h => hw (by simp [h])
    simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
      cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop,
      cfiBaseEquiv, cfiBaseMap]
    rw [cfiFlipIsoOn_edge_of_ne (B := (⊤ : SimpleGraph (Fin m))) huw _ _ hne]
    rfl
  | apex e he =>
    simp only [cfiSingleFlipIso, cfiFlipIso, RelIso.trans_apply, CFIVertex.castAway,
      cfiGraphIsoCfiGraphOnTop, RelIso.coe_fn_mk, Equiv.coe_fn_mk, cfiVertexEquivTop,
      cfiBaseEquiv, cfiBaseMap]
    rw [cfiFlipIsoOn_apex (B := (⊤ : SimpleGraph (Fin m))) huw]
    rfl

/-- When both `u` and `w` (`u ≠ w`) lie in `x.support` and `w'` is distinct from `u` and `w`,
`cfiSingleFlipIso huw'` carries `x.castAway w'` to `cfiBaseEquiv u w huw.symm x`. -/
theorem cfiSingleFlipIso_castAway_eq_cfiBaseEquiv_of_mem {u w w' : Fin m} (huw : u ≠ w)
    (huw' : u ≠ w') (hww' : w ≠ w')
    (hfw' : ∀ v ≠ w', (0 : Fin m → ZMod 2) v = (Pi.single w' 1 : Fin m → ZMod 2) v)
    (x : CFIVertex m 0) (hu : u ∈ x.support) (hw : w ∈ x.support) (hw' : w' ∉ x.support) :
    cfiSingleFlipIso huw' (x.castAway w' hfw' hw') = cfiBaseEquiv u w huw.symm x := by
  let _ := hww'
  rw [cfiSingleFlipIso_castAway_eq_cfiBaseEquiv huw' hfw' x hw']
  cases x with
  | gadget v _ _ =>
    simp only [CFIVertex.support_gadget, Finset.mem_singleton] at hu hw
    exact absurd (hu.trans hw.symm) huw
  | edge _ _ _ | apex _ _ => rfl

end EdgeTwist

/-! ### Exact isomorphism classification by parity sum -/

section NonIsomorphism

variable {m : ℕ}

private theorem top_connected_of_three_le (hm : 3 ≤ m) :
    (⊤ : SimpleGraph (Fin m)).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact ⟨.nil⟩
  · exact ⟨.cons hne .nil⟩

/-- **Cai–Fürer–Immerman non-isomorphism** ([CaiFurerImmerman1992], Section 6): when `3 ≤ m` and
`∑ v, f v ≠ ∑ v, g v`, `cfiGraph m f` and `cfiGraph m g` have no graph isomorphism. -/
theorem isEmpty_iso_cfiGraph_of_sum_ne (hm : 3 ≤ m) {f g : Fin m → ZMod 2}
    (hsum : ∑ v, f v ≠ ∑ v, g v) : IsEmpty (cfiGraph m f ≃g cfiGraph m g) :=
  ⟨fun φ =>
    (isEmpty_iso_cfiGraphOn_of_sum_ne (top_connected_of_three_le hm) (by simpa using hm) hsum).false
      ((cfiGraphIsoCfiGraphOnTop f).symm.trans (φ.trans (cfiGraphIsoCfiGraphOnTop g)))⟩

/-- `¬ Nonempty` form of `SimpleGraph.isEmpty_iso_cfiGraph_of_sum_ne`. -/
theorem not_nonempty_iso_cfiGraph_of_sum_ne (hm : 3 ≤ m) {f g : Fin m → ZMod 2}
    (hsum : ∑ v, f v ≠ ∑ v, g v) : ¬ Nonempty (cfiGraph m f ≃g cfiGraph m g) :=
  fun ⟨φ⟩ => (isEmpty_iso_cfiGraph_of_sum_ne hm hsum).false φ

/-- **Cai–Fürer–Immerman isomorphism classification** ([CaiFurerImmerman1992], Section 6): for
`3 ≤ m`, `cfiGraph m f` and `cfiGraph m g` are isomorphic if and only if their twist functions have
the same `ZMod 2`-sum. -/
theorem nonempty_iso_cfiGraph_iff_sum_eq (hm : 3 ≤ m) {f g : Fin m → ZMod 2} :
    Nonempty (cfiGraph m f ≃g cfiGraph m g) ↔ ∑ v, f v = ∑ v, g v := by
  rw [← nonempty_iso_cfiGraphOn_iff_sum_eq (top_connected_of_three_le hm) (by simpa using hm)]
  exact ⟨fun ⟨φ⟩ => ⟨(cfiGraphIsoCfiGraphOnTop f).symm.trans
      (φ.trans (cfiGraphIsoCfiGraphOnTop g))⟩,
    fun ⟨ψ⟩ => ⟨(cfiGraphIsoCfiGraphOnTop f).trans
      (ψ.trans (cfiGraphIsoCfiGraphOnTop g).symm)⟩⟩

/-- `cfiEven k` and `cfiOdd k` have no graph isomorphism for any `k : ℕ`. -/
theorem isEmpty_iso_cfiEven_cfiOdd (k : ℕ) : IsEmpty (cfiEven k ≃g cfiOdd k) := by
  refine isEmpty_iso_cfiGraph_of_sum_ne (by omega) ?_
  simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']; decide

/-- `¬ Nonempty` form of `SimpleGraph.isEmpty_iso_cfiEven_cfiOdd`. -/
theorem not_nonempty_iso_cfiEven_cfiOdd (k : ℕ) : ¬ Nonempty (cfiEven k ≃g cfiOdd k) :=
  fun ⟨φ⟩ => (isEmpty_iso_cfiEven_cfiOdd k).false φ

end NonIsomorphism

end SimpleGraph
