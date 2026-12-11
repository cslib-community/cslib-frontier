/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle.FormulaGraph

/-!
# Switch-Gadget Graph, Vertices, and Specialization Matrix

This module defines the characteristic-free (`[CommSemiring K]`) reversible switch-gadget graph
attached to a compiled `GatedDAG K n m k`, along with its specialization matrix `GatedDAG.hcMatrix`,
linear vertex-count bound `GatedDAG.card_hcVertex_le`, and the shared combinatorial predicates used
by both the structural cycle analysis (`SwitchGadget.CycleAnalysis`) and the explicit tour
construction (`SwitchGadget.Tour`).

## Main definitions

* `Cslib.Circuits.Arithmetic.GatedDAG.segCount`: number of edges of `G` gated by variable `r`.
* `Cslib.Circuits.Arithmetic.GatedDAG.HCVertex`: vertex type of the switch-gadget graph.
* `Cslib.Circuits.Arithmetic.GatedDAG.hcMatrix`: weighted adjacency matrix of the switch-gadget
  graph over `MvPolynomial (Fin n) K`.
* `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget.ValidCycle`: `Prop`-valued structure bundling
  a single Hamiltonian cycle on `HCVertex` using only syntactically allowed edges.

## Main results

* `Cslib.Circuits.Arithmetic.GatedDAG.card_hcVertex_le`: linear upper bound
  `Fintype.card (HCVertex k m (segCount G)) ≤ 2 + 9 * k + 3 * m + 4 * G.gatedEdgeCount`.
* `Cslib.Circuits.Arithmetic.GatedDAG.isSubstMatrix_hcMatrix`: every entry of `hcMatrix G` is a
  constant or a single input indeterminate `X i`.

## Implementation notes

* The edge support `SwitchGadget.hcAllow` is tracked syntactically via `(hcEdgeLabel G x y).isSome`
  rather than `hcMatrix G x y ≠ 0`, so all combinatorial arguments work uniformly over every
  commutative semiring `K`, regardless of zero divisors or characteristic `2`.
* Spine endpoints of segment `l : Fin (sc r)` are abbreviated by `SwitchGadget.spineLeft` and
  `SwitchGadget.spineRight` so downstream switch and diamond specifications avoid repeated index
  proofs.
* Cross-submodule helpers live under `Cslib.Circuits.Arithmetic.GatedDAG.SwitchGadget` so that the
  top-level `GatedDAG` namespace exposes only the user-facing graph and matrix API.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000],
  Chapter 2
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Equiv Cslib.Circuits

universe u

namespace GatedDAG

variable {K : Type u} {n m k : ℕ}

/-! ### 1. Gated-Edge Enumeration and Vertex Type -/

namespace SwitchGadget

/-- Ordered, duplicate-free list of DAG edges `(u, v)` gated by Boolean variable `r : Fin m`. -/
def gatedList (G : GatedDAG K n m k) (r : Fin m) :
    List (Fin (k + 2) × Fin (k + 2)) :=
  (List.finRange (k + 2) ×ˢ List.finRange (k + 2)).filter fun p =>
    match G.edge p.1 p.2 with
    | some (_, some r') => decide (r' = r)
    | _ => false

private theorem nodup_gatedList (G : GatedDAG K n m k) (r : Fin m) : (gatedList G r).Nodup :=
  ((List.nodup_finRange (k + 2)).product (List.nodup_finRange (k + 2))).filter _

/-- Membership characterization for `gatedList G r`. -/
theorem mem_gatedList_iff (G : GatedDAG K n m k) (r : Fin m)
    (p : Fin (k + 2) × Fin (k + 2)) :
    p ∈ gatedList G r ↔ ∃ wt, G.edge p.1 p.2 = some (wt, some r) := by
  dsimp only [gatedList]
  rw [List.mem_filter]
  refine ⟨fun ⟨_, h⟩ => ?_, fun ⟨wt, h⟩ =>
    ⟨List.mem_product.2 ⟨List.mem_finRange p.1, List.mem_finRange p.2⟩,
      by
        rw [h]
        exact decide_eq_true rfl⟩⟩
  cases he : G.edge p.1 p.2 with
  | none =>
    rw [he] at h
    cases h
  | some q =>
    rcases q with ⟨wt, g⟩
    cases g with
    | none =>
      rw [he] at h
      cases h
    | some r' =>
      rw [he] at h
      have hrr : r' = r := of_decide_eq_true h
      subst hrr
      exact ⟨wt, rfl⟩

end SwitchGadget

open SwitchGadget

/-- Number of edges in `G` gated by Boolean variable `r : Fin m`. -/
def segCount (G : GatedDAG K n m k) (r : Fin m) : ℕ :=
  (gatedList G r).length

private theorem sum_segCount_eq_gatedEdgeCount (G : GatedDAG K n m k) :
    ∑ r : Fin m, segCount G r = G.gatedEdgeCount := by
  have hcard : ∀ r : Fin m, segCount G r = (gatedList G r).toFinset.card := fun r =>
    (List.toFinset_card_of_nodup (SwitchGadget.nodup_gatedList G r)).symm
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset, mem_gatedList_iff,
      Finset.mem_filter]
    constructor
    · rintro ⟨r, wt, he⟩
      rw [he]
      rfl
    · intro h
      cases he : G.edge p.1 p.2 with
      | none =>
        rw [he] at h
        cases h
      | some q =>
        rcases q with ⟨wt, g⟩
        cases g with
        | none =>
          rw [he] at h
          cases h
        | some r => exact ⟨r, wt, rfl⟩
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [List.mem_toFinset, mem_gatedList_iff] at hp1 hp2
    obtain ⟨wt₁, h1⟩ := hp1
    obtain ⟨wt₂, h2⟩ := hp2
    rw [h1] at h2
    exact hne (Option.some.inj (Prod.mk.inj (Option.some.inj h2)).2)

namespace SwitchGadget

/-- The `l`-th edge of `G` gated by variable `r`. -/
def gatedEdge (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    Fin (k + 2) × Fin (k + 2) :=
  (gatedList G r)[l.val]

/-- Every indexed gated edge belongs to `gatedList G r`. -/
theorem gatedEdge_mem (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    gatedEdge G r l ∈ gatedList G r :=
  List.getElem_mem l.isLt

/-- Every indexed gated edge `gatedEdge G r l` is an edge of `G` gated by `r`. -/
theorem gatedEdge_spec (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    ∃ wt, G.edge (gatedEdge G r l).1 (gatedEdge G r l).2 = some (wt, some r) :=
  (mem_gatedList_iff G r _).1 (gatedEdge_mem G r l)

/-- Every gated edge respects the topological order on `G`. -/
theorem gatedEdge_lt (G : GatedDAG K n m k) (r : Fin m) (l : Fin (segCount G r)) :
    (gatedEdge G r l).1.val < (gatedEdge G r l).2.val := by
  obtain ⟨wt, h⟩ := gatedEdge_spec G r l
  exact G.acyclic _ _ (by
    rw [h]
    rfl)

/-- Distinct indices in `gatedList G r` yield distinct gated edges. -/
theorem gatedEdge_inj_same (G : GatedDAG K n m k) (r : Fin m)
    {l₁ l₂ : Fin (segCount G r)} (h : gatedEdge G r l₁ = gatedEdge G r l₂) : l₁ = l₂ :=
  Fin.ext ((List.Nodup.getElem_inj_iff (nodup_gatedList G r)).1 h)

/-- Equal gated edges must be gated by the same Boolean variable. -/
theorem gatedEdge_gate_eq (G : GatedDAG K n m k) {r₁ r₂ : Fin m}
    {l₁ : Fin (segCount G r₁)} {l₂ : Fin (segCount G r₂)}
    (h : gatedEdge G r₁ l₁ = gatedEdge G r₂ l₂) : r₁ = r₂ := by
  obtain ⟨wt₁, h1⟩ := gatedEdge_spec G r₁ l₁
  obtain ⟨wt₂, h2⟩ := gatedEdge_spec G r₂ l₂
  rw [h, h2] at h1
  exact Option.some.inj (Prod.mk.inj (Option.some.inj h1)).2.symm

/-- Weight label of the `l`-th edge gated by `r`. -/
def gatedEdgeWeight [Zero K] (G : GatedDAG K n m k) (r : Fin m)
    (l : Fin (segCount G r)) : Fin n ⊕ K :=
  match G.edge (gatedEdge G r l).1 (gatedEdge G r l).2 with
  | some (wt, _) => wt
  | none => .inr 0

/-- Evaluating `gatedEdgeWeight` when the underlying DAG edge has weight `wt`. -/
theorem gatedEdgeWeight_eq [Zero K] (G : GatedDAG K n m k) {r : Fin m}
    {l : Fin (segCount G r)} {u v : Fin (k + 2)} {wt : Fin n ⊕ K}
    (hl : gatedEdge G r l = (u, v)) (hedge : G.edge u v = some (wt, some r)) :
    gatedEdgeWeight G r l = wt := by
  dsimp only [gatedEdgeWeight]
  rw [hl, hedge]

/-- Lookup index of a gated edge `p` inside `gatedList G r`. -/
def findGatedIdx (G : GatedDAG K n m k) (r : Fin m)
    (p : Fin (k + 2) × Fin (k + 2)) : Option (Fin (segCount G r)) :=
  if h : (gatedList G r).idxOf p < segCount G r then
    some ⟨(gatedList G r).idxOf p, h⟩
  else none

/-- Looking up an edge present in `gatedList G r` recovers its unique index. -/
theorem findGatedIdx_eq_some (G : GatedDAG K n m k) (r : Fin m)
    {p : Fin (k + 2) × Fin (k + 2)} (hp : p ∈ gatedList G r) :
    ∃ l : Fin (segCount G r), findGatedIdx G r p = some l ∧ gatedEdge G r l = p := by
  have hlt : (gatedList G r).idxOf p < segCount G r := List.idxOf_lt_length_of_mem hp
  exact ⟨⟨(gatedList G r).idxOf p, hlt⟩, dite_eq_left hlt, List.getElem_idxOf hlt⟩

end SwitchGadget

/-- Vertex set of the characteristic-free directed Hamiltonian cycle switch-gadget graph. -/
inductive HCVertex (k m : ℕ) (sc : Fin m → ℕ) : Type
  | src
  | snk
  | dagIn (i : Fin k)
  | dagOut (i : Fin k)
  | master (i : Fin k)
  | eqSw1 (i : Fin k) (p : Fin 3)
  | eqSw2 (i : Fin k) (p : Fin 3)
  | varTop (r : Fin m)
  | varSpine (r : Fin m) (j : Fin (max 1 (sc r) + 1))
  | varSw (r : Fin m) (l : Fin (sc r)) (p : Fin 3)
  deriving DecidableEq

instance instFintypeHCVertex (k m : ℕ) (sc : Fin m → ℕ) : Fintype (HCVertex k m sc) :=
  Fintype.ofEquiv
    ((Unit ⊕ Unit) ⊕
      (Fin k ⊕ Fin k ⊕ Fin k ⊕ (Fin k × Fin 3) ⊕ (Fin k × Fin 3)) ⊕
      (Fin m ⊕ (Σ r : Fin m, Fin (max 1 (sc r) + 1)) ⊕ (Σ r : Fin m, Fin (sc r) × Fin 3)))
    { toFun := fun
        | .inl (.inl ()) => .src
        | .inl (.inr ()) => .snk
        | .inr (.inl (.inl i)) => .dagIn i
        | .inr (.inl (.inr (.inl i))) => .dagOut i
        | .inr (.inl (.inr (.inr (.inl i)))) => .master i
        | .inr (.inl (.inr (.inr (.inr (.inl (i, p)))))) => .eqSw1 i p
        | .inr (.inl (.inr (.inr (.inr (.inr (i, p)))))) => .eqSw2 i p
        | .inr (.inr (.inl r)) => .varTop r
        | .inr (.inr (.inr (.inl ⟨r, j⟩))) => .varSpine r j
        | .inr (.inr (.inr (.inr ⟨r, (l, p)⟩))) => .varSw r l p
      invFun := fun
        | .src => .inl (.inl ())
        | .snk => .inl (.inr ())
        | .dagIn i => .inr (.inl (.inl i))
        | .dagOut i => .inr (.inl (.inr (.inl i)))
        | .master i => .inr (.inl (.inr (.inr (.inl i))))
        | .eqSw1 i p => .inr (.inl (.inr (.inr (.inr (.inl (i, p))))))
        | .eqSw2 i p => .inr (.inl (.inr (.inr (.inr (.inr (i, p))))))
        | .varTop r => .inr (.inr (.inl r))
        | .varSpine r j => .inr (.inr (.inr (.inl ⟨r, j⟩)))
        | .varSw r l p => .inr (.inr (.inr (.inr ⟨r, (l, p)⟩)))
      left_inv := fun x => by
        rcases x with (⟨⟩ | ⟨⟩) | (i | i | i | ⟨i, p⟩ | ⟨i, p⟩) | (r | ⟨r, j⟩ | ⟨r, l, p⟩) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

namespace SwitchGadget

/-- Exact cardinality formula for `HCVertex k m sc`. -/
theorem card_hcVertex (k m : ℕ) (sc : Fin m → ℕ) :
    Fintype.card (HCVertex k m sc) =
      2 + 9 * k + (m + ∑ r : Fin m, (max 1 (sc r) + 1) + ∑ r : Fin m, sc r * 3) := by
  change @Fintype.card _ (Fintype.ofEquiv _ _) = _
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_sigma]
  omega

/-- Every compiled switch-gadget graph has at least `11` vertices, ruling out short cycles. -/
theorem eleven_le_card_hcVertex (G : GatedDAG K n m k) :
    11 ≤ Fintype.card (HCVertex k m (segCount G)) := by
  rw [card_hcVertex]
  have := G.pos
  omega

end SwitchGadget

/-- Linear upper bound on the number of vertices in the switch-gadget graph. -/
theorem card_hcVertex_le (G : GatedDAG K n m k) :
    Fintype.card (HCVertex k m (segCount G)) ≤ 2 + 9 * k + 3 * m + 4 * G.gatedEdgeCount := by
  rw [card_hcVertex, ← sum_segCount_eq_gatedEdgeCount G]
  have hspine : ∑ r : Fin m, (max 1 (segCount G r) + 1) ≤ ∑ r : Fin m, (segCount G r + 2) :=
    Finset.sum_le_sum fun r _ => by omega
  have hsum2 : ∑ r : Fin m, (segCount G r + 2) = (∑ r : Fin m, segCount G r) + 2 * m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hsum3 : ∑ r : Fin m, segCount G r * 3 = 3 * ∑ r : Fin m, segCount G r := by
    rw [← Finset.sum_mul, mul_comm]
  omega

/-! ### 2. Switch-Gadget Endpoints, Edge Table, and Specialization Matrix -/

namespace SwitchGadget

/-- Endpoint in `HCVertex` where DAG edges leaving `u : Fin (k + 2)` originate. -/
@[expose] def dagSrcV {sc : Fin m → ℕ} (u : Fin (k + 2)) : HCVertex k m sc :=
  if h0 : u.val = 0 then .src
  else if h1 : u.val ≤ k then .dagOut ⟨u.val - 1, by omega⟩
  else .snk

/-- Endpoint in `HCVertex` where DAG edges entering `v : Fin (k + 2)` terminate. -/
@[expose] def dagDstV {sc : Fin m → ℕ} (v : Fin (k + 2)) : HCVertex k m sc :=
  if h0 : v.val = 0 then .src
  else if h1 : v.val ≤ k then .dagIn ⟨v.val - 1, by omega⟩
  else .snk

/-- Next vertex on the master spine after `i : Fin k` (wraps back to `.src` at `k - 1`). -/
@[expose] def nextMaster {sc : Fin m → ℕ} (i : Fin k) : HCVertex k m sc :=
  if h : i.val + 1 < k then .master ⟨i.val + 1, h⟩ else .src

/-- Unique successor of `.snk`: enters variable diamond `0` if `m > 0`, else `.master 0`. -/
@[expose] def afterSnk {sc : Fin m → ℕ} (hk : 0 < k) : HCVertex k m sc :=
  if h : 0 < m then .varTop ⟨0, h⟩ else .master ⟨0, hk⟩

/-- Exit vertex of variable diamond `r`: next `varTop`, or `.master 0` at `r = m - 1`. -/
@[expose] def varBot {sc : Fin m → ℕ} (hk : 0 < k) (r : Fin m) : HCVertex k m sc :=
  if h : r.val + 1 < m then .varTop ⟨r.val + 1, h⟩ else .master ⟨0, hk⟩

/-- Last spine index `max 1 (sc r)` of variable diamond `r`. -/
abbrev spineLast {sc : Fin m → ℕ} (r : Fin m) : Fin (max 1 (sc r) + 1) :=
  Fin.last (max 1 (sc r))

/-- Left spine endpoint of segment `l` in variable diamond `r`. -/
abbrev spineLeft {sc : Fin m → ℕ} {r : Fin m} (l : Fin (sc r)) : Fin (max 1 (sc r) + 1) :=
  ⟨l.val, by omega⟩

/-- Right spine endpoint of segment `l` in variable diamond `r`. -/
abbrev spineRight {sc : Fin m → ℕ} {r : Fin m} (l : Fin (sc r)) : Fin (max 1 (sc r) + 1) :=
  ⟨l.val + 1, by omega⟩

/-- Edge label table of the switch-gadget graph (`none` = absent edge, `some w` = allowed edge of
weight `Sum.elim X C w`). -/
@[expose] def hcEdgeLabel [Zero K] [One K] (G : GatedDAG K n m k)
    (x y : HCVertex k m (segCount G)) : Option (Fin n ⊕ K) :=
  match x with
  | .src =>
    match y with
    | .dagIn j =>
      match G.edge G.src (G.internal j) with
      | some (wt, none) => some wt
      | _ => none
    | .varSw r l p =>
      if p = 0 ∧ (gatedEdge G r l).1 = G.src then some (gatedEdgeWeight G r l) else none
    | _ => none
  | .snk =>
    if y = afterSnk G.pos then some (.inr 1) else none
  | .dagIn i =>
    if y = .dagOut i then some (.inr 1) else none
  | .dagOut i =>
    match y with
    | .eqSw2 i' p => if i' = i ∧ p = 0 then some (.inr 1) else none
    | .dagIn j =>
      match G.edge (G.internal i) (G.internal j) with
      | some (wt, none) => some wt
      | _ => none
    | .snk =>
      match G.edge (G.internal i) G.snk with
      | some (wt, none) => some wt
      | _ => none
    | .varSw r l p =>
      if p = 0 ∧ (gatedEdge G r l).1 = G.internal i then some (gatedEdgeWeight G r l) else none
    | _ => none
  | .master i =>
    if y = .eqSw1 i 0 ∨ y = .eqSw1 i 2 then some (.inr 1) else none
  | .eqSw1 i p =>
    match p with
    | ⟨0, _⟩ => if y = .eqSw1 i 1 ∨ y = .eqSw2 i 2 then some (.inr 1) else none
    | ⟨1, _⟩ => if y = .eqSw1 i 0 ∨ y = .eqSw1 i 2 then some (.inr 1) else none
    | ⟨2, _⟩ => if y = .eqSw1 i 1 ∨ y = .dagIn i then some (.inr 1) else none
  | .eqSw2 i p =>
    match p with
    | ⟨0, _⟩ => if y = .eqSw2 i 1 ∨ y = nextMaster i then some (.inr 1) else none
    | ⟨1, _⟩ => if y = .eqSw2 i 0 ∨ y = .eqSw2 i 2 then some (.inr 1) else none
    | ⟨2, _⟩ => if y = .eqSw2 i 1 ∨ y = nextMaster i then some (.inr 1) else none
  | .varTop r =>
    if y = .varSpine r 0 ∨ y = .varSpine r (spineLast r) then some (.inr 1) else none
  | .varSpine r j =>
    if y = varBot G.pos r ∧ (j = 0 ∨ j = spineLast r) then some (.inr 1)
    else if segCount G r = 0 then
      if (j.val = 0 ∧ y = .varSpine r (spineLast r)) ∨
          (j = spineLast r ∧ y = .varSpine r 0) then some (.inr 1) else none
    else
      match y with
      | .varSpine r' j' =>
        if r' = r ∧ j.val + 1 = j'.val then some (.inr 1) else none
      | .varSw r' l p =>
        if r' = r ∧ p = 2 ∧ (l.val = j.val ∨ l.val + 1 = j.val) then some (.inr 1) else none
      | _ => none
  | .varSw r l p =>
    match p with
    | ⟨0, _⟩ =>
      if y = .varSw r l 1 ∨
          y = .varSpine r (spineLeft l) ∨
          y = .varSpine r (spineRight l) then
        some (.inr 1)
      else none
    | ⟨1, _⟩ => if y = .varSw r l 0 ∨ y = .varSw r l 2 then some (.inr 1) else none
    | ⟨2, _⟩ =>
      if y = .varSw r l 1 ∨ y = dagDstV (gatedEdge G r l).2 then some (.inr 1) else none

/-- Syntactic edge support of the switch-gadget graph (independent of zero divisors in `K`). -/
@[expose] def hcAllow [Zero K] [One K] (G : GatedDAG K n m k)
    (x y : HCVertex k m (segCount G)) : Prop :=
  (hcEdgeLabel G x y).isSome

instance instDecidableHcAllow [Zero K] [One K] (G : GatedDAG K n m k) (x y) :
    Decidable (hcAllow G x y) := by
  unfold hcAllow
  infer_instance

end SwitchGadget

/-- Weighted adjacency matrix of the switch-gadget graph over `MvPolynomial (Fin n) K`. -/
noncomputable def hcMatrix [CommSemiring K] (G : GatedDAG K n m k) :
    Matrix (HCVertex k m (segCount G)) (HCVertex k m (segCount G)) (MvPolynomial (Fin n) K) :=
  Matrix.of fun x y =>
    match hcEdgeLabel G x y with
    | none => 0
    | some w => Sum.elim X C w

/-- Every entry of `hcMatrix G` is a constant or a single input indeterminate `X i`. -/
theorem isSubstMatrix_hcMatrix [CommSemiring K] (G : GatedDAG K n m k) :
    IsSubstMatrix (hcMatrix G) := by
  intro x y
  dsimp only [hcMatrix, Matrix.of_apply]
  cases hcEdgeLabel G x y with
  | none => exact .zero
  | some w => exact ⟨w, rfl⟩

namespace SwitchGadget

/-! ### 3. Shared Matrix, Endpoint, Cycle, and `chainNodes` Lemmas -/

section SharedLemmas

variable (G : GatedDAG K n m k)

/-- An entry of `hcMatrix G` whose syntactic label is `some w` equals `Sum.elim X C w`. -/
theorem hcMatrix_eq_of_label [CommSemiring K] {x y : HCVertex k m (segCount G)} {w : Fin n ⊕ K}
    (h : hcEdgeLabel G x y = some w) : hcMatrix G x y = Sum.elim X C w := by
  dsimp only [hcMatrix, Matrix.of_apply]
  rw [h]

/-- Any disallowed edge has entry `0` in `hcMatrix G`. -/
theorem hcMatrix_eq_zero_of_not_allow [CommSemiring K]
    {x y : HCVertex k m (segCount G)} (h : ¬ hcAllow G x y) :
    hcMatrix G x y = 0 := by
  dsimp only [hcMatrix, Matrix.of_apply]
  dsimp only [hcAllow] at h
  cases hl : hcEdgeLabel G x y with
  | none => rfl
  | some w =>
    rw [hl] at h
    exact absurd rfl h

/-- Any unit-labeled edge has entry `1` in `hcMatrix G`. -/
theorem hcMatrix_eq_one_of_label_one [CommSemiring K]
    {x y : HCVertex k m (segCount G)} (h : hcEdgeLabel G x y = some (.inr 1)) :
    hcMatrix G x y = 1 := by
  rw [hcMatrix_eq_of_label G h]
  simp only [Sum.elim_inr, map_one]

theorem dagSrcV_src : dagSrcV (sc := segCount G) G.src = .src := rfl

theorem dagSrcV_internal (i : Fin k) :
    dagSrcV (sc := segCount G) (G.internal i) = .dagOut i := by
  dsimp only [dagSrcV, internal]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg HCVertex.dagOut (Fin.ext (by
    dsimp only
    omega))

theorem dagDstV_internal (i : Fin k) :
    dagDstV (sc := segCount G) (G.internal i) = .dagIn i := by
  dsimp only [dagDstV, internal]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg HCVertex.dagIn (Fin.ext (by
    dsimp only
    omega))

theorem dagSrcV_snk : dagSrcV (sc := segCount G) G.snk = .snk := by
  dsimp only [dagSrcV, snk, Fin.last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem dagDstV_snk : dagDstV (sc := segCount G) G.snk = .snk := by
  dsimp only [dagDstV, snk, Fin.last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem dagSrcV_inj_of_le {u₁ u₂ : Fin (k + 2)} (hu₁ : u₁.val ≤ k) (hu₂ : u₂.val ≤ k)
    (h : dagSrcV (sc := segCount G) u₁ = dagSrcV (sc := segCount G) u₂) : u₁ = u₂ := by
  dsimp only [dagSrcV] at h
  by_cases h1 : u₁.val = 0 <;> by_cases h2 : u₂.val = 0
  · exact Fin.ext (h1.trans h2.symm)
  · rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left hu₂] at h
    cases h
  · rw [dite_eq_right h1, dite_eq_left hu₁, dite_eq_left h2] at h
    cases h
  · rw [dite_eq_right h1, dite_eq_left hu₁, dite_eq_right h2, dite_eq_left hu₂] at h
    have hv := congrArg Fin.val (HCVertex.dagOut.inj h)
    dsimp only at hv
    exact Fin.ext (by omega)

theorem dagSrcV_ne_varSw (u : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagSrcV (sc := segCount G) u ≠ .varSw r l p := by
  dsimp only [dagSrcV]
  split_ifs <;> intro h <;> cases h

theorem dagDstV_ne_varSw (v : Fin (k + 2)) (r : Fin m) (l : Fin (segCount G r))
    (p : Fin 3) : dagDstV (sc := segCount G) v ≠ .varSw r l p := by
  dsimp only [dagDstV]
  split_ifs <;> intro h <;> cases h

theorem varBot_ne_varSpine (r r' : Fin m) (j : Fin (max 1 (segCount G r') + 1)) :
    varBot (sc := segCount G) G.pos r ≠ .varSpine r' j := by
  dsimp only [varBot]
  split_ifs <;> intro h <;> cases h

theorem varBot_ne_varSw (r r' : Fin m) (l : Fin (segCount G r')) (p : Fin 3) :
    varBot (sc := segCount G) G.pos r ≠ .varSw r' l p := by
  dsimp only [varBot]
  split_ifs <;> intro h <;> cases h

theorem spine_eq_zero_or_last {r : Fin m} (h0 : segCount G r = 0)
    (j : Fin (max 1 (segCount G r) + 1)) : j = 0 ∨ j = spineLast r :=
  if hj0 : j.val = 0 then Or.inl (Fin.ext hj0)
  else Or.inr (Fin.ext (by
    have := j.isLt
    simp only [Fin.val_last]
    omega))

/-- A valid Hamiltonian cycle in the switch-gadget graph: a single cycle on all vertices using
only syntactically allowed edges `hcAllow G`. -/
structure ValidCycle [Zero K] [One K] (σ : Perm (HCVertex k m (segCount G))) : Prop where
  /-- `σ` is a single cycle spanning every vertex of `HCVertex`. -/
  isCycle : σ.IsCycleOn Set.univ
  /-- Every step `(x, σ x)` is syntactically allowed in the switch-gadget graph. -/
  allow : ∀ x, hcAllow G x (σ x)

/-- Extracted Boolean assignment from a valid Hamiltonian cycle: `α r = true` iff `varTop r`
enters the left endpoint `varSpine r 0`. -/
@[expose] def extractAssign (σ : Perm (HCVertex k m (segCount G))) (r : Fin m) : Bool :=
  decide (σ (.varTop r) = .varSpine r 0)

/-- Extracted active internal-vertex subset: `i ∈ S` iff `eqSw1 i` is in Mode A. -/
@[expose] def extractActive (σ : Perm (HCVertex k m (segCount G))) : Finset (Fin k) :=
  Finset.univ.filter fun i => σ (.eqSw1 i 1) = .eqSw1 i 0

/-- Whether edge `p` is traversed by `G.chainNodes S`. -/
@[expose] def isUsedEdge (S : Finset (Fin k)) (p : Fin (k + 2) × Fin (k + 2)) : Bool :=
  decide (p ∈ (G.chainNodes S).zip (G.chainNodes S).tail)

/-- The vertices of `G.chainNodes S` are strictly increasing in topological order. -/
theorem pairwise_lt_chainNodes (S : Finset (Fin k)) :
    (G.chainNodes S).Pairwise (· < ·) := by
  dsimp only [chainNodes]
  rw [List.cons_append, List.pairwise_cons]
  have hlt_fr : (List.finRange k).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun _ _ _ _ hab => by
      simp only [List.getElem_finRange, Fin.lt_def, Fin.val_cast]
      exact hab
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      change (0 : Fin (k + 2)).val < i.val + 1
      simp only [Fin.val_zero]
      omega
    · rw [List.mem_singleton] at hx
      subst hx
      change (0 : Fin (k + 2)).val < k + 1
      simp only [Fin.val_zero]
      omega
  · rw [List.pairwise_append]
    refine ⟨(hlt_fr.filter _).map G.internal (fun _ _ h => Nat.succ_lt_succ h),
      List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_singleton] at hy
    subst hy
    change i.val + 1 < k + 1
    omega

/-- Membership characterization for `G.chainNodes S`. -/
theorem mem_chainNodes_iff (S : Finset (Fin k)) (u : Fin (k + 2)) :
    u ∈ G.chainNodes S ↔ u = G.src ∨ (∃ i ∈ S, u = G.internal i) ∨ u = G.snk := by
  dsimp only [chainNodes]
  rw [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩ | rfl)
    · exact Or.inl rfl
    · rw [List.mem_filter] at hi
      exact Or.inr (Or.inl ⟨i, of_decide_eq_true hi.2, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | ⟨i, hi, rfl⟩ | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩)
    · exact Or.inr (Or.inr rfl)

/-- Every `G.chainNodes S` contains at least `src` and `snk`. -/
theorem chainNodes_length_ge_two (S : Finset (Fin k)) : 2 ≤ (G.chainNodes S).length := by
  dsimp only [chainNodes]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The first vertex of `G.chainNodes S` is `G.src`. -/
theorem chainNodes_getElem_zero (S : Finset (Fin k)) :
    (G.chainNodes S)[0]'(by
      have := chainNodes_length_ge_two G S
      omega) = G.src := rfl

/-- The final vertex of `G.chainNodes S` is `G.snk`. -/
theorem chainNodes_getElem_last (S : Finset (Fin k)) :
    (G.chainNodes S)[(G.chainNodes S).length - 1]'(by
      have := chainNodes_length_ge_two G S
      omega) = G.snk := by
  have hne : G.chainNodes S ≠ [] :=
    List.ne_nil_of_length_pos (by
      have := chainNodes_length_ge_two G S
      omega)
  rw [← List.getLast_eq_getElem hne]
  simp [chainNodes]

end SharedLemmas

end SwitchGadget

end GatedDAG

end Cslib.Circuits.Arithmetic
